#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <math.h>
#include <string.h>

/* ══════════════════════════════════════════════
 * 공통 파라미터
 * ══════════════════════════════════════════════ */
#define P              0.5
#define N              500000
#define Q              500000
#define HOT_KEYS       150
#define BASE_LEVEL     11
#define MAX_LEVEL      (BASE_LEVEL + 1)
#define MAX_HOT        512
#define PROMO_INTERVAL 64
#define ASCENT_THRESH  4
#define DESCENT_THRESH 1

/* ── v4 개선 파라미터 ──
 *
 * [변경 1] DIRECT_MAP_SIZE: N(500000) → 512
 *   - 이전: 포인터 4MB → L3 캐시를 잡아먹어 α 낮을 때 캐시 미스 폭발
 *   - 이후: 포인터 4KB → L1/L2 캐시에 충분히 안착 가능
 *   - HOT_KEYS=150개를 수용하기에 512(=2^9)는 충분하며,
 *     load factor ≈ 0.29 수준으로 collision을 낮게 유지
 *
 * [변경 2] 해시 함수: key/2 단순 인덱싱 → XOR-shift 해시 + key 비교
 *   - 이전: collision 감지 없이 direct_map[key/2]를 맹신
 *   - 이후: h->key == key 검사로 false-positive 완전 차단
 *
 * [변경 3] preds 수집 lazy화
 *   - 이전: 검색 시 항상 preds[i] = curr 기록 (스택 쓰기 오버헤드)
 *   - 이후: promotion 결정이 난 경우에만 hot_collect_preds()로 재순회
 *   - promotion 빈도(1/32)가 낮으므로 재순회 비용 < 매번 기록 비용
 *
 * [변경 4] direct_map 업데이트 위치 이동
 *   - 검색 성공 후 항상 갱신 → hot key가 자연스럽게 캐시로 승격
 */
/* ── v5 신규 변경 ──
 *
 * [v5-1] direct_map 등록과 promotion(레벨 승격)을 완전 분리
 *   - 이전(v4): hot_nodes[]에 올라간 노드만 direct_map에 등록됨
 *     → α=1.0에서 hot_cnt=17, direct_map 거의 비어있어 fast path 미작동
 *   - 이후(v5): access_count >= DM_ADMIT_THRESH(=3)이면 즉시 direct_map 등록
 *     → warm-up 빠르게 끝나 α=1.0에서도 fast path 충분히 작동
 *
 * [v5-2] cold key에 대한 direct_map 쓰기 제거
 *   - 이전(v4): slow path 히트 시 매번 direct_map[didx] = curr 수행
 *     → α=1.0에서 cold key 50만 번 쓰기 → 순수 오버헤드
 *   - 이후(v5): access_count >= DM_ADMIT_THRESH일 때만 갱신
 *     → 자주 보이는 key만 캐시에 올라오고 cold key는 쓰기 비용 0
 */
#define DIRECT_MAP_SIZE  512     /* 2의 거듭제곱 필수 (비트마스크 사용) */
#define DIRECT_MAP_MASK  (DIRECT_MAP_SIZE - 1)
#define DEMOTE_INTERVAL  64
#define DM_ADMIT_THRESH  3       /* 이 횟수 이상 접근된 key를 direct_map에 등록 */

/* ══════════════════════════════════════════════
 * Zipfian 분포 생성기
 * ══════════════════════════════════════════════ */
typedef struct {
    double* cdf;
    int     n;
} Zipf;

Zipf* zipf_create(int n, double alpha) {
    Zipf* z = (Zipf*)malloc(sizeof(Zipf));
    z->n   = n;
    z->cdf = (double*)malloc(sizeof(double) * n);
    double sum = 0.0;
    for (int i = 1; i <= n; i++)
        sum += 1.0 / pow((double)i, alpha);
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc += 1.0 / pow((double)(i + 1), alpha);
        z->cdf[i] = acc / sum;
    }
    return z;
}

int zipf_next(Zipf* z) {
    double r = (double)rand() / RAND_MAX;
    int lo = 0, hi = z->n - 1;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (z->cdf[mid] < r) lo = mid + 1;
        else                  hi = mid;
    }
    return lo;
}

void zipf_free(Zipf* z) { free(z->cdf); free(z); }

/* ══════════════════════════════════════════════
 * 공통 유틸
 * ══════════════════════════════════════════════ */
static unsigned int prng = 0x12345678;
static inline unsigned int fast_rand8() {
    prng ^= prng << 13;
    prng ^= prng >> 17;
    prng ^= prng << 5;
    return prng & 0xff;
}

double now_sec() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int random_level_base() {
    int lvl = 1;
    while (((double)rand() / RAND_MAX) < P && lvl < BASE_LEVEL)
        lvl++;
    return lvl;
}

int random_level_full() {
    int lvl = 1;
    while (((double)rand() / RAND_MAX) < P && lvl < MAX_LEVEL)
        lvl++;
    return lvl;
}

/* ══════════════════════════════════════════════
 * 1. 일반 Skip List
 * ══════════════════════════════════════════════ */
typedef struct PlainNode {
    int key;
    struct PlainNode* forward[MAX_LEVEL];
} PlainNode;

typedef struct {
    int level;
    PlainNode* header;
} PlainSkipList;

PlainNode* plain_create_node(int key) {
    PlainNode* n = (PlainNode*)malloc(sizeof(PlainNode));
    n->key = key;
    for (int i = 0; i < MAX_LEVEL; i++) n->forward[i] = NULL;
    return n;
}

PlainSkipList* plain_create() {
    PlainSkipList* sl = (PlainSkipList*)malloc(sizeof(PlainSkipList));
    sl->level  = 1;
    sl->header = plain_create_node(-1);
    return sl;
}

void plain_insert(PlainSkipList* sl, int key) {
    PlainNode* update[MAX_LEVEL];
    PlainNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        update[i] = curr;
    }
    int lvl = random_level_full();
    if (lvl > sl->level) {
        for (int i = sl->level; i < lvl; i++) update[i] = sl->header;
        sl->level = lvl;
    }
    PlainNode* nn = plain_create_node(key);
    for (int i = 0; i < lvl; i++) {
        nn->forward[i]        = update[i]->forward[i];
        update[i]->forward[i] = nn;
    }
}

int plain_search(PlainSkipList* sl, int key) {
    PlainNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--)
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
    curr = curr->forward[0];
    return curr && curr->key == key;
}

/* ══════════════════════════════════════════════
 * 2. Hot-Tier Skip List v4
 *
 * 핵심 변경:
 *   - direct_map: 크기 N → 512, XOR-shift 해시 + key 비교
 *   - preds 수집 lazy화: 검색 경로에서 제거, promote 시에만 재순회
 *   - direct_map 갱신: 검색 성공 시 항상 업데이트 (hot key 자동 승격)
 * ══════════════════════════════════════════════ */
typedef struct HotNode {
    int key;
    int access_count;
    long last_access_ts;
    int height;
    int hot_idx;
    struct HotNode* forward[MAX_LEVEL];
} HotNode;

/* [변경 1] 512 슬롯 해시 테이블 (≈4KB, L1/L2 친화적) */
static HotNode* direct_map[DIRECT_MAP_SIZE];

/* [변경 2] XOR-shift 해시: key를 DIRECT_MAP_SIZE 범위로 균등 분산 */
static inline int dm_hash(int key) {
    unsigned int k = (unsigned int)key;
    k ^= k >> 16;
    k *= 0x45d9f3b;
    k ^= k >> 16;
    return (int)(k & DIRECT_MAP_MASK);
}

typedef struct {
    int level;
    long ts;
    long demote_clock;
    HotNode* header;
    HotNode* hot_nodes[MAX_HOT];
    int hot_cnt;
} HotSkipList;

HotNode* hot_create_node(int key) {
    HotNode* n = (HotNode*)malloc(sizeof(HotNode));
    n->key = key; n->access_count = 0;
    n->last_access_ts = 0; n->height = 1; n->hot_idx = -1;
    for (int i = 0; i < MAX_LEVEL; i++)
        n->forward[i] = NULL;
    return n;
}

HotSkipList* hot_create() {
    HotSkipList* sl = (HotSkipList*)malloc(sizeof(HotSkipList));
    sl->level = 1; sl->ts = 0; sl->hot_cnt = 0; sl->demote_clock = 0;
    sl->header = hot_create_node(-1);
    for (int i = 0; i < DIRECT_MAP_SIZE; i++) direct_map[i] = NULL;
    return sl;
}

void hot_insert(HotSkipList* sl, int key) {
    HotNode* update[MAX_LEVEL];
    HotNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        update[i] = curr;
    }
    int lvl = random_level_base();
    if (lvl > sl->level) {
        for (int i = sl->level; i < lvl; i++) update[i] = sl->header;
        sl->level = lvl;
    }
    HotNode* nn = hot_create_node(key);
    nn->height = lvl;
    for (int i = 0; i < lvl; i++) {
        nn->forward[i]        = update[i]->forward[i];
        update[i]->forward[i] = nn;
    }
}

HotNode* pick_random_hot(HotSkipList* sl) {
    if (sl->hot_cnt == 0) return NULL;
    return sl->hot_nodes[fast_rand8() % sl->hot_cnt];
}

/*
 * [변경 3] hot_collect_preds: promotion이 결정된 경우에만 호출
 * 검색 경로에서 preds 기록을 제거했으므로, promote가 필요할 때
 * 루트부터 다시 순회해서 predecessor를 수집한다.
 * promotion 빈도(≈1/32)가 낮으므로 총 비용은 감소한다.
 */
static void hot_collect_preds(HotSkipList* sl, int key, HotNode* preds[]) {
    HotNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        preds[i] = curr;
    }
}

void hot_try_promote(HotSkipList* sl, HotNode* n, HotNode** preds) {
    if (n->height >= MAX_LEVEL) return;
    int lvl = n->height;
    if (lvl < BASE_LEVEL) {
        if ((fast_rand8() & 0x01) == 0) {
            HotNode* pred = preds[lvl];
            if (pred->forward[lvl] != n) {
                n->forward[lvl]    = pred->forward[lvl];
                pred->forward[lvl] = n;
                n->height++;
            }
        }
    } else {
        int required = PROMO_INTERVAL << (lvl - BASE_LEVEL + 1);
        if (n->access_count >= required) {
            HotNode* pred = (lvl < sl->level) ? preds[lvl] : sl->header;
            if (pred->forward[lvl] != n) {
                n->forward[lvl]    = pred->forward[lvl];
                pred->forward[lvl] = n;
                n->height++;
                if (n->height == BASE_LEVEL + 1) {
                    if (n->hot_idx == -1 && sl->hot_cnt < MAX_HOT) {
                        n->hot_idx = sl->hot_cnt;
                        sl->hot_nodes[sl->hot_cnt++] = n;
                    }
                }
                n->access_count /= 2;
            }
        }
    }
    if (n->height > sl->level) sl->level = n->height;
}

void hot_try_demote(HotSkipList* sl, HotNode* n) {
    if (n->height <= BASE_LEVEL) return;
    int lvl = n->height - 1;

    HotNode* pred = sl->header;
    while (pred->forward[lvl] && pred->forward[lvl] != n)
        pred = pred->forward[lvl];

    if (pred->forward[lvl] == n)
        pred->forward[lvl] = n->forward[lvl];

    n->forward[lvl] = NULL;
    n->height--;

    if (n->height == BASE_LEVEL && n->hot_idx != -1) {
        int idx = n->hot_idx;
        HotNode* last = sl->hot_nodes[--sl->hot_cnt];
        sl->hot_nodes[idx] = last;
        last->hot_idx = idx;
        n->hot_idx = -1;
        /* direct_map에서도 제거 */
        int hidx = dm_hash(n->key);
        if (direct_map[hidx] == n) direct_map[hidx] = NULL;
    }
    while (sl->level > 1 && sl->header->forward[sl->level - 1] == NULL)
        sl->level--;
}

int hot_search(HotSkipList* sl, int key) {
    sl->ts++;

    /* ── Fast path: direct_map (≈4KB, 캐시 친화적) ──
     * [변경 2] XOR-shift 해시 + key 비교로 collision 완전 차단
     * α 낮아도 이 배열 접근 자체는 L1/L2 캐시 안에서 끝남
     */
    int didx = dm_hash(key);
    HotNode* h = direct_map[didx];
    if (h && h->key == key) {
        h->access_count++;
        h->last_access_ts = sl->ts;

        if (++sl->demote_clock % DEMOTE_INTERVAL == 0) {
            HotNode* cand = pick_random_hot(sl);
            if (cand) {
                long idle      = sl->ts - cand->last_access_ts;
                long threshold = 1L << (cand->height + 1);
                if (idle > threshold && cand->height > BASE_LEVEL)
                    hot_try_demote(sl, cand);
            }
        }
        return 1;
    }

    /* ── Slow path: Skip List 순회 ──
     * [변경 3] preds 기록 없이 순수 검색만 수행
     * → Plain Skip List와 동일한 CPU 파이프라인 효율
     */
    HotNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--)
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
    curr = curr->forward[0];

    if (curr && curr->key == key) {
        curr->access_count++;
        curr->last_access_ts = sl->ts;

        /* [v5-1] promotion은 기존 조건 유지 (레벨 승격은 엄격하게) */
        if ((fast_rand8() & 0x1F) == 0) {
            HotNode* preds[MAX_LEVEL];
            hot_collect_preds(sl, key, preds);
            hot_try_promote(sl, curr, preds);
        }

        /* [v5-1,v5-2] direct_map 등록을 promotion과 분리:
         *   - access_count >= DM_ADMIT_THRESH면 즉시 fast path 등록
         *   - 조건 불만족(cold key)이면 쓰기 자체를 하지 않음
         *   - α=1.0에서 warm-up이 빠르게 끝나고 cold key 쓰기 오버헤드 0
         */
        if (curr->access_count >= DM_ADMIT_THRESH)
            direct_map[didx] = curr;

        return 1;
    }
    return 0;
}

/* ══════════════════════════════════════════════
 * 3. Splay-List
 * ══════════════════════════════════════════════ */
typedef struct SplayNode {
    int key;
    int hits;
    int height;
    struct SplayNode* forward[MAX_LEVEL];
    struct SplayNode* backward[MAX_LEVEL];
} SplayNode;

typedef struct {
    int level;
    SplayNode* header;
} SplayList;

SplayNode* splay_create_node(int key) {
    SplayNode* n = (SplayNode*)malloc(sizeof(SplayNode));
    n->key = key; n->hits = 0; n->height = 1;
    for (int i = 0; i < MAX_LEVEL; i++)
        { n->forward[i] = NULL; n->backward[i] = NULL; }
    return n;
}

SplayList* splay_create() {
    SplayList* sl = (SplayList*)malloc(sizeof(SplayList));
    sl->level  = 1;
    sl->header = splay_create_node(-1);
    return sl;
}

void splay_insert(SplayList* sl, int key) {
    SplayNode* update[MAX_LEVEL];
    SplayNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        update[i] = curr;
    }
    int lvl = random_level_base();
    if (lvl > sl->level) {
        for (int i = sl->level; i < lvl; i++) update[i] = sl->header;
        sl->level = lvl;
    }
    SplayNode* nn = splay_create_node(key);
    nn->height = lvl;
    for (int i = 0; i < lvl; i++) {
        nn->forward[i]  = update[i]->forward[i];
        nn->backward[i] = update[i];
        if (update[i]->forward[i])
            update[i]->forward[i]->backward[i] = nn;
        update[i]->forward[i] = nn;
    }
}

void splay_rebalance(SplayList* sl, SplayNode* n, SplayNode* preds[]) {
    if (n->height < MAX_LEVEL && n->hits >= ASCENT_THRESH) {
        int lvl = n->height;
        SplayNode* pred = (lvl < sl->level) ? preds[lvl] : sl->header;
        if (lvl >= sl->level) sl->level = lvl + 1;
        if (pred->forward[lvl] != n) {
            n->forward[lvl]  = pred->forward[lvl];
            n->backward[lvl] = pred;
            if (pred->forward[lvl])
                pred->forward[lvl]->backward[lvl] = n;
            pred->forward[lvl] = n;
            n->height++;
        }
        n->hits /= 2;
    }
    if (n->height > 1 && n->hits <= DESCENT_THRESH) {
        int lvl = n->height - 1;
        SplayNode* pred = n->backward[lvl];
        SplayNode* next = n->forward[lvl];
        if (pred) pred->forward[lvl]  = next;
        if (next) next->backward[lvl] = pred;
        n->forward[lvl] = NULL; n->backward[lvl] = NULL;
        n->height--;
        while (sl->level > 1 && sl->header->forward[sl->level - 1] == NULL)
            sl->level--;
    }
}

int splay_search(SplayList* sl, int key) {
    SplayNode* preds[MAX_LEVEL];
    SplayNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        preds[i] = curr;
    }
    curr = curr->forward[0];
    if (curr && curr->key == key) {
        curr->hits++;
        if ((fast_rand8() & 0x07) == 0)
            splay_rebalance(sl, curr, preds);
        return 1;
    }
    return 0;
}

/* ══════════════════════════════════════════════
 * 벤치마크
 * ══════════════════════════════════════════════ */
typedef struct {
    double total_ns;
    double hot_ns;
    long   hot_cnt;
    int    found;
} Result;

static int query_keys[Q];

void gen_zipf_queries(Zipf* z) {
    for (int i = 0; i < Q; i++)
        query_keys[i] = zipf_next(z) * 2;
}

Result bench_plain(PlainSkipList* sl) {
    Result r = {0};
    double start = now_sec();
    for (int i = 0; i < Q; i++) {
        int key = query_keys[i];
        if (key < HOT_KEYS * 2) {
            double t1 = now_sec();
            r.found += plain_search(sl, key);
            r.hot_ns += (now_sec() - t1) * 1e9;
            r.hot_cnt++;
        } else {
            r.found += plain_search(sl, key);
        }
    }
    r.total_ns = (now_sec() - start) * 1e9;
    return r;
}

Result bench_hot(HotSkipList* sl) {
    Result r = {0};
    double start = now_sec();
    for (int i = 0; i < Q; i++) {
        int key = query_keys[i];
        if (key < HOT_KEYS * 2) {
            double t1 = now_sec();
            r.found += hot_search(sl, key);
            r.hot_ns += (now_sec() - t1) * 1e9;
            r.hot_cnt++;
        } else {
            r.found += hot_search(sl, key);
        }
    }
    r.total_ns = (now_sec() - start) * 1e9;
    printf("  hot_cnt (promoted nodes) = %d\n", sl->hot_cnt);
    return r;
}

Result bench_splay(SplayList* sl) {
    Result r = {0};
    double start = now_sec();
    for (int i = 0; i < Q; i++) {
        int key = query_keys[i];
        if (key < HOT_KEYS * 2) {
            double t1 = now_sec();
            r.found += splay_search(sl, key);
            r.hot_ns += (now_sec() - t1) * 1e9;
            r.hot_cnt++;
        } else {
            r.found += splay_search(sl, key);
        }
    }
    r.total_ns = (now_sec() - start) * 1e9;
    return r;
}

void print_result(const char* name, Result r) {
    printf("%-22s | found=%d | avg=%7.2f ns | hot_avg=%6.2f ns (cnt=%ld)\n",
           name, r.found,
           r.total_ns / Q,
           r.hot_cnt ? r.hot_ns / r.hot_cnt : 0.0,
           r.hot_cnt);
}

int main() {
    double alphas[] = {1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0};
    int    n_alpha  = 11;

    for (int ai = 0; ai < n_alpha; ai++) {
        double alpha = alphas[ai];
        printf("\n==============================\n");
        printf("  Zipfian alpha = %.2f  (N=%d)\n", alpha, N);
        printf("==============================\n");

        srand(423);
        prng = 0x12345678;

        Zipf* z = zipf_create(N, alpha);
        gen_zipf_queries(z);
        zipf_free(z);

        PlainSkipList* plain = plain_create();
        HotSkipList*   hot   = hot_create();
        SplayList*     splay = splay_create();

        srand(423);
        for (int i = 0; i < N; i++) {
            plain_insert(plain, i * 2);
            hot_insert(hot, i * 2);
            splay_insert(splay, i * 2);
        }

        srand(423);
        Result rp = bench_plain(plain);
        srand(423);
        Result rh = bench_hot(hot);
        srand(423);
        Result rs = bench_splay(splay);

        printf("%-22s | %-8s | %-17s | %s\n",
               "Implementation", "found", "avg latency", "hot key latency");
        printf("---------------------------------------------------------------\n");
        print_result("Plain Skip List", rp);
        print_result("Hot-Tier v5", rh);
        print_result("Splay-List", rs);
    }

    return 0;
}