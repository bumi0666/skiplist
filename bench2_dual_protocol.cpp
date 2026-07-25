#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <list>
#include <memory>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#define P                   0.5
#define N                   1000000
#define Q                   1000000
#define HOT_KEYS            250
#define MAX_LEVEL           12
#define HOT_ADMIT_THRESH    3
#define HOT_CACHE_CAPACITY  30000
#define N_RUNS              5

struct Zipf {
    double* cdf;
    int n;
};

static unsigned int prng = 0x12345678;

static inline unsigned int fast_rand() {
    prng ^= prng << 13;
    prng ^= prng >> 17;
    prng ^= prng << 5;
    return prng;
}

double now_sec() {
    using namespace std::chrono;
    static const steady_clock::time_point t0 = steady_clock::now();
    return duration<double>(steady_clock::now() - t0).count();
}

int random_level() {
    int lvl = 1;
    while (((double)rand() / RAND_MAX) < P && lvl < MAX_LEVEL)
        lvl++;
    return lvl;
}

Zipf* zipf_create(int n, double alpha) {
    Zipf* z = new Zipf;
    z->n = n;
    z->cdf = new double[n];

    double sum = 0.0;
    for (int i = 1; i <= n; i++)
        sum += 1.0 / std::pow((double)i, alpha);

    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc += 1.0 / std::pow((double)(i + 1), alpha);
        z->cdf[i] = acc / sum;
    }
    return z;
}

int zipf_next(Zipf* z) {
    double r = (double)rand() / RAND_MAX;
    int lo = 0;
    int hi = z->n - 1;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (z->cdf[mid] < r) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

void zipf_free(Zipf* z) {
    delete[] z->cdf;
    delete z;
}

struct PlainNode {
    int key;
    PlainNode* forward[MAX_LEVEL];
};

struct PlainSkipList {
    int level;
    PlainNode* header;
};

PlainNode* plain_create_node(int key) {
    PlainNode* n = new PlainNode;
    n->key = key;
    for (int i = 0; i < MAX_LEVEL; i++) n->forward[i] = nullptr;
    return n;
}

PlainSkipList* plain_create() {
    PlainSkipList* sl = new PlainSkipList;
    sl->level = 1;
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

    curr = curr->forward[0];
    if (curr && curr->key == key) return;

    int lvl = random_level();
    if (lvl > sl->level) {
        for (int i = sl->level; i < lvl; i++) update[i] = sl->header;
        sl->level = lvl;
    }

    PlainNode* nn = plain_create_node(key);
    for (int i = 0; i < lvl; i++) {
        nn->forward[i] = update[i]->forward[i];
        update[i]->forward[i] = nn;
    }
}

int plain_search(PlainSkipList* sl, int key) {
    PlainNode* curr = sl->header;
    for (int i = sl->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
    }
    curr = curr->forward[0];
    return curr && curr->key == key;
}

void plain_free(PlainSkipList* sl) {
    PlainNode* curr = sl->header;
    while (curr) {
        PlainNode* next = curr->forward[0];
        delete curr;
        curr = next;
    }
    delete sl;
}

struct TreapNode {
    int key;
    unsigned int pri;
    TreapNode* left;
    TreapNode* right;
};

TreapNode* treap_new_node(int key) {
    TreapNode* n = new TreapNode;
    n->key = key;
    n->pri = fast_rand();
    n->left = nullptr;
    n->right = nullptr;
    return n;
}

static inline TreapNode* rotate_right(TreapNode* x) {
    TreapNode* y = x->left;
    x->left = y->right;
    y->right = x;
    return y;
}

static inline TreapNode* rotate_left(TreapNode* x) {
    TreapNode* y = x->right;
    x->right = y->left;
    y->left = x;
    return y;
}

TreapNode* treap_insert_node(TreapNode* node, int key) {
    if (!node) return treap_new_node(key);
    if (key < node->key) {
        node->left = treap_insert_node(node->left, key);
        if (node->left->pri > node->pri) node = rotate_right(node);
    } else if (key > node->key) {
        node->right = treap_insert_node(node->right, key);
        if (node->right->pri > node->pri) node = rotate_left(node);
    }
    return node;
}

TreapNode* treap_find(TreapNode* node, int key) {
    while (node) {
        if (key < node->key) node = node->left;
        else if (key > node->key) node = node->right;
        else return node;
    }
    return nullptr;
}

TreapNode* treap_delete_node(TreapNode* node, int key) {
    if (!node) return nullptr;
    if (key < node->key) {
        node->left = treap_delete_node(node->left, key);
    } else if (key > node->key) {
        node->right = treap_delete_node(node->right, key);
    } else {
        if (!node->left && !node->right) {
            delete node;
            return nullptr;
        }
        if (!node->right || (node->left && node->left->pri > node->right->pri)) {
            node = rotate_right(node);
            node->right = treap_delete_node(node->right, key);
        } else {
            node = rotate_left(node);
            node->left = treap_delete_node(node->left, key);
        }
    }
    return node;
}

void treap_free(TreapNode* node) {
    if (!node) return;
    treap_free(node->left);
    treap_free(node->right);
    delete node;
}

struct PlainTreap {
    TreapNode* root;
};

PlainTreap* plain_treap_create() {
    PlainTreap* t = new PlainTreap;
    t->root = nullptr;
    return t;
}

void plain_treap_insert(PlainTreap* t, int key) {
    t->root = treap_insert_node(t->root, key);
}

int plain_treap_search(PlainTreap* t, int key) {
    return treap_find(t->root, key) != nullptr;
}

void plain_treap_free(PlainTreap* t) {
    treap_free(t->root);
    delete t;
}

struct HotSet {
    virtual ~HotSet() = default;
    virtual bool contains(int key) = 0;
    virtual bool insert(int key) = 0;
    virtual bool erase(int key) = 0;
    virtual bool evict_one(int* victim_key) {
        (void)victim_key;
        return false;
    }
    virtual const char* name() const = 0;
};

struct HashHotSet : public HotSet {
    std::unordered_set<int> keys;
    bool contains(int key) override { return keys.find(key) != keys.end(); }
    bool insert(int key) override { return keys.insert(key).second; }
    bool erase(int key) override { return keys.erase(key) > 0; }
    const char* name() const override { return "SkipList + Hash"; }
};

struct HashLruHotSet : public HotSet {
    std::list<int> order;
    std::unordered_map<int, std::list<int>::iterator> pos;

    bool contains(int key) override {
        auto it = pos.find(key);
        if (it == pos.end()) return false;
        order.splice(order.begin(), order, it->second);
        it->second = order.begin();
        return true;
    }

    bool insert(int key) override {
        auto it = pos.find(key);
        if (it != pos.end()) {
            order.splice(order.begin(), order, it->second);
            it->second = order.begin();
            return false;
        }
        order.push_front(key);
        pos[key] = order.begin();
        return true;
    }

    bool erase(int key) override {
        auto it = pos.find(key);
        if (it == pos.end()) return false;
        order.erase(it->second);
        pos.erase(it);
        return true;
    }

    bool evict_one(int* victim_key) override {
        if (order.empty()) return false;
        *victim_key = order.back();
        order.pop_back();
        pos.erase(*victim_key);
        return true;
    }

    const char* name() const override { return "SkipList + HashLRU"; }
};

struct SortedArrayHotSet : public HotSet {
    std::vector<int> keys;
    bool contains(int key) override {
        return std::binary_search(keys.begin(), keys.end(), key);
    }
    bool insert(int key) override {
        auto it = std::lower_bound(keys.begin(), keys.end(), key);
        if (it != keys.end() && *it == key) return false;
        keys.insert(it, key);
        return true;
    }
    bool erase(int key) override {
        auto it = std::lower_bound(keys.begin(), keys.end(), key);
        if (it == keys.end() || *it != key) return false;
        keys.erase(it);
        return true;
    }
    const char* name() const override { return "SkipList + SortedArray"; }
};

struct RbTreeHotSet : public HotSet {
    std::set<int> keys;
    bool contains(int key) override { return keys.find(key) != keys.end(); }
    bool insert(int key) override { return keys.insert(key).second; }
    bool erase(int key) override { return keys.erase(key) > 0; }
    const char* name() const override { return "SkipList + RBTree"; }
};

struct TreapHotSet : public HotSet {
    TreapNode* root = nullptr;
    ~TreapHotSet() override { treap_free(root); }
    bool contains(int key) override { return treap_find(root, key) != nullptr; }
    bool insert(int key) override {
        if (treap_find(root, key)) return false;
        root = treap_insert_node(root, key);
        return true;
    }
    bool erase(int key) override {
        if (!treap_find(root, key)) return false;
        root = treap_delete_node(root, key);
        return true;
    }
    const char* name() const override { return "SkipList + Treap"; }
};

struct SkipListHotSet : public HotSet {
    PlainSkipList* sl;
    SkipListHotSet() : sl(plain_create()) {}
    ~SkipListHotSet() override { plain_free(sl); }
    bool contains(int key) override { return plain_search(sl, key) != 0; }
    bool insert(int key) override {
        if (plain_search(sl, key)) return false;
        plain_insert(sl, key);
        return true;
    }
    bool erase(int key) override { return plain_erase(sl, key) != 0; }
    const char* name() const override { return "SkipList + HotSkipList"; }

    static int plain_erase(PlainSkipList* sl, int key) {
        PlainNode* update[MAX_LEVEL];
        PlainNode* curr = sl->header;
        for (int i = sl->level - 1; i >= 0; i--) {
            while (curr->forward[i] && curr->forward[i]->key < key)
                curr = curr->forward[i];
            update[i] = curr;
        }

        curr = curr->forward[0];
        if (!curr || curr->key != key) return 0;

        for (int i = 0; i < sl->level; i++) {
            if (update[i]->forward[i] != curr) break;
            update[i]->forward[i] = curr->forward[i];
        }
        delete curr;

        while (sl->level > 1 && sl->header->forward[sl->level - 1] == nullptr)
            sl->level--;
        return 1;
    }
};

struct CacheSkipList {
    PlainSkipList* base;
    HotSet* hot;
    int capacity;
    std::vector<int> access_count;
    std::vector<int> resident_keys;
    std::unordered_map<int, int> resident_pos;

    CacheSkipList(HotSet* hot_set, int cap)
        : base(plain_create()),
          hot(hot_set),
          capacity(cap),
          access_count(N * 2 + 2, 0) {}

    ~CacheSkipList() {
        delete hot;
        plain_free(base);
    }
};

void cache_insert(CacheSkipList* sl, int key) {
    plain_insert(sl->base, key);
}

static inline void resident_add(CacheSkipList* sl, int key) {
    sl->resident_pos[key] = (int)sl->resident_keys.size();
    sl->resident_keys.push_back(key);
}

static inline void resident_remove(CacheSkipList* sl, int key) {
    auto it = sl->resident_pos.find(key);
    if (it == sl->resident_pos.end()) return;
    int idx = it->second;
    int last = sl->resident_keys.back();
    sl->resident_keys[idx] = last;
    sl->resident_pos[last] = idx;
    sl->resident_keys.pop_back();
    sl->resident_pos.erase(it);
}

void cache_admit(CacheSkipList* sl, int key) {
    if (sl->resident_pos.find(key) != sl->resident_pos.end()) return;
    if ((int)sl->resident_keys.size() >= sl->capacity) {
        int victim_key = -1;
        if (!sl->hot->evict_one(&victim_key)) {
            int victim_idx = (int)(fast_rand() % sl->resident_keys.size());
            victim_key = sl->resident_keys[victim_idx];
            sl->hot->erase(victim_key);
        }
        resident_remove(sl, victim_key);
    }
    if (sl->hot->insert(key)) resident_add(sl, key);
}

int cache_search(CacheSkipList* sl, int key) {
    if (sl->hot->contains(key)) return 1;
    if (!plain_search(sl->base, key)) return 0;

    sl->access_count[key]++;
    if (sl->access_count[key] >= HOT_ADMIT_THRESH)
        cache_admit(sl, key);
    return 1;
}

struct Result {
    double total_ns = 0.0;
    double hot_ns = 0.0;
    long hot_cnt = 0;
    int found = 0;
    std::vector<double> latencies_ns;
    std::vector<double> hot_latencies_ns;
};

struct Stats {
    double avg_mean = 0.0;
    double avg_std = 0.0;
    double avg_min = 0.0;
    double p99_mean = 0.0;
    double p99_std = 0.0;
    double hot_mean = 0.0;
    double hot_std = 0.0;
    double hot_p99_mean = 0.0;
    double hot_p99_std = 0.0;
    long hot_cnt = 0;
};

static int query_keys[Q];

void gen_zipf_queries(Zipf* z) {
    for (int i = 0; i < Q; i++)
        query_keys[i] = zipf_next(z) * 2;
}

template <typename SearchFn>
Result bench(SearchFn search_fn) {
    Result r;
    r.latencies_ns.reserve(Q);
    r.hot_latencies_ns.reserve(Q / 2);

    double start = now_sec();
    for (int i = 0; i < Q; i++) {
        int key = query_keys[i];
        double t1 = now_sec();
        int found = search_fn(key);
        double elapsed_ns = (now_sec() - t1) * 1e9;
        r.found += found;
        r.latencies_ns.push_back(elapsed_ns);
        if (key < HOT_KEYS * 2) {
            r.hot_ns += elapsed_ns;
            r.hot_cnt++;
            r.hot_latencies_ns.push_back(elapsed_ns);
        }
    }
    r.total_ns = (now_sec() - start) * 1e9;
    return r;
}

double percentile_ns(std::vector<double> values, double p) {
    if (values.empty()) return 0.0;
    size_t idx = (size_t)std::ceil(p * values.size()) - 1;
    if (idx >= values.size()) idx = values.size() - 1;
    std::nth_element(values.begin(), values.begin() + idx, values.end());
    return values[idx];
}

Stats compute_stats(const double avgs[],
                    const double p99s[],
                    const double hots[],
                    const double hot_p99s[],
                    long hot_cnt) {
    Stats s;
    s.hot_cnt = hot_cnt;
    for (int i = 0; i < N_RUNS; i++) {
        s.avg_mean += avgs[i];
        s.p99_mean += p99s[i];
        s.hot_mean += hots[i];
        s.hot_p99_mean += hot_p99s[i];
    }
    s.avg_mean /= N_RUNS;
    s.p99_mean /= N_RUNS;
    s.hot_mean /= N_RUNS;
    s.hot_p99_mean /= N_RUNS;

    for (int i = 0; i < N_RUNS; i++) {
        s.avg_std += (avgs[i] - s.avg_mean) * (avgs[i] - s.avg_mean);
        s.p99_std += (p99s[i] - s.p99_mean) * (p99s[i] - s.p99_mean);
        s.hot_std += (hots[i] - s.hot_mean) * (hots[i] - s.hot_mean);
        s.hot_p99_std += (hot_p99s[i] - s.hot_p99_mean) * (hot_p99s[i] - s.hot_p99_mean);
    }
    s.avg_std = std::sqrt(s.avg_std / N_RUNS);
    s.p99_std = std::sqrt(s.p99_std / N_RUNS);
    s.hot_std = std::sqrt(s.hot_std / N_RUNS);
    s.hot_p99_std = std::sqrt(s.hot_p99_std / N_RUNS);

    s.avg_min = avgs[0];
    for (int i = 1; i < N_RUNS; i++) {
        if (avgs[i] < s.avg_min) s.avg_min = avgs[i];
    }
    return s;
}

void print_stats(const char* name, const Stats& s) {
    std::printf("%-24s | avg=%8.2f | p99=%8.2f | hot=%8.2f | hot_p99=%8.2f | cnt=%ld\n",
                name,
                s.avg_mean,
                s.p99_mean,
                s.hot_mean,
                s.hot_p99_mean,
                s.hot_cnt);
}

struct BenchSuite {
    PlainSkipList* plain = nullptr;
    PlainTreap* plain_treap = nullptr;
    CacheSkipList* hash_cache = nullptr;
    CacheSkipList* hash_lru_cache = nullptr;
    CacheSkipList* array_cache = nullptr;
    CacheSkipList* rbtree_cache = nullptr;
    CacheSkipList* treap_cache = nullptr;
    CacheSkipList* skip_cache = nullptr;
};

BenchSuite create_suite() {
    BenchSuite suite;
    suite.plain = plain_create();
    suite.plain_treap = plain_treap_create();
    suite.hash_cache = new CacheSkipList(new HashHotSet(), HOT_CACHE_CAPACITY);
    suite.hash_lru_cache = new CacheSkipList(new HashLruHotSet(), HOT_CACHE_CAPACITY);
    suite.array_cache = new CacheSkipList(new SortedArrayHotSet(), HOT_CACHE_CAPACITY);
    suite.rbtree_cache = new CacheSkipList(new RbTreeHotSet(), HOT_CACHE_CAPACITY);
    suite.treap_cache = new CacheSkipList(new TreapHotSet(), HOT_CACHE_CAPACITY);
    suite.skip_cache = new CacheSkipList(new SkipListHotSet(), HOT_CACHE_CAPACITY);
    return suite;
}

void destroy_suite(BenchSuite* suite) {
    plain_free(suite->plain);
    plain_treap_free(suite->plain_treap);
    delete suite->hash_cache;
    delete suite->hash_lru_cache;
    delete suite->array_cache;
    delete suite->rbtree_cache;
    delete suite->treap_cache;
    delete suite->skip_cache;
}

void populate_suite(BenchSuite* suite) {
    for (int i = 0; i < N; i++) {
        int key = i * 2;
        plain_insert(suite->plain, key);
        plain_treap_insert(suite->plain_treap, key);
        cache_insert(suite->hash_cache, key);
        cache_insert(suite->hash_lru_cache, key);
        cache_insert(suite->array_cache, key);
        cache_insert(suite->rbtree_cache, key);
        cache_insert(suite->treap_cache, key);
        cache_insert(suite->skip_cache, key);
    }
}

struct ProtocolResults {
    Stats plain;
    Stats plain_treap;
    Stats hash;
    Stats hash_lru;
    Stats array;
    Stats rbtree;
    Stats treap;
    Stats hot_skip;
};

void record_result(const Result& r,
                   int run,
                   double avgs[],
                   double hots[],
                   double p99s[],
                   double hot_p99s[]) {
    avgs[run] = r.total_ns / Q;
    hots[run] = r.hot_cnt ? r.hot_ns / r.hot_cnt : 0.0;
    p99s[run] = percentile_ns(r.latencies_ns, 0.99);
    hot_p99s[run] = percentile_ns(r.hot_latencies_ns, 0.99);
}

template <typename RunnerFn>
ProtocolResults finish_protocol(RunnerFn run_one, bool destroy_after_run) {
    double p_avgs[N_RUNS], p_hots[N_RUNS], p_p99s[N_RUNS], p_hot_p99s[N_RUNS];
    double pt_avgs[N_RUNS], pt_hots[N_RUNS], pt_p99s[N_RUNS], pt_hot_p99s[N_RUNS];
    double h_avgs[N_RUNS], h_hots[N_RUNS], h_p99s[N_RUNS], h_hot_p99s[N_RUNS];
    double l_avgs[N_RUNS], l_hots[N_RUNS], l_p99s[N_RUNS], l_hot_p99s[N_RUNS];
    double a_avgs[N_RUNS], a_hots[N_RUNS], a_p99s[N_RUNS], a_hot_p99s[N_RUNS];
    double r_avgs[N_RUNS], r_hots[N_RUNS], r_p99s[N_RUNS], r_hot_p99s[N_RUNS];
    double t_avgs[N_RUNS], t_hots[N_RUNS], t_p99s[N_RUNS], t_hot_p99s[N_RUNS];
    double s_avgs[N_RUNS], s_hots[N_RUNS], s_p99s[N_RUNS], s_hot_p99s[N_RUNS];

    Result rp, rpt, rh, rl, ra, rr, rt, rs;

    for (int run = 0; run < N_RUNS; run++) {
        BenchSuite* suite = run_one(run);

        rp = bench([&](int k) { return plain_search(suite->plain, k); });
        rpt = bench([&](int k) { return plain_treap_search(suite->plain_treap, k); });
        rh = bench([&](int k) { return cache_search(suite->hash_cache, k); });
        rl = bench([&](int k) { return cache_search(suite->hash_lru_cache, k); });
        ra = bench([&](int k) { return cache_search(suite->array_cache, k); });
        rr = bench([&](int k) { return cache_search(suite->rbtree_cache, k); });
        rt = bench([&](int k) { return cache_search(suite->treap_cache, k); });
        rs = bench([&](int k) { return cache_search(suite->skip_cache, k); });

        record_result(rp, run, p_avgs, p_hots, p_p99s, p_hot_p99s);
        record_result(rpt, run, pt_avgs, pt_hots, pt_p99s, pt_hot_p99s);
        record_result(rh, run, h_avgs, h_hots, h_p99s, h_hot_p99s);
        record_result(rl, run, l_avgs, l_hots, l_p99s, l_hot_p99s);
        record_result(ra, run, a_avgs, a_hots, a_p99s, a_hot_p99s);
        record_result(rr, run, r_avgs, r_hots, r_p99s, r_hot_p99s);
        record_result(rt, run, t_avgs, t_hots, t_p99s, t_hot_p99s);
        record_result(rs, run, s_avgs, s_hots, s_p99s, s_hot_p99s);

        if (destroy_after_run) {
            destroy_suite(suite);
            delete suite;
        }
    }

    ProtocolResults out;
    out.plain = compute_stats(p_avgs, p_p99s, p_hots, p_hot_p99s, rp.hot_cnt);
    out.plain_treap = compute_stats(pt_avgs, pt_p99s, pt_hots, pt_hot_p99s, rpt.hot_cnt);
    out.hash = compute_stats(h_avgs, h_p99s, h_hots, h_hot_p99s, rh.hot_cnt);
    out.hash_lru = compute_stats(l_avgs, l_p99s, l_hots, l_hot_p99s, rl.hot_cnt);
    out.array = compute_stats(a_avgs, a_p99s, a_hots, a_hot_p99s, ra.hot_cnt);
    out.rbtree = compute_stats(r_avgs, r_p99s, r_hots, r_hot_p99s, rr.hot_cnt);
    out.treap = compute_stats(t_avgs, t_p99s, t_hots, t_hot_p99s, rt.hot_cnt);
    out.hot_skip = compute_stats(s_avgs, s_p99s, s_hots, s_hot_p99s, rs.hot_cnt);
    return out;
}

ProtocolResults run_cumulative_protocol(BenchSuite* suite) {
    return finish_protocol([&](int run) {
        prng = 0x12345678 + run;
        return suite;
    }, false);
}

void print_protocol_block(const char* label, const ProtocolResults& pr) {
    std::printf("\n[%s]\n", label);
    std::printf("%-24s | %-10s | %-10s | %-10s | %-12s | %s\n",
                "Implementation",
                "avg mean",
                "p99 mean",
                "hot mean",
                "hot p99 mean",
                "hot_cnt");
    std::printf("----------------------------------------------------------------------------------------------------------------------\n");
    print_stats("Plain Skip List", pr.plain);
    print_stats("Plain Treap", pr.plain_treap);
    print_stats("SkipList + Hash", pr.hash);
    print_stats("SkipList + HashLRU", pr.hash_lru);
    print_stats("SkipList + SortedArray", pr.array);
    print_stats("SkipList + RBTree", pr.rbtree);
    print_stats("SkipList + Treap", pr.treap);
    print_stats("SkipList + HotSkipList", pr.hot_skip);
}

int main() {
    std::printf("N_RUNS            = %d\n", N_RUNS);
    std::printf("N                 = %d\n", N);
    std::printf("Q                 = %d\n", Q);
    std::printf("HOT_KEYS          = %d\n", HOT_KEYS);
    std::printf("HOT_ADMIT_THRESH  = %d\n", HOT_ADMIT_THRESH);
    std::printf("HOT_CACHE_CAP     = %d\n\n", HOT_CACHE_CAPACITY);

    const double alphas[] = {0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2, 1.3, 1.4, 1.5};
    const int n_alpha = (int)(sizeof(alphas) / sizeof(alphas[0]));

    for (int ai = 0; ai < n_alpha; ai++) {
        double alpha = alphas[ai];
        std::printf("\n==============================\n");
        std::printf("  Zipfian alpha = %.2f  (N=%d, runs=%d)\n", alpha, N, N_RUNS);
        std::printf("==============================\n", alpha);

        srand(423);
        prng = 0x12345678;
        Zipf* z = zipf_create(N, alpha);
        gen_zipf_queries(z);
        zipf_free(z);

        BenchSuite cumulative_suite = create_suite();
        srand(423);
        populate_suite(&cumulative_suite);
        ProtocolResults cumulative = run_cumulative_protocol(&cumulative_suite);
        ProtocolResults independent = finish_protocol([&](int run) {
            srand(423 + run);
            prng = 0x22345678 + run;
            BenchSuite* suite = new BenchSuite(create_suite());
            populate_suite(suite);
            return suite;
        }, true);

        print_protocol_block("Cumulative", cumulative);
        print_protocol_block("Independent", independent);

        destroy_suite(&cumulative_suite);
    }

    return 0;
}
