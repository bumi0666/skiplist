    #include <stdio.h>
    #include <stdlib.h>
    #include <time.h>

    #define P 0.5
    #define N 600000
    #define Q 600000
    #define PROMO_INTERVAL 16
    //#define DEMO_INTERVAL 64
    #define HOT_KEYS 50
    #define BASE_LEVEL 11
    #define MAX_LEVEL (BASE_LEVEL+1)
    #define MAX_HOT 512
    #define HOT_HASH_SIZE 128

    typedef struct Node {
        int key;
        int access_count; 
        long last_access_ts;
        int height;
        int hot_idx;
        struct Node* forward[MAX_LEVEL];
        struct Node* backward[MAX_LEVEL];
    } Node;

    Node* hot_hash[HOT_HASH_SIZE];

    static inline int hot_hash_idx(int key) {
    return (key >> 1) & (HOT_HASH_SIZE - 1);
}

    typedef struct SkipList {
        int level;
        long ts;
        Node* header;

        Node* hot_nodes[MAX_HOT];
        int hot_cnt;
    } SkipList;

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

    Node* pick_random_hot(SkipList* list) {
    if (list->hot_cnt == 0) return NULL;
    int idx = fast_rand8() % list->hot_cnt;
    return list->hot_nodes[idx];
    }   

    Node* find_pred_at_level(SkipList* list, int key, int level) {
        Node* curr = list->header;

        for (int i = list->level - 1; i >= level; i--) {
            while (curr->forward[i] && curr->forward[i]->key < key)
                curr = curr->forward[i];
        }
        return curr;
    }


    int random_level_base() {
        int lvl = 1;
        while (((double)rand() / RAND_MAX) < P && lvl < BASE_LEVEL)
            lvl++;
        return lvl;
    }

    Node* create_node(int key) {
        Node* n = (Node*)malloc(sizeof(Node));
        n->key = key;
        n->access_count = 0; 
        n->last_access_ts = 0;
        n->height = 1;
        n->hot_idx = -1;
        for (int i = 0; i < MAX_LEVEL; i++)
            { n->forward[i] = NULL; n->backward[i] = NULL; }
        return n;
    }

    SkipList* create_skiplist() {
        SkipList* list = (SkipList*)malloc(sizeof(SkipList));
        list->level = 1;
        list->header = create_node(-1);
        list->hot_cnt = 0;
        list->ts = 0;
        for (int i = 0; i < HOT_HASH_SIZE; i++) hot_hash[i] = NULL;
        return list;
    }

    void insert(SkipList* list, int key) {
        Node* update[MAX_LEVEL];
        Node* curr = list->header;

        for (int i = list->level - 1; i >= 0; i--) {
            while (curr->forward[i] && curr->forward[i]->key < key)
                curr = curr->forward[i];
            update[i] = curr;
        }

        int lvl = random_level_base();
        if (lvl > list->level) {
            for (int i = list->level; i < lvl; i++)
                update[i] = list->header;
            list->level = lvl;
        }

        Node* new_node = create_node(key);
        new_node->height = lvl;
        for (int i = 0; i < lvl; i++) {
            new_node->forward[i] = update[i]->forward[i];
            new_node->backward[i] = update[i];

            if (update[i]->forward[i])
                update[i]->forward[i]->backward[i] = new_node;

            update[i]->forward[i] = new_node;
        }
    }

void count_nodes_by_forward(SkipList* list) {
    printf("\n[Node count by forward pointers]\n");

    for (int lvl = 0; lvl < list->level; lvl++) {
        int cnt = 0;
        Node* curr = list->header->forward[lvl];
        while (curr) {
            cnt++;
            curr = curr->forward[lvl];
        }
        printf("Level %2d : %d nodes\n", lvl + 1, cnt);
    }
}

void print_key_access_counts(SkipList* list) {
    Node* curr = list->header->forward[0];

    printf("\n[key access counts]\n");
    while (curr) {
        printf("key=%d access=%d height=%d\n",
               curr->key, curr->access_count, curr->height);
        curr = curr->forward[0];
    }
}


void try_promote_fast(SkipList* list, Node* n, Node** preds) {
    if (n->height >= MAX_LEVEL) return;
    int lvl = n->height;
    //if (lvl >= list->level) return;

    if (lvl < BASE_LEVEL) {
        if ((fast_rand8() & 0x01) == 0) {
            Node* pred = preds[lvl];
            if (pred->forward[lvl] != n) {
                //n->forward[lvl] = pred->forward[lvl];
                //pred->forward[lvl] = n;
                //n->height++;
                n->forward[lvl] = pred->forward[lvl];
                n->backward[lvl] = pred;

                if (pred->forward[lvl])
                    pred->forward[lvl]->backward[lvl] = n;

                pred->forward[lvl] = n;
                n->height++;
            }
        }
    } 
    else {
        int required = PROMO_INTERVAL << (lvl - BASE_LEVEL + 1);
        if (n->access_count >= required) {
            Node* pred; 
            if (lvl < list->level) {pred=preds[lvl];}
            else {pred = list->header;}
            if (pred->forward[lvl] != n) {
                //n->forward[lvl] = pred->forward[lvl];
                //pred->forward[lvl] = n;
                //n->height++;
                n->forward[lvl] = pred->forward[lvl];
                n->backward[lvl] = pred;

                if (pred->forward[lvl])
                    pred->forward[lvl]->backward[lvl] = n;

                pred->forward[lvl] = n;
                n->height++;
            
                if (n->height == BASE_LEVEL + 1) {
            //list->hot_nodes[list->hot_cnt++] = n;
            if (n->hot_idx == -1 && list->hot_cnt < MAX_HOT) {
                hot_hash[hot_hash_idx(n->key)] = n;
            n->hot_idx = list->hot_cnt;
            list->hot_nodes[list->hot_cnt++] = n;
        }
    }
                n->access_count /= 2;
            }
        }
    }
    

    if (n->height > list->level) list->level = n->height;
}

void try_demote_fast(SkipList* list, Node* n) {
    if (n->height <= BASE_LEVEL)
        return;

    int lvl = n->height - 1;

    Node* pred = n->backward[lvl];
    Node* next = n->forward[lvl];

    if (pred)
        pred->forward[lvl] = next;
    if (next)
        next->backward[lvl] = pred;

    n->forward[lvl] = NULL;
    n->backward[lvl] = NULL;
    n->height--;

    if (n->height == BASE_LEVEL && n->hot_idx != -1) {
        int idx = n->hot_idx;
        Node* last = list->hot_nodes[--list->hot_cnt];

        list->hot_nodes[idx] = last;
        last->hot_idx = idx;

        n->hot_idx = -1;
        int hidx = hot_hash_idx(n->key);
        if (hot_hash[hidx] == n) hot_hash[hidx] = NULL;
    }

    while (list->level > 1 &&
           list->header->forward[list->level - 1] == NULL)
        list->level--;
}

int search(SkipList* list, int key) {
    list->ts++;
/*
    for (int i = 0; i < list->hot_cnt; i++) {
        Node* h = list->hot_nodes[i];
        if (h && h->key == key) {
            h->access_count++;
            h->last_access_ts = list->ts;
            return 1;
        }
    }
*/
    int idx = hot_hash_idx(key);
    Node* h = hot_hash[idx];

    if (h && h->key == key) {
        //list->ts++;
        h->access_count++;
        h->last_access_ts = list->ts;
        return 1;
    }

    Node* preds[MAX_LEVEL];
    Node* curr = list->header;

    for (int i = list->level - 1; i >= 0; i--) {
        while (curr->forward[i] && curr->forward[i]->key < key)
            curr = curr->forward[i];
        preds[i] = curr;
    }

    curr = curr->forward[0];
    if (curr && curr->key == key) {

        long idle = list->ts - curr->last_access_ts;
        long threshold = 1L << (curr->height + 1);

        curr->access_count++;

        if ((fast_rand8() & 0x07) == 0) {
            try_promote_fast(list, curr, preds);
        }
/*
        if (idle > threshold &&
            (fast_rand8() & 0x07) == 0 &&
            curr->height > BASE_LEVEL) {
                printf("!");
            try_demote_fast(list, curr);
        }
*/
    Node* cand = pick_random_hot(list);
    if (cand && (fast_rand8() & 0x07) == 0) {
        long idle2 = list->ts - cand->last_access_ts;
        long threshold2 = 1L << (cand->height + 1);

        if (idle2 > threshold2 && cand->height > BASE_LEVEL) {
            try_demote_fast(list, cand);
        }
    }
        curr->last_access_ts = list->ts;

        return 1;
    }
    return 0;
}


    int main() {
        srand(423);
        SkipList* list = create_skiplist();
        long hot_cnt = 0;
        double hot_time = 0.0;

        for (int i = 0; i < N; i++)
            insert(list, i * 2);

        double start = now_sec();

        int found = 0;
        
        for (int i = 0; i < Q; i++) {
            int key;
            int r = rand() % 100;

            if (r < 80) {
                key = (rand() % HOT_KEYS) * 2;
            } else {
                key = (rand() % N) * 2;
            }

            if (key < HOT_KEYS*2) {
            double t1 = now_sec();
            found += search(list, key);
            double t2 = now_sec();

            hot_time += (t2 - t1);
            hot_cnt++;
            } else {found += search(list, key);}
        }
            

        double end = now_sec();

        printf("found = %d\n", found);
        printf("search time: %.6f sec\n", end - start);
        printf("avg search: %.2f ns\n",
            (end - start) * 1e9 / Q);
        if (hot_cnt > 0) {
            printf("hot key avg search: %.2f ns\n",
            (hot_time * 1e9) / hot_cnt);
            }
        //count_nodes_by_forward(list);
        //print_key_access_counts(list);

        return 0;
    }
