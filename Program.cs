//*****************************************************************************
//** 3347. Maximum Frequency of an Element After Performing Operations II lc **
//*****************************************************************************
//** Three numbers stand, their gaps too wide,                               **
//** Each bound by k where shifts collide.                                   **
//** One move allowed so choose with care,                                   **
//** To bind too close, not all that’s flair.                                **
//*****************************************************************************


// This is AI diahreah
// I know it's bad, I just want to see if it works.

int cmp_ll(const void *a, const void *b) {
    long long A = *(const long long*)a;
    long long B = *(const long long*)b;
    if (A < B) return -1;
    if (A > B) return 1;
    return 0;
}

long long *dup_and_sort_unique(long long *src, int n, int *out_n) {
    long long *arr = (long long*)malloc(sizeof(long long) * n);
    if (!arr) return NULL;
    for (int i = 0; i < n; ++i) arr[i] = src[i];
    qsort(arr, n, sizeof(long long), cmp_ll);
    int m = 0;
    for (int i = 0; i < n; ++i) {
        if (m == 0 || arr[i] != arr[m-1]) arr[m++] = arr[i];
    }
    *out_n = m;
    return arr;
}

int lower_bound_ll(long long *arr, int n, long long key) {
    int l = 0, r = n; // [l, r)
    while (l < r) {
        int mid = (l + r) >> 1;
        if (arr[mid] < key) l = mid + 1;
        else r = mid;
    }
    return l;
}

int upper_bound_ll(long long *arr, int n, long long key) {
    int l = 0, r = n; // [l, r)
    while (l < r) {
        int mid = (l + r) >> 1;
        if (arr[mid] <= key) l = mid + 1;
        else r = mid;
    }
    return l;
}

/* ---------- sparse table (range max) ---------- */

int floor_log2(int x) {
    int r = 0;
    while ((1 << (r+1)) <= x) ++r;
    return r;
}

/* build sparse table on array 'a' (length n). returns st array (LOG * n) row-major:
   st[level * n + i] = max on interval [i, i + (1<<level) - 1]
   caller must free returned pointer. */
int *build_sparse_table_int(const int *a, int n, int *out_LOG, int **out_lg) {
    if (n <= 0) { *out_LOG = 0; *out_lg = NULL; return NULL; }
    int LOG = floor_log2(n) + 1;
    int *st = (int*)malloc(sizeof(int) * LOG * n);
    if (!st) return NULL;
    int *lg = (int*)malloc(sizeof(int) * (n+1));
    if (!lg) { free(st); return NULL; }
    lg[0] = -1; // unused, keep consistent
    lg[1] = 0;
    for (int i = 2; i <= n; ++i) lg[i] = lg[i >> 1] + 1;

    // level 0
    for (int i = 0; i < n; ++i) st[i] = a[i];
    for (int level = 1; level < LOG; ++level) {
        int len = 1 << level;
        int half = 1 << (level - 1);
        int base = level * n;
        int prev = (level - 1) * n;
        for (int i = 0; i + len <= n; ++i) {
            int a1 = st[prev + i];
            int a2 = st[prev + i + half];
            st[base + i] = (a1 >= a2) ? a1 : a2;
        }
        for (int i = n - len + 1; i < n; ++i) {
            // fill tail values (safe fallback): use previous level's values where available
            // but guard bounds: set to previous value since interval doesn't fit
            st[base + i] = st[prev + i]; 
        }
    }

    *out_LOG = LOG;
    *out_lg = lg;
    return st;
}

int rmq_int(const int *st, int n, int LOG, int *lg, int l, int r) {
    if (l > r) return 0;
    int len = r - l + 1;
    int j = lg[len];
    int a = st[j * n + l];
    int b = st[j * n + r - (1 << j) + 1];
    return (a >= b) ? a : b;
}

/* ---------- main algorithm in C ---------- */

int maxFrequency(int* nums, int numsSize, int k, int numOperations) {
    if (numsSize <= 1) return numsSize;

    int n = numsSize;
    // Copy nums into long long array for safe arithmetic
    long long *A = (long long*)malloc(sizeof(long long) * n);
    if (!A) return 0;
    for (int i = 0; i < n; ++i) A[i] = (long long)nums[i];

    // Build events: for each a_i, event at L=a_i-k (+1), and R+1=a_i+k+1 (-1)
    long long *events_pos = (long long*)malloc(sizeof(long long) * 2 * n);
    int *events_delta = (int*)malloc(sizeof(int) * 2 * n);
    if (!events_pos || !events_delta) { free(A); if (events_pos) free(events_pos); if (events_delta) free(events_delta); return 0; }
    for (int i = 0; i < n; ++i) {
        long long L = A[i] - (long long)k;
        long long R1 = A[i] + (long long)k + 1; // R+1
        events_pos[2*i] = L;
        events_delta[2*i] = 1;
        events_pos[2*i+1] = R1;
        events_delta[2*i+1] = -1;
    }

    // Build coords array: include all event positions and all exact nums
    int coords_cap = 2*n + n;
    long long *coords_tmp = (long long*)malloc(sizeof(long long) * coords_cap);
    if (!coords_tmp) { free(A); free(events_pos); free(events_delta); return 0; }
    int cidx = 0;
    for (int i = 0; i < 2*n; ++i) coords_tmp[cidx++] = events_pos[i];
    for (int i = 0; i < n; ++i) coords_tmp[cidx++] = A[i];
    // deduplicate sorted
    qsort(coords_tmp, cidx, sizeof(long long), cmp_ll);
    int coords_n = 0;
    for (int i = 0; i < cidx; ++i) {
        if (coords_n == 0 || coords_tmp[i] != coords_tmp[coords_n-1]) coords_tmp[coords_n++] = coords_tmp[i];
    }

    // delta array (per coordinate)
    long long *delta = (long long*)calloc(coords_n, sizeof(long long));
    if (!delta) { free(A); free(events_pos); free(events_delta); free(coords_tmp); return 0; }

    // map events into delta
    for (int i = 0; i < 2*n; ++i) {
        int idx = lower_bound_ll(coords_tmp, coords_n, events_pos[i]);
        if (idx >= 0 && idx < coords_n && coords_tmp[idx] == events_pos[i]) {
            delta[idx] += events_delta[i];
        } else {
            // Should not happen because coords contains events_pos
        }
    }

    // coverage per coordinate (prefix sum of delta)
    int *coverage = (int*)malloc(sizeof(int) * coords_n);
    if (!coverage) { free(A); free(events_pos); free(events_delta); free(coords_tmp); free(delta); return 0; }
    long long cur = 0;
    for (int i = 0; i < coords_n; ++i) {
        cur += delta[i];
        if (cur > INT_MAX) coverage[i] = INT_MAX;
        else coverage[i] = (int)cur;
    }

    // exact frequency per coordinate (counts placed into the coords index for each exact A[i])
    int *exact_freq = (int*)calloc(coords_n, sizeof(int));
    if (!exact_freq) { free(A); free(events_pos); free(events_delta); free(coords_tmp); free(delta); free(coverage); return 0; }
    for (int i = 0; i < n; ++i) {
        int idx = lower_bound_ll(coords_tmp, coords_n, A[i]);
        if (idx >= 0 && idx < coords_n && coords_tmp[idx] == A[i]) {
            exact_freq[idx] += 1;
        }
    }

    // Build sparse table for exact_freq (range max)
    int LOG = 0;
    int *lg = NULL;
    int *st = build_sparse_table_int(exact_freq, coords_n, &LOG, &lg);
    if (!st) { free(A); free(events_pos); free(events_delta); free(coords_tmp); free(delta); free(coverage); free(exact_freq); return 0; }

    // For each coord index i, segment is [coords[i], coords[i+1]-1] (or coords[i] if last)
    long long best = 1;
    for (int i = 0; i < coords_n; ++i) {
        long long segL = coords_tmp[i];
        long long segR = (i + 1 < coords_n) ? (coords_tmp[i+1] - 1) : coords_tmp[i];

        // find indices range [l = i, r = upper_bound(coords, segR) - 1]
        int l = i;
        int ub = upper_bound_ll(coords_tmp, coords_n, segR);
        int r = ub - 1;
        if (r < l) {
            // no exact values fall inside this integer segment
            r = l - 1; // empty
        }

        int maxExact = 0;
        if (l <= r) maxExact = rmq_int(st, coords_n, LOG, lg, l, r);

        int possible = coverage[i];
        int needOps = possible - maxExact;
        if (needOps < 0) needOps = 0;
        int add = (numOperations < needOps) ? numOperations : needOps;
        long long reach = (long long)maxExact + (long long)add;
        if (reach > best) best = reach;
    }

    if (best > n) best = n;

    /* free everything */
    free(A);
    free(events_pos);
    free(events_delta);
    free(coords_tmp);
    free(delta);
    free(coverage);
    free(exact_freq);
    free(st);
    free(lg);

    return (int)best;
}
