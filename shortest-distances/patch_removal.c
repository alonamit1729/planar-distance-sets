/* Check of the theorem "Removing points from a patch" (Section 6 of the note) on every patch inside two
   regions of the triangular lattice: the hexagon of side 2 (19 points) and a 4 x 6 parallelogram (24 points).

   A subset P with smallest distance 1 is a patch if one cluster of its unit triangles (clusters: triangles
   joined through common sides) covers it.  For every patch P the program removes one point, every pair of
   points, and every set of three or more points no two of which are neighbours, and tests whether the rest S
   is covered by one cluster of nondegenerate triangles with sides among the two shortest distances of S.  The
   theorem says: always for a set of points without neighbours (|P| >= 5, or |P| = 4 and one point); for two
   neighbours if all 8 neighbours of the pair are in P.

   Build and run: gcc -O2 -o patch_removal patch_removal.c && ./patch_removal > patch_removal.log   (about 2 minutes)
*/
#include <stdio.h>
#include <stdlib.h>
#define MAXN 24
#define MAXT 2024
int X[MAXN], Y[MAXN], N, nr[MAXN][MAXN], tri[MAXT][3], NT, par[MAXT];
static int nrm(int dx, int dy) { return dx * dx - dx * dy + dy * dy; }
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }

/* 1 if one cluster of triangles with sides among the k shortest distances of S covers S */
static int patch(unsigned S, int k) {
    if (__builtin_popcount(S) < 3) return 0;
    int v0 = 1 << 30, v1 = 1 << 30;
    for (int i = 0; i < N; i++) if (S >> i & 1) for (int j = i + 1; j < N; j++) if (S >> j & 1) {
        int t = nr[i][j];
        if (t < v0) { v1 = v0; v0 = t; } else if (t > v0 && t < v1) v1 = t;
    }
    int lim = (k == 1) ? v0 : v1, na = 0;
    static int act[MAXT], own[MAXN][MAXN]; static unsigned cov[MAXT];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) own[i][j] = -1;
    for (int t = 0; t < NT; t++) {
        int a = tri[t][0], b = tri[t][1], c = tri[t][2];
        if (!((S >> a & 1) && (S >> b & 1) && (S >> c & 1))) continue;
        if (nr[a][b] > lim || nr[a][c] > lim || nr[b][c] > lim) continue;
        par[t] = t; act[na++] = t;
        int e[3][2] = {{a, b}, {a, c}, {b, c}};
        for (int q = 0; q < 3; q++) { int *o = &own[e[q][0]][e[q][1]]; if (*o < 0) *o = t; else par[find(t)] = find(*o); }
    }
    for (int i = 0; i < na; i++) cov[act[i]] = 0;
    for (int i = 0; i < na; i++) { int t = act[i]; cov[find(t)] |= (1u << tri[t][0]) | (1u << tri[t][1]) | (1u << tri[t][2]); }
    for (int i = 0; i < na; i++) if (cov[act[i]] == S) return 1;
    return 0;
}

static void run(const char *name) {
    NT = 0;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) nr[i][j] = nrm(X[i] - X[j], Y[i] - Y[j]);
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) for (int c = b + 1; c < N; c++) {
        if ((X[b] - X[a]) * (Y[c] - Y[a]) == (Y[b] - Y[a]) * (X[c] - X[a])) continue;
        tri[NT][0] = a; tri[NT][1] = b; tri[NT][2] = c; NT++;
    }
    long np = 0, one = 0, onebad = 0, far = 0, farbad = 0, adj = 0, adjbad = 0, ring = 0, ringbad = 0, ind = 0, indbad = 0;
    for (unsigned P = 0; P < (1u << N); P++) {
        int n = __builtin_popcount(P);
        if (n < 4 || !patch(P, 1)) continue;
        int unit = 0;                                   /* smallest distance 1: no scaled copies */
        for (int i = 0; i < N && !unit; i++) if (P >> i & 1) for (int j = i + 1; j < N; j++) if ((P >> j & 1) && nr[i][j] == 1) { unit = 1; break; }
        if (!unit) continue;
        np++;
        for (int i = 0; i < N; i++) if (P >> i & 1) { one++; if (!patch(P & ~(1u << i), 2)) onebad++; }
        if (n < 5) continue;
        unsigned nb[MAXN];                              /* any number of points, no two of them neighbours */
        for (int i = 0; i < N; i++) { nb[i] = 0; for (int j = 0; j < N; j++) if (nr[i][j] == 1) nb[i] |= 1u << j; }
        for (unsigned R = P; R; R = (R - 1) & P) {
            if (__builtin_popcount(R) < 3 || n - __builtin_popcount(R) < 3) continue;
            int ok = 1;
            for (int i = 0; i < N && ok; i++) if ((R >> i & 1) && (nb[i] & R)) ok = 0;
            if (!ok) continue;
            ind++; if (!patch(P & ~R, 2)) indbad++;
        }
        for (int i = 0; i < N; i++) if (P >> i & 1) for (int j = i + 1; j < N; j++) if (P >> j & 1) {
            int bad = !patch(P & ~(1u << i) & ~(1u << j), 2);
            if (nr[i][j] != 1) { far++; farbad += bad; continue; }
            adj++; adjbad += bad;
            int c = 0;
            for (int z = 0; z < N; z++) if (z != i && z != j && (P >> z & 1) && (nr[z][i] == 1 || nr[z][j] == 1)) c++;
            if (c == 8) { ring++; ringbad += bad; }
        }
    }
    printf("%s: %d points, %ld patches with at least 4 points\n", name, N, np);
    printf("   one point removed: %ld cases, rest not one patch of its two shortest distances: %ld\n", one, onebad);
    printf("   two points, not neighbours: %ld cases, not one patch: %ld\n", far, farbad);
    printf("   two neighbours: %ld cases, not one patch: %ld\n", adj, adjbad);
    printf("   two neighbours with all 8 neighbours of the pair present: %ld cases, not one patch: %ld\n", ring, ringbad);
    printf("   three or more points, no two of them neighbours: %ld cases, not one patch: %ld\n", ind, indbad);
    fflush(stdout);
}

int main(void) {
    N = 0;
    for (int x = -2; x <= 2; x++) for (int y = -2; y <= 2; y++) if (abs(x - y) <= 2) { X[N] = x; Y[N] = y; N++; }
    run("hexagon of side 2");
    N = 0;
    for (int x = 0; x < 6; x++) for (int y = 0; y < 4; y++) { X[N] = x; Y[N] = y; N++; }
    run("parallelogram 4 x 6");
    return 0;
}
