// All rank patterns of m points in convex position with at most eight distances and a given diameter graph.
//
// The points p_0..p_{m-1} are in strictly convex position, in cyclic order.  A pair at the r-th smallest distance has rank r;
// rank 8 is the largest distance D, and the pairs of rank 8 are exactly the edges of the graph.  Rules (all necessary):
//  (B) for a pair a, b the perpendicular bisector meets each boundary arc from a to b once, so along the arc from a to b the
//      sign of |xa| - |xb| is -...-, at most one 0, +...+.
//  (S) two points c, d on the same side of the line jk do not have |jc| = |jd| and |kc| = |kd|.
//  (T) for every rank, fewer than TAU points never meet all pairs of that rank.
//  (G) for four points whose six ranks are known the Gram determinant vanishes.  In the gaps x_r = d_r^2 - d_(r-1)^2 > 0 it is a
//      cubic (gram.txt, without one-signed factors).  If a rational combination of these cubics has no negative coefficient
//      and is not zero, there is no solution.  A linear program in floating point proposes the combination; its coefficients
//      are then computed exactly with FLINT, and the node is closed only if the exact combination has the property.
// The search branches on an open rank.  A leaf has all ranks fixed and passes all rules; it is printed.
//
// usage: ranks M TAU gram.txt [K part] < graphs      a line of input:  id  number-of-edges  a b  a b ...
//        with K > 1 only every K-th node at depth SPLIT is searched (part = 0..K-1)
// output: "L id r01 r02 ..." for a leaf, "G id nodes ... " at the end of a graph
#include <bits/stdc++.h>
#include <flint/fmpz.h>
#include <flint/fmpz_mat.h>
#include <flint/nmod_mat.h>
using namespace std;
typedef long long ll;
const int R = 8, SPLIT = 12;
const unsigned long PRIME = (1UL << 61) - 1;

// ---- the cubics ---------------------------------------------------------------------------------------------------
typedef vector<pair<int, ll>> Poly;                      // (index of a monomial of degree 3, coefficient)
struct Entry { bool impossible = false; vector<Poly> eqs; };
vector<Entry> entries;
vector<int> table_(1 << (3 * 6), -1);                    // six ranks (minus 1), 3 bits each -> entry
int NM = 0;                                              // number of monomials of degree 3

void monomials(int degree, vector<array<int, R>> &out, array<int, R> e = {}, int i = 0) {
    if (i == R - 1) { e[i] = degree; out.push_back(e); return; }
    for (int x = degree; x >= 0; x--) { e[i] = x; monomials(degree - x, out, e, i + 1); }
}

void load(const char *file) {
    map<array<int, R>, int> index;
    vector<array<int, R>> all; monomials(3, all);
    for (auto &e : all) index[e] = NM++;
    const int pair_[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    ifstream in(file); string line;
    while (getline(in, line)) {
        istringstream s(line); int r[6]; string kind; Entry E;
        for (int &x : r) { s >> x; x--; }
        s >> kind;
        if (kind == "X") E.impossible = true;
        else if (kind != "0") {
            int terms = stoi(kind), degree = 0; vector<pair<array<int, R>, ll>> T(terms);
            for (auto &[e, c] : T) { degree = 0; for (int &x : e) { s >> x; degree += x; } s >> c; }
            vector<array<int, R>> up; monomials(3 - degree, up);   // lower degree: multiply up to degree 3
            for (auto &u : up) {
                Poly p;
                for (auto &[e, c] : T) { auto f = e; for (int i = 0; i < R; i++) f[i] += u[i]; p.push_back({index[f], c}); }
                E.eqs.push_back(p);
            }
        }
        int id = entries.size(), v[4] = {0, 1, 2, 3}; entries.push_back(E);
        do {
            int code = 0;
            for (int a = 0, i = 0; a < 4; a++) for (int b = a + 1; b < 4; b++, i++) code |= r[pair_[v[a]][v[b]]] << (3 * i);
            table_[code] = id;
        } while (next_permutation(v, v + 4));
    }
    if (count(table_.begin(), table_.end(), -1)) { fprintf(stderr, "gram.txt is incomplete\n"); exit(1); }
}

// ---- the linear test ----------------------------------------------------------------------------------------------
// Is there y >= 1 (the monomials, scaled) with p(y) = 0 for all cubics p?  With z = y - 1 >= 0 this is a phase-one simplex
// tableau to which the cubics are added one at a time.  Row: NM coefficients, right side, multipliers of the cubics.
long n_cert = 0, n_reject = 0, n_drop = 0;
struct LP {
    static constexpr int MAX = 128;
    int k = 0, W;
    vector<double> T; vector<int> basis; vector<const Poly *> src;
    LP() : W(NM + 1 + MAX) {}
    double *row(int i) { return &T[(size_t)i * W]; }

    void pivot(vector<double> &a, int r, int c) {        // the row a under construction has index k
        double *p = r == k ? a.data() : row(r), f = 1 / p[c]; int w = NM + 1 + src.size();
        for (int j = 0; j < w; j++) p[j] *= f;
        p[c] = 1;
        for (int i = 0; i <= k; i++) if (i != r) {
            double *q = i == k ? a.data() : row(i); f = q[c];
            if (f != 0) { for (int j = 0; j < w; j++) q[j] -= f * p[j]; q[c] = 0; }
        }
    }
    void append(vector<double> &a, int c) { pivot(a, k, c); T.insert(T.end(), a.begin(), a.end()); basis.push_back(c); k++; }

    // Adds a cubic.  True: contradiction, proved exactly.  A cubic that causes numerical trouble is left out (this only weakens the test).
    bool add(const Poly &p) {
        if ((int)src.size() == MAX) return false;
        const int RHS = NM; vector<double> a(W, 0.0); double big = 0;
        for (auto &[i, c] : p) big = max(big, fabs((double)c));
        for (auto &[i, c] : p) { a[i] = c / big; a[RHS] -= c / big; }
        int me = RHS + 1 + src.size(); a[me] = 1; src.push_back(&p);
        for (int i = 0; i < k; i++) { double f = a[basis[i]], *q = row(i); if (f != 0) { for (int j = 0; j < me; j++) a[j] -= f * q[j]; a[basis[i]] = 0; } }
        if (a[RHS] < 0) for (int j = 0; j <= me; j++) a[j] = -a[j];
        for (int it = 0; it < 400; it++) {
            if (a[RHS] < 1e-9) {                         // satisfied: put the row into the basis, or drop it if dependent
                int c = -1; double b = 1e-7;
                for (int j = 0; j < NM; j++) if (fabs(a[j]) > b) { b = fabs(a[j]); c = j; }
                if (c < 0) { src.pop_back(); return false; }
                a[RHS] = 0; append(a, c); return false;
            }
            int c = -1; double b = 1e-9;
            for (int j = 0; j < NM; j++) if (a[j] > b) { c = j; if (it >= 200) break; b = a[j]; }
            if (c < 0) {                                 // a z = positive with a <= 0, z >= 0
                if (a[RHS] > 1e-7) { if (certified(a)) return true; n_reject++; }
                break;
            }
            int r = k; double q = a[RHS] / a[c], pv = a[c];
            for (int i = 0; i < k; i++) if (row(i)[c] > 1e-9) {
                double v = row(i)[RHS] / row(i)[c];
                if (v < q - 1e-13 || (v < q + 1e-13 && row(i)[c] > pv)) { q = v; r = i; pv = row(i)[c]; }
            }
            if (r == k) { if (a[c] < 1e-7) break; append(a, c); return false; }
            pivot(a, r, c); basis[r] = c;
            for (int i = 0; i < k; i++) { double &z = row(i)[RHS]; if (z < 0 && z > -1e-9) z = 0; }
        }
        n_drop++; src.pop_back(); return false;
    }

    // The tableau row a suggests which cubics take part and at which monomials (the basis) the combination vanishes.
    // Solve for the multipliers over Q and look at the signs of all coefficients of the exact combination.
    bool certified(const vector<double> &a) {
        n_cert++; vector<int> S; double big = 0; int s = src.size();
        for (int i = 0; i < s; i++) big = max(big, fabs(a[NM + 1 + i]));
        for (int i = 0; i < s; i++) if (fabs(a[NM + 1 + i]) > 1e-9 * big) S.push_back(i);
        s = S.size(); if (!s) return false;
        vector<char> in_basis(NM, 0); for (int b : basis) in_basis[b] = 1;
        vector<int> at(NM, -1); int t = 0;
        for (int i : S) for (auto &[m, c] : *src[i]) if (in_basis[m] && at[m] < 0) at[m] = t++;
        vector<vector<ll>> D(s, vector<ll>(t, 0));
        for (int i = 0; i < s; i++) for (auto &[m, c] : *src[S[i]]) if (at[m] >= 0) D[i][at[m]] = c;
        fmpz_mat_t X; fmpz_mat_init(X, s - 1, 1); fmpz_t den; fmpz_init_set_ui(den, 1); bool ok = s == 1;
        if (s > 1) {                                     // s - 1 independent columns, chosen modulo a prime
            nmod_mat_t N; nmod_mat_init(N, s - 1, t, PRIME); vector<int> col;
            for (int i = 0; i < s - 1; i++) for (int c = 0; c < t; c++) nmod_mat_set_entry(N, i, c, D[i][c] >= 0 ? D[i][c] : PRIME - (unsigned long)(-D[i][c]));
            if (nmod_mat_rref(N) == s - 1) for (int i = 0, c = 0; i < s - 1; i++) { while (!nmod_mat_get_entry(N, i, c)) c++; col.push_back(c); }
            nmod_mat_clear(N);
            if (!col.empty()) {
                fmpz_mat_t A, B; fmpz_mat_init(A, s - 1, s - 1); fmpz_mat_init(B, s - 1, 1);
                for (int c = 0; c < s - 1; c++) { for (int i = 0; i < s - 1; i++) fmpz_set_si(fmpz_mat_entry(A, c, i), D[i][col[c]]); fmpz_set_si(fmpz_mat_entry(B, c, 0), -D[s - 1][col[c]]); }
                ok = fmpz_mat_solve(X, den, A, B); fmpz_mat_clear(A); fmpz_mat_clear(B);
            }
        }
        if (ok) {                                        // multipliers X/den for the first s - 1 cubics and 1 for the last
            vector<fmpz> v(NM, 0); bool pos = true, neg = true, zero = true;
            for (int i = 0; i < s; i++) for (auto &[m, c] : *src[S[i]]) {
                const fmpz *z = i < s - 1 ? fmpz_mat_entry(X, i, 0) : den;
                if (c >= 0) fmpz_addmul_ui(&v[m], z, c); else fmpz_submul_ui(&v[m], z, -c);
            }
            for (auto &x : v) { int g = fmpz_sgn(&x); pos &= g >= 0; neg &= g <= 0; zero &= g == 0; fmpz_clear(&x); }
            ok = !zero && (pos || neg);
        }
        fmpz_mat_clear(X); fmpz_clear(den); return ok;
    }
};

// ---- the points ---------------------------------------------------------------------------------------------------
typedef uint16_t Set;                                    // set of ranks, bit r for rank r
typedef array<Set, 120> Dom;
int m, TAU, np, id_[20][20];
vector<pair<int, int>> pairs_;
struct Arc { vector<pair<int, int>> x; };                // (pair xa, pair xb) for the points x from a to b
struct Side { int jc, kc, jd, kd; };
struct Quad { int p[6]; };
vector<Arc> arcs; vector<Side> sides; vector<Quad> quads;
vector<vector<int>> arcs_of, sides_of;
static inline int low(Set d) { return __builtin_ctz(d); }
static inline int high(Set d) { return 31 - __builtin_clz(d); }
static inline bool single(Set d) { return !(d & (d - 1)); }

void setup() {
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { id_[i][j] = id_[j][i] = np++; pairs_.push_back({i, j}); }
    arcs_of.resize(np); sides_of.resize(np);
    for (auto [a, b] : pairs_) for (int s : {1, m - 1}) {
        Arc A; for (int x = (a + s) % m; x != b; x = (x + s) % m) A.x.push_back({id_[x][a], id_[x][b]});
        if (A.x.empty()) continue;
        for (auto [u, v] : A.x) { arcs_of[u].push_back(arcs.size()); arcs_of[v].push_back(arcs.size()); }
        arcs.push_back(A);
    }
    for (auto [j, k] : pairs_) for (bool inner : {true, false}) {
        vector<int> v; for (int x = 0; x < m; x++) if (x != j && x != k && (x > j && x < k) == inner) v.push_back(x);
        for (size_t c = 0; c < v.size(); c++) for (size_t d = c + 1; d < v.size(); d++) {
            Side t{id_[j][v[c]], id_[k][v[c]], id_[j][v[d]], id_[k][v[d]]};
            for (int z : {t.jc, t.kc, t.jd, t.kd}) sides_of[z].push_back(sides.size());
            sides.push_back(t);
        }
    }
    for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) for (int c = b + 1; c < m; c++) for (int d = c + 1; d < m; d++)
        quads.push_back({{id_[a][b], id_[a][c], id_[a][d], id_[b][c], id_[b][d], id_[c][d]}});
}

// rules (B) and (S) until nothing changes; false: contradiction
bool propagate(Dom &d, vector<int> todo) {
    vector<char> in_arcs(arcs.size(), 0), in_todo(np, 0); vector<int> arc_todo;
    for (int p : todo) in_todo[p] = 1;
    auto set_ = [&](int p, Set s) { if (s != d[p]) { d[p] = s; if (!in_todo[p]) { in_todo[p] = 1; todo.push_back(p); } } return s != 0; };
    auto differ = [&](int a, int b, int c, int e) {      // if a and b have the same single rank, c and e differ
        if (!single(d[a]) || d[a] != d[b]) return true;
        if (single(d[c]) && !set_(e, d[e] & ~d[c])) return false;
        return !single(d[e]) || set_(c, d[c] & ~d[e]);
    };
    while (!todo.empty() || !arc_todo.empty()) {
        if (!todo.empty()) {
            int p = todo.back(); todo.pop_back(); in_todo[p] = 0;
            for (int k : arcs_of[p]) if (!in_arcs[k]) { in_arcs[k] = 1; arc_todo.push_back(k); }
            if (single(d[p])) for (int k : sides_of[p]) { auto &t = sides[k]; if (!differ(t.jc, t.jd, t.kc, t.kd) || !differ(t.kc, t.kd, t.jc, t.jd)) return false; }
            continue;
        }
        int k = arc_todo.back(); arc_todo.pop_back(); in_arcs[k] = 0;
        auto &A = arcs[k].x; int n = A.size(), S[20], F[21], B[21];
        const int NEG = 1, ZERO = 2, POS = 4;            // signs, and the last sign seen so far (a set of possibilities)
        F[0] = NEG;
        for (int i = 0; i < n; i++) {
            Set a = d[A[i].first], b = d[A[i].second];
            S[i] = (low(a) < high(b) ? NEG : 0) | (a & b ? ZERO : 0) | (high(a) > low(b) ? POS : 0);
            F[i + 1] = (F[i] & NEG ? S[i] & (NEG | ZERO) : 0) | (S[i] & POS);
            if (!F[i + 1]) return false;
        }
        B[n] = F[n];
        for (int i = n - 1; i >= 0; i--) {
            int f = S[i] & B[i + 1] & (F[i] & NEG ? NEG | ZERO | POS : POS);
            B[i] = (f & (NEG | ZERO) ? NEG : 0) | (f & POS ? F[i] : 0);
            Set a = d[A[i].first], b = d[A[i].second], a2 = 0, b2 = 0;
            for (Set x = a; x; x &= x - 1) {
                Set u = x & -x, ok = 0;
                if (f & NEG) ok |= b & ~(u | (u - 1));
                if (f & ZERO) ok |= b & u;
                if (f & POS) ok |= b & (u - 1);
                if (ok) { a2 |= u; b2 |= ok; }
            }
            if (!a2) return false;
            set_(A[i].first, a2); set_(A[i].second, b2);
        }
    }
    return true;
}

bool cover_at_least(const vector<pair<int, int>> &E, int k, unsigned removed) {
    if (k <= 0) return true;
    for (auto [a, b] : E) if (!(removed >> a & 1) && !(removed >> b & 1))
        return cover_at_least(E, k - 1, removed | 1u << a) && cover_at_least(E, k - 1, removed | 1u << b);
    return false;
}
bool covers(const Dom &d) {                              // rule (T)
    if (TAU > 0) for (int r = 1; r < R; r++) {
        vector<pair<int, int>> E; for (int p = 0; p < np; p++) if (d[p] >> r & 1) E.push_back(pairs_[p]);
        if (!cover_at_least(E, TAU, 0)) return false;
    }
    return true;
}

// ---- the search ---------------------------------------------------------------------------------------------------
long nodes, by_rules, by_cover, by_gram, leaves, frontier; int graph, K = 1, part = 0;
void node(Dom d, const vector<int> &changed, LP lp, vector<char> done, int depth) {
    if (K > 1 && depth == SPLIT && frontier++ % K != part) return;
    bool counts = depth >= SPLIT || part == 0;           // the nodes above the split are searched by every part
    nodes += counts;
    if (!propagate(d, changed)) { by_rules += counts; return; }
    if (!covers(d)) { by_cover += counts; return; }
    static vector<long> seen(entries.size(), 0); static long stamp = 0; stamp++;
    for (size_t k = 0; k < quads.size(); k++) if (!done[k]) {
        int code = 0; bool all = true;
        for (int i = 0; i < 6 && all; i++) { Set x = d[quads[k].p[i]]; all = single(x); code |= (low(x) - 1) << (3 * i); }
        if (!all) continue;
        done[k] = 1; int e = table_[code]; if (seen[e] == stamp) continue;
        seen[e] = stamp;
        bool bad = entries[e].impossible;
        for (auto &p : entries[e].eqs) if (!bad) bad = lp.add(p);
        if (bad) { by_gram += counts; return; }
    }
    vector<int> gain(np, 0);                             // how many quadruples a pair would complete
    for (size_t k = 0; k < quads.size(); k++) if (!done[k]) {
        int open = 0, w = -1; for (int z : quads[k].p) if (!single(d[z])) { w = z; if (++open > 1) break; }
        if (open == 1) gain[w]++;
    }
    static const double LOG[9] = {0, 0, 1, 1.585, 2, 2.322, 2.585, 2.807, 3};  // few possible ranks, many new quadruples
    int best = -1; double score = 1e9;
    for (int p = 0; p < np; p++) if (!single(d[p])) { double s = LOG[__builtin_popcount(d[p])] / (0.2 + gain[p] * gain[p]); if (s < score) { score = s; best = p; } }
    if (best < 0) {
        if (!counts) return;
        leaves++; printf("L %d", graph); for (int p = 0; p < np; p++) printf(" %d", low(d[p])); puts(""); return;
    }
    for (Set x = d[best]; x; x &= x - 1) { Dom f = d; f[best] = x & -x; node(f, {best}, lp, done, depth + 1); }
}

int main(int argc, char **argv) {
    m = atoi(argv[1]); TAU = atoi(argv[2]); load(argv[3]);
    if (argc > 5) { K = atoi(argv[4]); part = atoi(argv[5]); }
    setup(); vector<int> all(np); iota(all.begin(), all.end(), 0); string line;
    while (getline(cin, line)) {
        istringstream s(line); int edges; s >> graph >> edges; Dom d; d.fill(0);
        for (int p = 0; p < np; p++) d[p] = 0xFE;
        for (int i = 0; i < edges; i++) { int a, b; s >> a >> b; d[id_[a][b]] = 1 << R; }
        nodes = by_rules = by_cover = by_gram = leaves = frontier = n_cert = n_reject = n_drop = 0; clock_t t = clock();
        node(d, all, LP(), vector<char>(quads.size(), 0), 0);
        printf("G %d nodes %ld rules %ld cover %ld gram %ld leaves %ld certificates %ld rejected %ld dropped %ld sec %.1f\n", graph, nodes, by_rules,
               by_cover, by_gram, leaves, n_cert, n_reject, n_drop, double(clock() - t) / CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
