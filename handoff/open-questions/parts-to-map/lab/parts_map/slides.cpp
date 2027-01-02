// Exact map of a set of parts that slide, parts of any polyhedral shape.
//
// This program knows nothing of shapes. slides.py turns the parts into planes and calls it.
//
//   position     z = (shift of every loose part, and optionally the gap e)
//   plane        n.(t_j - t_i) + r e >= h      for two parts i < j, part 0 is held still
//   piece pair   a list of planes. The two pieces are apart exactly when one of them holds
//   room         a list of planes. All positions that satisfy them form one convex set
//
// The search starts with one room around the start. For every room it walks through all positions just
// outside: "the first k planes hold, plane k+1 fails". Such a region is kept only if it touches the room.
// The program takes a point of the region right next to the room. If two pieces collide there, the region is
// split by the planes of this piece pair. If a known room holds the point, the rest of the region is cut
// along the planes of that room. Otherwise a new room is made there, as large as the planes allow.
// When nothing is left, no motion leaves the rooms that were found.
//
// Linear programs are solved in floating point. Every answer is then confirmed in exact fractions, and
// repaired with exact steps if the confirmation fails. So no result depends on rounding.
//
// Build: g++ -O2 -std=c++17 -o slides slides.cpp        Input and output: see `engine` in slides.py
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef vector<uint32_t> Mag;

// ---------- whole numbers of any size, fast while they fit in 127 bits ----------
static void trim(Mag& a) { while (!a.empty() && !a.back()) a.pop_back(); }
static int cmpMag(const Mag& a, const Mag& b) {
  if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
  for (size_t i = a.size(); i--;) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
  return 0;
}
static Mag addMag(const Mag& a, const Mag& b) {
  Mag r; uint64_t c = 0;
  for (size_t i = 0; i < max(a.size(), b.size()) || c; i++) {
    c += (i < a.size() ? a[i] : 0ull) + (i < b.size() ? b[i] : 0ull);
    r.push_back((uint32_t)c); c >>= 32;
  }
  trim(r); return r;
}
static Mag subMag(const Mag& a, const Mag& b) {  // a >= b
  Mag r(a.size()); int64_t c = 0;
  for (size_t i = 0; i < a.size(); i++) {
    int64_t v = (int64_t)a[i] - (i < b.size() ? b[i] : 0) + c;
    c = v < 0 ? -1 : 0; r[i] = (uint32_t)v;
  }
  trim(r); return r;
}
static Mag mulMag(const Mag& a, const Mag& b) {
  if (a.empty() || b.empty()) return {};
  Mag r(a.size() + b.size(), 0);
  for (size_t i = 0; i < a.size(); i++) {
    uint64_t c = 0;
    for (size_t j = 0; j < b.size() || c; j++) {
      c += r[i + j] + (j < b.size() ? (uint64_t)a[i] * b[j] : 0ull);
      r[i + j] = (uint32_t)c; c >>= 32;
    }
  }
  trim(r); return r;
}
static void divMag(const Mag& a, const Mag& b, Mag& q, Mag& r) {  // schoolbook division, base 2^32
  if (cmpMag(a, b) < 0) { q.clear(); r = a; return; }
  if (b.size() == 1) {
    q.assign(a.size(), 0); uint64_t c = 0;
    for (size_t i = a.size(); i--;) { c = (c << 32) | a[i]; q[i] = (uint32_t)(c / b[0]); c %= b[0]; }
    trim(q); r.clear(); if (c) r.push_back((uint32_t)c);
    return;
  }
  int s = __builtin_clz(b.back());
  auto shl = [&](const Mag& x) {
    Mag y(x.size() + 1, 0);
    for (size_t i = 0; i < x.size(); i++) {
      y[i] |= x[i] << s;
      if (s) y[i + 1] = x[i] >> (32 - s);
    }
    return y;
  };
  Mag u = shl(a), v = shl(b); trim(v);
  size_t n = v.size(), m = u.size() - n;
  q.assign(m, 0);
  for (size_t j = m; j--;) {
    uint64_t num = ((uint64_t)u[j + n] << 32) | u[j + n - 1], qh = num / v[n - 1], rh = num % v[n - 1];
    while (qh >> 32 || (u128)qh * v[n - 2] > (((u128)rh << 32) | u[j + n - 2])) {
      qh--; rh += v[n - 1];
      if (rh >> 32) break;
    }
    int64_t bor = 0; uint64_t car = 0;
    for (size_t i = 0; i < n; i++) {
      car += qh * v[i];
      int64_t t = (int64_t)u[i + j] - (int64_t)(uint32_t)car + bor;
      u[i + j] = (uint32_t)t; bor = t >> 32; car >>= 32;
    }
    int64_t t = (int64_t)u[j + n] - (int64_t)car + bor;
    u[j + n] = (uint32_t)t;
    if (t < 0) {
      qh--; uint64_t c = 0;
      for (size_t i = 0; i < n; i++) { c += (uint64_t)u[i + j] + v[i]; u[i + j] = (uint32_t)c; c >>= 32; }
      u[j + n] += (uint32_t)c;
    }
    q[j] = (uint32_t)qh;
  }
  trim(q); u.resize(n); trim(u);
  r.assign(u.size(), 0);
  for (size_t i = 0; i < u.size(); i++) r[i] = (u[i] >> s) | (s && i + 1 < u.size() ? u[i + 1] << (32 - s) : 0);
  trim(r);
}

struct Int {
  i128 v = 0; Mag* m = nullptr; bool neg = false;  // m is set only when the number does not fit in v
  Int() {}
  Int(long long x) : v(x) {}
  static Int small(i128 x) { Int r; r.v = x; return r; }
  Int(const Int& o) : v(o.v), m(o.m ? new Mag(*o.m) : nullptr), neg(o.neg) {}
  Int(Int&& o) noexcept : v(o.v), m(o.m), neg(o.neg) { o.m = nullptr; }
  Int& operator=(const Int& o) { if (this != &o) { Mag* k = o.m ? new Mag(*o.m) : nullptr; delete m; m = k; v = o.v; neg = o.neg; } return *this; }
  Int& operator=(Int&& o) noexcept { swap(m, o.m); v = o.v; neg = o.neg; return *this; }
  ~Int() { delete m; }
  Mag mag() const {
    if (m) return *m;
    Mag r; u128 a = v < 0 ? -(u128)v : (u128)v;
    while (a) { r.push_back((uint32_t)a); a >>= 32; }
    return r;
  }
  bool isneg() const { return m ? neg : v < 0; }
  int sgn() const { return m ? (neg ? -1 : 1) : (v > 0) - (v < 0); }
  static Int make(bool ng, Mag a) {
    trim(a); Int r;
    if (a.size() < 4 || (a.size() == 4 && !(a[3] >> 31))) {
      u128 x = 0; for (size_t i = a.size(); i--;) x = (x << 32) | a[i];
      r.v = ng ? -(i128)x : (i128)x;
    } else { r.m = new Mag(move(a)); r.neg = ng; }
    return r;
  }
  double d() const {
    if (!m) return (double)v;
    double r = 0; for (size_t i = m->size(); i--;) r = r * 4294967296.0 + (*m)[i];
    return neg ? -r : r;
  }
  string str() const {
    Mag a = mag(), q, r; if (a.empty()) return "0";
    string s; while (!a.empty()) { divMag(a, Mag{1000000000u}, q, r); uint32_t x = r.empty() ? 0 : r[0]; a = q;
      for (int i = 0; i < 9; i++) { s += char('0' + x % 10); x /= 10; } }
    while (s.size() > 1 && s.back() == '0') s.pop_back();
    if (isneg()) s += '-';
    reverse(s.begin(), s.end()); return s;
  }
};
static Int operator-(const Int& a) { if (a.m) { Int r(a); r.neg = !a.neg; return r; } return Int::small(-a.v); }
static Int addBig(const Int& a, const Int& b, bool flip) {
  Mag x = a.mag(), y = b.mag(); bool p = a.isneg(), q = b.isneg() != flip;
  if (p == q) return Int::make(p, addMag(x, y));
  int c = cmpMag(x, y);
  return c >= 0 ? Int::make(p, subMag(x, y)) : Int::make(q, subMag(y, x));
}
static inline Int operator+(const Int& a, const Int& b) { i128 r; if (!a.m && !b.m && !__builtin_add_overflow(a.v, b.v, &r)) return Int::small(r); return addBig(a, b, false); }
static inline Int operator-(const Int& a, const Int& b) { i128 r; if (!a.m && !b.m && !__builtin_sub_overflow(a.v, b.v, &r)) return Int::small(r); return addBig(a, b, true); }
static inline Int operator*(const Int& a, const Int& b) { i128 r; if (!a.m && !b.m && !__builtin_mul_overflow(a.v, b.v, &r)) return Int::small(r); return Int::make(a.isneg() != b.isneg(), mulMag(a.mag(), b.mag())); }
static Int divExact(const Int& a, const Int& b) {
  if (!a.m && !b.m) return Int::small(a.v / b.v);
  Mag q, r; divMag(a.mag(), b.mag(), q, r); return Int::make(a.isneg() != b.isneg(), q);
}
static Int gcd(const Int& a, const Int& b) {
  if (!a.m && !b.m) {
    u128 x = a.v < 0 ? -(u128)a.v : a.v, y = b.v < 0 ? -(u128)b.v : b.v;
    while (y && ((x >> 64) || (y >> 64))) { u128 t = x % y; x = y; y = t; }
    uint64_t p = (uint64_t)x, q = (uint64_t)y;
    if (!y) return Int::small((i128)x);
    while (q) { uint64_t t = p % q; p = q; q = t; }
    return Int::small((i128)p);
  }
  Mag x = a.mag(), y = b.mag(), q, r;
  while (!y.empty()) { divMag(x, y, q, r); x = y; y = r; }
  return Int::make(false, x);
}
static Int parseInt(const string& s) {
  Int r; size_t i = s[0] == '-';
  for (; i < s.size(); i++) r = r * Int(10) + Int(s[i] - '0');
  return s[0] == '-' ? -r : r;
}

struct Q {  // fraction in lowest terms, d > 0
  Int n, d = Int(1);
  Q() {}
  Q(long long x) : n(x) {}
  Q(const Int& a) : n(a) {}
  Q(Int a, Int b) { if (b.isneg()) { a = -a; b = -b; } Int g = gcd(a, b); if (!(!g.m && g.v == 1)) { a = divExact(a, g); b = divExact(b, g); } n = move(a); d = move(b); }
  bool whole() const { return !d.m && d.v == 1; }
  int sgn() const { return n.sgn(); }
  double f() const { return n.d() / d.d(); }
  string str() const { return whole() ? n.str() : n.str() + "/" + d.str(); }
};
static Q operator-(const Q& a) { Q r(a); r.n = -r.n; return r; }
static Q operator+(const Q& a, const Q& b) { if (a.whole() && b.whole()) return Q(a.n + b.n); return Q(a.n * b.d + b.n * a.d, a.d * b.d); }
static Q operator-(const Q& a, const Q& b) { if (a.whole() && b.whole()) return Q(a.n - b.n); return Q(a.n * b.d - b.n * a.d, a.d * b.d); }
static Q operator*(const Q& a, const Q& b) { if (a.whole() && b.whole()) return Q(a.n * b.n); return Q(a.n * b.n, a.d * b.d); }
static Q operator/(const Q& a, const Q& b) { return Q(a.n * b.d, a.d * b.n); }
static int cmp(const Q& a, const Q& b) { return (a.n * b.d - b.n * a.d).sgn(); }
static Q parseQ(const string& s) { size_t k = s.find('/'); return k == string::npos ? Q(parseInt(s)) : Q(parseInt(s.substr(0, k)), parseInt(s.substr(k + 1))); }

// ---------- data ----------
struct Plane {
  int i, j; Int n[3], r, h; int normal;   // normal: number of its direction within the pair (i, j)
  double gn[3], gr, gh, w; long long wi;  // scaled to unit length; w and wi are the weight in "largest slack" programs
};
struct Pair { int i, j; vector<int> f; double lo[3], hi[3]; };
static int dim, loose, D;          // D = dim * loose = number of shift coordinates
static bool gapMode;               // the gap e is one more coordinate
static Q e0, e1;
static double scaleL;               // lengths are divided by this in floating point, a whole number
static Int capWhole;
static vector<Plane> planes;
static vector<Pair> pairsV;
// rows are written as one number: 2 * plane (the plane holds) or 2 * plane + 1 (it fails or just holds)
enum { E_LO = -1, E_HI = -2, CAP = -3, WIDE = -4, UNIT = -10, DIFF = -100000 };
// e >= e0, e <= e1, slack <= 1, slack <= a million, UNIT - c: +-v_c <= 1 for directions (the gap does not change: v_D = 0),
// DIFF - c: slack variable >= -(+-)(t_g - t_j)_k with c = ((g * 1000 + j) * 3 + k) * 2 + (0 or 1)

struct Pt { vector<Int> x; Int q = Int(1); vector<double> f; };  // x / q, f = the same in scaled floating point
static Pt makePt(const vector<Q>& z) {
  Pt p; for (auto& a : z) { Int g = gcd(p.q, a.d); p.q = p.q * divExact(a.d, g); }
  for (auto& a : z) { p.x.push_back(a.n * divExact(p.q, a.d)); p.f.push_back(a.f() / scaleL); }
  return p;
}
static vector<Q> ptQ(const Pt& p) { vector<Q> z; for (auto& a : p.x) z.push_back(Q(a, p.q)); return z; }

// value of plane p at a point; for a direction leave out h
static int signAt(const Plane& p, const Pt& z, bool direction) {
  Int s; for (int k = 0; k < dim; k++) if (p.n[k].sgn()) {
    Int u = z.x[(p.j - 1) * dim + k]; if (p.i) u = u - z.x[(p.i - 1) * dim + k];
    s = s + p.n[k] * u;
  }
  if (gapMode) s = s + p.r * z.x[D];
  if (!direction) s = s - p.h * z.q;
  return s.sgn();
}
static double valueAt(const Plane& p, const vector<double>& z) {
  double s = -p.gh; for (int k = 0; k < dim; k++) s += p.gn[k] * (z[(p.j - 1) * dim + k] - (p.i ? z[(p.i - 1) * dim + k] : 0));
  if (gapMode) s += p.gr * z[D];
  return s;
}
static const double FAR = 1e-6;
// sign of plane p at the point x, and if it is zero there, a little further along v
static int side(const Plane& p, const Pt& x, const Pt* v) {
  double s = valueAt(p, x.f);
  if (s > FAR) return 1;
  if (s < -FAR) return -1;
  int c = signAt(p, x, false);
  return c || !v ? c : signAt(p, *v, true);
}

// ---------- linear programs ----------
// min z_o subject to g.z >= b for every row. Row 0 is z_o >= bound. Column simplex on the dual.
struct Prog {
  int N, o; vector<int> code; vector<long long> w;  // w = weight of the slack variable in the row
  vector<double> g, b;
  int m() const { return (int)code.size(); }
};
struct Basis { vector<int> at; int enter = -1; int status = 0; double val = 0; vector<double> z; };  // at[p] = row or -1
static long long nLP = 0, nPivot = 0, nExact = 0, nRepair = 0;

static int slackVar, NV;
static void addRow(Prog& P, int code, bool weighted) {
  size_t k = P.g.size(); P.g.resize(k + P.N, 0.0); double* g = &P.g[k]; double b = 0; long long wi = 0;
  if (code >= 0) {
    const Plane& p = planes[code >> 1]; double s = code & 1 ? -1 : 1;
    for (int c = 0; c < dim; c++) { g[(p.j - 1) * dim + c] += s * p.gn[c]; if (p.i) g[(p.i - 1) * dim + c] -= s * p.gn[c]; }
    if (gapMode) g[D] = s * p.gr;
    b = s * p.gh;
    if (weighted) { wi = p.wi; g[slackVar] = p.w; }
  } else if (code == E_LO) { g[D] = 1; b = e0.f() / scaleL; }
  else if (code == E_HI) { g[D] = -1; b = -e1.f() / scaleL; }
  else if (code == CAP) { g[slackVar] = 1; b = -1; }
  else if (code == WIDE) { g[slackVar] = 1; b = -1e6; }
  else if (code <= DIFF) { int c = DIFF - code, k = (c >> 1) % 3, a = (c >> 1) / 3; double s = c & 1 ? -1 : 1;
    g[slackVar] = 1; g[(a / 1000 - 1) * dim + k] = s; if (a % 1000) g[(a % 1000 - 1) * dim + k] = -s; }
  else { int c = UNIT - code; g[c >> 1] = c & 1 ? -1 : 1; b = (c >> 1) == D ? 0 : -1; }
  P.code.push_back(code); P.w.push_back(wi); P.b.push_back(b);
}
static void exactRow(const Prog& P, int r, vector<Int>& g, Q& b, bool direction) {
  g.assign(P.N, Int()); int code = P.code[r];
  if (code >= 0) {
    const Plane& p = planes[code >> 1]; bool s = code & 1;
    for (int c = 0; c < dim; c++) { Int a = s ? -p.n[c] : p.n[c]; g[(p.j - 1) * dim + c] = a; if (p.i) g[(p.i - 1) * dim + c] = -a; }
    if (gapMode) g[D] = s ? -p.r : p.r;
    b = direction ? Q(0) : Q(s ? -p.h : p.h);
    if (P.w[r]) g[slackVar] = Int(P.w[r]);
  } else if (code == E_LO) { g[D] = Int(1); b = direction ? Q(0) : e0; }
  else if (code == E_HI) { g[D] = Int(-1); b = direction ? Q(0) : -e1; }
  else if (code == CAP) { g[slackVar] = Int(1); b = Q(-capWhole); }
  else if (code == WIDE) { g[slackVar] = Int(1); b = Q(-capWhole * Int(1000000)); }
  else if (code <= DIFF) { int c = DIFF - code, k = (c >> 1) % 3, a = (c >> 1) / 3; bool s = c & 1;
    g[slackVar] = Int(1); g[(a / 1000 - 1) * dim + k] = Int(s ? -1 : 1); if (a % 1000) g[(a % 1000 - 1) * dim + k] = Int(s ? 1 : -1); b = Q(0); }
  else { int c = UNIT - code; g[c >> 1] = Int(c & 1 ? -1 : 1); b = Q((c >> 1) == D ? 0 : -1); }
}

static void solveFloat(const Prog& P, Basis& B, bool direction) {
  nLP++;
  int N = P.N, m = P.m(); static vector<double> I, y, cb, d; 
  I.assign(N * N, 0); for (int i = 0; i < N; i++) I[i * N + i] = 1;
  y.assign(N, 0); y[P.o] = 1; d.assign(N, 0);
  B.at.assign(N, -1); B.at[P.o] = 0; B.z.assign(N, 0); B.z[P.o] = P.b[0]; B.status = 0; B.enter = -1;
  vector<double>& z = B.z;
  for (int it = 0; it < 2000; it++) {
    int in = -1; double best = 1e-9;
    for (int r = 0; r < m; r++) {
      const double* g = &P.g[(size_t)r * N]; double v = direction && P.code[r] >= 0 ? 0 : P.b[r];
      for (int k = 0; k < N; k++) v -= g[k] * z[k];
      if (v > best) { best = v; in = r; if (it > 300) break; }
    }
    if (in < 0) { B.val = z[P.o]; return; }
    const double* g = &P.g[(size_t)in * N];
    for (int p = 0; p < N; p++) { double s = 0; const double* R = &I[p * N]; for (int k = 0; k < N; k++) s += R[k] * g[k]; d[p] = s; }
    int out = -1; double big = 1e-9;
    for (int p = 0; p < N; p++) if (B.at[p] < 0 && fabs(d[p]) > big) { big = fabs(d[p]); out = p; }
    if (out < 0) {
      double th = 1e300;
      for (int p = 0; p < N; p++) if (B.at[p] >= 0 && d[p] > 1e-9) {
        double t = max(0.0, y[p]) / d[p];
        if (out < 0 || t < th - 1e-12 || (t < th + 1e-12 && (it > 300 ? B.at[p] < B.at[out] : d[p] > d[out]))) { th = min(th, t); out = p; }
      }
    }
    if (out < 0) { B.status = 1; B.enter = in; return; }
    nPivot++;
    double pv = 1 / d[out], *R = &I[out * N]; double th = y[out] * pv;
    for (int k = 0; k < N; k++) R[k] *= pv;
    for (int p = 0; p < N; p++) if (p != out && d[p]) { double f = d[p], *S = &I[p * N]; for (int k = 0; k < N; k++) S[k] -= f * R[k]; y[p] -= f * th; }
    y[out] = th; B.at[out] = in;
    for (int k = 0; k < N; k++) z[k] += best * R[k];
  }
  B.status = 2;
}

// Solve A x = c for a square matrix of fractions. Returns false if A is singular.
static bool gauss(vector<vector<Q>>& A, vector<Q>& x) {
  int n = A.size(); x.assign(n, Q());
  vector<int> col(n, -1); vector<char> used(n, 0);
  for (int c = 0; c < n; c++) {
    int best = -1, cnt = 1 << 30;
    for (int r = 0; r < n; r++) if (!used[r] && A[r][c].sgn()) { int k = 0; for (int q = c; q <= n; q++) k += A[r][q].sgn() != 0; if (k < cnt) { cnt = k; best = r; } }
    if (best < 0) return false;
    used[best] = 1; col[c] = best; auto& P = A[best]; Q iv = Q(1) / P[c];
    for (int q = c; q <= n; q++) if (P[q].sgn()) P[q] = P[q] * iv;
    for (int r = 0; r < n; r++) if (r != best && A[r][c].sgn()) { Q f = A[r][c]; for (int q = c; q <= n; q++) if (P[q].sgn()) A[r][q] = A[r][q] - f * P[q]; }
  }
  for (int c = 0; c < n; c++) x[c] = A[col[c]][n];
  return true;
}

struct Exact { int status; Q val; vector<Q> z; vector<pair<int, Q>> y; };  // y: multipliers (row, amount) that prove the value
// Confirm the basis in fractions. If it is not the best one, go on with exact steps (smallest index rule).
static Exact solveExact(const Prog& P, Basis& B, bool direction) {
  nExact++;
  int N = P.N, m = P.m(); vector<vector<Int>> g(m); vector<Q> b(m);
  vector<char> have(m, 0); auto row = [&](int r) -> vector<Int>& { if (!have[r]) { exactRow(P, r, g[r], b[r], direction); have[r] = 1; } return g[r]; };
  if (B.status == 2) { B.at.assign(N, -1); B.at[P.o] = 0; B.enter = -1; B.status = 0; }
  for (int round = 0;; round++) {
    vector<int> real; for (int p = 0; p < N; p++) if (B.at[p] >= 0) real.push_back(p);
    int k = real.size();
    // multipliers of the basis rows for a right-hand side c: sum y_r g_r = c on the coordinates in `real`.
    // The other coordinates must then agree as well, otherwise a free coordinate enters.
    auto combine = [&](const vector<Int>& c, vector<Q>& y, int& bad) {
      vector<vector<Q>> A(k, vector<Q>(k + 1));
      for (int a = 0; a < k; a++) { for (int q = 0; q < k; q++) A[a][q] = Q(row(B.at[real[q]])[real[a]]); A[a][k] = Q(c[real[a]]); }
      if (!gauss(A, y)) return false;
      bad = -1;
      for (int p = 0; p < N; p++) if (B.at[p] < 0) { Q s = -Q(c[p]); for (int q = 0; q < k; q++) if (row(B.at[real[q]])[p].sgn()) s = s + y[q] * Q(row(B.at[real[q]])[p]); if (s.sgn()) { bad = p; break; } }
      return true;
    };
    vector<Int> unit(N); unit[P.o] = Int(1);
    vector<Q> y; int bad; bool ok = combine(unit, y, bad) && bad < 0;
    if (ok) for (auto& a : y) if (a.sgn() < 0) ok = false;
    if (!ok) {  // the floating basis is useless: begin again from the trivial one
      if (round > 20000) { fprintf(stderr, "exact simplex failed\n"); exit(3); }
      nRepair++; B.at.assign(N, -1); B.at[P.o] = 0; B.status = 0; B.enter = -1; continue;
    }
    int in = -1; Exact R; 
    if (B.status == 1) in = B.enter;
    else {
      vector<vector<Q>> A(k, vector<Q>(k + 1)); vector<Q> zz;
      for (int a = 0; a < k; a++) { auto& gr = row(B.at[real[a]]); for (int q = 0; q < k; q++) A[a][q] = Q(gr[real[q]]); A[a][k] = b[B.at[real[a]]]; }
      if (!gauss(A, zz)) { B.at.assign(N, -1); B.at[P.o] = 0; continue; }
      R.z.assign(N, Q()); for (int a = 0; a < k; a++) R.z[real[a]] = zz[a];
      Pt z = makePt(R.z);
      for (int r = 0; r < m && in < 0; r++) {
        if (find(B.at.begin(), B.at.end(), r) != B.at.end()) continue;
        auto& gr = row(r); Int s; for (int q = 0; q < N; q++) if (gr[q].sgn() && z.x[q].sgn()) s = s + gr[q] * z.x[q];
        if ((s * b[r].d - b[r].n * z.q).sgn() < 0) in = r;
      }
      if (in < 0) {
        R.status = 0; R.val = R.z[P.o]; for (int q = 0; q < k; q++) if (y[q].sgn()) R.y.push_back({B.at[real[q]], y[q]});
        return R;
      }
      nRepair++;
    }
    vector<Q> d; if (!combine(row(in), d, bad)) { B.at.assign(N, -1); B.at[P.o] = 0; B.status = 0; continue; }
    if (bad >= 0) { B.at[bad] = in; B.status = 0; B.enter = -1; continue; }
    int out = -1; Q th;
    for (int q = 0; q < k; q++) if (d[q].sgn() > 0) { Q t = y[q] / d[q]; int c = out < 0 ? -1 : cmp(t, th); if (c < 0 || (c == 0 && B.at[real[q]] < B.at[real[out]])) { th = t; out = q; } }
    if (out < 0) {
      Q v = b[in]; for (int q = 0; q < k; q++) v = v - d[q] * b[B.at[real[q]]];
      if (v.sgn() <= 0) { B.status = 0; B.enter = -1; continue; }  // not violated after all
      R.status = 1; R.val = v; R.y.push_back({in, Q(1)}); for (int q = 0; q < k; q++) if (d[q].sgn()) R.y.push_back({B.at[real[q]], -d[q]});
      return R;
    }
    B.at[real[out]] = in; B.status = 0; B.enter = -1;
  }
}

// ---------- rooms and regions ----------
struct Room { vector<int> rows; int parent; Pt joint; double key; double born; int part; };  // part: number of its component
struct Node { char type; int ref; vector<int> kids; vector<pair<int, Int>> mult; int room; };
// N contradiction, S split by piece pair ref, R cut along room ref, O still open
struct Region { int room, node; vector<int> rows; vector<char> strict; Pt x; double key; long long seq; };
static vector<Room> rooms; static int parts = 0;  // parts: number of components
static vector<Node> nodes; static vector<vector<int>> roots;
struct Later { bool operator()(const Region* a, const Region* b) const { return a->key != b->key ? a->key > b->key : a->seq < b->seq; } };
static priority_queue<Region*, vector<Region*>, Later> todo;
static long long seqNo = 0; static set<pair<int, int>> links; static bool wantTree = true;
static vector<int> goalRows, goalOut; static int goalKind = 0;  // 0 none, 1 in, 2 out, 3 anywhere but the start, 4 some body leaves some other
static vector<Q> startPoint;

static Prog start(bool slack) {
  Prog P; P.N = NV + 1; P.o = slack ? slackVar : D;
  addRow(P, slack ? CAP : E_LO, false);
  if (slack && gapMode) addRow(P, E_LO, false);
  if (gapMode) addRow(P, E_HI, false);
  return P;
}
static vector<pair<int, Int>> wholeMult(const Prog& P, const vector<pair<int, Q>>& y, bool leaveOut) {
  Int l(1); for (auto& a : y) l = l * divExact(a.second.d, gcd(l, a.second.d));
  vector<pair<int, Int>> r;
  for (auto& a : y) if (!(leaveOut && (P.code[a.first] == CAP))) r.push_back({P.code[a.first], a.second.n * divExact(l, a.second.d)});
  return r;
}

// Does room `a` touch the region? If so, give a common point x (in gap mode one with the smallest gap, key).
static bool touch(const vector<int>& a, const vector<int>& z, Pt& x, double& key, vector<pair<int, Int>>* why, vector<Q>* exactPoint = nullptr, Q* val = nullptr) {
  Prog P = start(!gapMode); vector<int> all;
  for (int c : a) all.push_back(c);
  for (int c : z) if (find(all.begin(), all.end(), c) == all.end()) all.push_back(c);
  for (int c : all) addRow(P, c, !gapMode && find(all.begin(), all.end(), c ^ 1) == all.end());
  Basis B; solveFloat(P, B, false); Exact E = solveExact(P, B, false);
  bool yes = gapMode ? E.status == 0 : E.val.sgn() <= 0;  // slack variable is minus the slack
  if (!yes) { if (why) *why = wholeMult(P, E.y, true); return false; }
  E.z.resize(NV); x = makePt(E.z); if (gapMode) key = E.val.f() / scaleL;
  if (exactPoint) *exactPoint = E.z;
  if (val) *val = E.val;
  return true;
}
// A point of the region at which every strict row fails to be an equality. Prefers a point with room on all sides.
static bool inside(const vector<int>& z, const vector<char>& strict, Pt& y, vector<pair<int, Int>>* why) {
  for (int pass = 0; pass < 2; pass++) {
    Prog P = start(true); bool some = false;
    for (size_t r = 0; r < z.size(); r++) { bool s = strict[r] || (!pass && find(z.begin(), z.end(), z[r] ^ 1) == z.end()); some |= strict[r]; addRow(P, z[r], s); }
    Basis B; solveFloat(P, B, false);
    if (!pass && B.status == 0 && B.val > -1e-7 && some) continue;
    Exact E = solveExact(P, B, false);
    if (E.val.sgn() < 0 || !some) { E.z.resize(NV); y = makePt(E.z); return true; }
    if (pass) { if (why) *why = wholeMult(P, E.y, true); return false; }
  }
  return false;
}
static Pt toward(const Pt& y, const Pt& x) {
  Pt r; r.q = Int(1);  // a direction: the length does not matter, so the common denominator is dropped
  for (size_t k = 0; k < y.x.size(); k++) r.x.push_back(y.x[k] * x.q - x.x[k] * y.q);
  Int g; for (auto& a : r.x) g = gcd(g, a);
  if (g.sgn()) for (auto& a : r.x) a = divExact(a, g);
  double s = y.q.d() * x.q.d() / max(1.0, g.d()); for (auto& a : r.x) r.f.push_back(a.d() / s / scaleL);
  return r;
}
static bool inRoom(const vector<int>& rows, const Pt& x, const Pt* v) {
  for (int c : rows) if (side(planes[c >> 1], x, v) < 0) return false;
  return true;
}
// Do the two pieces collide at x, a little along v?
static bool collide(const Pair& K, const Pt& x, const Pt* v) {
  for (int k = 0; k < dim; k++) {
    double u = x.f[(K.j - 1) * dim + k] - (K.i ? x.f[(K.i - 1) * dim + k] : 0);
    if (u < K.lo[k] - FAR || u > K.hi[k] + FAR) return false;
  }
  for (int f : K.f) if (side(planes[f], x, v) >= 0) return false;
  return true;
}
// Can the two pieces collide somewhere in the convex set given by rows?
static long long nIdle = 0;
static bool mayCollide(const Pair& K, const vector<int>& rows, vector<int>& support) {
  for (int c : rows) {
    const Plane& r = planes[c >> 1]; if (r.i != K.i || r.j != K.j) continue;
    for (int f : K.f) {
      const Plane& p = planes[f];
      if (c == 2 * f || (p.normal == r.normal && p.gh <= r.gh - 1e-9 && (!gapMode || (p.gr == r.gr)))) { support.assign(1, c); return false; }
    }
  }
  nIdle++;
  Prog P = start(true);
  for (int c : rows) addRow(P, c, false);
  for (int f : K.f) addRow(P, 2 * f + 1, true);
  Basis B; solveFloat(P, B, false); double s = -B.val; bool yes;
  if (B.status || (s > 1e-11 && s < 1e-6)) { Exact E = solveExact(P, B, false); yes = E.status == 0 && E.val.sgn() < 0; }
  else yes = s > 0.5e-6;
  if (!yes) { support.clear(); for (int a : B.at) if (a >= 0 && P.code[a] >= 0) support.push_back(P.code[a]); }
  return yes;
}

static int makeRoom(const Pt& x, const Pt* v, int parent, double born) {
  struct Want { double s; int k, f; };
  vector<Want> want;
  for (size_t k = 0; k < pairsV.size(); k++) {
    double best = -1e300, bd = -1e300; int bf = -1;
    for (int f : pairsV[k].f) {
      double s = valueAt(planes[f], x.f); if (s < best - 1e-9 || s < -FAR) continue;
      if (side(planes[f], x, v) < 0) continue;
      double dv = 0; if (v) { dv = valueAt(planes[f], v->f) + planes[f].gh; }
      if (bf < 0 || s > best + 1e-9 || dv > bd) { best = s; bd = dv; bf = f; }
    }
    if (bf < 0) { fprintf(stderr, "no plane for a free piece pair\n"); exit(4); }
    want.push_back({best, (int)k, bf});
  }
  stable_sort(want.begin(), want.end(), [](const Want& a, const Want& b) { return a.s < b.s; });
  Room R; map<int, vector<int>> support; vector<int> owner;
  for (auto& w : want) {
    vector<int> s;
    if (mayCollide(pairsV[w.k], R.rows, s)) { R.rows.push_back(2 * w.f); owner.push_back(w.k); s.assign(1, 2 * w.f); }
    support[w.k] = s;
  }
  for (size_t r = R.rows.size(); r--;) {  // try to leave rows out again
    vector<int> rest = R.rows; rest.erase(rest.begin() + r);
    map<int, vector<int>> fresh; bool ok = true; vector<int> s;
    if (mayCollide(pairsV[owner[r]], rest, s)) continue;
    fresh[owner[r]] = s;
    for (auto& a : support) if (a.first != owner[r] && find(a.second.begin(), a.second.end(), R.rows[r]) != a.second.end()) {
      vector<int> t; if (mayCollide(pairsV[a.first], rest, t)) { ok = false; break; }
      fresh[a.first] = t;
    }
    if (!ok) continue;
    for (auto& a : fresh) support[a.first] = a.second;
    R.rows = rest; owner.erase(owner.begin() + r);
  }
  R.part = parent >= 0 ? rooms[parent].part : parts++; R.parent = parent; R.joint = x; R.key = 0; R.born = born;
  rooms.push_back(R); return rooms.size() - 1;
}

// ---------- goals ----------
static vector<Q> goalPoint, goalDir; static Q goalGap; static int goalRoom = -1;
static double goalDistance(int r) {  // how far the goal planes are from being met in this room, 0 if they can be met
  Prog P = start(true); for (int c : rooms[r].rows) addRow(P, c, false);
  for (int c : goalRows) addRow(P, c, true);
  Basis B; solveFloat(P, B, false); return B.status ? 1e9 : max(0.0, B.val);
}
// Smallest value of -(+-)(t_g - t_j)_k in a room, or of the same for directions of length at most 1 in which the room goes on.
static Exact farthest(int r, int g, int j, int k, int s, bool direction) {
  Prog P; P.N = NV + 1; P.o = slackVar; addRow(P, WIDE, false);
  if (direction) for (int c = 0; c < 2 * NV; c++) addRow(P, UNIT - c, false);
  else if (gapMode) { addRow(P, E_LO, false); addRow(P, E_HI, false); }
  for (int c : rooms[r].rows) addRow(P, c, false);
  addRow(P, DIFF - (((g * 1000 + j) * 3 + k) * 2 + s), false);
  Basis B; solveFloat(P, B, direction); Exact E = solveExact(P, B, direction);
  for (auto& a : E.y) a.first = P.code[a.first];
  return E;
}
// A direction in which the room goes on forever and every goal part leaves every other part. Exact.
static bool escapes(int r, vector<Q>& dir) {
  dir.assign(NV, Q());
  vector<vector<Q>> found;
  if (goalKind == 4) {
    for (int g = 1; g <= loose; g++) for (int k = 0; k < dim; k++) for (int s = 0; s < 2; s++) {
      Exact E = farthest(r, g, 0, k, s, true); if (E.val.sgn() < 0) { E.z.resize(NV); dir = E.z; return true; }
    }
    return false;
  }
  for (int g : goalOut) for (int j = 0; j <= loose; j++) {
    if (j == g) continue;
    bool ok = false;
    for (auto& v : found) { for (int k = 0; k < dim && !ok; k++) { Q a = v[(g - 1) * dim + k]; if (j) a = a - v[(j - 1) * dim + k]; if (a.sgn()) ok = true; } if (ok) break; }
    for (int k = 0; k < dim && !ok; k++) for (int s = 0; s < 2 && !ok; s++) {
      Exact E = farthest(r, g, j, k, s, true);
      if (E.val.sgn() < 0) { E.z.resize(NV); found.push_back(E.z); ok = true; }
    }
    if (!ok) return false;
  }
  // add the directions with weights 1, t, t^2, ... until no needed difference vanishes
  for (long long t = 1; t < 1000; t++) {
    Q w(1); dir.assign(NV, Q());
    for (auto& v : found) { for (int k = 0; k < NV; k++) dir[k] = dir[k] + w * v[k]; w = w * Q(t); }
    bool ok = true;
    for (int g : goalOut) for (int j = 0; j <= loose; j++) if (j != g) {
      bool some = false; for (int k = 0; k < dim; k++) { Q a = dir[(g - 1) * dim + k]; if (j) a = a - dir[(j - 1) * dim + k]; if (a.sgn()) some = true; }
      if (!some) ok = false;
    }
    if (ok) return true;
  }
  return false;
}
struct Win { double key; Q gap; vector<Q> point; int room; };
static vector<Win> wins;  // gap mode: a goal is counted when the search has reached its gap
static bool checkGoal(int r, double level) {
  if (goalKind == 1) {
    Pt x; double key = level; vector<Q> z; Q val;
    if (!touch(rooms[r].rows, goalRows, x, key, nullptr, &z, &val)) return false;
    if (!gapMode) { goalPoint = z; goalRoom = r; return true; }
    wins.push_back({max(key, level), val, z, r});
  } else if (goalKind == 2 || goalKind == 4) {
    vector<Q> v; if (!escapes(r, v)) return false;
    goalDir = v; goalRoom = r; return true;
  } else if (goalKind == 3) {
    for (int g = 1; g <= loose; g++) for (int k = 0; k < dim; k++) for (int s = 0; s < 2; s++) {
      Exact E = farthest(r, g, 0, k, s, false); const Q& a = startPoint[(g - 1) * dim + k];
      if (cmp(E.val, s ? a : -a) < 0) { E.z.resize(NV); goalPoint = E.z; goalRoom = r; return true; }
    }
  }
  return false;
}

// ---------- the search ----------
static void pushRegion(int room, int parentNode, vector<int> rows, vector<char> strict, double level) {
  // A row that is already there, or whose opposite is there as a strict row, is handled here.
  int id = nodes.size(); nodes.push_back({'O', -1, {}, {}, room});
  if (parentNode >= 0) nodes[parentNode].kids.push_back(id); else roots[room].push_back(id);
  Region* g = new Region{room, id, move(rows), move(strict), Pt(), 0, 0};
  double key = rooms[room].key; vector<pair<int, Int>> why;
  if (!touch(rooms[room].rows, g->rows, g->x, key, &why)) { nodes[id].type = 'N'; if (wantTree) nodes[id].mult = why; delete g; return; }
  g->key = gapMode ? max(level, key) : key; g->seq = ++seqNo; todo.push(g);
}
static void openRoom(int r, double level) {
  roots.resize(rooms.size());
  vector<int> rows; vector<char> strict;
  vector<int> own = rooms[r].rows;
  for (int c : own) {
    rows.push_back(c ^ 1); strict.push_back(1);
    pushRegion(r, -1, rows, strict, level);
    rows.back() = c; strict.back() = 0;
  }
}
static long long nSplit = 0, nCut = 0;
static void cutAlong(Region* g, int b, double level) {
  nodes[g->node].type = 'R'; nodes[g->node].ref = b; nCut++;
  vector<int> rows = g->rows; vector<char> strict = g->strict;
  for (int c : rooms[b].rows) {
    if (find(rows.begin(), rows.end(), c) != rows.end()) { nodes[g->node].kids.push_back(-1); continue; }
    rows.push_back(c ^ 1); strict.push_back(1);
    pushRegion(g->room, g->node, rows, strict, level);
    rows.back() = c; strict.back() = 0;
  }
}

static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

int main(int argc, char** argv) {
  double t0 = now(); long long maxRooms = 1000000; double maxTime = 1e18; string mode = "start"; bool tree = false;
  for (int a = 1; a < argc; a++) {
    string s = argv[a];
    if (s == "--all") mode = "all"; else if (s == "--tree") tree = true;
    else if (s == "--rooms") maxRooms = atoll(argv[++a]); else if (s == "--time") maxTime = atof(argv[++a]);
  }
  wantTree = tree;
  string s; int np, nk;
  cin >> dim >> loose >> gapMode >> s; e0 = parseQ(s); cin >> s; e1 = parseQ(s); cin >> scaleL; capWhole = Int((long long)scaleL);
  D = dim * loose; NV = D + (gapMode ? 1 : 0); slackVar = NV;
  cin >> np; planes.resize(np); map<vector<string>, int> dirs;
  for (auto& p : planes) {
    vector<string> key(2 + dim); cin >> p.i >> p.j; key[0] = to_string(p.i); key[1] = to_string(p.j);
    double len = 0; for (int k = 0; k < dim; k++) { cin >> s; key[2 + k] = s; p.n[k] = parseInt(s); len += p.n[k].d() * p.n[k].d(); }
    cin >> s; p.r = parseInt(s); cin >> s; p.h = parseInt(s); len = sqrt(len);
    for (int k = 0; k < 3; k++) p.gn[k] = k < dim ? p.n[k].d() / len : 0;
    p.gr = p.r.d() / len; p.gh = p.h.d() / len / scaleL; p.wi = len > 9e17 ? (long long)9e17 : max(1LL, llround(len)); p.w = p.wi / len;
    cin >> s; p.normal = stoi(s);
  }
  cin >> nk; pairsV.resize(nk);
  for (auto& K : pairsV) { int n; cin >> K.i >> K.j >> n; K.f.resize(n); for (int& f : K.f) cin >> f; for (int k = 0; k < dim; k++) { cin >> K.lo[k] >> K.hi[k]; K.lo[k] /= scaleL; K.hi[k] /= scaleL; } }
  vector<Q> z(NV); for (int k = 0; k < D; k++) { cin >> s; z[k] = parseQ(s); }
  if (gapMode) { cin >> s; z[D] = parseQ(s); }
  startPoint = z; cin >> goalKind; int n = 0;
  if (goalKind == 1) { cin >> n; goalRows.resize(n); for (int& r : goalRows) cin >> r; }
  if (goalKind == 2) { cin >> n; goalOut.resize(n); for (int& r : goalOut) cin >> r; }

  string answer = "impossible"; Pt x0 = makePt(z); double level = gapMode ? x0.f[D] : 0;
  for (auto& K : pairsV) if (collide(K, x0, nullptr)) { printf("{\"answer\":\"start collides\",\"pair\":%d}\n", (int)(&K - &pairsV[0])); return 0; }
  auto newRoom = [&](const Pt& x, const Pt* v, int parent, double lev) {
    int r = makeRoom(x, v, parent, lev);
    if (goalKind == 1 && !gapMode) rooms[r].key = goalDistance(r);
    else if ((goalKind == 2 || goalKind == 4) && parent >= 0) rooms[r].key = rooms[parent].key + 1;
    return r;
  };
  int first = newRoom(x0, nullptr, -1, level);
  bool done = checkGoal(first, level);
  if (!done) openRoom(first, level);
  long long steps = 0; bool stop = false;
  auto explore = [&]() { while (!done && !todo.empty()) {
    Region* g = todo.top();
    if (gapMode) {
      level = max(level, g->key); bool hit = false;
      for (auto& w : wins) if (w.key <= level) { if (!hit || cmp(w.gap, goalGap) < 0) { goalGap = w.gap; goalPoint = w.point; goalRoom = w.room; } hit = true; }
      if (hit) { done = true; break; }
    }
    todo.pop(); steps++;
    if ((long long)rooms.size() > maxRooms || now() - t0 > maxTime) { answer = "stopped"; stop = true; delete g; break; }
    Pt y; vector<pair<int, Int>> why;
    if (!inside(g->rows, g->strict, y, &why)) { nodes[g->node].type = 'N'; if (wantTree) nodes[g->node].mult = why; delete g; continue; }
    Pt v = toward(y, g->x);
    int hit = -1, few = 1 << 30;
    for (size_t k = 0; k < pairsV.size(); k++) if (collide(pairsV[k], g->x, &v)) {
      int c = 0; for (int f : pairsV[k].f) c += valueAt(planes[f], g->x.f) > -FAR;
      if (c < few) { few = c; hit = k; }
    }
    if (hit >= 0) {
      nodes[g->node].type = 'S'; nodes[g->node].ref = hit; nSplit++;
      vector<int> rows = g->rows; vector<char> strict = g->strict;
      for (int f : pairsV[hit].f) {
        rows.push_back(2 * f); strict.push_back(0);
        pushRegion(g->room, g->node, rows, strict, level);
        rows.back() = 2 * f + 1; strict.back() = 1;
      }
      delete g; continue;
    }
    int b = -1;
    for (size_t r = 0; r < rooms.size() && b < 0; r++) if ((int)r != g->room && inRoom(rooms[r].rows, g->x, &v)) b = r;
    if (b < 0) {
      b = newRoom(g->x, &v, g->room, max(level, g->key));
      if (checkGoal(b, max(level, g->key))) { if (!gapMode || goalKind != 1) { done = true; if (gapMode) { goalGap = ptQ(g->x)[D]; } } }
      if (!done) openRoom(b, level);
    }
    links.insert({min(b, g->room), max(b, g->room)});
    if (!done) cutAlong(g, b, level);
    delete g;
  } };
  explore();
  if (mode == "all" && !stop && !done) {  // look at every position: cut away what is known until nothing is left
    struct Rest { vector<int> rows; vector<char> strict; };
    vector<Rest> rest(1);
    while (!rest.empty() && !stop) {
      Rest g = move(rest.back()); rest.pop_back(); Pt y; steps++;
      if (now() - t0 > maxTime || (long long)rooms.size() > maxRooms) { answer = "stopped"; break; }
      double key; if (!touch({}, g.rows, y, key, nullptr) || !inside(g.rows, g.strict, y, nullptr)) continue;
      vector<int> own; bool hit = false;
      for (auto& K : pairsV) if (collide(K, y, nullptr)) { for (int f : K.f) own.push_back(2 * f); hit = true; break; }
      if (!hit) {
        int b = -1; for (size_t r = 0; r < rooms.size() && b < 0; r++) if (inRoom(rooms[r].rows, y, nullptr)) b = r;
        if (b < 0) { b = newRoom(y, nullptr, -1, level); openRoom(b, level); explore(); if (stop) break; }
        own = rooms[b].rows;
      }
      for (int c : own) {
        if (find(g.rows.begin(), g.rows.end(), c) != g.rows.end()) continue;
        int add = hit ? c : c ^ 1;
        Rest h = g; h.rows.push_back(add); h.strict.push_back(!hit); rest.push_back(h);
        g.rows.push_back(add ^ 1); g.strict.push_back(hit);
      }
    }
  }
  if (done) answer = "possible";
  if (!done && gapMode && answer == "impossible") { for (auto& w : wins) { if (!done || cmp(w.gap, goalGap) < 0) { goalGap = w.gap; goalPoint = w.point; goalRoom = w.room; } done = true; } if (done) answer = "possible"; }

  // ---------- output ----------
  auto list = [&](const vector<Q>& v, int from, int to) { string r = "["; for (int k = from; k < to; k++) r += (k > from ? ",\"" : "\"") + v[k].str() + "\""; return r + "]"; };
  printf("{\"answer\":\"%s\",\n\"rooms\":[", answer.c_str());
  for (size_t r = 0; r < rooms.size(); r++) {
    printf("%s\n{\"rows\":[", r ? "," : ""); for (size_t k = 0; k < rooms[r].rows.size(); k++) printf("%s%d", k ? "," : "", rooms[r].rows[k] >> 1);
    printf("],\"component\":%d,\"parent\":%d,\"joint\":%s}", rooms[r].part, rooms[r].parent, list(ptQ(rooms[r].joint), 0, NV).c_str());
  }
  printf("],\n\"links\":["); bool c1 = false; for (auto& l : links) { printf("%s[%d,%d]", c1 ? "," : "", l.first, l.second); c1 = true; }
  printf("]");
  if (done) {
    printf(",\n\"goal_room\":%d", goalRoom);
    if (!goalPoint.empty()) printf(",\"goal_point\":%s", list(goalPoint, 0, NV).c_str());
    if (!goalDir.empty()) printf(",\"goal_direction\":%s", list(goalDir, 0, D).c_str());
    if (gapMode) printf(",\"gap\":\"%s\"", goalGap.str().c_str());
  }
  if (tree && answer == "impossible") {
    printf(",\n\"trees\":["); 
    function<void(int)> out = [&](int id) {
      if (id < 0) { printf("0"); return; }
      Node& k = nodes[id];
      if (k.type == 'N') { printf("[\"N\""); for (auto& a : k.mult) printf(",[%d,\"%s\"]", a.first, a.second.str().c_str()); printf("]"); return; }
      printf("[\"%c\",%d", k.type, k.ref); for (int c : k.kids) { printf(","); out(c); } printf("]");
    };
    for (size_t r = 0; r < rooms.size(); r++) { printf("%s\n[", r ? "," : ""); for (size_t k = 0; k < roots[r].size(); k++) { if (k) printf(","); out(roots[r][k]); } printf("]"); }
    printf("]");
    auto mult = [&](const vector<pair<int, Int>>& w) { string t; for (auto& a : w) t += (t.empty() ? "[" : ",[") + to_string(a.first) + ",\"" + a.second.str() + "\"]"; return t; };
    if (goalKind && goalKind != 3) printf(",\n\"no_goal\":[");
    for (size_t r = 0; r < rooms.size() && goalKind && goalKind != 3; r++) {
      if (r) printf(",\n");
      if (goalKind == 1) { Pt x; double key; vector<pair<int, Int>> why; touch(rooms[r].rows, goalRows, x, key, &why); printf("[%s]", mult(why).c_str()); continue; }
      // kind 2: one body j that one goal body g cannot leave. Kind 4: no body can leave the still one.
      bool found = false; vector<int> gs = goalOut; if (goalKind == 4) { gs.clear(); for (int g = 1; g <= loose; g++) gs.push_back(g); printf("["); }
      for (int g : gs) for (int j = 0; j <= (goalKind == 4 ? 0 : loose) && !found; j++) if (j != g) {
        string t; bool all = true;
        for (int k = 0; k < dim && all; k++) for (int s = 0; s < 2 && all; s++) {
          Exact E = farthest(r, g, j, k, s, false); Int l(1); vector<pair<int, Int>> w;
          for (auto& a : E.y) { if (a.first == WIDE) all = false; l = l * divExact(a.second.d, gcd(l, a.second.d)); }
          for (auto& a : E.y) w.push_back({a.first, a.second.n * divExact(l, a.second.d)});
          t += ",[" + mult(w) + "]";
        }
        if (all) { printf("%s[%d,%d%s]", goalKind == 4 && g > 1 ? "," : "", g, j, t.c_str()); found = goalKind == 2; }
      }
      if (goalKind == 4) printf("]"); else if (!found) printf("null");
    }
    if (goalKind && goalKind != 3) printf("]");
  }
  printf(",\n\"work\":{\"rooms\":%zu,\"regions\":%zu,\"steps\":%lld,\"splits\":%lld,\"cuts\":%lld,\"programs\":%lld,\"pivots\":%lld,\"exact\":%lld,\"repairs\":%lld,\"planes\":%d,\"piece_pairs\":%d,\"seconds\":%.3f}}\n",
         rooms.size(), nodes.size(), steps, nSplit, nCut, nLP, nPivot, nExact, nRepair, np, nk, now() - t0);
}
