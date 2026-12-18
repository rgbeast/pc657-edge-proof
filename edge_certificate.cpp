// Proof checker for the two-step lemma. See edge_proof.md, Sections 3-5.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
// The full audit matches the unquotiented tables of EdgeChecks.lean.
#ifdef PC657_ALL_TABLES
constexpr bool allTables = true;
#else
constexpr bool allTables = false;
#endif
using V = array<int, 5>;
using M = array<V, 5>;
struct Arm {
  V weight;
  int d;
};
// Enumerate multisets of pins and private grandchild lists.
vector<Arm> arms(int n, int active) {
  vector<Arm> out;
  auto rec = [&](auto &&self, int start, int left, int d, V W) -> void {
    if (!left) {
      if (d == active)
        out.push_back({W, d});
      return;
    }
    for (int i = start; i < 32; ++i) {
      int k = __builtin_popcount(i);
      if (k != 1 && k != 2)
        continue;
      V a = W;
      for (int x = 0; x < 5; ++x)
        a[x] *= k - ((i >> x) & 1);
      self(self, i, left - 1, d + (k == 2), a);
    }
  };
  rec(rec, 0, n, 0, {1, 1, 1, 1, 1});
  return out;
}
// An active diagonal must avoid the colors of both incident children.
vector<M> diagonal(int active) {
  vector<M> out;
  for (int i = 0; i < 32; ++i) {
    if (active ? __builtin_popcount(i) != 3 : i != 0)
      continue;
    M z;
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        z[x][y] = active ? __builtin_popcount(i & ~(1 << x) & ~(1 << y)) : 1;
    out.push_back(z);
  }
  return out;
}
struct Wing {
  M weight;
  int d;
};
vector<Wing> wing(int e, int d) {
  vector<Wing> out;
  for (auto a : arms(3 - e, d - e))
    for (auto m : diagonal(e)) {
      for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
          m[y][x] *= a.weight[x];
      out.push_back({m, a.d + e});
    }
  return out;
}

using I = long long;
using Big = __int128;
constexpr I Q = 1000;
struct Interval {
  I lo, R, M, V, T, L, N;
};
void require(bool x) {
  if (!x) {
    cerr << "invalid data or arithmetic bound\n";
    exit(2);
  }
}
Big sq(I x) { return Big(x) * x; }
Big up(Big a, I b) { return (a + b - 1) / b; }
I root(I a) {
  if (a == 0)
    return 0;
  require(a > 0);
  I s = 1LL << ((64 - __builtin_clzll(a) + 1) / 2);
  while (s * s > a)
    s = (s + a / s) / 2;
  require(s * s <= a && (s + 1) * (s + 1) > a);
  return s;
}
I total = 0, failures = 0;
int cases = 0;
void check(int k, int miss, int e, int f, int d, int h, int l) {
  if (d + h + l == 0)
    return;
  ++cases;
  for (int x : {k, miss, e, f, d, h, l}) {
    int y;
    require(bool(cin >> y) && x == y);
  }
  I U;
  int count;
  require(bool(cin >> U >> count) && U >= 0 && U <= 200 && count > 0 &&
          count <= Q);
  vector<Interval> cert(count);
  I next = 0;
  for (auto &[lo, R, M, V, T, L, N] : cert) {
    require(bool(cin >> lo >> R >> M >> V >> T >> L >> N));
    require(lo == next && lo < R && R <= Q);
    next = R;
    for (I x : {M, V, T, L, N})
      require(-100000 <= x && x <= 100000);
    require(M > 0 && N > 0);
  }
  require(next == Q);
  // Missing child positions are inert under every relevant ban.
  int dummy = (miss & 2) ? 1 : 4;
  if (k < 3 && !(miss >> dummy & 1))
    abort();
  auto A = wing(e, d), C = wing(f, l);
  auto B = arms(3 - e - f, h - e - f);
  if (k <= 2) {
    M w{};
    for (auto &row : w)
      row[dummy] = 1;
    C = {{w, 0}};
  }
  if (k == 1) {
    V w{};
    w[dummy] = 1;
    B = {{w, 0}};
  }

  constexpr int factorial[] = {1, 1, 2, 6};
  const int positions = allTables ? k : 3;
  const int divisor = 50 * factorial[positions];
  I n = 0, bad = 0;
  double worst = -1e9;
  for (int i = 0; i < (int)A.size(); ++i)
    for (int j = (!allTables && k == 3 && e == f && d == l ? i : 0); j < (int)C.size(); ++j)
      for (auto b : B) {
        const auto &a = A[i];
        const auto &c = C[j];
        int dg[] = {a.d, b.d + e + f, c.d};
        // avoiding one color on each wing, conditional on the middle child
        int left[5][5], right[5][5];
        for (int y = 0; y < 5; y++) {
          int s = 0, t = 0;
          for (int x = 0; x < 5; x++) {
            s += a.weight[y][x];
            t += c.weight[y][x];
          }
          for (int x = 0; x < 5; x++) {
            left[x][y] = s - a.weight[y][x];
            right[x][y] = t - c.weight[y][x];
          }
        }
        auto Z = [&](int x, int y, int z) {
          int s = 0;
          for (int k = 0; k < 5; k++)
            if (k != y)
              s += left[x][k] * b.weight[k] * right[z][k];
          return s;
        };
        int p[5], sum = 0;
        for (int x = 0; x < 5; x++) {
          p[x] = (miss >> x & 1) ? 0 : Z(x, x, x);
          sum += p[x];
        }
        // Only the present colors other than 0 and 1 can be sorted here.
        if (!allTables && (p[2] < p[3] || p[3] < p[4]))
          continue;
        ++n;

        require(sum > 0 && sum <= 180000);
        // cost[j] is the integer c_j. Mask r records the already switched
        // children.
        I cost[5] = {};
        for (int v = 1; v < 5; v++) {
          if ((miss >> v) & 1) {
            cost[v] = 0;
            continue;
          }
          int z[8];
          for (int r = 0; r < (1 << positions); r++)
            z[r] = Z((r & 1) ? 0 : v, (r & 2) ? 0 : v, (r & 4) ? 0 : v);
          I s = 0;
          for (int r = 0; r < (1 << positions) - 1; r++) {
            for (int t = 0; t < positions; t++)
              if (!(r & (1 << t))) {
                int m = 0;
                for (int k = 0; k < 5; k++) {
                  if (t == 1 ? (k == 0 || k == v) : (k == ((r & 2) ? 0 : v)))
                    continue;
                  int x = (r & 1) ? 0 : v, y = (r & 4) ? 0 : v;
                  m += (left[x][k] - (t == 0 ? a.weight[k][0] : 0)) *
                       b.weight[k] *
                       (right[y][k] - (t == 2 ? c.weight[k][0] : 0));
                }
                int den = max(z[r], z[r | (1 << t)]);

                require(0 <= m && m <= min(z[r], z[r | (1 << t)]) && den > 0 &&
                        den <= 36000);
                I lower = root(I(m) * sum * Q * Q);
                I num = 50 * Q * sum - U * lower + 5 * U * U * den;
                require(num >= 0);
                int before = __builtin_popcount(r);
                s += dg[t] * num * factorial[before] * factorial[positions - 1 - before];
              }
          }
          cost[v] = (s + divisor - 1) / divisor;
          require(cost[v] <= 100 * Q * sum);
        }
        I w = 3 - __builtin_popcount(miss & 28), P = sum - p[0] - p[1],
          S = cost[2] + cost[3] + cost[4];
        I D = w * Q * Q * Q * sum;
        bool failed = false;
        // D times the quadratic score, with the two penalties rounded up
        // separately.
        for (auto [lo, R, M, V, T, L, N] : cert) {
          Big residual = 0;
          for (int x = 2; x <= 4; x++)
            if (!(miss >> x & 1))
              residual += sq(N * (w * p[x] - P) + w * cost[x] - S);
          Big extra = up(R * Q * residual, 4 * N * w * sum);
          for (I r : {lo, R}) {
            I H = Q * p[0] - r * sum - (Q - r) * p[1];
            // sn and base are W and G in Section 5.
            I sn = (Q - r) * w * Q * Q * sum + cost[1] * w * Q * Q -
                   R * (2 * Q - r) * S + T * H * Q * w +
                   (M * p[1] - V * sum) * w * Q * Q;
            I base = (Q - r) * (R * S - w * Q * Q * sum) +
                     V * p[1] * w * Q * Q + L * H * w * Q;
            Big val = base + up(sq(sn), 4 * M * w * Q * Q * sum) + extra;
            if (val > -D / 125)
              failed = true;
            worst = max(worst, double(val) / D);
          }
        }
        if (failed) {
          ++bad;
          cout << k << "_" << miss << "_" << e << f << d << h << l;
          for (auto x : p)
            cout << " " << double(x) / sum;
          for (int x = 1; x < 5; x++)
            cout << " " << double(cost[x]) / (Q * sum);
          cout << "\n";
        }
      }
  require(n > 0);
  total += n;
  failures += bad;
  fprintf(stderr, "%d_%d_%d%d%d%d%d %lld rows, %lld failed, max %.9f\n", k,
          miss, e, f, d, h, l, n, bad, worst);
}
int main() {
  cout.precision(17);
  for (int e : {1, 0})
    for (int f = e; f >= 0; --f)
      for (int d = e; d <= 2 + e; ++d)
        for (int h = e + f; h <= 1 + e + f; ++h)
          for (int l = (e == f ? d : f); l <= 2 + f; ++l)
            check(3, 0, e, f, d, h, l);
  for (int m : {16, 2})
    for (int e : {1, 0})
      for (int d = e; d <= 3; ++d)
        for (int h = d; h <= 3; ++h)
          check(2, m, e, 0, d, h, 0);
  for (int m : {16, 2, 24, 18})
    for (int d = 1; d <= 3; ++d)
      check(1, m, 0, 0, d, 0, 0);
  cin >> ws;
  require(cin.eof());
  cerr << cases << " cases, " << total << " rows, " << failures << " failed\n";
  return failures ? 1 : 0;
}
