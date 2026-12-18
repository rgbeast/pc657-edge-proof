// Independent diagnostic. Direct child tuples, explicit order permutations,
// floating point dual evaluation. Never used to decide the theorem.
#include <bits/stdc++.h>
using namespace std;
using Row = array<int, 5>;
using Pair = array<Row, 5>;
using Real = long double;
struct Test {
  Real r, R, m, v, t, l, n;
};
int sizeOf(int mask) { return __builtin_popcount(mask); }
vector<Row> privateLists(int pins, int active) {
  if (pins + active == 0)
    return {{1, 1, 1, 1, 1}};
  set<Row> unique;
  for (auto u : privateLists(max(0, pins - 1), active - (pins == 0))) {
    for (int s = 1; s < 32; s++)
      if (sizeOf(s) == (pins ? 1 : 2)) {
        Row v{};
        for (int c = 0; c < 5; c++)
          v[c] = u[c] * sizeOf(s & ~(1 << c));
        unique.insert(v);
      }
  }
  return {unique.begin(), unique.end()};
}
vector<Pair> sharedLists(bool exists) {
  vector<Pair> result;
  for (int s = 0; s < 32; s++)
    if (exists ? sizeOf(s) == 3 : s == 0) {
      Pair matrix;
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++)
          matrix[i][j] = exists ? sizeOf(s & ~((1 << i) | (1 << j))) : 1;
      result.push_back(matrix);
    }
  return result;
}
int main() {
  int k, missing, e, f, D[3], u, n;
  long long total = 0;
  while (cin >> k >> missing >> e >> f >> D[0] >> D[1] >> D[2] >> u >> n) {
    vector<Test> tests;
    for (int i = 0; i < n; i++) {
      Real lo, R, m, v, t, l, N;
      cin >> lo >> R >> m >> v >> t >> l >> N;
      for (Real x : {lo, R})
        tests.push_back({x / 1000, R / 1000, m / 1000, v / 1000, t / 1000,
                         l / 1000, N / 1000});
    }
    vector<Row> arm[3];
    int common[3] = {e, e + f, f};
    for (int i = 0; i < 3; i++)
      arm[i] = i < k ? privateLists(3 - D[i], D[i] - common[i])
                     : vector<Row>{{1, 0, 0, 0, 0}};
    vector<int> I;
    for (int j = 2; j < 5; j++)
      if (!(missing & (1 << j)))
        I.push_back(j);
    vector<array<int, 3>> orders;
    array<int, 3> perm = {0, 1, 2};
    do {
      orders.push_back(perm);
    } while (next_permutation(perm.begin(), perm.begin() + k));
    long long count = 0;
    Real maximum = -1000;
    for (auto ab : sharedLists(e))
      for (auto bc : sharedLists(f))
        for (auto A : arm[0])
          for (auto B : arm[1])
            for (auto C : arm[2]) {
              struct Assignment {
                int w;
                Row positions;
              };
              Assignment words[125];
              int num = 0;
              Row allowed{};
              for (int x = 0; x < 5; x++)
                if (A[x])
                  for (int y = 0; y < 5; y++)
                    if (B[y])
                      for (int z = 0; z < 5; z++)
                        if (C[z]) {
                          int weight = A[x] * B[y] * C[z] * ab[x][y] * bc[y][z];
                          Row bits{};
                          bits[x] |= 1;
                          if (k >= 2)
                            bits[y] |= 2;
                          if (k == 3)
                            bits[z] |= 4;
                          words[num++] = {weight, bits};
                          for (int j = 0; j < 5; j++)
                            if (!bits[j])
                              allowed[j] += weight;
                        }
              int Z = 0;
              for (int j = 0; j < 5; j++) {
                if (missing & (1 << j))
                  allowed[j] = 0;
                Z += allowed[j];
              }
              if (allowed[2] < allowed[3] || allowed[3] < allowed[4])
                continue;
              ++count;
              Real p[5], cost[5] = {};
              for (int j = 0; j < 5; j++)
                p[j] = Real(allowed[j]) / Z;
              for (int j = 1; j < 5; j++)
                if (allowed[j]) {
                  // For each assignment mark all mixed bans it satisfies.
                  int X[8] = {}, both[8][3] = {};
                  int all = (1 << k) - 1;
                  for (int q = 0; q < num; q++) {
                    int zero = words[q].positions[0],
                        jota = words[q].positions[j];
                    int freeBits = all ^ zero ^ jota;
                    for (int sub = freeBits;; sub = (sub - 1) & freeBits) {
                      int mask = sub | jota;
                      X[mask] += words[q].w;
                      for (int i = 0; i < k; i++)
                        if ((freeBits ^ sub) & (1 << i))
                          both[mask][i] += words[q].w;
                      if (!sub)
                        break;
                    }
                  }
                  assert(X[0] == allowed[j] && X[all] == allowed[0]);
                  long long charge = 0;
                  for (auto order : orders) {
                    int mask = 0;
                    for (int a = 0; a < k; a++) {
                      int i = order[a], next = mask | (1 << i);
                      long long s = sqrtl(1000000.L * Z * both[mask][i]);
                      charge += D[i] * (50000LL * Z - u * s +
                                        5LL * u * u * max(X[mask], X[next]));
                      mask = next;
                    }
                  }
                  int div = 50 * int(orders.size());
                  cost[j] = Real((charge + div - 1) / div) / (1000 * Z);
                }
              Real b = p[1], center = 0, mean = 0;
              for (int j : I) {
                center += p[j] / I.size();
                mean += cost[j] / I.size();
              }
              for (auto [r, R, m, v, t, l, N] : tests) {
                Real gap = p[0] - b - r * (1 - b);
                Real z = 1 - r + cost[1] - R * (2 - r) * mean + t * gap;
                Real value = (1 - r) * (R * mean - 1) + l * gap + b * z +
                             pow(m * b - z + v, 2) / (4 * m);
                for (int j : I) {
                  Real x = p[j] - center, y = cost[j] - mean;
                  value += R * (x * y + pow(N * x - y, 2) / (4 * N));
                }
                maximum = max(maximum, value);
              }
            }
    cout << k << '_' << missing << '_' << e << f << D[0] << D[1] << D[2] << " "
         << count << " " << setprecision(13) << maximum << endl;
    if (maximum > -0.008L || !count)
      return 1;
    total += count;
  }
  cout << "Total " << total << endl;
}
