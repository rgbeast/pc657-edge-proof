// Exact local inequalities for PC-657, under the proper exterior convention.
// Build with c++ -std=c++17 -O3 strip_certificate.cpp -o strip_certificate.
// No floating point, random sampling, solver, or disabled-in-release assertions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
using Row = std::vector<Int>;
using Matrix = std::vector<Row>;

void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

template<int H> using Word = std::array<int,H>;

template<int H> std::vector<Word<H>> words() {
    std::vector<Word<H>> out;
    Word<H> x{};
    auto extend = [&](auto&& self, int pos) -> void {
        if (pos == H) {
            out.push_back(x);
            return;
        }
        for (int c=0; c<5; ++c) {
            if (pos && c == x[pos-1]) continue;
            x[pos] = c;
            self(self,pos+1);
        }
    };
    extend(extend,0);
    return out;
}

// Cap colors of the first column are 0 and d. Count its legal fillings
// between each incoming word and each output word.
template<int H> Matrix bridges(const std::vector<Word<H>>& p, int d) {
    int m = int(p.size());
    require(m == (H == 2 ? 20 : 80), "word count");
    Matrix k(m, Row(m,0));
    for (int a=0; a<m; ++a) for (int x=0; x<m; ++x) {
        for (const auto& v : p) {
            if (v.front() == 0 || v.back() == d) continue;
            bool ok = true;
            for (int r=0; r<H; ++r)
                if (v[r] == p[a][r] || v[r] == p[x][r]) ok = false;
            k[a][x] += ok;
        }
        require(k[a][x] > 0 && k[a][x] <= m, "bridge count");
    }
    return k;
}

void two_rows(bool full) {
    const auto p = words<2>();
    // If only the first output site is active, only one future color is read.
    const int m = full ? 20 : 5;
    Int cases=0, tests=0, positive=0, tight=0;
    for (int d : {0,1}) {
        const auto k=bridges<2>(p,d);
        for (int top=1; top<5; ++top) for (int other=0; other<5; ++other) {
            // Either the second cap at the output, or the missing site's pin.
            if (full && other == d) continue;
            std::vector<int> xs;
            for (int x=0; x<20; ++x)
                if (p[x][0]!=top && (full ? p[x][1]!=other : p[x][1]==other))
                    xs.push_back(x);
            // Precompute f_i(x) and F_i for every possible incoming word.
            std::vector<Matrix> f(20,Matrix(m,Row(xs.size())));
            Matrix F(20,Row(m));
            for (int a=0; a<20; ++a) for (int i=0; i<m; ++i) {
                for (int r=0; r<int(xs.size()); ++r) {
                    int x=xs[r];
                    if (p[x][0]==(full ? p[i][0] : i) || (full && p[x][1]==p[i][1])) continue;
                    f[a][i][r]=k[a][x];
                    F[a][i]+=k[a][x];
                }
                require(F[a][i]>0, "empty two-row output");
            }
            for (int a=0; a<20; ++a) for (int b=0; b<a; ++b) {
                ++cases;
                Row loss(m);
                for (int i=0; i<m; ++i) for (int j=0; j<=i; ++j) {
                    ++tests;
                    Int norm=0;
                    for (int r=0; r<int(xs.size()); ++r) {
                        Int cross=f[a][i][r]*F[b][j]-f[b][i][r]*F[a][j]
                                + f[a][j][r]*F[b][i]-f[b][j][r]*F[a][i];
                        norm+=std::abs(cross);
                    }
                    Int A=31*norm-22*(F[a][i]*F[b][j]+F[a][j]*F[b][i]);
                    if (i==j) loss[i]+=A;
                    else if (A>0) {
                        loss[i]+=A;
                        loss[j]+=A;
                        ++positive;
                    }
                }
                for (Int v : loss) {
                    require(v<=0, "two-row diagonal test");
                    tight+=(v==0);
                }
            }
        }
    }
    std::cout<<"width 2, active outputs "<<(full?2:1)<<": "<<cases<<" tables, "
             <<tests<<" entries, "<<positive<<" positive off-diagonal, "<<tight<<" tight rows\n";
}

void three_rows() {
    const auto p=words<3>();
    Int cross_tests=0, tests=0, min_slack=INT64_MAX;
    for (int d : {0,1}) {
        const auto k=bridges<3>(p,d);
        // If an output is missing, that coordinate is the same pin for
        // every suffix. Check every pair that agrees anywhere.
        for (int x=0; x<80; ++x) for (int y=0; y<x; ++y) {
            if (p[x][0]!=p[y][0] && p[x][1]!=p[y][1] && p[x][2]!=p[y][2]) continue;
            for (int a=0; a<80; ++a) for (int b=0; b<80; ++b) {
                ++cross_tests;
                require(k[a][x]*k[b][y]<=9*k[b][x]*k[a][y], "fixed coordinate cross ratio");
            }
        }
        // Full output column. Condition on the next word, including any pins.
        for (int top=1; top<5; ++top) for (int bot=0; bot<5; ++bot) {
            if (bot==d) continue;
            for (const auto& z : p) {
                std::vector<int> xs;
                for (int x=0; x<80; ++x)
                    if (p[x][0]!=top && p[x][2]!=bot && p[x][0]!=z[0] &&
                        p[x][1]!=z[1] && p[x][2]!=z[2]) xs.push_back(x);
                require(!xs.empty(), "empty three-row output");
                for (int a=0; a<80; ++a) for (int b=0; b<80; ++b) {
                    ++tests;
                    Int slack=0;
                    for (int x:xs) {
                        Int f=k[a][x], g=k[b][x];
                        slack+=7*g-f-4*std::abs(f-2*g);
                    }
                    require(slack>=0, "three-row slack");
                    min_slack=std::min(slack,min_slack);
                }
            }
        }
    }
    std::cout<<"width 3: "<<cross_tests<<" fixed-coordinate inequalities, "<<tests
             <<" full-output inequalities, minimum slack "<<min_slack<<"\n";
}

// Two isolated end sites, with the middle pin renamed to 0. This even
// permits arbitrary incoming colors at both ends of the first column.
void split_column() {
    struct Run { Int f[5], g[5]; };
    std::vector<Run> runs;
    for(int cap=0; cap<5; ++cap) for(int i=0; i<5; ++i) for(int j=0; j<5; ++j) {
        Run h{};
        for(int x=0; x<5; ++x) for(int v=1; v<5; ++v) if(v!=cap && v!=x) {
            h.f[x]+=v!=i;
            h.g[x]+=v!=j;
        }
        runs.push_back(h);
    }
    Int exceptions=0, checks=0;
    for(const Run& a:runs) for(const Run& b:runs) {
        bool small=true;
        for(int x=0; x<5; ++x) for(int u=0; u<5; ++u) {
            require(a.f[x]*a.g[u]<=4*a.g[x]*a.f[u], "one variable end");
            for(int y=0; y<5; ++y) for(int v=0; v<5; ++v)
                if(a.f[x]*b.f[y]*a.g[u]*b.g[v]>9*a.g[x]*b.g[y]*a.f[u]*b.f[v])
                    small=false;
        }
        if(small) continue;
        ++exceptions;
        auto slack=[&](int x, int y) {
            Int f=a.f[x]*b.f[y], g=a.g[x]*b.g[y];
            return 7*g-f-4*std::abs(f-2*g);
        };
        for(int x=0; x<5; ++x) for(int r=0; r<x; ++r)
            for(int y=0; y<5; ++y) for(int v=0; v<y; ++v) {
                require(slack(x,y)+slack(r,y)+slack(x,v)+slack(r,v)>=0,
                        "isolated-site compensation");
                ++checks;
            }
    }
    std::cout<<"width 3, split column: "<<runs.size()*runs.size()<<" cases, "
             <<exceptions<<" above cross ratio 9, "<<checks<<" rectangle checks\n";
}

int main() {
    two_rows(true);
    two_rows(false);
    three_rows();
    split_column();
}
