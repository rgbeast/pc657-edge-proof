# Exponential strong mixing from a local boundary count

## Statement

Consider uniform proper five-colorings on a finite induced subgraph $V$ of the square grid. Distances are ambient Manhattan distances. Let $E(V)$ be its vertex exterior and $B_j(v)$ the closed ball. Throughout the argument we can allow arbitrary colors on $E(V)$, imposing properness only on edges incident to $V$. This includes the registered problem because admissible exteriors there are proper. Dropping constraints between pins lets us change pins one at a time in auxiliary comparisons. All such auxiliary laws exist by greedy filling.

**Theorem.** Assume the surrounded-block estimate of [Hernandez, #563, §§2–3](https://github.com/unbowedgod/openrsi-physics-submissions/blob/main/PC-657/submission/proof.md), hence ultimately [Platnick and Randall, Lemma 3.1](https://arxiv.org/abs/2611.35288v1). There are absolute constants $a>0,D_0$ with the following property. Fix **one** integer $D\ge D_0$. Suppose that for every grid vertex $v$,

$$
 |E(V)\cap B_{2D}(v)|\ \le\ aD\log D. \tag{1}
$$

For any two pin assignments differing only at $y$, there is a coupling of their full laws with

$$
 \mathbb E\sum_{z\in V} e^{\lambda d(y,z)}1_{X_z\ne Y_z}\le H,
 \qquad \lambda=\frac{\log 2}{2M+2},\quad M=D^3,
 \qquad H=8(9D^2+1). \tag{2}
$$

In particular the joint marginal TV on **any** set at distance at least $s$ is at most $He^{-\lambda s}$. The constants are uniform over all regions satisfying (1) at that same scale. They deteriorate if $D$ is allowed to depend on the particular region.

For example any class with $|E(V)\cap B_j(v)|\le K(j+1)$ uniformly in $j,v$ satisfies the conclusion with constants depending only on $K$. This includes all rectangles regardless of aspect ratio, and regions bounded by any fixed number of axis-parallel segments. Condition (1) also allows a positive spatial density of holes, for instance a square punctured periodically at spacing $5D$. There are no constraints on the number of holes or on the number of radii where they occur. The condition fails for a sufficiently dense two-dimensional array of microscopic holes.

## 1. Input and a joint estimate for sites at different depths

Here is precisely the earlier input used. There is a fixed rectangular block of area $A$, with block plus exterior of diameter at most $R$, and numbers $S,t$ with $t>1$, $tS<A$. For two proper colorings of its rim the conditional block laws have a coupling of expected Hamming cost at most $\sum_v K_v1_{\sigma_v\ne\tau_v}$, where the sum of the nonnegative charges over rim positions is at most $S$. Section 2 of #563 gives $A=2\cdot 2^{25}$, $R=2^{25}+3$, $t=1.000001$, $S=209714108544/3125$. This is the **aggregate** bound, including the fixed ends. The free-end lemma alone is insufficient. We use no new enumeration for this input.

For every finite active region $W$, arbitrary exterior pins, and subset $F\subset W$, there is a bound

$$
 W_{\rm Ham}(\mu_F,\nu_F)
 \le C\sum_{x\in F} e^{-c d(x,E(W))}. \tag{3}
$$

Here the left side is minimum expected Hamming distance over couplings. For clarity, the two laws may differ at every exterior site. To see (3), retain the depth of each summand in the stationary argument of #563. For nonempty $F$ set $w(v)=e^{-\gamma d(v,F)}$, $\gamma=(\log t)/R$. Use every translate whose block and entire rim lie inside $W$. At stationarity of the coupled heat baths with each prescribed Gibbs marginal, the expected weighted cost removed equals that inserted. Such a stationary joint law exists by averaging iterates on a finite space, starting from any coupling. Each conditional update given the pair has the correct marginal in each copy. Global chain irreducibility is unnecessary.

Put $J=\{v\in W:d(v,E(W))\le R\}$. Every point outside $J$ is covered exactly $A$ times. Insertion charged to a rim discrepancy at $v$ costs at most $t w(v)$ times its positional charge. Summing over translates and writing $I_v=1_{X_v\ne Y_v}$ gives

$$
 (A-tS)\mathbb E\sum_{v\notin J}w(v)I_v\le tS\sum_{v\in J}w(v).
$$

If no update exists then $W=J$ and the same inequality holds. Adding the shallow sites and observing that the weight is one on $F$, expected Hamming distance there is at most $A/(A-tS)$ times $\sum_{v\in J}w(v)$. Use $w(v)\le\sum_{x\in F} e^{-\gamma d(v,x)}$ and $d(v,x)\ge d(x,E(W))-R$. With $c=\gamma/2$ and $P=\sum_{j\ge0}4(j+1)e^{-cj}$ this proves (3) with $C=A e^{cR}P/(A-tS)$. This proof uses proper rims only inside the active region. In particular (3) holds for the auxiliary crossing-edge convention. A sum of individual TVs alone would not justify a joint coupling.

## 2. A single changed pin in a clipped square

Let $Q$ be any translate of an $M\times M$ square and put $W=V\cap Q$. Its exterior is contained in $E(V)\cup E(Q)$. The square adds at most $4(4D+1)$ pins in any ball of radius $2D$. For sufficiently large $D$ we therefore have

$$
 N=|E(W)\cap B_{2D}(u)|\le 2aD\log D
$$

at any changed pin $u\in E(W)$. We show that the conditional laws differing at $u$ admit a coupling with expected Hamming cost at most $K_D=9D^2+1$.

Let $L=\log D$ and $g=\lceil 8L/c\rceil+3$. For a radius $j$ in $[\lceil D/2\rceil,D]$, write $S_j=\{x\in W:d(x,u)=j\}$ and $b(x)=d(x,E(W))$. There are at least $D/4$ radii satisfying

$$
 C\sum_{x\in S_j} e^{-cb(x)}\le L/(40\log 5). \tag{4}
$$

Indeed, summing the left side over all these radii gives at most $C(2D+1)^2 e^{-cD}+CPN$. For $b(x)>D$ use the first term. Otherwise charge $x$ to any nearest pin within $2D$ of $u$, then use the summable lattice kernel defining $P$. Choose $a=1/(1280CP\log 5)$. The second term is at most $DL/(640\log 5)$ and eventually the first is as small. At most $D/8$ radii can fail (4). Choosing the smallest remaining good radius and skipping the next $g-1$ positions yields at least $D/(4g)$ good radii with successive gaps at least $g$.

## 3. From transport to the probability of agreement

The next step needs agreement on a whole layer, even when the expected number of disagreements grows logarithmically. A union bound is useless in this regime.

**Overlap lemma.** Suppose $p,q$ are positive laws on a common finite set. Suppose a coupling $(X,Y)$ satisfies $\mathbb E k(X,Y)\le m$ for some nonnegative cost, and for every $x,y$,

$$
 p(x)\le e^{k(x,y)}p(y),\qquad q(y)\le e^{k(x,y)}q(x).
$$

Then $1-\operatorname{TV}(p,q)\ge e^{-m}/2$. Indeed set $A(x)=\min(p(x),q(x))/p(x)$ and $B(y)=\min(p(y),q(y))/q(y)$. When $p(y)\le q(x)$, we have $A(x)\ge e^{-k(x,y)}$. In the opposite case $B(y)\ge e^{-k(x,y)}$. Thus the expectation of $A(X)+B(Y)$, twice the common mass, is at least $\mathbb E e^{-k(X,Y)}\ge e^{-m}$. See [Overlap.transport](Overlap.lean). The coupling used to estimate $m$ can be replaced by a maximal coupling to exploit this overlap.

Proceed in increasing order of selected radii. At the first step the two laws on $W$ differ only at $u$. At subsequent attempts the residual region is $W'=\{x\in W:d(x,u)>j_0\}$, where $j_0$ is the last attempted radius. Its new exterior pins come from the last exposed layer. All older disagreements that still touch the residual are confined to that layer. Conditional on the pair of histories, each marginal on $W'$ is its own Gibbs law.

For the next radius $j$ any new pins are at distance at least $g$ from $S_j$. The residual depth at $x\in S_j$ is at least $\min(b(x),g)$. By (3), (4), and $C(2D+1)^2e^{-cg}\le L/(40\log 5)$, the two layer laws have a coupling of expected Hamming cost at most $L/(20\log 5)$. This includes the first attempt, where there are no new pins.

The layer is independent as a graph, by parity. Its fixed neighbors have common colors because the possibly different pins are farther than one. Therefore both layer laws have the same support, exactly the product of the lists avoiding those fixed neighbors. Every such prescription extends greedily. In either law the ratio of the masses of two supported words differing on $k$ sites is at most $5^{4k}$. To verify this, take the changed sites and their active neighbors, at most $5k$ vertices. Keep everything outside this set fixed, install the desired layer word and greedily refill the erased neighbors. Every supported exterior fiber of the original word thus has at least one completion for the new word, compared with at most $5^{4k}$ before the change because the old word already fixes the erased layer colors. The other layer sites are untouched.

Apply the overlap lemma with cost eight times Hamming distance. Since $4\log 5<8<5\log 5$, $m=L/4$ suffices. Under a maximal layer coupling the conditional probability of complete agreement at this attempt, given any prior failed history, is at least

$$
 p=\tfrac12 D^{-1/4}.
$$

Sample all other colors by the correct conditional laws. More explicitly, after exposing the layer, the nearer and farther regions factor because edges change the radius by one. Fill the nearer part now. Upon success the two farther laws coincide and are sampled identically. Upon failure continue recursively on the farther part. When there are no further attempts, use any coupling. This recursive specification also works for an empty separator. It avoids conditioning a pre-existing coupling on success and then assuming a Markov property for it.

All discrepancies upon any success lie within $B_D(u)$. The failure probability is at most $\exp(-D^{3/4}/(8g))$. Thus expected cost is at most

$$
 (2D+1)^2 + M^2\exp(-D^{3/4}/(8g))\le 9D^2+1
$$

for sufficiently large $D$. This proves the assertion of §2. Gluing these couplings along arbitrary single-pin changes on $E(W)$ gives the bound $K_D$ times the number of differing pins. Every intermediate prescription is feasible in the crossing-edge convention, even when neighboring pins have equal colors.

## 4. From local cost to exponential decay

Update all nonempty clipped squares $V\cap Q$, indexed by the translate even when their intersections coincide. There are only finitely many. Use a uniform random index and the preceding couplings of the conditional laws. Take a stationary coupling with the required Gibbs marginals as in §1. Use weights $w(z)=e^{\lambda d(y,z)}$. The ratio of a weight in a clipped square to one on its rim is at most two by the choice of $\lambda$.

Every active site is erased exactly $M^2$ times. A differing **active** rim site must be outside the geometric square and can be charged at most $4M$ times. The changed **exterior** pin $y$ can also be inside the geometric square, hence contributes at most $M^2+4M$ charges, each with weight $w(y)=1$. No other exterior pin contributes. Writing $Z=\sum_{z\in V}w(z)I_z$, stationarity gives

$$
 (M^2-8MK_D)\mathbb E Z\le 2K_D(M^2+4M).
$$

For large $D$, $M\ge16K_D$ and $M\ge4$. This gives even $\mathbb E Z\le8K_D$. The stated bound follows, and a disagreement anywhere at distance at least $s$ costs at least $e^{\lambda s}$. The proof uses only finite measures and does not pass to an infinite-volume limit.

### Alternative interpolation using only admissible exterior assignments

For the official target one can also avoid improper intermediate exteriors in §§2–4. Given two proper exteriors on $E(W)$, process the initially different vertices in any order. Before installing a target color, recolor each neighbor blocking it to a color avoiding its current neighbors and the target color being installed. The exterior graph has maximum degree three since each pin has a neighbor in $W$. Hence this is possible. A blocker cannot already have its own final color, by properness of the final exterior. Consequently no initially agreeing or previously finalized vertex is ever disturbed. At most four one-pin steps per initial disagreement are needed, and every proper exterior extends greedily. For the endpoint rims from an actual update, properness holds because $W\cup E(W)\subseteq V\cup E(V)$. With this variant use $4K_D$ in place of $K_D$ in §4 and enlarge $D_0$ and $H$ accordingly. The sharper stated constants use the crossing-edge interpolation.

## Scope

The overlap lemma and its application to the registered marginals, including the repair bound, are verified in [Overlap](Overlap.lean), [LayerCost](LayerCost.lean) and [Separator](Separator.lean) with standard axioms. The auxiliary version allowing improper pins, the geometric estimates and the coupled dynamics are written arguments. It relies on the explicit surrounded-block hypothesis of §1. In particular it does not follow solely from an unweighted exponential bound for a fixed observation. None of the new strip tables or their native computations are required. The argument leaves unresolved regions whose local boundaries are too dense at every sufficiently large common scale.
