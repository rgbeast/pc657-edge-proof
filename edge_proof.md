---
title: Two-step contraction for proper five-colorings of the square lattice
author: |
  Grigory I. Rubtsov\
  \small Institute for Nuclear Research of the Russian Academy of Sciences\
  \small ORCID 0000-0002-6106-2673
date: ""
abstract: |
  We prove strong spatial mixing for proper five-colorings of the square lattice on arbitrary finite regions. If two admissible exterior colorings differ at one vertex, the total variation distance between their joint marginals on any nonempty set at distance $d$ from that vertex is at most $4(124/125)^{\lfloor(d-1)/2\rfloor}$. The bound is independent of the size of the observation set. We follow a disagreement through two generations and retain the local coloring counts in a common convex mixture. A quadratic estimate controls products of their means. We formalize the strong spatial mixing theorem in Lean 4, including the finite inequalities that establish contraction. The coupling argument also gives a bound on expected weighted Hamming distance.
---

We address Physics Commons PC-657 [\[1\]](https://openrsi.foundation/openrsi-physics/#commons/p/PC-657). Sections 2–4 reduce the problem to a local inequality. Section 5 gives a direct integer certificate. Section 6 describes a second verification of the local bound within Lean.

**Context.** Recursive edge comparisons go back to Goldberg, Martin and Paterson [\[2\]](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/spatial.pdf) and are developed for the square lattice by Goldberg et al. [\[3\]](https://arxiv.org/abs/math-ph/0507067). The six-color result also follows from the block method of Achlioptas et al. [\[4\]](https://arxiv.org/abs/cond-mat/0508737). The free-rectangle sampling result of Platnick and Randall [\[5\]](https://arxiv.org/abs/2611.35288) leaves the five-color strong mixing question open. Hernandez [\[6\]](https://github.com/OpenRSI-Foundation/physics-commons/issues/563) gives weak mixing under a strip input and strong bounds for restricted geometries. Our two-generation certificate directly treats the distance to the changed site, with no restriction on common boundary sites. None of these previous estimates is needed in the proof.

## 1. Statement

Let $\Lambda$ be any finite vertex set in the square lattice. Give every edge from $\Lambda$ to its complement its own forbidden color at the interior endpoint. Use the uniform distribution on proper five-colorings respecting these restrictions. Write $d$ for ambient Manhattan distance, and set $\rho=124/125$.

**Theorem.** Change one edge restriction at $v$. For every nonempty $U\subseteq\Lambda$ the total variation distance of the two **joint** laws on $U$ is at most
$$
\rho^{\lfloor d(v,U)/2\rfloor}.
$$
Consequently the answer to PC-657 is affirmative. With one changed exterior vertex $y$ and $\ell=d(y,U)$ the bound is
$$
\min\{1,4\rho^{\lfloor(\ell-1)/2\rfloor}\}
\le (4/\rho)\exp(-c\ell),\qquad c=\tfrac12\log(125/124)>0.
$$
This also implies the requested inequality with a factor $|U|$.

Indeed the nonempty extension hypotheses imply propriety of both exterior assignments on exterior edges. Thus each endpoint law is exactly the edge-restriction law. Change up to four edge restrictions in succession and use the triangle inequality and $d(v,U)\ge\ell-1$. Intermediate edge restrictions need not agree on edges meeting the same exterior vertex. They always give a nonempty sample space. Greedy completion works from any compatible partial assignment since each vertex sees at most four constraints.

## 2. Propagating one disagreement

Release the changed restriction at $v$ to form the cavity distribution. The other active neighbors of $v$ are its $k\le3$ children. The remaining $3-k$ fixed restrictions leave a list $L$ at $v$ of size at least $k+2$. Every color in $L$ has positive probability by greedy completion. Write $p_i$ for the cavity probabilities. Label the two competing forbidden colors 0 and 1, interchanging the two laws if necessary so that $a=p_0\ge b=p_1$. If $a=0$ the laws coincide. Otherwise $0\in L$. Put
$$
I=L\setminus\{0,1\},\qquad r=(a-b)/(1-b)\in[0,1].
$$
We may assume $k>0$, so $I$ is nonempty.

Couple the root laws conditioned to avoid 0 and to avoid 1. Match the minimum mass for each color. The only excess on the second side is at 0. On the first side the excess at $j$ pairs with 0 with mass
$$
\pi_1=b/(1-a),\qquad
\pi_j=r p_j/(1-a)\quad(j\in I).
$$
These follow by subtracting the probabilities $p_j/(1-b)$ from $p_j/(1-a)$ for $j\in I$. The total discrepancy is $a/(1-b)$. A matched pair admits an identical completion. When $1\notin L$, omit the zero-mass branch.

In a mismatched branch $(j,0)$ delete $v$. Its children now have one pin each, initially forbidding $j$. Switch them one at a time to forbidding 0. Average the triangle inequality over all orders. At a step switching child $i$, let $S$ be the children already switched. Write $X,Y$ for the numbers of residual colorings before and after this step, and $m$ for the number satisfying both conditions. Then the total variation distance between the two **color laws at the child** is exactly
$$
\alpha_{j,S,i}=1-\frac{m}{\max(X,Y)}.
$$
Indeed each common color has the same count in both systems, and all other colors occur on at most one side. Both denominators are positive. Couple the child maximally. For equal colors use the same completion. For unequal colors delete $i$ and interpolate changes at its $d_i$ remaining active neighbors one edge at a time. Each new edge comparison has a root at distance two from $v$. This argument uses only conditional uniformity and the triangle inequality. Shared vertices can receive a charge in both comparisons.

Let $\mathrm{Av}$ denote the uniform average over orders, with $S_i$ the set preceding $i$. Define
$$
B_j=\mathrm{Av}\sum_i d_i\alpha_{j,S_i,i},\qquad
F=\frac{b B_1+r\sum_{j\in I}p_jB_j}{1-a},
$$
taking $B_1=0$ in the omitted branch. For $k=0$ or $\sum d_i=0$ take $F=0$.

**Two-step lemma.** $F\le\rho$ for every instance.

To deduce the theorem, induct on the number of active vertices. At distance zero or one use TV at most one. At distance $s\ge2$, neither the root nor any child belongs to $U$. The TV of the joint law on $U$ is bounded by the average of the conditional TVs under any coupling of the exposed colors, by the triangle inequality applied to the mixture. Apply this observation twice as above. Each last comparison contributes at most $\rho^{\lfloor s/2\rfloor-1}$ by induction on the smaller region, since its distance to $U$ is at least $s-2$. Multiplying by $F$ proves the assertion, including when no comparison remains.

**Transport consequence.** For any $\lambda>0$ with $\rho e^{2\lambda}<1$, one coupling of the full configurations satisfies
$$
\mathbb E\sum_{x\in\Lambda}e^{\lambda d(v,x)}{\bf1}_{\sigma_x\ne\sigma'_x}
\le K=\frac{1+3e^\lambda}{1-\rho e^{2\lambda}}.
$$
Use the minimum expected weighted Hamming cost. Its triangle inequality follows by gluing two couplings conditionally on the common intermediate configuration. The same induction adds at most 1 for the root and at most $3e^\lambda$ for the child comparisons, since the root mismatch mass and every child TV are at most one. In the remaining comparisons the weight at each vertex is at most $e^{2\lambda}$ times the weight based at the new root. The total is at most $1+3e^\lambda+F e^{2\lambda}K\le K$. At $\lambda=0$ this gives 500 expected disagreements per changed edge. For one changed exterior vertex the analogous bound based at $y$ is $4e^\lambda K$.

**Why take two steps?** Consider the origin with its north, east and south neighbors active. The west pin switches from 0 to 1. Give the northwest and southwest pins color 4, northeast 0, southeast 1, and the axial pins at distance two to the north, east and south colors 1, 4 and 0 respectively. Both exterior assignments are proper. The three children each have list $\{2,3\}$ before seeing the root. Cavity counts at the root are $(8,8,1,1,8)$. Its mismatch probability is $4/9$, so counting three outgoing changes gives $4/3$. The second-generation charge is zero. This disproves the corresponding one-step unweighted contraction, even for physical exteriors.

## 3. A convex set of count vectors

Call all active neighbors of children other than $v$ grandchildren. Freeze everything outside the root, children and grandchildren. There are no edges within either generation, and no grandchild touches the root. A grandchild touches $t=1$ or $2$ children. Its list after freezing has size at least $1+t$, since at most $4-t$ constraints are fixed. In sums over its color replace that list by all sublists of size $1+t$, weighting each by the reciprocal of the number of such sublists containing a specified member. That number is $\binom{|L'|-1}{t}$ for a list $L'$. The identity holds for every choice of child colors simultaneously.

Call each resulting system a row. A private grandchild contributes $|A\setminus\{x\}|$ to the weight of child color $x$, with $|A|=2$. A pin contributes the same factor with a singleton $A$. A shared grandchild contributes $|A\setminus\{x,y\}|$ for the two colors with $|A|=3$. Multiply these factors to obtain the weight of each child tuple. Let $Z_i$ be its summed weight over tuples avoiding $i$ at all children for $i\in L$, and zero otherwise. Write $Z=\sum_i Z_i$. The counts $X,Y,m$ are sums of the same weights with their corresponding bans. Each $Z_i$ for $i\in L$ is positive. Each child can avoid its pins and the root color, and each grandchild can then avoid its incident child colors.

The vector of **all** unnormalized counts in the original problem is a positive linear combination of row vectors. This includes the comparisons after deleting the root because the frozen restrictions and the sublist expansion do not use its color. Divide every coordinate by the cavity total. This yields one common convex combination of the normalized row vectors, with weights proportional to the previous coefficients times the row totals $Z$. Denote this expectation by $E$. In particular the root probabilities are $E(Z_i/Z)$. No hypothesis on independence in this mixture is made.

For normalized counts $x=X/Z,y=Y/Z,q=m/Z$, any $u\ge0$ gives
$$
1-\frac q{\max(x,y)}
\le 1-2u\sqrt q+u^2\max(x,y).
$$
The difference is $(\sqrt q-u\max(x,y))^2$ divided by $\max(x,y)$. The right side is convex in the normalized counts. Thus each $B_j$ is bounded above by $E C_j$, where $C_j$ is the row average over orders of the sum of the right sides weighted by $d_i$, rounded **up** as in Section 5. Use the same $u$ throughout each geometry. Put $C_1=0$ if $1\notin L$. All $C_j$ are nonnegative.

## 4. A quadratic bound valid on the entire mixture

In this section lower-case $a,b,p_j$ inside expectations denote row coordinates $Z_0/Z,Z_1/Z,Z_j/Z$. The orientation $Ea\ge Eb$ applies only to the mixture. Keep $r=(Ea-Eb)/(1-Eb)$ fixed. For a certificate interval $[r_0,R]$ containing $r$, put
$$
w=|I|,\quad c=C_1,\quad d=w^{-1}\sum_{j\in I}C_j,\quad
P_j=p_j-w^{-1}\sum_{i\in I}p_i,\quad D_j=C_j-d.
$$
Define
$$
h=a-r-(1-r)b,\quad
g=(1-r)(Rd-1),\quad z=1-r+c-R(2-r)d.
$$
We have $Eh=0$ and $\sum_{j\in I}Ep_j=1-r-(2-r)Eb$. By Section 3 and $r\le R$,
$$
\begin{aligned}
(1-Ea)(F-1)
&\le Ea-1+(Eb)(Ec)+R\sum_{j\in I}(Ep_j)(EC_j)\\
&=Eg+(Eb)(Ez)+R\sum_{j\in I}(EP_j)(ED_j).
\end{aligned}
$$
In the last equality, expand the centered product and use $Ea=r+(1-r)Eb$.

For $m_0,n>0$ and arbitrary $v,t,l$ it suffices that **every row** satisfy
$$
g+vb+lh+
\frac{(m_0 b+z+th-v)^2}{4m_0}
+\frac{R}{4n}\sum_{j\in I}(nP_j+D_j)^2
\ \le -1/125. \tag{1}
$$
Indeed $xy\le vx+(m_0x+y-v)^2/(4m_0)$ by completing the square. Apply it to $x=Eb,y=E(z+th)$, and its $v=0$ version to each centered product with $n$ replacing $m_0$. The square of a mean is bounded by the mean square. Adding $lEh=0$ gives the expectation of (1) as an upper bound. Since $0<1-Ea\le1$, this proves the two-step lemma. For fixed parameters and fixed upper endpoint $R$ the left side of (1) is convex in $r$, being affine plus squares of affine functions with nonnegative coefficients. It suffices to check both endpoints with the same parameters.

## 5. Direct integer verification of (1)

The C++ verifier [\[7\]](edge_certificate.cpp) reads the integer certificate [\[8\]](edge_certificate.txt). Run `./check_edge.sh` with GCC supporting 128-bit integers. The expected output [\[9\]](edge_output.txt) has 83 cases, 12,137,115 tested rows and zero failures. The following specifies the enumeration and integer test independently of the source.

**Root lists.** Use the bit of weight $2^i$ for color $i$. Up to permutations of 2,3,4, the missing masks are

| children | masks |
|---|---|
|3|0|
|2|16, 2|
|1|16, 2, 24, 18|

Indeed the $3-k$ pins exclude between one and $3-k$ distinct colors when present, never 0. Each allowed color has positive row mass, so sorting the row probabilities of 2,3,4 in decreasing order fixes the missing suffix among them. The test is invariant under permutations of the present colors in this group. Sorting is only a reduction of the individual tests in (1). The mixtures used in Section 4 retain their original labels.

**Geometry.** Write $A,B,C$ for child positions, $e,f$ for the indicators of active shared grandchildren on $AB,BC$, and $d_A,d_B,d_C$ for outgoing degrees. Use zero indicators and degrees for absent positions. Exclude only zero total degree in the following ranges.

* With three children take their three consecutive compass directions in order. The wings are opposite. Each adjacent pair shares exactly one possible diagonal. By reflection take $e\ge f$. The degree ranges are $[e,2+e]$, $[e+f,1+e+f]$, $[f,2+f]$ respectively. Each missing diagonal forces a pin at each incident child. If $e=f$, order the wing degrees and, at equality, order the entire wing data including their diagonal lists.
* With two children use $A,B$. If a shared grandchild is active then $e=1$, otherwise $e=0$ including the opposite case. Allow $e\le d_A\le d_B\le3$. This can include extra rows when a diagonal is missing. With one child take $1\le d_A\le3$.

At child $i$ with $s_i$ active shared grandchildren choose an unordered multiset of $3-s_i$ private factors. Exactly $d_i-s_i$ are pairs and $3-d_i$ singletons. Choose every shared triple independently. Missing shared sites are accounted for by the singletons. The algorithm permits the pins on different edges there to differ. For fewer than three children, a dummy position has degree zero and color 1 if missing, otherwise 4, always absent from the root list. Its weight is one and no relevant ban affects it. Uniform orders of three positions induce uniform orders of the real children.

**Counts.** For fixed middle color, the product in Section 3 separates into two wing weights incorporating their diagonal factors and a middle private weight. Sum each wing over its colors except its ban, multiply by the middle weight and the other wing sum, then sum over the allowed middle colors. To obtain the common count exclude both 0 and $j$ at the switched position. The weight of a tuple is at most $2^{9-2(e+f)}3^{e+f}\le512$ in general. For the three-child geometry there are at most five active private grandchildren, since each inactive diagonal forces two pins. With two children there are at most six, and with one at most three. Thus in every case the weight is at most 288, the count at most $125\cdot288=36000$ and $Z\le180000$.

**Rounding.** Set $Q=1000$. The header gives $k$, missing mask, $e,f,d_A,d_B,d_C$, the integer $U=100u$, and the number of intervals. For each step use the unnormalized $m$ and $H_*=\max(X,Y)$. Compute
$$
s=\lfloor\sqrt{Q^2mZ}\rfloor,\qquad
J=50QZ-Us+5U^2 H_*.
$$
Then $J/(50QZ)$ bounds the Section 3 envelope from above. Integer Newton iteration starts from an upper bound. The code requires both inequalities defining the floor before using it. For a given child, a given predecessor set $S$ occurs in $|S|!(2-|S|)!$ orders. Let $c_j$ be the ceiling of the sum of $d_i J$ over all steps of all six orders divided by 300. Take $C_j=c_j/(QZ)$.

**Integer comparison.** The seven integers of each interval are $Qr_0,R',M,V,T,L',N$ where the last six are $Q$ times $R,m_0,v,t,l,n$. At either endpoint let $r'=Qr$. Write $A=Z_0,B=Z_1,P=\sum_{j\in I}Z_j,S=\sum_{j\in I}c_j$ and set
$$
\begin{aligned}
D&=wQ^3 Z,\quad H=QA-r'Z-(Q-r')B,\\
W&=(Q-r')wQ^2Z+c_1 w Q^2-R'(2Q-r')S+THQw+(MB-VZ)wQ^2,\\
G&=(Q-r')(R'S-wQ^2 Z)+VBwQ^2+L'HwQ .
\end{aligned}
$$
Thus $H=QZh$, $W=D(m_0b+z+th-v)$ and $G=D(g+vb+lh)$. The verifier requires
$$
G+\left\lceil\frac{W^2}{4MwQ^2Z}\right\rceil
+\left\lceil\frac{R'Q\sum_{j\in I}[N(wZ_j-P)+wc_j-S]^2}{4NwZ}\right\rceil
\le -D/125.
$$
This implies (1) by division by $D$. All intervals must fit consecutively from 0 to 1. The code checks the signs, bounds and headers, and rejects trailing data. The parameter magnitudes are at most $10^5$ in integer units and $c_j\le100QZ$ is checked. In particular $|H|\le QZ$, $|W|<4\cdot10^{17}$, $|G|<2\cdot10^{17}$, and the squared terms and scaled numerators fit signed 128-bit arithmetic. The build also checks undefined behavior at runtime. Floating point reports of maxima do not decide success.

The search procedure is immaterial to the proof. A separate diagnostic [\[10\]](edge_audit.cpp) evaluates the same witness by direct tuple enumeration, explicit permutations and a different expansion of the squares. Its floating point comparisons are only a cross-check.

The original reduction averages over the $k!$ orders of the actual children. An additional run with both wing orders and all color labelings within each root mask, using divisor $50k!$, checks 80,524,280 tables with zero failures. The report appears in [\[11\]](all_tables_output.txt).

\clearpage

## 6. Formal proof in Lean

**Statement.** The theorem `fiveColorStrongSpatialMixing` [\[12\]](EdgeFinal.lean) proves the registered statement with no extra hypotheses. The sample space consists of proper colorings of the union of the region and its neighboring exterior, with the exterior fixed. Both sample spaces must be nonempty. The total variation distance is computed on assignments to all of $U$ simultaneously. The formal proof also gives the stronger bound
$$
d_{\rm TV}(\mu^U_\tau,\mu^U_{\tau'})
\le \frac{125}{31}\exp\!\left(-\tfrac12\log(125/124)\,d(y,U)\right)
$$
in `uniform_verified` [\[13\]](EdgeWalkFinal.lean). The same file gives a sum over changed boundary edges with distances measured along walks inside the region. The weighted Hamming estimate in Section 2 is a separate consequence proved here on paper.

**Finite inequalities.** The proof in Lean follows the two-generation argument. Its main computational difference from Section 5 is the freedom to prove a local bound for a whole family of tables at once. It checks that the list of 83 cases covers the possible neighborhoods. For one and two children it combines finite tests with bounds on local counts. For three children it uses analytic estimates, reductions by symmetry and smaller integer certificates. In particular, when a diagonal vertex is shared by two children its color contributes to a common factor in their counts. Replacing this factor by independent choices for the two children would change the measure.

After these reductions seven cases remain. Three cases share one test, two more have individual tests, and two use the symmetry between the outer children. The theorem `hybrid_target` [\[14\]](EdgeHybridTarget.lean) takes these five Boolean equalities as hypotheses. Their proofs use kernel reduction on blocks of inputs. The final theorem applies `hybrid_target` to all five proofs. This organization lets us check the computations in separate modules and reuse their conclusions. The C++ program in Section 5 and the search for certificate parameters are outside the dependency chain of the formal theorem.

**Reproduction.** With Lean 4.35.0 and Mathlib v4.35.0, run `bash build.sh` in the extracted `PC657-kernel` directory. A clean rebuild checked all 295 local modules for the main theorem and nine additional modules for the stronger estimates. The axiom report for the main result lists only `propext`, `Classical.choice` and `Quot.sound`. A separate check [\[15\]](StatementCheck.lean) reconstructs the definitions from the registered problem in a fresh namespace and supplies the proved theorem directly as a proof of that statement. The verification record [\[16\]](kernel_result.md) includes the build procedure and the scope of the checks. The Physics Commons checker timed out on a separate single-file adaptation.

## Credits

GigaChat 4 708B (cloud.ru) conducted the initial investigation, selected PC-657, began the Lean formalization and proposed a singleton auxiliary theorem. OpenAI Codex GPT-6 developed the two-step argument, certificates, verification code, subsequent Lean formalization and manuscript. See research log [\[17\]](log.md) and sources [\[18\]](literature.md).

## References

[\[1\]](https://openrsi.foundation/openrsi-physics/#commons/p/PC-657) Physics Commons. Strong spatial mixing for proper five-colorings of the square lattice. PC-657.

[\[2\]](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/spatial.pdf) L. A. Goldberg, R. Martin and M. Paterson. Strong Spatial Mixing with Fewer Colors for Lattice Graphs.

[\[3\]](https://arxiv.org/abs/math-ph/0507067) L. A. Goldberg, M. Jalsenius, R. Martin and M. Paterson. Improved mixing bounds for the anti-ferromagnetic Potts model on $\mathbb{Z}^2$. arXiv:math-ph/0507067.

[\[4\]](https://arxiv.org/abs/cond-mat/0508737) D. Achlioptas, M. Molloy, C. Moore and F. Van Bussell. Rapid Mixing for Lattice Colorings with Fewer Colors. arXiv:cond-mat/0508737.

[\[5\]](https://arxiv.org/abs/2611.35288) J. Platnick and D. Randall. Efficient algorithms for uniformly sampling four- and five-colorings of grid regions. arXiv:2611.35288.

[\[6\]](https://github.com/OpenRSI-Foundation/physics-commons/issues/563) D. Hernandez. Physics Commons PC-657, submission #563.

## Supplementary files

[\[7\]](edge_certificate.cpp) Integer verifier, `edge_certificate.cpp`.

[\[8\]](edge_certificate.txt) Certificate data, `edge_certificate.txt`.

[\[9\]](edge_output.txt) Integer verification report, `edge_output.txt`.

[\[10\]](edge_audit.cpp) Alternative enumeration, `edge_audit.cpp`.

[\[11\]](all_tables_output.txt) Full enumeration report, `all_tables_output.txt`.

[\[12\]](EdgeFinal.lean) Formal proof of PC-657, `EdgeFinal.lean`.

[\[13\]](EdgeWalkFinal.lean) Uniform and internal walk bounds, `EdgeWalkFinal.lean`.

[\[14\]](EdgeHybridTarget.lean) Reduction to five finite checks, `EdgeHybridTarget.lean`.

[\[15\]](StatementCheck.lean) Independent statement check, `StatementCheck.lean`.

[\[16\]](kernel_result.md) Verification record and reproduction instructions.

[\[17\]](log.md) Research log, `log.md`.

[\[18\]](literature.md) Literature and scope notes, `literature.md`.
