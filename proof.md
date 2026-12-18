# Proof guide for PC-657

For the improved width-two bound, see the [physical two-row argument](two_rows.md).

## From single sites to joint marginals

Write $\mu_s$ for the uniform measure on proper extensions of an exterior coloring $s$. The Lean definitions include exterior–exterior edges.

In [Solution.lean](Solution.lean), fix an assignment $\eta$ on $U\subseteq\Lambda$ that occurs in a proper extension. The residual boundary on $\Lambda\setminus U$ uses $\eta$ on newly exposed sites and retains the old boundary elsewhere. Restriction gives a bijection between the fiber over $\eta$ and proper residual extensions. In the inverse map, glue a residual extension into a witness of the fiber. Edges touching the residual region are checked by the new extension. All other edges retain their witness colors. This proves the counting identity for every residual event (fiber_card).

The joint probability of $\eta$ and a new site's color factors into prefix probability and residual probability (joint_mass). For an empty fiber both sides vanish. For two prefix masses $p,q$ and conditional laws $f,g$ at the new site, the triangle inequality gives

$$
\sum_a |p f(a)-q g(a)| \le |p-q|+2pD
$$

when the conditional TV is at most $D$. The zero-mass cases only require normalization on the side with positive mass. Summing over prefixes gives tv_insert.

If two original boundaries agree off $y$, the pinned boundaries do too. When $y$ drops out they agree everywhere. If the single-site bound $B(x)$ holds on all subregions for all such pairs, induction gives

$$
\operatorname{TV}(\mu_s|_U,\mu_t|_U)\le \sum_{x\in U} B(x).
$$

This is tv_le_sum. Taking $B(x)=C\exp(-c\,d(y,x))$ and replacing each distance by its minimum proves one direction of joint_iff_singleSite. Taking $U=\{x\}$ proves the converse with the same constants. The existential equivalence strongSpatialMixing_iff_singleSite has the literal challenge proposition on its left.

The earlier singletonStrongSpatialMixing sets **both** sets equal to a singleton. There $d=1$, so normalization and $C=e,c=1$ suffice. Only the arbitrary-region equivalence addresses unbounded distances.

## Transfer with two active middle sites

[Transfer.lean](Transfer.lean) treats the following finite model from [#563, §1](https://github.com/unbowedgod/openrsi-physics-submissions/blob/main/PC-657/submission/proof.md). For each possible output, let $A,B$ be common lists of at least three colors each. This size is natural when one cap and one output color are forbidden per site. Each input can remove at most one more color per list. The number of proper middle pairs is

$$ N(X,Y)=|X||Y|-|X\cap Y|. $$

Compare two inputs giving $X,Y$ and $Z,T$. Write $z=|Z|$, $t=|T|$, $j=|Z\cap T|$. Then $z,t\ge2$, and

$$
N(X,Y)\le N(A,B)\le (z+1)(t+1)-j,\qquad N(Z,T)=zt-j\ge2.
$$

Since $j\le\min(z,t)$ and $zt\ge 2\max(z,t)$, we have $2z+2t+2+5j\le5zt$. Consequently $2N(X,Y)\le7N(Z,T)$. Swapping inputs gives the other direction. No enumeration of cap or endpoint cases is required.

Multiply both counts by any common nonnegative output weights with at least one positive entry. Let $f,g$ be the weighted rows and $F,G$ their positive sums. For each output use

$$
45(fG-Fg)=(7G-2F)(7f-2g)-(7F-2G)(7g-2f).
$$

Both products are nonnegative. The triangle inequality gives
$45\sum |fG-Fg|\le 2(7G-2F)(7F-2G)\le50FG$.
Dividing by $90FG$ gives TV at most $5/9$. This works for zero entries without taking any entrywise quotient.

For a kernel $K$ with that row bound, choose the sign of the output difference at each state. Its expectation over rows has range at most $10/9$. Subtract the maximum minus $5/9$ to center it in $[-5/9,5/9]$. The constant cancels for equal-mass inputs. This proves the Dobrushin contraction (contract). Each bridge preserves mass, so a list of $n$ bridges on a fixed finite index type contracts TV by at most $(5/9)^n$ (chain_contraction).

With caps 0, states 12 and 21 and equal weights, the kernel is $\frac19\left(\begin{smallmatrix}7&2\\2&7\end{smallmatrix}\right)$. Every zero-sum difference is multiplied by $5/9$. Repetition attains the bound for every length (sharp_chain). This is sharpness over the allowed reweightings. Physical realization of the repeated weights is not established.

## From lattice extensions to a contracting kernel

The next argument uses the official lattice definitions throughout. It shares the general normalization and contraction lemmas with the two-row calculation. It gives a different quantitative bound.

### Repair

Let $s,t$ be admissible boundary assignments. Suppose $S\subseteq L$ contains every interior neighbor of a changed boundary site. Fix a coloring $\eta$ on $L\setminus S$. Let $N_s(\eta)$ count its proper extensions under $s$.

If $N_s(\eta)>0$, changing to $t$ leaves all edges outside $S$ proper. For exterior–exterior edges this follows from admissibility of $t$. Fill $S$ one vertex at a time. A site sees at most four forbidden colors and always has an available color. Thus $N_t(\eta)>0$. Projection to $S$ distinguishes extensions of the fixed $\eta$, so $N_s(\eta)\le 5^{|S|}$. Exchanging the boundaries gives

$$
N_s(\eta)\le R N_t(\eta),\qquad N_t(\eta)\le R N_s(\eta),\qquad R=5^w
$$

for $|S|\le w$ and $w\ge1$. See fill, repair and fiber_bound in [Repair.lean](Repair.lean).

For nonnegative count vectors $f,g$ with these two inequalities, let $F,G$ be their positive totals. The identity

$$
(R^2-1)(fG-Fg)=(RG-F)(Rf-g)-(RF-G)(Rg-f)
$$

bounds the sum of absolute values on the right by $2(RG-F)(RF-G)\le 2(R-1)^2 FG$. Dividing proves the TV bound $\rho_w=(5^w-1)/(5^w+1)$ for the normalized marginals on $L\setminus S$. This is ratios in Transfer.lean and shield_tv in [Mixing.lean](Mixing.lean).

### Deleting a prefix

Take a larger set $P$ disjoint from $U$ and suppose no vertex of $S$ is on the exterior boundary of $L\setminus P$. Suppose the old exterior colors that touch $L\setminus P$ agree. There is a single stochastic kernel from assignments on $L\setminus S$ to observations on $U$ that sends each of the two marginals on $L\setminus S$ to its corresponding marginal on $U$.

To define a row, choose any compatible full coloring for either boundary with that assignment. Pin its colors on $P$ and use the resulting marginal on $U$ in the residual region. All choices give the same residual boundary, since only the exposed part of $P$ matters. For an input of zero mass on both sides, use any admissible witness. The identity for each output probability follows by partitioning the original extensions according to their colors on $P$ (mixture). This kernel averages over the residual region anew. It need not be the conditional law given the entire input assignment.

Let $D$ bound the pairwise joint TV of these residual marginals. The centered-sign argument for rectangular kernels (contract_general) gives

$$
\operatorname{TV}_U(s,t)\le D\,\operatorname{TV}_{L\setminus S}(s,t).
$$

This is cut. It avoids a sum over the observations in $U$.

### Application to distance layers

Write $a(x)=d_1(y,x)$ and $d=\min_{x\in U}a(x)$. At step $i$ starting with $i=0$, every remaining interior site has distance at least $1+2i$. All current boundary disagreements lie at smaller distances. Take $S$ at level $1+2i$ and delete $P$ consisting of this and the next level. A nearest-neighbor edge changes distance by at most one, so $S$ shields the changed boundary and is hidden from the new interior. The remaining boundary can differ only below level $3+2i$. These facts justify the induction in peel in [Layers.lean](Layers.lean), even with holes and disconnected components.

Let $n=\lfloor(d-1)/2\rfloor$. Among the first $n$ odd levels let $k$ be the number with at most $w$ active sites. On these levels use $\rho_w$ and on all others use the trivial TV bound 1. This proves sparse_layers,

$$ \operatorname{TV}_U(s,t)\le \rho_w^k. $$

For example, place the defect at $(0,0)$ and take a corridor of sites $(1,0),\ldots,(2m+1,0)$ joined to an arbitrary finite area contained in $x\ge 2m+2$. For any nonempty observation set in that area the first $m$ odd layers have one site each. The joint TV is at most $(2/3)^m$ regardless of the size of the attached area. This is an illustrative consequence of the general theorem.

Two exponential estimates follow. Put $b_j=1/(5^j+1)$.

* **At most $w$ rows.** Each row meets a distance layer at most twice. Thus $k=n$ at threshold $2w$. Using $\rho_j=1-2b_j\le e^{-2b_j}$ and $d\le 2n+2$ gives strip_ssm with $\operatorname{TV}_U\le e^{2b_{2w}}e^{-b_{2w}d}$. The rows need not be consecutive.
* **Linear volume at one radius.** Suppose the region has at most $wr$ vertices at distance strictly less than $r=2n$. The selected odd layers are disjoint inside this ball. At least $n/2$ have at most $4w$ sites (many_thin). Hence linear_volume_ssm gives $\operatorname{TV}_U\le e^{2b_{4w}}e^{-b_{4w}d/2}$. There is no restriction on the region outside that ball.

## Limits and comparison with #563

The strip theorem in §1 of #563 already establishes exponential SSM for bounded-width strips, with better width-dependent decay rates than the radial estimate. The radial proof gives a joint bound independent of the number of observations and applies the same argument when only some layers are sparse. No priority claim is made. The separate [two-row proof](two_rows.md) replaces the greedy bound by actual fiber counts and improves the physical rate in §1 of #563 from $5/9$ to $1/2$ for the official boundary convention. A [computer-assisted refinement](strip_rates.md) obtains $11/31$ and $1/2$ at widths two and three respectively. On a dense square there may be only a bounded number of thin layers for any fixed threshold. This proof therefore does not give unrestricted SSM. Arithmetic.lean checks the supplied numerical expressions separately.
