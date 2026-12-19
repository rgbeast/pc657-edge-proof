# Direct two-step estimates for sparse neighborhoods

This local extension to the PC-657 proof was developed by OpenAI Codex GPT-6. GigaChat 4 708B (cloud.ru) initiated the project, selected the problem, started the Lean formalization and proposed the singleton auxiliary theorem. See README.md for credits.

The argument allows the boundary pins of two edges meeting the same exterior vertex to be inconsistent. This matters during the intermediate switches of the coupling.

## A single changed pin

Write $Z(p)$ for the number of valid colorings with pins $p$. Suppose $p$ and $q$ differ only on one boundary edge incident to $v$. Every coloring valid for $p$ but invalid for $q$ has the same color at $v$, namely the new forbidden color. Keep every other vertex fixed and recolor $v$ to avoid its neighbors and its new pins. There are at most four forbidden colors and five choices. Select any such repair for each coloring.

The repair is injective on the difference set. The original color at $v$ is known and the other vertices did not change. Thus $Z(p) \le 2 Z(q)$, since both the difference set and the intersection have size at most $Z(q)$. This injection is [ratio_edge](EdgeRatio.lean).

## Marginal bound

Let $k$ be the number of internal neighbors of $v$. For any two allowed root colors $a,b$, deletion of $v$ leaves two systems that differ in at most $k$ boundary pins. Change them one at a time. The preceding inequality gives $P(a)\le 2^k P(b)$ for the root marginal $P$. The inequality also holds for forbidden $a$ whenever $b$ is allowed.

There are at least $k+1$ allowed colors because at most $4-k$ exterior pins meet $v$. Summing over at least $k$ allowed colors other than $a$ yields

$$
kP(a)\le 2^k(1-P(a)).
$$

For the ordered comparison $Z(p)\le Z(q)$, the loss $1-|\Omega_p\cap\Omega_q|/Z(q)$ is the probability under $q$ of the old forbidden root color. By symmetry the same bound holds in either order. In particular the loss is at most $2/3$ for $k=1,2$ and $8/11$ for $k=3$. No strict bound is asserted at $k=0$. See [loss_degree](EdgeLoss.lean).

## Two steps

After deleting the root, let $d_i$ be the number of remaining neighbors of child $i$, and let $D=\sum_i d_i$. A shared grandchild contributes once for each edge leading to it. Suppose $D\le2$. Each child with positive degree has degree one or two, so the total cost along the schedule that switches each child exactly once is at most $2D/3\le4/3$. A degree-zero child contributes zero regardless of its loss.

For at least one child, the root loss is at most $8/11$. Thus the weighted two-step cost is at most $32/33 < 124/125$. With no children the cost is zero. The proof of [sparse_budget](EdgeSparse.lean) uses the full schedule, including every intermediate pin system.

## Three children with three outgoing edges

Suppose $k=D=3$ and $d_i\le2$ for every child. The [layout proof](EdgeDense.lean) checks this last condition on all six relevant entries. Order the systems by $Z(p)\le Z(q)$ and write $a,b$ for the old and new forbidden colors at the root. Equal systems have zero loss. Otherwise $a\ne b$ and a coloring in the second system using $a$ at the root exists.

Delete the root and leave the three incident pins unspecified. Write $B$ for the number of resulting colorings and $T_c$ for the number in which no child uses $c$. Put $T=T_a$. The root loss is $T/Z(q)$.

### Counting the possible root colors

Fix the coloring of every remaining vertex other than the children. The children are pairwise nonadjacent, so their choices form a Cartesian product of three palettes of size at least two. For color $c$, let $x,y,z$ be its frequencies in these palettes. Let $P_c=(1-x)(1-y)(1-z)$ and $s_c=x+y+z$. Then

$$
4P_c+2s_c-3=(1-2x)(1-2y)(1-2z)+4xyz\ge0.
$$

Sum this over the three colors outside $\{a,b\}$. Use $P_a+s_a\ge1$, $s_b\ge0$ and $\sum_c s_c=3$. This gives $4\sum_{c\ne b}P_c\ge5+2P_a$. Multiply by the size of the product and sum over the fixed exterior colorings. Since the only exterior pin at the root forbids $b$, this proves

$$
4Z(q)\ge 5B+2T.
$$

The [product decomposition](EdgeFibers.lean), [palette inequality](EdgeParity.lean) and [summation](EdgeThreeMass.lean) allow arbitrary dependence through the rest of the region.

### Paying for the switches

Let $J_i$ count colorings among the $B$ in which child $i$ alone among the children uses $a$. Then $T+\sum_i J_i\le B$. If no other pin at $i$ forbids $a$, some other pin forbids a different color because $d_i\le2$. Hence at most three colors occur at $i$ among the $T$ colorings. For each such color, delete $i$ and compare with fixing its color to $a$, keeping all siblings constrained to avoid $a$. At most $d_i$ pins have to be changed, giving [the bound](EdgeDeviation.lean) $T\le3\cdot 2^{d_i}J_i$.

In this case charge $f_i=2d_i/3$ for switching the pin at $i$ to $a$. If another pin already forbids $a$, the switch only enlarges the coloring set. Its size increases by a factor of at most two, so charge $f_i=d_i/2$. These [charges](EdgeTrade.lean) hold for every starting color and intermediate system in the canonical order.

Set $u(d)=250d+115\lfloor d/2\rfloor$. For $d_i=0,1,2$ the preceding estimates imply

$$
500 f_i T\le u(d_i)T+620J_i.
$$

The tightest comparison for an unpinned color occurs at degree two, where $500\cdot4/3=615+620/12$. Since $\sum_i u(d_i)\le865$, summing gives

$$
500T\sum_i f_i\le245T+620B\le248T+620B\le496Z(q).
$$

Thus the root loss times the total charge is at most $124/125$. The [Lean proof](EdgeThreeBudget.lean) uses only counts, with no division by a potentially empty deviation class. Together the two estimates bypass twelve three-child entries. They prove the required budget directly and make no claim about the score tests on these entries.

## A color-dependent bound beyond the three-edge estimate

Suppose every child has another exterior pin forbidding $a$. For any starting color $c$, each switch to $a$ enlarges the set of colorings by inclusion. If consecutive counts are $N_i,N_{i+1}$, the loss is exactly $1-N_i/N_{i+1}$. It is at most $\log N_{i+1}-\log N_i$. Hence if all child degrees are at most $m$, the entire schedule costs at most $m(\log T_a-\log T_c)$. This holds even for schedules with repeated sites. The theorem [nested_cost](EdgeNested.lean) is a separate estimate for general schedules. Its hypothesis on all the pins is essential to this proof.

For a limitation of the earlier uniform bound, run [the palette check](research/palette_limit.py). With $a=0,b=1$ and palettes $\{2,3\},\{3,4\},\{4,2\}$ the conditional counts by color are $(8,8,2,2,2)$. For $D=4$ charging $D/2$ gives $8/7$ after multiplication by the conditional root loss. The color-dependent bound gives zero for $c=b$ in this isolated product. These conditional computations alone cannot be substituted for the global coupling.

## Three children with the target color forbidden at every child

Suppose each child has another pin forbidding $a$. This implies $d_i\le2$ and allows up to six outgoing edges. Write $T=T_a$, $U=T_b$, $P=Z(p)$ and $Q=Z(q)$ with $P\le Q$. Consider distinct $a,b$. All counts $T_c$ are positive by greedy completion.

In the palette calculation, retain the bound $P_b+s_b\ge1$ as well as $P_a+s_a\ge1$. Summing the five column bounds gives $7B\le4(Q-T)+2T+2U$. As $T\le B$, [the resulting estimate](EdgeBoth.lean) is
$$9T\le4Q+2U.$$
Also $P+T=Q+U$ because both sides count configurations with the root pin removed.

For a starting color $c$, let $x,y,z$ be the ratios of the earlier to the later configuration counts at the three switches in the canonical order. The configuration sets are nested. Thus $xyz=T_c/T$ and the cost $f_c$ is at most $2(3-x-y-z)$. For every real $r$,
$$xyz(4r-x-y-z)\le r^4.$$
If the last factor is nonnegative this is the arithmetic mean–geometric mean inequality. Otherwise the left side is nonpositive. [EdgeAM](EdgeAM.lean) proves the resulting inequality
$$T_c f_c\le2r^4T+(6-8r)T_c.$$
Use $r=3/5$ for $b$ and $r=3/4$ for the three remaining colors outside $\{a,b\}$. Rounding the coefficients upwards gives
$$U f_b\le(13/50)T+(6/5)U,\qquad T_c f_c\le(19/30)T.$$
The excess at $b$ is $U/P$, and at the other three colors it is $T_c(1/P-1/Q)$. Consequently the weighted cost is at most
$$
\frac{(13/50)T+(6/5)U}{P}+\left(\frac1P-\frac1Q\right)\frac{19}{10}T\le\frac9{10}.
$$
For the final inequality multiply through by $PQ$. Since $T\ge U$, the factor $(9/10)P-(13/50)T-(6/5)U$ is at least $(173/200)T-(3/4)U\ge0$. Multiply this lower bound by $(9/4)T-U/2\le Q$ and subtract $(19/10)T(T-U)$. The result is
$$\frac{(75U-22T)^2}{15000}+\frac{839T^2}{60000}\ge0.$$

[EdgeAMBound](EdgeAMBound.lean) proves this contraction and supplies the routes to [EdgeDense](EdgeDense.lean). The remaining tables still cover boundary assignments in which at least one child lacks the extra pin. A whole geometry cannot be discarded solely on the basis of this argument.
