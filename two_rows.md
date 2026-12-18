# The half bound for physical two-row strips

## Result

Let $L$ be any finite subset of two consecutive horizontal rows of the square lattice. Use the uniform distributions on proper five-color extensions of two admissible exterior assignments $s,t$ agreeing except possibly at $y$. With $d=d_1(y,U)$ for any nonempty $U\subseteq L$, we prove

$$
\operatorname{TV}(\mu^s_U,\mu^t_U)
 \le |U|\,2^{-\max(0,\lfloor(d-3)/2\rfloor)}.
$$

[TwoRows.lean](TwoRows.lean), theorem PC000657.Strip.two_rows, uses the definitions in the registered challenge. The exponent uses natural subtraction and division. The estimate also implies the exponential form with $C=4$ and $c=(\log 2)/2$.

For this boundary convention, the same exponent appears with base $5/9$ in [Danilo Hernandez's #563, §1](https://github.com/unbowedgod/openrsi-physics-submissions/blob/main/PC-657/submission/proof.md). The improvement concerns uniform extensions on actual lattice regions. Arbitrary nonnegative weights on the output words may concentrate on just two extreme words, attaining $5/9$ as shown in [Transfer.lean](Transfer.lean). Here each complete legal suffix is counted once. This extra structure forces compensating contributions. A [further computer-assisted argument](strip_rates.md) sharpens the base to $11/31$.

## 1. The physical transition

Orient the horizontal axis in either direction. Suppose the region starts at column $a$ and the two boundary assignments agree at every column at least $a$. Changes to the left can reach the region only through the first column. Let $S$ be its active sites. We bound TV on the entire suffix $L\setminus S$.

If the first two columns have no connecting edge, the joint suffix laws agree. With just one site in $S$, each boundary can disallow at most one choice at this site that the other allows. Every feasible suffix extends under both boundaries by greedy filling. Thus the two positive counts have ratio between $1/2$ and $2$. The normalization inequality gives TV at most $1/3$. See single_count and column_bound in [Columns.lean](Columns.lean).

Otherwise the first column has two sites $p,q$. Order them so that $p$ has an active neighbor $v$ in the next column. The other outgoing neighbor $z$ may be exterior. The diagram shows the order along the oriented axis.

~~~text
           c
           |
      i -- p -- v (color x) -- ...
           |
      j -- q -- z (color y) -- ...
           |
           d
~~~

In the local calculations $c,d$ denote the common cap colors, $(i,j)$ and $(k,l)$ the incoming colors, and $x,y$ the outgoing colors. For a complete suffix assignment $\eta$, let $f(\eta),g(\eta)$ count the extensions under the two boundaries. They have the same support, by repair. On that support set

$$
 A=[5]\setminus\{c,x\},\quad B=[5]\setminus\{d,y\},
 \quad X=A\setminus\{i\},\quad Y=B\setminus\{j\},
 \quad Z=A\setminus\{k\},\quad T=B\setminus\{l\}.
$$

Then $f=N(X,Y)$, $g=N(Z,T)$ where $N(X,Y)=|X||Y|-|X\cap Y|$. In [Domino.lean](Domino.lean), test and count prove this by a bijection of the actual fibers. Edges outside the pair are handled by a witness extension.

## 2. Why the two extreme words cannot carry the entire mass

Group supported suffixes according to all their colors except $x$. Each class has at least two elements. Indeed, leave the first column uncolored. The vertex $v$ has at most three other neighbors. Avoid their colors and its original color. An alternative is available among five colors. Fill the two uncolored sites greedily. The resulting suffix is in the same class and differs at $v$ (Domino.recolor).

Define the oriented slack

$$
 D(f,g)=7g-f-4|f-2g|=\min(3f-g,15g-5f).
$$

The following local argument is formalized in [Alternatives.lean](Alternatives.lean), lemmas extreme, compensation and offset.

* Suppose $f>3g$. Both lists for $g$ have size at least 2. If both have size at least 3, then $g\ge6$ and $f\le16$, impossible. A list of size 2 leaves its common parent of size 3. Hence $f\le12$ and $g\le3$. Both lists for $g$ must now have size 2, since sizes 2 and 3 would already give at least 4 pairs. Thus both parents have size 3, $f\le9$, $g=2$ and $Z=T$. The bound $2f\le 7g$ gives $f=7$, forcing $|X|=|Y|=3$.
* Replace $x$ by any different color $r$ and use primes for the resulting counts and top lists. Then $x\in Z'$ because $x$ differs from both $c$ and $k$, while $x\notin T=Z$. Write $m=|X'|$, $n=|Z'|$. These sizes are at least 2 and differ by at most 1. Since $|Y|=3$ and $|T|=2$, we have $2m\le f'\le 2m+2$ and $n+1\le g'\le2n$. The upper bound for $f'$ uses $|X'\cup Y|\le5$. These imply $f'+1\le3g'$ and $g'+5\le3f'$.
* Consequently $D(7,2)=-5$ and every partner contributes at least 5. In the reverse case $D(2,7)=-1$ and the swapped inequalities give at least 1. There is at most one negative term in a class, and every such term has a partner. Unsupported suffixes contribute zero.

The grouped sums therefore satisfy

$$
 4\sum|f-2g|\le7G-F,\qquad
 4\sum|g-2f|\le7F-G,\qquad F=\sum f,\quad G=\sum g .
$$

This argument uses an actual alternative with the rest of the suffix unchanged. It would fail if an arbitrary output weight could be set to zero. The optional [local_check.py](local_check.py) independently checks all $5^8$ local tuples and all alternative colors for negative terms.

## 3. Normalization

[Balance.lean](Balance.lean) proves that the two aggregate inequalities imply TV at most $1/2$ for nonnegative weights with positive totals. If $F\ge2G$, the first aggregate estimate gives

$$
 \sum|fG-Fg|\le G\sum|f-2g|+(F-2G)G
 \le G(7G-F)/4+(F-2G)G\le FG.
$$
Interchange the roles if $G\ge 2F$. Otherwise use

$$
 3(fG-Fg)=(2F-G)(f-2g)-(2G-F)(g-2f).
$$

Both coefficients are nonnegative. The triangle inequality and the aggregate estimates give

$$
 12\sum |fG-Fg|\le(2F-G)(7G-F)+(2G-F)(7F-G)
 =12FG-9(F-G)^2.
$$

Dividing by $24FG$ proves the stated TV bound for the suffix.

## 4. Iteration and the defect

The lemma tail in [TwoRows.lean](TwoRows.lean) gives the joint bound $2^{-n}$ on any observation supported in columns at least $a+2n-1$. For $n=1$, marginalization of the full suffix cannot increase TV. For a longer tail, delete columns $a,a+1$ via [cut](Mixing.lean). The remaining boundary disagreements are confined to columns below $a+2$. Apply induction and multiply by the first-column contraction.

For a single observation orient the axis toward it and delete the portion through column $\operatorname{col}(y)+1$. This removes every possible interior neighbor of the defect. Conditional boundaries now meet the hypotheses of tail. The vertical separation is at most two, so $n=\max(0,\lfloor(d-3)/2\rfloor)$ steps fit. Finally tv_le_sum in [Solution.lean](Solution.lean) lifts the result to arbitrary $U$. Deletions preserve the two-row condition. The height estimate uses the original exterior membership of $y$, even if it later drops off the residual boundary.

## 5. A physical example attaining the sharper bound

The optimal uniform constant for the **one transition** in column_bound is at least $11/31$. For the full $2\times2$ square, pin the top rail to $(0,1)$, bottom to $(0,2)$, right to $(2,1)$, and compare the two left rails $(3,4)$ and $(4,3)$. Read horizontal rails left to right and vertical rails top to bottom. Each rail is proper. The legal outputs and numbers of first-column fillings are

| Output | 03 | 04 | 30 | 34 | 40 | 43 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Left 34 | 4 | 7 | 7 | 7 | 4 | 2 | 31 |
| Left 43 | 7 | 4 | 4 | 2 | 7 | 7 | 31 |

The sum of absolute differences is 22. The TV is $22/(2\cdot31)=11/31$. Both incoming colors change in this example, which is allowed by column_bound. This is not a lower bound for a single exterior defect or for the asymptotic decay rate.

The optional Python check examines the full square with all proper rails and fixed top, bottom and right rails in each comparison. Renaming colors puts the first top and bottom colors into one of two cases. This leaves $2\cdot4^2\cdot20\cdot\binom{20}{2}=121600$ comparisons, with maximum $11/31$. This finite search and example are separate from the Lean upper bound. The [finite inequalities for arbitrary physical suffixes](strip_rates.md) supply the matching upper bound.
