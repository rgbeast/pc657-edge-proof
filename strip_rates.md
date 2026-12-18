# Physical strip transitions for five colors

Use the exterior of [PC-657](Challenge.lean), with proper coloring on **all** edges of the union of the region and its exterior. Let $L$ be any finite subset of $w$ consecutive rows, with holes allowed. Let the two admissible exterior assignments agree except possibly at $y$. For nonempty $U\subseteq L$ and $d=d_1(y,U)$ we obtain

$$
\operatorname{TV}(\mu^s_U,\mu^t_U)
\le \min\{|U|,2\}\,\rho_w^{\max(0,\lfloor(d-w-1)/2\rfloor)},
\qquad \rho_2=11/31,\qquad \rho_3=1/2.
$$

These bases improve on $5/9$ and $2/3$ in [Danilo Hernandez, #563, §1](https://github.com/unbowedgod/openrsi-physics-submissions/blob/main/PC-657/submission/proof.md) under the registered boundary convention. The two-row constant is exact for the **local** statement below. Optimal asymptotic rates remain open here.

This is a computer-assisted proof. The lattice reduction to the finite tables is given below in prose. The [integer checker](strip_certificate.cpp) establishes the finite inequalities. Width two also has a separate Lean verification of the finite inequalities and their application to full suffixes. Lean verifies the analytic criteria in [Envelope](Envelope.lean), [Suffix](Suffix.lean) and [Balance](Balance.lean), and the implication from the local bound to the displayed theorem in [TwoRows](TwoRows.lean) and [Joint](Joint.lean). The [earlier two-row bound](two_rows.md) with base $1/2$ has an end-to-end Lean proof.

## 1. A transition and its suffix

Orient the horizontal axis in either direction. Suppose $L$ lies in columns $a$ and higher. Allow the boundaries to differ anywhere strictly to the left of $a$. The local claim, called ColumnBound in Lean, bounds the joint TV on the entire suffix left after deleting $S$, the sites of $L$ in column $a$, by $\rho_w$. A site in $L$ is called active. The output column is $a+1$.

Consider suffix colorings satisfying all constraints away from $S$. Their set is common because every neighbor in $L$ of a changed pin belongs to $S$ and each exterior is proper. Every such suffix extends on both sides by greedy filling, since each vertex has at most four neighbors. Its two unnormalized weights are the numbers of ways to fill $S$. When no edge joins $S$ to the suffix these weights are constant and TV is zero. For a singleton $S$ only the left neighbor can change, so the positive counts differ by at most one. Their ratios in either order are at most two, giving TV at most $1/3$ by Transfer.ratios.

Suppose $S$ fills the band. The upper and lower pins adjacent to it can be renamed $0,d'$ with $d'\in\{0,1\}$. Write $p,q$ for the two incoming words at $a-1$ and $x$ for the output word, including pins at inactive positions. All these words are vertically proper, since every position is in the region or its exterior. Define

$$
 K(p,x)=\#\{v\text{ vertically proper}: v_1\ne0,\ v_w\ne d',\quad v_r\notin\{p_r,x_r\}\text{ for every }r\}.
$$

Each suffix with word $x$ has weights $K(p,x),K(q,x)$. Grouping by $x$ preserves TV exactly, since the normalized difference has constant sign within each group. See suffix_tv and physical_bound.

For a full output column, fix the entire remaining future to the right of it. Include all fixed pins, imposing all constraints independent of the active output and $S$. Its word $i$ at $a+2$ is proper, including when that column is entirely exterior. The output must be vertically proper, avoid $i$ coordinatewise and avoid its own top and bottom caps at the ends. The latter caps differ respectively from $0,d'$ by proper exterior edges. These conditions suffice, since they exhaust the remaining edges outside $S$. Thus for $E_i$ the allowed set we have

$$
 f_i(x)=K(p,x)\mathbf1_{E_i}(x),\quad
 g_i(x)=K(q,x)\mathbf1_{E_i}(x),\quad
 f=\sum_i w_i f_i,\quad g=\sum_i w_i g_i,
$$

where $w_i$ counts the common future assignments with word $i$. The grouped laws are $f/F,g/G$ with $F=\sum_x f(x)$ and analogously for $G,F_i,G_i$. Both totals are positive. Allowing arbitrary nonnegative $w_i$ keeps the output constraints intact. Arbitrarily reweighting $x$ directly would lose those constraints.

At width two with one active output, reflect vertically to put it first, then rename the caps. The other output is fixed to a pin. Only the upper future color is read, so $i$ runs over five colors. The active output avoids that color, its upper cap and the fixed lower output. Constraints involving only the lower pin and future are absorbed into $w_i$. The checker allows all five lower pins, a superset of those possible.

## 2. Width two

For each pair of future indices define

$$
 C_{ij}=f_iG_j-g_iF_j+f_jG_i-g_jF_i,\qquad
 A_{ij}=31\sum_x|C_{ij}(x)|-22(F_iG_j+F_jG_i).
$$

The function two_rows checks, for each $i$,

$$
 A_{ii}+\sum_{j\ne i}\max(A_{ij},0)\le0.
$$

There are $2\cdot4\cdot4\cdot\binom{20}{2}=6080$ full tables and $2\cdot4\cdot5\cdot\binom{20}{2}=7600$ single-output tables. Equal incoming words give TV zero. Swapping them preserves $A$. The future index has size 20 or 5 respectively. Among the full tables **12** strictly upper triangular entries are positive, so a termwise nonpositivity test would fail.

By symmetry and $2w_iw_j\le w_i^2+w_j^2$, discarding negative off-diagonal contributions and charging each positive one to the two diagonal terms gives $\sum_{ij}w_iw_j A_{ij}\le0$. Since $\sum_{ij}w_iw_j C_{ij}=2(fG-gF)$, the triangle inequality gives

$$
 62\sum_x |f(x)G-g(x)F|\le44FG.
$$

Dividing by $124FG$ proves TV at most $11/31$ (two_row_envelope). The singleton bound $1/3$ is smaller. The [square in §5](two_rows.md) attains equality with both incoming pins changed. Square.witness verifies its enumerated output counts and TV in Lean. Thus the local constant is sharp even for a two-column region. This example supplies no matching lower bound for a single defect at long distance.

### Lean verification at width two

[KernelTable.lean](KernelTable.lean) uses pairs of colors for all indices. Disallowed words contribute zero. For a single active output the second future coordinate is a dummy fixed to zero. The inactive output coordinate is fixed to its pin. For a full output the two future colors must differ. The predicate valid checks all ordered proper incoming pairs, including equal pairs, for both cap cases. Thus this verification needs no symmetry of the incoming pair. The tables use unbounded integers.

[Tables.lean](Tables.lean) identifies the enumeration of the intervening pair with Balance.ways, proves that casting the integer defect to the reals gives Envelope.defect, and applies two_row_envelope. [FiberTable.lean](FiberTable.lean) then passes to full suffixes with the prescribed multiplicities. These implications use the standard axioms reported by Lean. [Certificate.lean](Certificate.lean) discharges valid by native_decide, adding trust in the compiler. The generated native axiom is visible in [the output](strip_output.txt).

[Verified.lean](Verified.lean) combines these results in complete_suffix. For finite types of suffixes $Y$ and complete futures $T$, it assumes each suffix yields an allowed word and future, this pair determines the suffix, and each allowed combination can be reconstructed. It derives the required multiplicities by a bijection for each output, grouping the futures by their next word. It bounds TV directly on $Y$ with weights given by Balance.ways. Renaming, Physical, Frame and Sharp now instantiate the width-two maps and counts for the registered extension sets, including cap renaming, reflection and the inactive masks. The statement of complete_suffix is independent of the size of $T$.

## 3. Width three

We use two criteria on positive weights indexed by feasible suffixes.

* If $f(x)g(y)\le9g(x)f(y)$ for every pair, scale $g$ by $\max_x(f(x)/g(x))/3$. Both ratios are then at most three and the normalized measures are unchanged. Transfer.ratios gives TV at most $1/2$ (cross_half).
* Put $D(f,g)=7g-f-4|f-2g|$. If the sums of $D$ in both orders are nonnegative, Balance.half gives TV at most $1/2$. The [normalization proof, §3](two_rows.md) works for arbitrary nonnegative weights with positive totals. Since $D$ is the minimum of $3f-g$ and $15g-5f$, it is superadditive and positively homogeneous. The criterion thus passes from every future index to any nonnegative mixture (three_row_envelope).

**Full first column.** If any output coordinate is pinned, every pair of output words agrees somewhere. The function three_rows checks

$$
 K(p,x)K(q,y)\le 9K(q,x)K(p,y)
$$

for every such distinct pair and every ordered pair of incoming words. Swapping the latter also covers the reversed output order. This gives the first criterion directly on complete suffixes. For a full output, the same function checks $\sum_x D(f_i(x),g_i(x))\ge0$ for every proper future word, both cap cases, all compatible output caps and every ordered incoming pair. There are $2\cdot4^2\cdot80^3=16{,}384{,}000$ tests with minimum sum 19. The second criterion applies.

**Two adjacent first sites.** The missing third site in this column is a common cap. The adjacent pair argument of [Domino.half_tv](Domino.lean) applies. Choose an end with an active right neighbor as the recoloring end, interchanging the endpoints if needed. The other right neighbor is either active or a common pin. The upper and lower caps are common, and the changed incoming pins do not touch the suffix. Extra sites in the third row preserve the bound of three fixed neighbors of the recolored site outside the pair. If neither right neighbor is active the suffix laws agree.

**Two isolated first sites.** Rename the common central pin to zero. For an end with outer cap $c$, incoming colors $p,q$ and outgoing color $x$, its weights are

$$
 a_f(x)=\#\{v\in\{1,2,3,4\}:v\notin\{c,p,x\}\},\qquad
 a_g(x)=\#\{v\in\{1,2,3,4\}:v\notin\{c,q,x\}\}.
$$

Write $b_f,b_g$ for the other end. Full weights factor as $a_f(x)b_f(y)$ and $a_g(x)b_g(y)$. The function split_column allows all $125^2$ pairs of triples, including ones excluded by exterior constraints. For one variable end the constant factor cancels in the cross ratio, which is at most four. For both variable ends the first criterion succeeds except on 576 pairs of triples.

For each exception fix the rest of the suffix, including the central output if active. The two outgoing ends are nonadjacent and each has at most three fixed neighbors after deleting $S$. Hence their choices form a Cartesian product $A\times B$, each set of size at least two. Every combination extends greedily through $S$. Write $P(x,y)=D(a_f(x)b_f(y),a_g(x)b_g(y))$. For every two distinct colors in each coordinate the checker verifies

$$
 P(x,y)+P(r,y)+P(x,v)+P(r,v)\ge0.
$$

This takes $576\binom52^2=57{,}600$ checks. Summing over rectangles inside $A\times B$ counts each term $(|A|-1)(|B|-1)$ times (rectangle in Lean). Summing over the fixed rest gives the desired inequality. Reversing the incoming assignments is included in the enumeration. This completes the second criterion and exhausts the masks.

## 4. From transitions to observations

Theorem band_ssm in [TwoRows.lean](TwoRows.lean) first gives the bound with prefactor $|U|$ from ColumnBound. A transition controls the entire suffix starting one column later. Cutting off the first two columns and conditioning on their colors leaves possible disagreements only to the left of the new region. Iterating the finite-kernel contraction controls observations in columns at least $a+2n-1$ by $\rho_w^n$ for $n\ge1$.

For each observation separately, orient the axis from the defect toward it. Vertical separation is at most $w$, since the defect neighbors the original band. Cut through column $\operatorname{col}(y)+1$ to remove all possible neighbors of the defect. With $a=\operatorname{col}(y)+2$, the horizontal separation $\ge d-w$ permits $n=\lfloor(d-w-1)/2\rfloor$ transitions when positive. Otherwise use TV at most one. The argument still applies after conditioning on earlier observations, since deleting sites preserves the band. The lemma tv_le_sum gives the factor $|U|$.

To obtain the second prefactor, put $A=\{x\in U:x_1<y_1\}$ and $B=U\setminus A$. For $n>0$ each block lies entirely in its corresponding distant tail. Write $p,q$ for the two laws on $A$. The joint TV is bounded by

$$
 \operatorname{TV}(p,q)+\sum_{\eta:p(\eta)q(\eta)>0}
 \min\{p(\eta),q(\eta)\}\,
 \operatorname{TV}(\mu^s_{B\mid\eta},\mu^t_{B\mid\eta}).
$$

Indeed, split each row into its common mass and its excess. Rows absent on one side contribute only to the first term. The leftward estimate bounds the first term by $\rho_w^n$. In each common row pin $A$ to $\eta$ on both sides. The residual region still lies in the same band and the new boundaries agree off $y$. The rightward estimate therefore bounds every conditional TV by $\rho_w^n$. The sum of common masses is at most one. This proves the factor two, with the trivial case $n=0$ covered by TV at most one. On a single side the directional estimate alone gives factor one. See tv_blocks and joint_band in [Joint.lean](Joint.lean).

## Reproduction and scope

Run `./check.sh`, `./check_strips.sh` and `./check_certificate.sh` as described in the [README](README.md). See [integer results](certificate_output.txt) and [Lean results](lean_output.txt). Counts in the C++ tables are at most 80, totals at most 6400. Even a row of 20 absolute defect bounds is bounded by $20(31\cdot80\cdot4\cdot80\cdot6400+44\cdot6400^2)<2^{40}$. The remaining products and sums are smaller. The checker uses signed 64-bit arithmetic for these calculations and throws on failure. The Python square check is supplementary.

At width two the complete lattice result is sharp_two_rows in [Sharp.lean](Sharp.lean). Its finite step uses native_decide in Certificate.lean. The lower witness in [Square.lean](Square.lean) uses only standard axioms. The width-three lattice identification and finite tests remain external. The [independent-component example](width_limit.md) rules out a uniform contraction below one for ColumnBound at arbitrary width.
