# A common certificate for three profiles with two shared neighbors

This local extension is by OpenAI Codex GPT-6. GigaChat 4 708B (cloud.ru) selected PC-657, began the Lean formalization and suggested the singleton auxiliary theorem.

## From the lattice to five masks

Order the children as left, center and right, with one shared grandchild on either side of the center. Work in a term of the minimal-list expansion of the exterior. For each private grandchild, expand its factor by choosing one color from its list and forbidding that color at its parent. A child incident to $s$ shared grandchildren has at most $3-s$ such exclusions and fixed pins combined. The residual pool $P$ therefore has size at least $2+s$.

For each child expand the indicator of its pool into indicators of all subsets of size $2+s$, weighted by $1/\binom{|P|-1}{1+s}$. This coefficient is independent of the child color. The two shared grandchildren retain their lists $A,B$ of size three. For a left, center and right palette $L,T,R$ of sizes $3,4,3$ and bans $D_0,D_1,D_2$, the count is
$$
\sum_{b\in T\setminus D_1}
  \left(\sum_{a\in L\setminus D_0}|A\setminus\{a,b\}|\right)
  \left(\sum_{c\in R\setminus D_2}|B\setminus\{b,c\}|\right).
$$
In particular if $a=b$, only one color is removed from $A$. The same coefficients apply to every set of bans, including the intersections between switch endpoints. Every diagonal factor is positive because at most two colors are removed. Each palette contains a color distinct from any specified root color. These facts give the positive normalizers used in [EdgeSharedRows](EdgeSharedRows.lean).

[EdgeSharedOrder](EdgeSharedOrder.lean) chooses a permutation for each row fixing the roles of the two incoming colors. It sorts the remaining three columns by the membership bits in $(L,T,R,A,B)$. [EdgeSharedRead](EdgeSharedRead.lean) proves the count identity for arbitrary bans. [EdgeSharedMap](EdgeSharedMap.lean) transports expectations back to the original color labels.

## One price for several profiles

Use $u=1.50$ for all steps. For each target color separately, compute the sum of switch charges over the six orders for each of $(2,3,2),(2,2,3),(1,3,3)$. Use the largest of the three sums before dividing and rounding. [EdgeSharedScore](EdgeSharedScore.lean) proves domination even after rounding. [EdgeSharedRoute](EdgeSharedRoute.lean) and [EdgeSharedBudget](EdgeSharedBudget.lean) apply the resulting price to the mixture. The common price is used consistently when computing the centered quadratic terms. Taking a maximum of three final scores would require a different justification.

## Verification status

Run `python3 research/shared_check.py` for an independent integer diagnostic. The combined 27-panel witness in [shared232_223_133.txt](research/shared232_223_133.txt) passes all 50,000 raw tuples. The worst rounded normalized score is approximately −0.009542902, below the threshold −0.008. There are 8,718 sorted tuples.

The kernel replay is split into ten pieces by the first mask. After the analytic dependencies are built, `bash research/check_shared.sh 7` builds the first piece. Omit the argument for all ten pieces and their conjunction. The aggregate Lean test is still pending. The reduction alone does not discharge these three cases.

## One shared neighbor and one retained private neighbor

For profile (3,2,2) with a single left diagonal, retain one of the two private grandchildren of the left child as well. Its list $D$ has size two. Expand only the remaining private sites. This gives mask sizes $(4,3,2,3,2)$ for $(L,T,R,A,D)$ and the count
$$
|R\setminus D_2|
\sum_{b\in T\setminus D_1}\sum_{a\in L\setminus D_0}
 |D\setminus\{a\}|\,|A\setminus\{a,b\}|.
$$
In [EdgeRetainArm](EdgeRetainArm.lean) the choice of which private sites to retain is arbitrary. A child with $s$ shared neighbors and $t$ retained private neighbors uses a palette of size $2+s+t$. [EdgeRetainRows](EdgeRetainRows.lean) proves the common mixture formula and [EdgeRetainBudget](EdgeRetainBudget.lean) deduces contraction from row estimates. [EdgeSingleLayout](EdgeSingleLayout.lean) instantiates this argument.

Run `python3 research/single_shared.py` to replay the 54-panel witness at $u=1.55$. All 50,000 rows passed with worst normalized rounded score approximately −0.009075547. Run `bash research/check_single.sh` after the analytic checks to run the full kernel certificate, or pass one of 15, 23, 27, 29, 30 to select a single mask. The full kernel replay is pending.
