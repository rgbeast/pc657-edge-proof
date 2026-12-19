# One certificate for three children of degree at most two

This extension was developed by OpenAI Codex GPT-6. GigaChat 4 708B (cloud.ru) initiated the investigation, selected PC-657, started the Lean formalization and suggested the singleton auxiliary theorem. See the project README for full credits.

## Statement and reduction

Suppose a five-color edge comparison has three children and each child has at most two neighbors remaining after deletion of the root. For arbitrary edge pins, the two-step weighted cost of the uniform distribution on all six orders is at most $124/125$ for the ordered, distinct root pin comparison. The estimate is uniform in the size of the region.

As in [the two-step proof](edge_proof.md), use $a=0$ for the old forbidden root color and $b=1$ for the new one after renaming colors and ordering the configuration counts. All five colors are available with the changed pin released. Delete the root. Fix every remaining color outside the three children. Each child has at most three constraints and therefore at least two colors available. The children are pairwise nonadjacent. Conditional on this exterior coloring their allowed words form a Cartesian product, including when some constraints come from the same vertex.

If a child has palette $A$, replace its indicator by
$$
 {\bf1}_{x\in A}=\frac{1}{|A|-1}\sum_{B\subseteq A,\ |B|=2} {\bf1}_{x\in B}.
$$
Multiply the three identities and sum over the exterior colorings. This is an identity of unnormalized counts for every word. All the linear functionals used to compute the coupling inherit the same coefficients. In particular both endpoints and the intersection at every switch must use those coefficients. [EdgePalRows](EdgePalRows.lean) supplies this decomposition and the positive normalizers. [EdgePalRead](EdgePalRead.lean) changes the order of the children and renames the five colors.

## Finite verification

The count of a row with child palettes $B_1,B_2,B_3$ and bans $D_1,D_2,D_3$ is
$$N(D_1,D_2,D_3)=\prod_i |B_i\setminus D_i|.$$
There are exactly $10^3$ ordered rows. Apply the upper envelope and the quadratic mixture argument of Sections 3–5 of [the two-step proof](edge_proof.md) with $u=142/100$. For each switch the envelope $1-2u\sqrt m+u^2\max(x,y)$ is nonnegative since $\max(x,y)\ge m$. Here $x,y,m$ are the two counts and their intersection, all divided by the same released root total. We may therefore charge degree two for every child, including those with smaller actual degree. This is the step that lets the same rows handle different geometries.

[The integer parameters](research/palette_panels.txt) give 43 consecutive intervals covering the entire range of the imbalance. As before, round square roots down and charges and penalties up. The exact test is $125\,\mathrm{score}\le -3\cdot1000^3 Z$ at both endpoints in each row and interval, where $Z$ denotes the released root total. The largest normalized rounded score in the independent Python calculation is approximately $-0.00918226$. The cutoff is $-0.008$.

[EdgePalTest](EdgePalTest.lean) uses kernel reduction on every ordered row, including the membership and interval coverage checks. [EdgePalLink](EdgePalLink.lean) identifies these computational rows with the product counts. [EdgePalScore](EdgePalScore.lean) transfers the integer bounds to the real endpoint scores and the switch prices. [EdgePalRoute](EdgePalRoute.lean) and [EdgePalBudget](EdgePalBudget.lean) connect these inequalities to the actual mixture and schedules. This argument does not assume that the score of the mean equals the mean score.

## Reproduction

Run the Lean scripts listed in the README through `./check_analytic.sh`. For a separate diagnostic run `python3 research/palette_certificate.py`. It uses only Python integers for acceptance. The optional `--fit` mode uses SciPy and NumPy to search for new panels and overwrites the parameter file on success. It is unnecessary for verification. The supplied parameters and generated Lean source are checked against each other by the replay script. Neither an optimizer nor an external Boolean result is trusted by the Lean theorem.

The table count here is independent of the 14 entries eliminated beyond the direct estimates. Those entries originally represented 4,642,142 ordered tables and 18,315,150 table-interval comparisons. This proof still requires a separate argument when a child has three remaining neighbors.
