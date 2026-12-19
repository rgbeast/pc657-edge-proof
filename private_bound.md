# Keeping one grandchild in the local count

GigaChat 4 708B (cloud.ru) selected PC-657, began the Lean development and proposed the singleton auxiliary theorem. OpenAI Codex GPT-6 developed the following reduction.

## Geometry and decomposition

Suppose that the root has three children and child 0 has three further neighbors. Each other child shares at most one of those neighbors with child 0 on the square lattice. Choose a neighbor $g$ of child 0 that is adjacent to neither other child. [EdgePrivateLayout](EdgePrivateLayout.lean) proves existence and reorders the children as needed.

Use the minimal-list expansion from the [two-step argument](edge_proof.md). The list $A$ at $g$ has size two. Choose a color from the minimal list of every other grandchild, using the **same** choice wherever two children meet that grandchild. After removing the incident pins and chosen colors, the three pools have sizes at least 3, 2 and 2. For a word $x$ in the pools there are exactly $2-\mathbf1_{x_0\in A}$ choices at $g$. This is the factor retained by [EdgePrivateFreeze](EdgePrivateFreeze.lean).

For a pool $P$ and $k\le |P|$, every member occurs in $\binom{|P|-1}{k-1}$ of its $k$-subsets. Expand each pool indicator as the sum of the subset indicators divided by this multiplicity. [EdgePrivateRows](EdgePrivateRows.lean) does this with $k=3,2,2$. The resulting rows have masks $(S,A,B,C)$ of sizes $(3,2,2,2)$ and count
$$
N(D)=\left(\sum_{x\in S\setminus D_0}(2-\mathbf1_{x\in A})\right)
|B\setminus D_1|\,|C\setminus D_2|.
$$
The coefficients are independent of the bans $D$. Thus endpoints and common counts use the same mixture. This identity concerns raw counts before division by the released root total.

## Verification

Fix the incoming colors as 0 and 1. Sort the membership columns of colors 2, 3 and 4 lexicographically in descending order within each row. [EdgePrivateOrder](EdgePrivateOrder.lean) and [EdgePrivateRead](EdgePrivateRead.lean) justify this change of labels. The prices are transported back to the original colors before averaging. [EdgePrivateRoute](EdgePrivateRoute.lean) and [EdgePrivateBudget](EdgePrivateBudget.lean) apply the bound of the [palette proof](palette_bound.md) with separate degree caps and the uniform average of all six schedules.

## A different parameter for each child

At an individual switch let $m$ be the normalized common count and let $x,y$ be the normalized endpoint counts. The upper bound $1-2u\sqrt m+u^2\max(x,y)$ can use a different $u$ at each switch. It must be fixed **across the rows of the mixture** within that switch. The order of expectation and summation in [EdgeChildFlexible](EdgeChildFlexible.lean) permits a parameter indexed by schedule and step. For schedule $\pi$ at step $t$, take $u_{\pi(t)}$ with $(u_0,u_1,u_2)=(1.38,1.34,1.79)$.

[EdgeChildScore](EdgeChildScore.lean) and [EdgeChildLink](EdgeChildLink.lean) connect the integer computations to these envelopes. [EdgeChildBudget](EdgeChildBudget.lean) maps the actual degrees to the upper profile $(3,2,1)$ using nonnegativity. [EdgeChildLayout](EdgeChildLayout.lean) places the highest degree first and orders the other two children. The resulting certificate covers eight entries with a degree-three child and total outgoing degree at most six. They account for 1,211,618 ordered tables.

[EdgePrivate321](EdgePrivate321.lean) checks 45 intervals and 1,795 sorted rows among 10,000 mask tuples. The kernel proves both interval coverage and the full test by reduction. The independent exact Python replay on all 10,000 tuples has worst normalized rounded score about −0.008431961, against the cutoff −0.008. Two earlier scalar certificates for (3,1,1) and (3,2,0) are superseded in the Lean replay. Their parameter files are retained for comparison in the Python diagnostic.

Run the Lean replay through `bash check_analytic.sh`. It compares the generated source with the output of [the generator](research/generate_private.py). For an independent integer diagnostic run `python3 research/oneprivate.py` from the project root. The optional parameter search uses NumPy and SciPy. No optimizer or externally computed Boolean is a premise of the kernel theorem.
