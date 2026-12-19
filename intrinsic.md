# Influence measured along walks in the region

[EdgeWalkFinal](EdgeWalkFinal.lean) proves the local inequality `CountBound` and its consequences below without any arithmetic hypotheses. The calculation is described in [the kernel guide](dense_checks.md).

## Statement

Let $L$ be a finite region of the square lattice, $U\subseteq L$, and $s,t$ exterior colorings admitting proper extensions. Let $D$ be the set of oriented incidences $(v,y)$ from $v\in L$ to a neighboring exterior vertex $y$ at which $s$ and $t$ differ. A larger finite set of boundary incidences also works. For each $e=(v,y)$ choose an integer $d_e\ge 0$ that is a lower bound on the length of **every walk inside $L$ from $v$ to $U$**. Write $q=124/125$. Then the joint marginals satisfy

$$
\left\|\mu^s_U-\mu^t_U\right\|_{\rm TV}
\le \sum_{e\in D}q^{\lfloor d_e/2\rfloor}.
$$

There is no factor depending on the size of the observation set. The distances start at the interior endpoints. A changed exterior site can have several such endpoints. If none of them can reach $U$, the two laws on $U$ coincide.

In particular, for one changed exterior vertex $y$ and nonempty $U$, let $r$ denote the minimum lattice distance from $y$ to $U$. Every interior endpoint is at least $r-1$ steps from $U$, and there are at most four. Hence

$$
\left\|\mu^s_U-\mu^t_U\right\|_{\rm TV}
\le 4q^{\lfloor(r-1)/2\rfloor}
\le \frac{125}{31}\exp\left(-\frac{\log(125/124)}2 r\right).
$$

The uniform one-site estimate already follows from the earlier discrete estimate in [EdgePins](EdgePins.lean). The walk formulation retains the geometry of obstacles and permits simultaneous changes at several exterior vertices.

## Proof

For $k\ge 0$ let $A_k(v)$ mean that no walk from $v$ of length less than $k$ reaches $U$ inside $L$. The predicate $A_0$ always holds. The predicate $A_{k+1}(v)$ holds exactly when $v\notin U$ and every neighbor $x$ of $v$ in $L$ satisfies $A_k(x)$. Passing to a smaller region containing $U$ preserves this predicate. [EdgeWalk](EdgeWalk.lean) proves the equivalence between the recursion and the quantified walk statement.

For two pin assignments differing on one incidence at $v$, suppose $A_{2n}(v)$. Their joint laws on $U$ are at distance at most $q^n$. For $n=0$ this is the unit bound. For $n+1$, remove $v$ and apply the ordered coupling from the local inequality. Each switch is at a neighbor $x$ of $v$ inside the current region. Both $v$ and $x$ are outside $U$. Removing $x$ passes the comparison to neighbors $z$ of $x$ still in the region. They satisfy $A_{2n}(z)$ by the recursion and monotonicity. Thus the inductive estimate $q^n$ applies to every continuation. The local weighted sum of their coefficients is at most $q$, giving $q^{n+1}$. [EdgeIntrinsic](EdgeIntrinsic.lean) uses the actual two edges of each switch in this argument.

Now change the pins on $D$ one incidence at a time. Intermediate assignments are edge constraints and need not come from a proper coloring of the exterior. This is essential because the official definition also tests exterior-to-exterior edges. Only the endpoint laws are identified with the official marginals, using the assumed extensions. The triangle inequality and the one-incidence result at depths $\lfloor d_e/2\rfloor$ give the displayed sum. See [EdgeInfluence](EdgeInfluence.lean). If no walk reaches $U$, all depths can be taken arbitrarily large simultaneously. The finite sum tends to zero, as formalized in `Intrinsic.separated`.

The one-vertex exponential estimate in [EdgeIntrinsicTarget](EdgeIntrinsicTarget.lean) uses $r\le 2\lfloor(r-1)/2\rfloor+2$. It implies the requested PC-657 bound since $|U|\ge 1$.

## Replay

After the analytic and refined builds run `bash research/check_intrinsic.sh base`. This checks the consequences of the local inequality, including the exact statement for multiple defects. The final invocation `bash research/check_intrinsic.sh final` requires the two diagonal families, the center family, their geometric corollaries, and the layer and hybrid aggregates. The final [axiom reports](kernel_final_output.txt) include these results.

GigaChat 4 708B (cloud.ru) conducted the initial investigation, selected PC-657, began the Lean formalization and proposed the singleton theorem. OpenAI Codex GPT-6 developed this extension.
