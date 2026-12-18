# A limitation of whole-column contraction

The local lemma [ColumnBound](TwoRows.lean) allows every incoming pin to change at once and compares the joint laws of the entire remaining suffix. For that lemma any coefficient at width $2n-1$, for $n\ge1$, must satisfy

$$
\rho_{2n-1}\ \ge\ 1-(17/18)^n .
$$

In particular, this route cannot give a single contraction factor strictly below one for all widths. The construction uses admissible boundaries in the registered convention.

## Region and pins

Take $n$ two-site horizontal components $\{(0,2j),(1,2j)\}$ for $0\le j<n$. At rows $2j-1$ for $0\le j\le n$ put exterior colors $(0,1)$ in columns $0,1$ when $j$ is even and $(1,0)$ when $j$ is odd. Pin $(2,2j)$ to 2. At $(-1,2j)$ put 3 in the first experiment and 4 in the second.

These are all exterior vertices. The only adjacent pairs within the exterior are the two pins on each odd row. They have different colors. Each active site sees both 0 and 1 vertically. The output in column 1 must therefore be 3 or 4. For each such output the first site has two choices if the output equals the incoming pin, and one otherwise. Thus both boundaries extend. The single-component count table is

| Left pin | Output 3 | Output 4 |
|---|---:|---:|
| 3 | 2 | 1 |
| 4 | 1 | 2 |

The inactive rows separate all components. Since the shared pins are deterministic, each law on the outputs is the product of its row of this table divided by three per component. Label output 3 by true.

## Amplification

Let $P,Q$ denote the two normalized product laws. For every word $x$,

$$
P(x)Q(x)=(2/9)^n\le ((17/36)^n)^2.
$$

Consequently $\min(P(x),Q(x))\le (17/36)^n$. Summing over the $2^n$ words and subtracting the overlap from one proves the claim. [Amplification.lower](Amplification.lean) formalizes the product-law argument including normalization. The identification of those laws with the lattice construction above is a written argument.

The local lemma imposes no connectivity assumption. For $n>1$ this example changes several exterior pins, whereas PC-657 permits a single defect. A width-independent argument will need to control how disagreements spread from that defect or exploit a different feature of the problem. In particular the example gives no lower bound on the decay rate from a single distant defect.

As a separate small check, [local_check.py](local_check.py) constructs the exterior from nearest neighbors and tests all edges in the full scope for one, two and three components. The exact TVs are $1/3,1/3,13/27$. These examples check the pin convention. The proof for general $n$ uses the product formula above.
