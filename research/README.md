# Experimental edge propagation

These files are research notes, outside the verified theorem package. They seek a width-independent bound without any geometric restriction. No numerical maximization is a proof of contraction.

Use arbitrary edge pins on a residual graph. Split a changed pin into changed edges. Change a single incoming forbidden color at v. Work in the cavity with that edge released. Write p for the marginal at v and orient the two colors 0,1 so a=p0 ≥ b=p1. Maximal coupling of the laws conditioned to avoid 0 and to avoid 1 has unmatched mass a/(1-b). The differing pair is (j,0) with mass b/(1-a) for j=1 or (a-b)pj/((1-a)(1-b)) for j≥2. Zero mass means that branch is omitted.

Remove v. Interpolate the outgoing edges one at a time from forbidding j to forbidding 0, taking the average over all orders. At each step the old and new one-site marginals at child i have TV 1-m/max(X,Y) where X,Y are the current two partition sums and m is the count with both colors forbidden. Multiply this TV by the number of active neighbors of i other than v. If the sum of the resulting charges averaged over the root mismatches and orders is strictly below one uniformly, the triangle inequality gives contraction of edge influence over two graph steps. The root first chooses an exact maximal coupling, while the comparisons on the outgoing edges are glued by transport.

Condition on the exterior of the two child generations in the cavity with v removed. There are at most three children. A private grandchild has at least two colors and a shared grandchild at least three. Expand a larger list as the sum over minimal sublists, divided by the common multiplicity of each symbol. Missing grandchildren are pins. The cavity count tensors are therefore positive mixtures of the enumerated tensors. The normalized tensors use total count Z with v present and its incoming edge released. Normalize m,X,Y by the very same Z.

For any scalar u ≥ 0 and M=max(X,Y), m/M ≥ 2u sqrt(m) - u² M. Concavity of square root and convexity of max therefore majorize each child TV under mixtures by the mixture of the upper envelopes 1-2u sqrt(m)+u² M. Only the final combination with the root p is nonlinear. This bends the high-dimensional mixture problem into a low-dimensional one.

## How the witness was found

The final witness and its complete verifier are in the parent directory. Their checks need none of these exploratory scripts. The paper describes the score in Section 4. Here is a restart recipe from the project root for an experimental search. Use scratch copies of the certificate and run on a machine with NumPy, SciPy and GCC.

~~~sh
mkdir -p .lake
g++ -std=c++17 -O3 research/gen.cpp -o .lake/gen
export OPENBLAS_NUM_THREADS=1
python3 research/train.py
python3 research/pack.py >.lake/trial.txt
~~~

The optimizer uses SLSQP on an expanding set of active constraints. For fixed endpoints it adds a worst violated row, refits a minimax score and checks the current training set. It bisects the interval when needed. Three-child cases start with only a sample. The nonlinear searches need not find a global optimum. Each proposal can be checked directly with the verifier built by check_edge.sh.

~~~sh
.lake/edge-check <.lake/trial.txt >.lake/failed 2>.lake/report
~~~

A failed score test returns 1. For this case append the failing rows to .lake/extra, run python3 research/refine.py and repack to .lake/trial.txt. Repeat and inspect .lake/report. A format or arithmetic error returns 2 and needs investigation before refitting. In the original run the rejection margin went through 0.000001, 0.005 and 0.008 in stages. The final verifier fixes 0.008. Temporary fast reruns restricted to problematic geometries were used for tuning only. The last proof runs cover every geometry.
