[日本語 README](README.ja.md)

# A lower bound of 1261/2000 for Fourier weight up to degree one in every dimension

Let $f$ be the sign of a real affine form in any dimension, and let $x_i$ be independent uniform random signs. We proved the inequality

$$
W^{\le 1}(f)=(\mathbb E f)^2+\sum_i(\mathbb E[x_i f])^2\ \ge\ \frac{1261}{2000}=0.6305
$$

in Lean 4, with the sign set to $+1$ wherever the affine form vanishes. We impose no lower bound on the dimension, require no regularity of the coefficients, and allow zeros of the affine form. The $2/\pi$ conjecture and questions of priority for earlier records are outside the scope of this proof.

## Final theorem and how to check it

The namespace in `Fourier.lean` is `Books.AnalysisOfBooleanFunctions`. The uppercase `Goal1261` defines the proposition, unchanged from the previous version. The lowercase `goal1261` is its proof.

```lean
theorem goal1261 : Goal1261 :=
  Fourier.reduce_to_two_estimates Fourier.slice_control Fourier.product_control

theorem degree_1_weight_1261_2000 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : IsLTF f) :
    1261 / 2000 ≤ fourierWeightLE 1 f := goal1261 f hf
```

| File to check | What it proves |
|---|---|
| `Fourier/Phase1/Complete.lean` | `all_ties` handles all 309 rows, and `slice_control` establishes condition 1. |
| `Fourier/Phase3/Complete.lean` | `Batch.gathered` matches the verified input sequence against the original tree, and `product_control` establishes condition 2. |
| `Fourier/Reduction.lean` | The reduction theorem. This file is byte-for-byte identical to `Fourier.lean` in the previous version. |
| `Statements.lean` | Displays the types above and the final proof term. At the end it also directly type-checks the expression with the function definition and sum of squares expanded. |

We preserved all 50 lower-level modules from the previous version. `logs/continuity.log` records the comparison for each file. Comments in those modules about proving something later, as well as `Remaining` and `unverified`, refer to intermediate propositions in the reduction. The final theorem has no outstanding proof obligations.

## Definitions and input

The version of [Google DeepMind's Degree1Weight.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Books/AnalysisOfBooleanFunctions/Degree1Weight.lean) consulted on the main branch has Git blob ID `8e4c53ea6c347b62cc486a11804256ff96536947`. In `Fourier/Phase1/Cube.lean` we included `fourierCoeff`, `fourierWeightLE`, and `IsLTF` under the same namespace. `Cube (Fin n)` abbreviates the type of functions from Fin n to ZMod 2. The project uses local definitions. The comparator checks the two statements in `Challenge.lean` against `Solution.lean` independently of the upstream project. `weight_eq` rewrites the definition in terms of the empty set and singletons as the squared mean plus the sum of the squared first-order correlations.

The input file `data/fourier_certificate.json` is 77,208 bytes long. Its SHA-256 is `fd950509815f9920df719758b67e36f77c895c76e30f1852127c219dead971fb`. The top-level keys are `weights`, `scores`, and `tree`. All leaves are null. The input does not specify which polynomials and per-frequency upper bounds to use, so we recomputed the candidates.

## Build and audit

The project uses Lean 4.37.0 and Mathlib v4.37.0. The Mathlib revision recorded in `lake-manifest.json` is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. With Elan available, run the following commands from the repository root.

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean Statements.lean
lake env lean Audit.lean
```

The build uses the included Lean sources and requires no Python. If memory is limited, you can set the thread count to 1 or 2. The following optional audit steps use the standard library of Python 3.10 or later. To measure the build time again, run line 1 in place of the usual `lake build` immediately after unpacking the project, before it has a build cache.

```sh
LEAN_NUM_THREADS=3 python3 scripts/measure.py > logs/build.log 2>&1
python3 scripts/audit.py
python3 scripts/module_logs.py
python3 scripts/reproduce.py
```

`module_logs.py` requires a log containing build lines for every module. An incremental build log does not provide all the entries. `reproduce.py` regenerates the integer certificates and the code connecting them to the proof in a temporary directory, then compares 102 Lean files byte for byte. The search script `witnesses.py` uses floating-point arithmetic, so rounding of candidates may vary across environments. Lean checks the distributed integer candidates and auxiliary data. The proof does not take the results of Python computations as assumptions.

### Continuous verification

The two targets in `comparator.json` are the `Palomar` versions of the theorems above. `Solution.lean` derives them from `Fourier.lean`. The separate `Challenge.lean` imports only the cube definitions and contains the two statement placeholders.

CI verifies every tracked file against `SHA256SUMS` except the manifest itself. It checks the module headers, file limits, forbidden tokens, and common credential and temporary file patterns. The proof job runs `lake --wfail build`, builds the audit and statement modules with the same warning policy, and compiles the challenge separately. It audits the library and both solution declarations, then compares the verbose `leanchecker` replay list against all tracked Lean sources. A separate Linux job runs `lake comparator --json` with the default bubblewrap sandbox and requires both a sandboxed run and an accepted verdict.

### Original local verification record

| Item | Result |
|---|---|
| `lake build` | Rebuilt all 180 project modules from an empty project cache. Exit code 0, 0 errors, 0 warnings |
| Measurements | 3 threads, 339.554 seconds of wall time, peak RSS for a single process of 2,277,140 KiB (about 2.17 GiB) |
| `#print axioms` | 833 public and 37 private declarations, 870 in total. Of these, 178 depend on no axioms and the remaining 692 depend only on a subset of the 3 standard axioms |
| Final theorems and key lemmas | `goal1261`, `degree_1_weight_1261_2000`, `slice_control`, and `product_control` each depend only on `propext`, `Classical.choice`, and `Quot.sound` |
| Forbidden tokens | 182 files scanned, including `Audit.lean` and `Statements.lean`, with 0 occurrences |

In a trial with 4 threads and 62 chunks, 4 computationally demanding chunks stopped with exit code 137. They succeeded with 2 threads. For the final version, we divided the work into 88 chunks according to workload. The measurements above cover 1 run of `lake build` with the final configuration. They exclude dependency setup, audits, and generation scripts.

- `logs/build.log` and `logs/modules/` contain the full output of the combined build and the individual module records. On Linux, `ru_maxrss` gives the maximum RSS for an individual process. The accompanying sum of RSS across the process group was sampled at 100-millisecond intervals and counts shared regions more than once.
- `logs/axioms.log` records the dependencies of all public and private theorems and lemmas. The end of `logs/statements.log` rechecks the key declarations. `logs/summary.log` and `logs/tokens.log` contain summaries.
- `logs/replay.log` records how the `leanchecker` bundled with Lean rechecked `Fourier.Phase1.Complete`, `Fourier.Reduction`, and `Fourier.Phase3.Complete` in sequence, for a total of 3 modules. For each module, the checker rechecks the new declarations starting from the environment provided by its imports.
- `logs/regenerate.log` records the comparison of the JSON with the regenerated results. Rerunning the candidate search required no changes to the original polynomial choices or per-frequency values.
- The verification machine used existing caches for Lean, Mathlib, and transitive dependencies. The distribution excludes environment-specific path settings and caches. We did not test fetching dependencies from scratch over the network.

## Phase 1. Normalization and block estimates

`Normalize` constructs a small positive shift that preserves the treatment of the finitely many zeros. It adds an independent sign to incorporate the constant term into the first-order correlations. By flipping signs, permuting coordinates, normalizing the norm, and padding with zeros, we obtain from any counterexample a nonnegative unit vector with coordinates in nonincreasing order in dimension at least 144. For each $i$, `Bad.bounds` gives

$$
a_i\le F(a)\le \sqrt{\sum_j \operatorname{corr}(g,j)^2}
< \sqrt{1261/2000}<4/5
$$

`Khintchine` proves a lower bound for the first absolute moment using a variance bound for even functions on the cube. By induction on the dimension before zero padding, `PairCut.reduce_pair` reduces the problem to the case where the sum of the first 2 entries is less than 1.182. Under this condition, `Quad.prefix4` proves that the sum of the first 4 entries is less than 1.842.

Given a support function estimate in the direction $\nu$, `Projection.project` gives the required projection inequality for $0\le C\le a\cdot\nu$. `project_moments` makes explicit the term on the tie set and the bias away from ties.

`BlocksData`, `BlocksCoverage`, and `BlocksReal` verify coverage, exact rational tests, and real threshold inequalities for all 309 rows. Using the binomial distribution and exchangeability of the signs, `BlockDist`, `BlockMoment`, `HeavyMoment`, `Symmetry`, and `Tie` establish that $F(\nu)$ and the signed linear term are expectations on the cube itself. The vector $\nu$ has its first $h$ entries equal to 2, its next $k$ entries equal to 1, and the rest equal to 0. We have $d=4h+k$ and $C=c/10^6$.

### Lower bound on the tie set

Let $A=a\cdot\nu$, let $B$ be the signed linear term `blockLinear`, and let $S^2$ be `Row.scoreSq`. From only $\sum a_i^2=1$, membership of the row in the table, and $h+k\le m$, `Fourier.all_ties` proves the following `Blocks.TieBound`.

$$
\frac{A F(\nu)}d-B+\sqrt{1-A^2/d}\, S
\le \mathbb E\left[\mathbf 1_{\nu\cdot x=0}\,|a\cdot x|\right].
$$

| Row type | Count | Key proof steps |
|---|---:|---|
| $e=-1$ | 28 | `one_heavy_tie` uses the balanced-set estimate after removing 2 coordinates |
| $h=0$ | 70 | `zero_tie` uses the balanced-set estimate and cancellation of the linear term |
| $e>0$ | 186 | `Match.positive` uses permutations of opposite-sign pairs, the Khintchine inequality for independent signs, and convexity of the norm |
| $e=-2$ | 11 | `two_heavy_tie` distinguishes whether the sum of the 2 heavy signs is 0 or has absolute value 2, then uses the balanced set and conditional means |
| $k=2$ | 14 | Applies `two_slice` and `tie_iff` from the previous version |

The common ingredients are `Balance.even_gap` and `Balance.balanced`. We construct a Laplacian from coordinate swaps on the balanced set and flips of independent tail signs. For this Laplacian, we bound the variance of functions invariant under simultaneous reversal of all signs with constant $4(k-1)$. Taking absolute values cannot increase the energy. Using this fact, for the centered sum of squares $V(c)=\sum c_i^2-(\sum c_i)^2/k$, tail $t$, and constant term $s$, we obtain the following lower bound on the conditional mean absolute value on the balanced set.

$$
\sqrt{\frac{k(k-2)}{2(k-1)^2}V(c)+\frac{\|t\|^2+s^2}2}
$$

In the Lean expression, both sides are multiplied by the probability of the balanced set.

### Radius for $e=-1$

All 28 rows have $h=1$ and even $k\ge6$. The light signs sum to $\pm2$, so removing 2 distinct coordinates carrying the majority sign in a specified order leaves the remaining $k-2$ coordinates balanced. Each sign sequence is counted with multiplicity $k(k+2)/4$. The lemmas `Omit.omit_two` and `Omit.shifted` combine this averaging with the projection estimate. Let $p=\Pr[\nu\cdot x=0]$, and let $D$ be the heavy coefficient minus 2 times the mean of the light coefficients. The contribution of the tie set is at least

$$
p\sqrt{\frac{\alpha_k^2 V(c)+(k-2)D^2/k+\|t\|^2}2},
\qquad
\alpha_k=\frac{\sqrt{(k-2)(k-4)}+2\sqrt{k-2}/k}{k-1}
$$

The factor $(k-2)/k$ in the contrast component is the correction factor in the original `Row.radiusSq`. The lemma `Blocks.shift_radius` verifies the rounding of $\sqrt{k-4}$ down to the nearest thousandth and derives $\mathrm{ellSq}\le p^2\alpha_k^2/2$. This also allows us to use `Row.ellSq` unchanged.

## Phase 2. Cosine polynomials and products

For degrees 24, 30, 36, 40, 46, 54, and 60, `Fourier.Poly.polynomial_bound` proves the following inequality for all 7 rows and every real $y$.

$$
\sum_{j=1}^{d} c_j\bigl(1-\cos(\pi j y/5)\bigr)\le |y|+6\cdot10^{-7}.
$$

The coefficients are the integers from the JSON divided by $10^9$. For the interval $[0,5]$, we divided the 16,001 endpoints among 4 modules. Across the 7 rows, we checked all 112,007 evaluations in the kernel. We checked the table in 36-bit fields against integer calculations and proved in `Unpack` that no carries occur between fields when computing the 7 rows simultaneously. The endpoint error is $10^{-7}$. Interpolation over intervals of width $1/3200$ uses a second-order remainder bound. The lemma `Trig.pi_interval` brackets a zero of the cosine using Taylor bounds and derives $3.14159265358\le\pi\le3.14159265360$. We did not use the specified Machin formula. The cosine values at the endpoints use one-sided bounds of degrees 18 and 12.

`Characteristic` converts the expectation over independent signs into a product of cosines. When all normalized coefficients are at most $5/42$, `Regular` handles the entire case with the degree-40 row. Otherwise we use the block estimates for the normalized vector and the finite tree described below.

## Phase 3. From the finite tree to bounds for real coefficients

`Tree` and `Data` verify the tree reconstructed from 8,369 nodes in preorder. The negative axis index −1 introduces the next coordinate, and each nonnegative index splits an existing coordinate. Thresholds are in units of one millionth. Without rounding the real coefficients, `Fourier.Cert.real_tree_sound` proves that at a split boundary the coefficient lies in the closed interval of at least one child.

| Leaf classification | Count | Verification result |
|---|---:|---|
| Lower bound on the first 2 entries | 47 | Contradicts the conditions for a counterexample |
| Lower bound on the first 4 entries | 157 | Same contradiction |
| Excess sum of squares | 49 | Contradicts the unit norm |
| Reversed endpoints | 4 | No real number lies in the interval |
| Cosine product bound | 3,928 | Verified correspondence with the tree, the weighted sum, and the product bound for real coefficients in every case |
| Total | 4,185 | Verified node and leaf counts, branching conditions, and classification |

The counts of candidates by degree, in order, are 1,189, 1,641, 675, 343, 64, 11, and 5. The theorem `Fourier.Cert.frequency_count` verifies that these candidates give a total of 119,624 frequency terms. Each integer $v$ encodes the candidate values $D_j$ for individual frequencies in base 100,000,001. The check `arithmetic_ok` verifies the structure of every entry and the inequality

$$
\sum_j (10^9 c_j) D_j \ge 79\,404\,160\,000\,000\,000
$$

For real coefficients in each box satisfying the `Batch.Ready` conditions, including normalization and block upper bounds, `Batch.every_item` proves

$$
D_j \le 10^8\left(1-\prod_i\cos(\pi j a_i/5)\right)
$$

The lemma `Poly.F_large` yields $F(a)\ge0.7940416-0.0000006=0.794041>\sqrt{1261/2000}$, ruling out any normalized counterexample.

### Verification by frequency

In the previous version, applying `BoxBound.digit` alone to the 119,624 terms left 117,171 unresolved. We checked every term afresh. The breakdown below comes from an auxiliary script. Lean proves the total number of terms and the inequality for every term.

| Bound used | Terms | Main declarations |
|---|---:|---|
| Candidate value of 0 | 45 | `Batch.zero_digit` |
| Monotonicity for small angles | 17,892 | `Trig.prod_small`, `Sharp.small_sound` |
| Distance from an interval to the integers and a tail bound | 48,190 | `Sharp.sharp_box`, `Sharp.bound_sound` |
| Nearest integer vector | 53,497 | `Nearest.bounded_label`, `Batch.near_sound` |

For the general interval bound, we refined the tail slope in `BoxBound.sharp_product` from units of one millionth to units of $10^{-12}$. We proved and used this refined estimate in `Sharp.sharp_box`. We use a one-sided Taylor bound of degree 12 for the cosine, scaled by $10^{12}$. For the exponential, we use fixed-point arithmetic scaled by $10^{16}$ and round upward at each of 25 squarings. We convert the result to an integer upper bound after taking the product.

In the nearest-integer case, a positive product rules out ties at half-integers and implies that the number of 1s, $k$, is even. We handle $d=4h+k>144$ in a single estimate. For the remaining cases, `Window.sound` restricts $h$ and $h+k$, and `Radial.sound` restricts $d$. The lemma `Batch.sweep_sound` establishes coverage of all required combinations. Of the 373,132 combinations counted with multiplicity, 315,932 use the block table and related estimates, 49,842 use the sum of the upper endpoints, and 7,358 use a bound for $d\le24$ that passes a positive trial scale to `Trig.score_cauchy`.

### Connecting the estimates to all leaves

The files `Chunks/Chunk000.lean` through `Chunk087.lean` use `decide +kernel` to verify each input and its auxiliary integers. The first 24 modules cover 16 leaves each, the next 16 modules cover 32 each, the following 47 modules cover 64 each, and the last covers 24 leaves. The theorem `Batch.batch_sound` derives the inequalities over the reals from the checks. The theorem `Batch.gathered` verifies that the input sequence reconstructed from the original tree, intervals, polynomial rows, and candidate integers equals the concatenation of the input sequences from the individual modules. The theorem `Batch.gather_sound` transfers the result back to the condition on the original tree, giving `Fourier.product_control`.

The file `logs/leaf-diagnostics.csv` lists the preorder index and initial box estimate for every leaf. The file `logs/products.csv` gives a breakdown in the same order for just the leaves using cosine estimates. Match the rows whose `class` is `products` in the first file to the rows of the second file in order. Leaf and product indices start at 1. Polynomial and chunk indices start at 0. The field `integer_excess` is the difference between the integer weighted sum and the test threshold.
