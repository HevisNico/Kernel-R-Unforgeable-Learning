# Boolean quadratic tests in Lean

This is a partial formalisation of the paper in PR #72, at revision
`8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049`. All names below are in
`BooleanQuadratic`, with finite-alphabet results in its `Alphabet` namespace.

## What is proved

| Paper | Lean entry points | Scope |
| --- | --- | --- |
| B | `tsa_necessary`, `labelled_necessary` | Necessity of $m=o(n^{3/2})$ for arbitrary length sequences, already for linear tests. |
| B | `sublinear_exact`, `sublinear_fools` | If $m=o(n)$, the entire output word is exactly uniform with high probability. |
| B | `tsa_pairs_iff`, `bounded_iff` | Sharp $n^{3/2}$ threshold for two-output XORs and for simultaneous exact uniformity of all sets of at most $r$ outputs, for any fixed $r\ge 2$. |
| D | `classification_forward`, `affine_gap` | Non-affinity and 2-resilience are necessary whenever $m>n$ eventually. Every affine host with $m>n$ admits a linear test of gap $1/2$. |
| A | `necessary`, `exists_shift`, `family_necessary`, `all_exponents`, `bounded_family` | The Walsh obstruction for any correlated set of $k$ slots. The shifted elementary symmetric family realizes the exact $n^{k/2}$ threshold for fixed support. Any shift with nonzero coefficient works, including the first one in mask order. |
| E | `mean_iff`, `public_optimizer`, `tsa_mean_lower`, `local_expansion` | Mean convergence, simultaneous choice of signed tests, and the leading constant for Tri-Sum-And at $m=2n$. See the two different scopes below. |
| C | `growing_supports`, `short_C` | The short-support step of §5, including simultaneous exact uniformity on up to $L^{21}$ outputs at the stated logarithmic loss. |
| F | `Alphabet.necessaryA`, `Alphabet.necessaryB`, `Alphabet.necessary` | Both necessary conditions for event tests over any finite field when $m>n\lvert X\rvert$ eventually. The pinning obstruction already applies for $m\ge n$. |
| Five-row example | `Five.pairwise_uniform`, `Five.tu`, `Five.parity`, `Five.linear_upper`, `Five.quadratic`, `Five.upper` | Pairwise independence, $D_1=1/16$, $D_2=5/64$ and optimality against every Boolean test. |

## Model and quantifiers

In [BooleanQuadratic.lean](../BooleanQuadratic.lean), a row is an injection
from the disjoint sum of two finite slot types into the seed coordinates.
A host is a function from output indices to rows. Uniform counting on this
function space samples the rows independently and permits repetitions.
The split into two summands singles out slots for the proof. The lemma
`reorder` transports the model across any slot permutation. Positions are
zero-based. Results about probabilities are used once the seed is at
least as long as a row.

`Test b` generates polynomials of degree at most $b$ using constants,
projections, XOR, multiplication and degree weakening. `Small b F ε` bounds
every admissible test on the fixed generator $F$. Thus the public host is
sampled before the maximum is taken. [MeanGap.lean](../MeanGap.lean)
constructs that maximum, proves `gap_accept` for the conversion between
phase and acceptance probabilities and orients a maximizer on each host.
`Below k M` is the limit $M(n)/\sqrt{n^k}\to0$.

## Proof routes

* For necessity, condition on the selected ordered label of each row.
  Two equal labels make the mean pair correlation at least the squared
  Walsh coefficient by independent averaging over the two completions.
  The completions may overlap. The falling-factorial birthday bound then
  yields the obstruction without any regularity assumption on $M$.
* [BoundedTests.lean](../BoundedTests.lean) counts small unions of seed
  positions. A set of $s$ rows with more than $(k+2d)s/2$ distinct
  positions has a row sharing fewer than $k$ slots. For a predicate on
  $k+d$ slots satisfying `Level`, integrating that row makes its output
  uniform conditional on the other outputs. Peeling proves exact joint
  uniformity. [SmallSupports.lean](../SmallSupports.lean) allows the
  support bound to grow. [Sublinear.lean](../Sublinear.lean) saves two
  factorials by counting unordered sets of rows and positions.
* [PhaseTransfer.lean](../PhaseTransfer.lean) proves Walsh inversion,
  Parseval, flatness and the Fourier cost of a quadratic. `kernelMass`
  is the fraction of directions with constant first difference.
  `fourier_cost` states that its square root times the spectral one-norm
  is one. `phase_transfer` isolates the estimates still needed on the
  random host.
* [FiveRows.lean](../FiveRows.lean) checks the density on the 32 output
  words using kernel reduction. The three characters in the density
  give the linear upper bound and total variation. The proof never
  enumerates all quadratic tests.

## The two mean bounds

For $n\ge5$ and any $b\ge1$, [MeanLower.lean](../MeanLower.lean) proves

$$
\mathbb E D_b \ge \frac{3}{2n}-\frac{75}{4n^2}.
$$

This bound allows arbitrary support. The unordered label space retains
the factor $3!$. For $n\ge10$, [LocalMean.lean](../LocalMean.lean)
also proves, with $D_{b,r}$ the maximum over tests depending on at most
$r\ge2$ outputs,

$$
\left|\mathbb E D_{b,r}-\frac{3}{2n}\right|
\le \frac{19+\mathrm{budget}(r)}{n^2}.
$$

The constant depends on $r$. A pair sharing exactly its three parity
positions contributes at most $1/8$. The remaining error counts pairs
with extra overlap and larger dense subhosts.

## Remaining arguments

The paper permits a quadratic to involve all $m$ outputs. B still needs
the superlinear upper bound for these tests, including the repeated-core
and spectral arguments. A and C need the top-degree rank and bias
estimates. D and F need the sufficient direction and quantitative
high-probability bounds. E needs the unrestricted upper estimate and
the general Walsh-mass asymptotic. The fixed-support statements cannot
be applied with $r=m$ without controlling their dependence on $r$.

## Verification

Run the following commands in the Lean package directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```
