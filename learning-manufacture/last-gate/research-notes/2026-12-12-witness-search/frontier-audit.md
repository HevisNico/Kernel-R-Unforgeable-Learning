# Kernel R · Forced variables and the common list for inversion

*Audit of the reductions · 12 December 2026*

Reviewed [main at ef7dbed](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/README.md#L70-L110), [PR 61 at 583e6f8](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/583e6f848b52b8174e0de08cd96352e5d5dc2b3e/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/README.md) and [PR 63 at 3130299](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md). This audit checks the reductions, the order of quantifiers and five finite programs. The host estimates are taken from the linked notes. The audit does not certify their proofs or extend the Lean development.

## 1. One decision that connects the two goals

Given a Boolean formula $F$ and a variable $x$, return a bit. **When $F$ is satisfiable and all its satisfying assignments agree on $x$, return that common value.** In every other case either bit is allowed. The procedure must return a bit on every input. Many witnesses may agree on the same variable.

| Resources for the procedure | What its existence means |
|---|---|
| A single deterministic polynomial-time algorithm | $\mathrm P=\mathrm{NP}$ |
| An unrestricted polynomial-size Boolean circuit family, one circuit per input length | $\mathrm{NP}\subseteq\mathrm{P/poly}$ |

**Reason.** Fix variables successively, appending their chosen values to the formula. When the current restriction is satisfiable, either the next value is forced or both choices preserve satisfiability. Check the final assignment. Unsatisfiable inputs fail this last check. This uses polynomially many calls. In the nonuniform case one can unroll the calls and include circuits for every possible query length up to a polynomial bound. Conversely a SAT solver can test whether $F\land x$ is satisfiable. Its answer is correct on every forced input.

This is the common logical question in [the image paper, forced variable and self-reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/papers/image-hardness/main.tex#L2017-L2078) and [PR 63, §1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md#L40-L48). The paper implements it on **designed hosts**. It does not give a reduction from arbitrary formulas to a random nine-letter host. A negative answer for uniform algorithms alone would not exclude nonuniform circuits.

## 2. Safe deletion in PR 63

[Theorem 1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md#L83-L108) and [§6](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md#L209-L224) ask for a total deterministic polynomial-time choice from the formula and 16 distinct prefixes of the same length. If exactly one prefix extends to any satisfying assignment, choose a nonconstant affine parity of its four-bit index and give the correct value. The algorithm may choose the parity itself.

For the SAT reduction, even the following output suffices. **Name one prefix to discard, avoiding the unique live prefix whenever there is one.** When several are live, deleting just one is safe. Extend the survivors by both bits and trim to 15 again. At most 30 candidates ever need to be held, and the final assignments are checked directly. The promise concerns uniqueness of a prefix, regardless of the number of satisfying assignments below it.

The 65,536-case program checks the safety implication **with the live mask supplied**. Computing a safe choice from the public formula is the missing direction. Full moment rank can expose all indices and leave no dependency for deletion. [The later transfer-width work](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/transfer-width/README.md#L9-L17) also leaves open a fixed positive relative gain on all promised inputs. [The gated parity result](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/transfer-width/gated-parities.md#L5-L17) is conditional on the structure of the inputs in the algorithmic regime.

## 3. A common test for the nine-letter host in PR 61

[Affine decoders, §10, equation (9)](affine-decoders.md) gives a direct test of the initial letters. It avoids introducing an extra public challenge.

Fix the balanced or [eligible promise](indicator-support.md). A host $H$ has $100n^2$ ordered nine-tuples of distinct positions. Each public letter in $Y_H(z)$ is the product of those nine letters of $z\in A_5^n$ in order. Require that the public array determine the promised word uniquely. Let $S$ be a minimum set of initial positions from which a [fixed propagation schedule](choosing-initial-letters.md) can recover every letter, using eight known positions of a row to solve for the ninth. For every fixed integer $h\ge3$, set $r=n^h$. Seek infinitely many sizes with such a host and a list $L$ of distinct promised words satisfying
$$
 1\le |L|\le r,\qquad
 \max_{|C|\le r}\Pr_{z\ \mathrm{uniform\ on}\ L}
      [C(Y_H(z))=z_S]\le 1/3 .
$$
The circuit can know $H,S,L$ in advance. It pays one shared gate budget for the vector. All nonlinear sharing is allowed. The list comes before the circuit. A separate counterexample for each circuit does not establish this test.

**Why this matters.** A circuit that always inverts could answer every list. In the opposite direction, if all lists are easy, sample $r$ words without replacement from any remaining population. If $p$ is the best success fraction on that population, a union bound gives
$$
  1\le \exp(O(r\log r))\,2^r p^{r/3}.
$$
Hence $p$ is at least inverse polynomial on every remaining population of size at least $r$. Hardwire a successful circuit, remove its successes, and repeat. There are at most $60^n$ words. Replay and verification combine polynomially many circuits and the final fewer than $r$ exceptions into an exact nonuniform inverter. This argument reconstructs an inverter from failure of the list criterion. It does not construct a hard list.

**A useful simplification of the host quantifier.** To separate NP from P/poly by this route, one identifiable host with such a hard list at each selected size is enough. The host and list can depend on the exponent. If NP had polynomial circuits, the NP predicate asking for a compatible promised word whose specified coordinate has a specified value would have polynomial circuits in the encoded input length. Hardwire the host, query the 60 possible values for each desired coordinate and use uniqueness. The resulting exact inverter has polynomial size in $n$ since the host encoding has polynomial length. It contradicts the list at a sufficiently large exponent. The hosts need not be found uniformly. This implication does not use the sparse-pivot decoder.

For the stronger claim about **a prescribed pivot on a random host**, one needs the probability quantifier. The proposed [sparse-pivot reduction, §6](sparse-pivots.md) uses $2s$ easy indices to invert on the same host, then averages over the symmetric host law. Hardness on one host alone gives no such probability estimate.

## 4. Where the other formulations stop

| Location | What still has to be proved |
|---|---|
| [One gate, equations (2)–(4)](one-gate.md) | Choose a distribution on positives before the trace so every loss up to budget $r$ has mass strictly below $1/r$. The reverse direction [hardwires detectors](one-gate.md). |
| [One public challenge, equation (1)](one-public-challenge.md) | A single list of at most $nr$ words must keep every size-$r$ circuit's mean absolute challenge correlation at most $1/n$. This is a different bit from a fixed identity pivot. |
| [Shared products, equation (18)](shared-products.md) | The tradeoff loses force when many gates form new XORs of earlier products before multiplying again. |
| [Two closures, §7](two-closures.md) | A small circuit can expand into exponentially many conjunctions. A term count alone does not bound its number of gates. |
| [Joint tests, §§6–7](joint-tests.md) | The transfer for pair tests restricts the number of partners per row. The necessary crossing pattern without that restriction can occur even when no positive is lost. |

The [polynomial-size control](one-public-challenge.md) satisfies the same restricted communication lower bound as the true target. For a fixed challenge, its bit has row degree at most two. To infer a lower bound for general circuits from a representation bound would require two further steps. First, the argument would have to cover arbitrary reuse of nonlinear gates. Second, ruling out almost-perfect prediction alone still allows the weak advantage relevant to the public challenge.

The main branch has its own [random-host questions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/README.md#L100-L110). Its erased output, the designed-host forced variable and the hidden nine-letter pivot have different input promises. A successful inverter on the random nine-letter experiment alone would not decide SAT by any reverse reduction established in the reviewed material.

## 5. Checks and recommendation

The [16-prefix program](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/check_kernel_r_sixteen.py), [two-gate enumeration](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/31302992418d09e5c6f92aff6b8d9849b263175b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/check_all_first_gates.py), [affine checks](checks/check_affine_decoders.py), [public-challenge checks](checks/check_public_challenge.py) and [joint tests](checks/check_joint_tests.py) passed with assertions enabled. The runs covered 65,536 live masks, 77,184 distinct ordered pairs of gate tables, 24,284 generating sets on small hosts, 128 noisy decoding tables and 131,072 table and anchor pairs. These finite checks give no universal circuit lower bound.

The uniform question is whether a forced-variable algorithm as in §1 exists, or equivalently whether the safe choice in §2 can be computed in polynomial time. For the lower-bound route in PR 61, the missing proof is that the same list defeats every circuit in §3, including circuits that know the list and reuse arbitrary nonlinear intermediate values.
