# Kernel R · Preserving the live prefixes when a bounded solver abstains

*Research note for review · 12 December 2026*

[Proposition 3 of Choosing a dependence from public clauses](../public-choice.md#5-what-can-be-hidden-from-the-extractor) already gives a linear encoding that hides an arbitrary 3-CNF from the earlier affine scan, single-pin probe and bounded elimination. [Degree-eight projection](../recovering-the-two-counters.md) later recovered the live index on that example. The [sixteen-prefix reduction](../README.md) already explains why one safe deletion per batch would suffice for polynomial-time SAT.

**What changes here?** We test a particular combination of projection, propagation, a union of alternative suffix sets, counting, modular equations, two-variable trials and witness repair. We give an explicit linear-size encoding into the abstentions of [this specific implementation](safe_delete.py) that preserves the entire live set. The claim concerns this combination of rules. The earlier affine scan and its preprocessing are outside the claim.

The same 16 source clauses give a direct comparison. Take all $(k \lor \pm x_5 \lor \pm x_6)$ with the first literal $k$ ranging over $x_1,\ldots,x_4$ and both signs chosen independently. The four sign patterns for each $k$ force that literal. Only index 15 is live.

| Encoding of this source | Clauses | Degree-eight projection | Default decision |
|---|---:|---|---|
| Earlier `wrap` | 5,272 | Only 15 survives | Delete 0 |
| [Copy construction](families.py) below | 2,012 | All 16 survive | Abstain |

The ten padding variables in the second row are pure. Setting those variables to true removes the padding. Projection then eliminates 158 variables and recovers exactly index 15 on this same input. This limitation matters when interpreting the result. It supplies no lower bound for arbitrary circuits or algorithms.

## 1. The contract

For distinct equal-length prefixes P = (p₀,…,p₁₅), let Sᵢ be the set of suffixes z satisfying F(pᵢ,z). The live set is L = {i ∣ Sᵢ is nonempty}. A deletion d is safe if L ≠ {d}. It may remove a viable prefix when another survives. An assignment outside the batch alone proves nothing about the choice.

The bounded program receives just F and P. It returns an index or abstains. The optional complete mode uses a possibly exponential search under p₀. A model there permits deleting index 1. Exhaustion permits deleting index 0. This distinction matters whenever the result is used recursively.

### One way to delete without refuting a prefix

It suffices to prove

$$S_i \subseteq \bigcup_{j\ne i} S_j.$$

A suffix private to i would satisfy the source residual CNF and falsify at least one residual clause for every alternative. The procedure branches on a falsified clause per alternative, skipping clauses shared with the source. It forces the literals of that clause false and applies unit propagation to the source. It accepts a cover only after all branches close. A cap, or an unrefuted branch after 15 choices, gives no certificate. The depth is fixed but the unrestricted number of choices can grow as the fifteenth power of the clause count.

On the 17-clause example, prefix 0 allows both values of variable 5. Prefix 1 covers one value and prefix 2 covers the other. No one alternative covers both. This rule can delete a viable prefix even when every prefix is viable.

## 2. A reduction into the abstentions

**Theorem.** For any list G of triples of signed literals, with repetitions allowed, `families.shield(G)` is a proper three-literal CNF H, with three distinct variables in each clause. The mask on variables 1 through 4 is identical for G and H. On H with all sixteen four-bit prefixes, `decide` with its shipped defaults returns `unknown`.

### Construction and preservation

Use fresh variables throughout. A copy of x consists of a fresh output y and two fresh bits a,b with

$$x=a\oplus b,\qquad y=a\oplus b.$$

Each equation uses the four ordinary clauses excluding its four invalid triples. A copy therefore enforces y = x, and either common value extends to the two auxiliary bits.

1. Copy each of the four marks to its own hub. Give each other source variable one free hub.
2. Copy the corresponding hub separately for **every** literal occurrence of G. Write each original clause using its three private outputs with the original signs.
3. Add five independent pairs of new variables (d,e). For every non-mark variable v created before this step and every pair, add both (v ∨ d ∨ e) and (¬v ∨ d ∨ e).

The last step is equivalent to requiring each pair to have a true member, independently of v. Setting all ten padding bits true works. Reading the hubs recovers a model of G from any model of H, and every model of G extends to H with the same four marks. If G has m triples and u distinct non-mark variables, H has 26 + 9m + u variables and 152 + 115m + 10u clauses.

### Why the shipped rules stop

The following argument applies to the default `decide` in [safe_delete.py](safe_delete.py). It does not cover the separate graph routine or arbitrary preprocessing. The two-variable test collects implications from pairs once. It does not feed the resulting units back into further pair tests.

- **Initial propagation and one-variable trials.** Pinning the four marks leaves four disjoint binary parity constraints on the first copy pairs. All remaining clauses have length three. A single additional assignment can fix one such pair and its hub, but cannot propagate past a second copy. No contradiction occurs.
- **Cover test.** Changing a mark changes only the binary clauses on its first pair. For any proposed source prefix, fix its four first pairs consistently with it. For each alternative, a differing mark supplies a binary clause falsified by this same choice. These pins force the four hubs, leaving the occurrence copies unassigned and no unit conflict. At least one path remains open, regardless of the order of alternatives. Reaching the cap also yields no proof.
- **Width-eight projection.** Every non-mark, non-padding variable has ten padding neighbors. Every padding variable has at least twelve non-mark neighbors. No eligible variable can be eliminated, and there is no clause on marks alone.
- **Packing and coloring.** Binary conflicts occur only on the first pairs. Each remaining ternary demand has a literal outside those pairs. This precludes the initial packing. In the layer test each selected disjoint demand contributes a separate isolated option, so there are at least as many layers as demands.
- **Public parity repair.** The repeated variable pairs in the copy tables violate the linear-triple test. The repair routine abstains.
- **Equal-scope modular equations.** The complete parity tables impose their intended XOR equations over the field of two elements. An odd binary pair also has weight one over the other tested primes. These equations are jointly consistent for every prefix. Each original clause has a fresh scope and excludes just one tuple. Each padding scope excludes two. Neither reaches the half-table threshold.
- **Two-variable trials.** After fixing the marks, the only conflicting assignments on two distinct variables under unit propagation are both members of a padding pair false, a first pair set to the wrong parity, or a wrong first hub together with either value of a member of its first pair. To see exhaustiveness, two pins in a later copy can complete that copy and thus set its hub and one occurrence. They cannot start another copy at that hub. Two pins in a source clause can set its third occurrence, but each occurrence touches its own fresh pair, which stays unset. One pin on a first pair can activate its hub. A second pin in a later copy can then set at most one occurrence. A single false padding bit can only force its partner true when an ordinary variable is set. Consequently the second round can infer correct first hubs, but these together do not propagate to any source clause. Restricting the list of tested variables can only remove inferences.

The fallback is disabled by default. This completes the proof for this implementation.

### Why this also covers arbitrary prefix batches

Given F and an arbitrary list of 16 equal-length prefixes, introduce four selector bits. For each index i and every clause in the residual F(pᵢ,z), add that clause guarded by the disjunction “selector differs from i”. This activates exactly the chosen residual. An empty residual clause still gets its guard. Convert long clauses to chains of triples with private existential variables, padding short clauses by repeating literals. This preserves satisfiability separately at every selector value. Applying the construction above gives an abstention with exactly the original live indices. Sixteen is fixed, so the transformation takes linear size in the usual literal-count model.

The standard self-reduction would apply immediately to a procedure handling *every* abstention of a sound polynomial-time algorithm. The point of the encoding is that the following statement holds already for the explicit image of `into_abstention`, even if the procedure fails on other abstentions.

**Corollary.** A deterministic polynomial-time safe choice on this subclass alone would decide SAT in polynomial time. Starting with the empty prefix, append both bits to every survivor. Whenever there are at least sixteen, encode any sixteen of them as above and delete the returned index. At most fifteen survivors remain per level. If any solution was present, one survives. Test the final full assignments. Conversely, if P = NP, a polynomial-time SAT test on the first residual suffices for a safe choice. This proves an equivalence, with no assumption that a given batch has a unique live prefix.

## 3. What the tests show

Indices start at zero. In the standard batch the first variable is the least significant bit.

| Input | Checked outcome |
|---|---|
| 155 clauses, 31 variables | The existing projection keeps all 16. A split on variable 16 deletes 0. The independent cover route uses alternatives 1, 2 and 4 in 18 visits. |
| Same formula, full self-reduction | Propagation, checked witnesses and the cover rule alone return the all-ones assignment after 406 deletions, with no exact fallback. |
| 396 columns, 498 rows | Its 1,380-clause encoding rejects 0 by splitting on variable 5. The graph routine also rejects 0. |
| 12,096 clauses | [One-block repair](../transfer-width/global_checks.py) supplies a model under 0, checked against every clause. Delete 1. This does not certify uniqueness. |
| 9,569 columns | The original depth-zero count abstains. The augmented graph count proves that the tested branch needs eight layers and has seven. Delete 0. [Rewriting](../branch-transfers.md) already handles this example. |
| 80 variables, 344 clauses | An independent bitset search finds exactly one viable prefix, 7. Without two-variable trials the bounded procedure abstains. With them it deletes 1. |
| Four forced bits, 612 clauses after encoding | All sixteen placements of the sole live prefix produce abstention. Setting the ten pure variables true and rerunning projection recovers the correct singleton in every case. |
| Modular grid | A weight equation modulo 3 works on the 2,188-clause version. Replacing each cell by the AND of two bits in a smaller grid gives 5,804 clauses and abstention for all 16 target positions. |

The grid check has a direct ground truth. Every column sum and every row sum except the first is zero modulo three. The first row sum is one for a wrong marked bit and zero otherwise. Counting the same cells by rows and columns forces the right bit. All-zero cells then work. Each mark has its own grid.

The optional `color_bound` argument of [the graph solver](../affine_join.py) takes [a chromatic lower bound](color_floor.py). The default graph solver is unchanged. The graph count first derives an incompatibility graph on demands. A choice of one layer per demand gives a proper coloring. Different connected components of the complement require disjoint palettes. Within a part choose a vertex a, and let T consist of its non-neighbors other than a. If every t in T has a proxy in the neighborhood of a adjacent to all of t's neighbors in T, then the part needs at least one more color than T. Indeed, the vertices of T colored like a are independent. Simultaneously recolor each with its proxy's color. This removes the color of a from T. In the large example each of two parts contributes one plus three colors from an odd cycle.

## 4. Interpretation and reproducibility

The ten pure variables expose an easy way to undo the padding on the small examples. The theorem concerns the frozen program. Any stronger version needs a fresh analysis. Even perfect removal of the whole encoding can return an arbitrary instance of SAT. A rule using only the fact that the program abstained cannot choose a fixed safe index, since all singleton masks occur. A rule reading the full formula may still succeed.

The three larger regressions reuse the existing [396-column construction](../affine-composition.md), [prism generator](../transfer-width/prism.py) and [9,569-column instance](../transfer-blocks-9569.json). The graph bound is a second proof on that instance. The solver receives only the rows and the marks. The prism check uses the generated clauses alone and independently checks the returned model.

Run from this directory with Python 3.10+ and the standard library.

```sh
python3 -B verify.py --all
python3 -B safe_delete.py ../projective31.cnf
python3 -B safe_delete.py random80.cnf
```

The function `families.into_abstention(F, P)` implements the entire transformation. The tests compare the selector masks against exhaustive enumeration on 64 batches with 46 distinct masks, check the resulting encoding sizes, and run one of these through the full bounded program. The full suite also checks the coloring lower bound against all 33,868 labeled simple graphs on zero through six vertices, enumerates models for 384 small batches including five-bit prefixes, and checks 64 complete reductions. See the [recorded results](results.jsonl). The finite checks complement the arguments above. For custom batches, pass `--prefixes` with a JSON file of 16 distinct equal-length bit arrays. The switch `--complete` enables exponential fallback.
