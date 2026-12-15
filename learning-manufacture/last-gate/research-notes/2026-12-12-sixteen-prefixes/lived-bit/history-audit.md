# Kernel R · What a lived history can establish about P versus NP

*13 December 2026 · Mathematical audit and reproduction notes · Discrete M2*

**Finding.** A lived history can contain information absent from every public state. The [last-writer reduction](README.md) also gives an exact formulation of the forced choice needed to decide SAT. The two results have different inputs. Neither supplies a polynomial-time SAT algorithm or a lower bound against all polynomial-time algorithms. [P versus NP remains open](https://www.claymath.org/millennium/p-vs-np/).

The [companion note](blocked-pairs/memory.md) gives proposed proofs and checks for a quantitative version of the observation question. A reader who must answer a single question about a known omission can need arbitrarily many bits **during** the run, even though its final answer is one bit and a linear-size circuit suffices given the complete input. The note also treats a question chosen **after** the run.

## 1. Which past is the question about?

Write $h$ for the history that actually ran, $J(h)$ for the public journal, $C$ for the catalogue and $W$ for the final occupied ports. In the discrete rule used here, each nonempty lesson is attempted once. It writes its entire support if that support is disjoint from the current state. Otherwise nothing changes.

| Question | Data and objective | Criterion |
| --- | --- | --- |
| Actual event | Recover $b(h)$ given $J(h)$ | $b$ must be constant on every set of histories sharing a record. This condition suffices with unlimited computation. |
| Compatible history | Produce any order of $C$ reaching $W$ | One witness suffices, even if a different history ran. |
| Fixed replay | Given $h$, drop a named lesson and preserve every other order | Direct simulation from empty, linear in the number of incidences for indexed ports. |
| Repair | Drop a named lesson and allow a new suffix after a prescribed opening | A completing permutation is a certificate. On the marked family, testing one specified opening is NP-complete. |

### Two histories, every reference state identical

In the [nine-port example](blocked-pairs/README.md#2-a-nine-port-example), `036` names the lesson on ports 0, 3 and 6. The journal includes every change and every stall. It omits the identities of the stalled attempts in their actual order.

| Run | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | 012 | 036 | 048 | 147 | 258 | 156 | 345 | 678 |
| B | 012 | 048 | 036 | 147 | 258 | 156 | 345 | 678 |
| Both journals | 012 | – | – | – | – | – | 345 | 678 |

Omit `012`. In A the writers are `036,147,258` and fill all nine ports. In B the writers are `048,156` and leave 2, 3 and 7 empty. A reader of the journal alone succeeds with probability at most one half on a fair choice between A and B, even with unlimited computation. Saving the first ID of the swapped pair resolves this particular ambiguity.

The sampling law matters. Among all $8!=40{,}320$ orders, exactly 120 have that journal. Of these, 72 give full replays and 48 leave the same three holes. The best prediction under the uniform law on those 120 succeeds 60% of the time. The [existing checker](blocked-pairs/check.py) enumerates both experiments.

At incidence at most two, adjacent stalled lessons in a full reference run must be disjoint. A shared port would need a third lesson to fill it. Disjoint lessons commute from every state, including after an omission elsewhere. At incidence three, the example and the [circuit construction](blocked-pairs/README.md#4-every-circuit-appears-at-incidence-three) show what changes.

### An arbitrary target

For nonempty lessons, $W$ is attainable exactly when some disjoint subcollection has union $W$ **and every lesson in the catalogue intersects $W$**. The writers supply the cover and every stalled lesson intersected an earlier writer. Conversely, play the cover first. Every remaining lesson then stalls. With catalogue $\{\{1\},\{2\}\}$ and target $\{1\}$, the cover exists but the second lesson will write. The intersection condition is automatic for a full target or one reached by a supplied honest history.

For a full target at incidence at most two, give each remaining lesson a bit saying whether it writes. At each port the incident bits sum to one over the integers. An empty constraint is impossible, a singleton is forced, and a pair requires opposite values. Component propagation decides these constraints, including any prescribed writer bits. This is a separate use of the incidence bound from commutation of adjacent stalls.

[Predictability](../../../../lean/General.lean) means all admissible orders have the same end. Two disjoint lessons show that the actual chronology can still be ambiguous. The [universality result](../../../../lean/Universal.lean) allows a guarded wiring of copies prepared at a reachable state. Its combinatorial embedding definition has no time bound on the translation maps. The source separates those resource claims from the formal statement.

## 2. From the last writer to a forced variable

The two supplied successful histories swap their first two lessons. After four attempts their states and remaining lists coincide. The very last lesson $D$ writes a single port. Remove $D$, reset, keep the first two attempts in one of the two orders, and allow the remaining suffix to change. Fixing all four attempts instead would start both suffix searches in the same situation.

For a 3-CNF $F$ with marked variable $a_i$, the [construction](README.md#3-a-curriculum-for-any-marked-formula) gives

$$
\text{opening }b\text{ has a full repair}
\quad\Longleftrightarrow\quad
\exists a\quad F(a)=1\ \land\ a_i=b.
$$

1. Without $D$, the exposed port forces $L_0$. This excludes $M_0$ and forces $L_1$, continuing along the chain. Every clause port formerly filled by an $M$ needs a witness.
2. Each variable cycle chooses exactly one of its two assignment lessons at every occurrence. The cyclic links force those choices to agree. The free literal ports are precisely the available true literals. The two auxiliary lessons at a three-literal clause allow any one true occurrence to witness it.
3. The first opening lesson blocks the readout for the opposite value. The remaining readout forces the marked variable to equal $b$. Conversely a satisfying assignment with that value supplies a disjoint cover. Play the first two attempts in the prescribed order, the rest of the cover, then all stalled attempts.

Both original successful histories can be generated even for an unsatisfiable formula. The construction has width and incidence at most three. For a fixed opening, a fresh marked variable pinned to that value carries an arbitrary SAT instance through the equivalence.

**The quantifier that matters.** A deterministic chooser must return a bit in polynomial time on every input. It must choose correctly only when exactly one opening works. At a satisfiable prefix, either the next value is forced or both values preserve a witness. Pin the chosen value, mark the next variable, and repeat. Evaluate the final assignment, which rejects every unsatisfiable input. Conversely a SAT solver can test whether the zero branch works. This proves equivalence to P = NP. The induction in [SelfReduction.lean](../../../../lean/SelfReduction.lean) takes correctness on forced decisions as a hypothesis.

The [sixteen-prefix variant](../README.md) would also suffice. Given any sixteen equal-length candidates, safely discard one while preserving at least one extendible candidate whenever one exists. Extend the at most fifteen survivors by both bits, then repeat the reduction to at most fifteen. There are at most thirty candidates before pruning. Testing the deletion logic on all 65,536 feasibility masks supplies the answers in advance. The [abstention tests](../abstentions/README.md) include sixteen re-encodings with different forced indices. The bounded solver abstains on each. Pure-variable projection exposes the index in those examples.

## 3. What an intervention can learn

The twin instances have 22 lessons and 19 ports. They require opposite openings. Their only support difference is one hidden literal incidence. The observed journals agree across all 508 paired comparisons with zero, one or two omissions. Three targeted omissions expose that incidence. If the literal masks are public, the difference is already in the input.

With resets to empty, stable IDs and unrestricted omissions, one can recover all supports of width and incidence at most three in at most seven passes. Delete all writers from the previous pass and replay the remainder. A lesson that keeps stalling must meet a new writer each pass and has at most six neighbours. Knowing the supports lets us check any proposed replay. It leaves the choice of a successful replay to be computed.

In the [failed-run experiment](failed-runs/README.md), subtracting the unavoidable reporter cost from the number of holes yields a quadratic Boolean function $Q$. Its values at zero, unit vectors and pairwise sums determine its coefficients in $1+n+n(n-1)/2$ trials. One must still find a Boolean zero. Three minimum cuts give the free doubled relaxation bound $L$ and the two pinned bounds $L_0,L_1$. The submodular pasting argument preserves a zero on a side attaining $L$ whenever a zero exists. A positive bound rules a side out.

| Control | Reproduced outcome | Limit of the inference |
| --- | --- | --- |
| 19 variables | All 191 calibration words fail on each of two examples. The three cuts identify the bit in both. | Failed trials can constrain the answer. |
| Six clauses | Only `000` and `011` work. The bounds are $(-6,-1,-2)$. | The smaller pinned bound would choose 1. The forced value is 0. The safe rule abstains. |
| $k$ arms | The wrong branch has $2^{k-1}-1$ nodes, including 63 at $k=7$. | This concerns the specified search order. A visible unit solves this family immediately. |

## 4. What the formal results establish

The [Lean 4.35.0 build log](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49039348858/job/150841770575) for [d3573af5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/d3573af57224a9e1c34fef7560fb06b563c950b5) reports 19,388 declarations checked with only `propext`, `Classical.choice` and `Quot.sound`. A source comparison found 191 of 193 local Lean files in [the audited module list](../../../../lean/Audit.lean), plus 13 ResXor modules. The other local files are the auditor itself and `GoldAudit.lean`, which prints statements. The 39 files in [lean-native](../../../../lean-native/README.md) belong to a separate package. This review used the existing CI log and source statements. The new memory proofs have no Lean formalization.

| Statement | Remaining hypothesis or restriction |
| --- | --- |
| [`greedy_iff`](../../../../lean/SelfReduction.lean) | The oracle must be exact on forced choices. |
| [`p_ne_np`](../../../../lean/Spine.lean) | The arguments are `PsubPpoly`, `ECinNP` and `MissingLowerBound`. The first two are standard facts taken as premises here. The last is the open lower bound. |
| [`np_not_in_ppoly_image`](../../../../lean/ImageBridge.lean) | Requires `ECinNP` and `ImageMissingLowerBound`. For every exponent $e$, some host in a single family must defeat all circuits of size at most $(n+m+2)^e$ correct on the valid encodings. |
| [`fisch_poly_exponential`](../../../../lean/FischPoly.lean) | At the constructed sizes, at least $8^t/2$ gates are required with at most $\lceil\log_2(n+1)\rceil-2$ negations. The analogous superpolynomial target with one more negation would have the consequence discussed by [Kardeş](https://eccc.weizmann.ac.il/report/2026/354/). |
| [Statement](../../../../lean/Statement.lean) and [PangBridge](../../../../lean/PangBridge.lean) | Refutation bounds are for specified proof systems. A general time lower bound would need an additional argument. |

### The group image and the missing lower bound

On an $A_5$ host every ordered triple reports the product of its vertex labels. The image problem asks whether **some** labelling gives the reports. For any nonempty triple host, all-identity labels, a constant three-cycle and its inverse give the same identity products. This collision is consistent with uniqueness for a typical random seed.

For the balanced erased bit in the [image paper](../../../../../papers/image-hardness/README.md), an exact recognizer can try the 30 group values carrying bit one. A false positive requires another labelling whose reports differ in at most the erased coordinate. With a unique completing value, the bit follows exactly. The planted-distribution route would suffice if ambiguity were at most $\exp(-cn)$ for fixed $c>0$ and every polynomial predictor budget incurred error at least $\exp(-\sqrt n)$ at infinitely many sizes on the same family. The unrestricted predictor bound remains open.

The designed hosts encode clauses. The random-host arguments have different quantifiers. Restricted bounds against $\mathrm{AC}^0[p]$ or hardness for $\mathrm{NC}^1$ do not exclude general polynomial-size circuits. Abelian controls allow linear algebra, and the structured variants $H'$ and $H''$ in the [host notes](../../../HOST-MAP.md) keep local properties while admitting efficient decoders. See the [earlier audit](../../2026-12-12-witness-search/frontier-audit.md) for the corresponding witness-search quantifiers.

## 5. What would close the argument?

If an instance determines a history by a uniform deterministic polynomial-time procedure, a solver can simulate it. A polynomial-length record fixed once per input length could serve as advice. A history supplied separately for each instance can already contain the answer in one bit. Any reduction relying on a **successful** repair must account for how it obtained that repair.

The constructive target is a total uniform polynomial-time rule for the forced choice in Section 2. The separation target requires a language in NP with no polynomial-time deterministic decider. Excluding all polynomial-size circuit families would prove the stronger statement $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. Any proposed transfer from the cost of observing a history to this last target must explain why it does not also rule out the elementary multiplexer in the [one-pass example](blocked-pairs/memory.md#2-a-single-known-omission).

## 6. Reproduction and limits

The baseline audit compared Git blob IDs for 808 selected files across three pinned revisions, including the 232 Lean files and 232 Markdown documents on the baseline. All 53 top-level Python commands exited successfully with assertions enabled. One witness-search driver itself ran 67 programs and 23 file or transcript comparisons. A successful exit includes intentional counterexamples and skips.

| Area | Finite checks | Qualification |
| --- | --- | --- |
| Last writer | 9,912 marked formulas and 19,824 protected first-writer cases | The journals do not select an opening. |
| Two reads and third bit | 109,061 transitions in the full suite and 128,252 other comparisons to the reference | A passive read can record an event on a supplied successful path. |
| Circuits | 71,232 lexicographic comparisons and 77,184 distinct product pairs in the prefix experiment | General recovery still needs a way to find the required trace. |
| Learning laws | 10,493 hinge-loss orders, 20,000 port trials and 1,259 graphs in the Hamiltonian reduction | The minibatch checks skipped 24 large state spaces. One cap-one control reports 62 failures as expected. |
| [PR 64 at 1375cd77](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1375cd77d5203c9165a099c358c756b5a2c0118f/learning-manufacture/key-between-two-lessons) | 2,044 ring orientations and 4,088 M2 comparisons | Full IDs disclose the order. The source of private randomness is an assumption. |
| [PR 65 at 92955666](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks) | For each of two 12-vertex hosts, propagation after trying 216,000 triples of labels gives a unique $A_5$ solution. | These instances do not establish asymptotic hardness. |

The two comparison branches above are separate snapshots. The audit did not rerun Singular, validate an analog device, rederive every random-host estimate or repeat every corpus experiment. The [one-pass and saved-record checks](blocked-pairs/memory-results.txt) are separate from the 53 baseline commands. The [two-flow](two-flows/README.md), [two-history](two-histories/README.md) and [hidden-contact](hidden-contacts/README.md) checks on this branch also ran separately.

<details>
<summary>Reproduce the 53 baseline commands</summary>

Use clean copies of the pinned revisions in sibling folders `main` (d3573af5), `pr64` (1375cd77) and `pr65` (92955666), plus [closure.py from kernel-R](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/closure.py) next to those folders. Some checks regenerate example files. Run the following in a fresh Bash process from the parent directory. The audit used Python 3.12.16 and NumPy 2.3.5. This list runs each command serially.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
base="$PWD/main/learning-manufacture"
gate="$base/last-gate"
prefixes="$gate/research-notes/2026-12-12-sixteen-prefixes"
lived="$prefixes/lived-bit"
key="$PWD/pr64/learning-manufacture/key-between-two-lessons"
group="$PWD/pr65/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks"
ref="$PWD/closure.py"
run_audit_check() (
    cd "$1"
    shift
    python3 -B "$@"
)
run_audit_check "$gate/research-notes/2026-12-12-witness-search" checks/run.py
run_audit_check "$prefixes/abstentions" verify.py --all
run_audit_check "$lived/honest-rewrite" verify.py --reference "$ref"
run_audit_check "$lived/third-bit" check.py --reference "$ref"
run_audit_check "$lived/adjacent-exchange" run.py
run_audit_check "$lived/failed-runs" probe.py
run_audit_check "$lived" check.py
run_audit_check "$lived" repair.py
run_audit_check "$lived" signs.py
run_audit_check "$lived/blocked-pairs" check.py
run_audit_check "$lived/blocked-pairs" pivot.py
run_audit_check "$key" check.py
run_audit_check "$key" compare_m2.py "$lived/blocked-pairs/replay.py"
run_audit_check "$key/first-difference" check.py "$ref"
run_audit_check "$key/without-issuer" check.py
run_audit_check "$key/without-issuer" source_check.py
run_audit_check "$group" keylib.py
run_audit_check "$group/six-readers" pr65_control.py ../keylib.py
run_audit_check "$group/six-readers" check.py
run_audit_check "$group/six-readers" compare.py "$key/interval.py" ../keylib.py
run_audit_check "$prefixes" check_kernel_r_sixteen.py
run_audit_check "$prefixes" check_all_first_gates.py
run_audit_check "$prefixes/latin-search" verify.py
run_audit_check "$prefixes/transfer-width" verify.py
run_audit_check "$prefixes" check_shared_pools.py
run_audit_check "$prefixes/branch-masks" verify.py
run_audit_check "$prefixes" check_choice63.py --stress
run_audit_check "$prefixes" kernel_r_order_free.py --large
run_audit_check "$prefixes" affine_join.py
run_audit_check "$prefixes" check_transfer.py --repo
run_audit_check "$prefixes" kernel_r_degree_three.py
run_audit_check "$prefixes" zero_three.py
run_audit_check "$prefixes" kernel_r_public_choice.py --extended
run_audit_check "$gate" lastgate_check.py
run_audit_check "$gate" lex_check.py
run_audit_check "$gate" invariant_check.py
run_audit_check "$gate" gadget_check.py
run_audit_check "$gate" gadget_disjoint_check.py
run_audit_check "$gate" twooutput_check.py
run_audit_check "$gate" separator_lift_check.py
run_audit_check "$base/dichotomy/order-collapse" check_deniability.py
run_audit_check "$base/dichotomy/order-collapse" check_hamilton.py
run_audit_check "$base/dichotomy/order-collapse" check_hinge.py
run_audit_check "$base/dichotomy/order-collapse" check_lean_statement.py
run_audit_check "$base/dichotomy/order-collapse" check_minibatch.py
run_audit_check "$base/dichotomy/order-collapse" check_owner.py
run_audit_check "$base/dichotomy/order-collapse" check_pegasos.py
run_audit_check "$base/dichotomy/order-collapse" check_perceptron.py
run_audit_check "$base/dichotomy/order-collapse" check_sis.py
run_audit_check "$base/dichotomy/learning-laws" check_bands.py
run_audit_check "$base/dichotomy/learning-laws" check_core.py
run_audit_check "$base/dichotomy/learning-laws" check_reductions.py
run_audit_check "$base/dichotomy/learning-laws" check_lean_gadget.py
```

</details>
