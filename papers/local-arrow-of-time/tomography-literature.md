# Priority and dependency review for What can local process tomography miss?

17 December 2026 · [Manuscript](tomography.pdf) · [Experiment](tomography-guide.md) · [Finite checks](check_tomography.py)

## Working assessment

The search located direct precedents for quantum masking, correlated Pauli error correction, Choi-based time reversal, capacity certification, the binary entropy curve and local channel reconstruction. I did not locate the simultaneous graph-normalized capacity formulas or the sharp local-to-global reversal bound in the models below. The search was targeted and incomplete. The mathematical claims are proposals for independent review. This note does not establish priority, outside adoption or peer validation.

Three distinctions matter when comparing results.

| Question | Data and hypotheses | Proposed result |
| --- | --- | --- |
| What communication can evade small process tests? | A graph family fixed in advance, bounded-depth controls around a memoryless noise layer, no bypass, local reference–output independence | The same factor $\theta$ for classical, assisted classical and quantum transmission. Output controls allowed for general noise. |
| How much reversal divergence can evade local symmetry? | Normalized Choi panels, fixed local circuit followed by independent qubit depolarization, fixed basis and site labels | An upper estimate from measured panels and a sharp coefficient for the unmeasured part. The upper bound allows nonunital circuits. |
| What can arbitrary measured data tell us? | Identical panels on a graph, with no promise of independence or symmetry | A capacity interval for assisted communication, for ordinary classical communication with final depolarization, and for classical binary devices. No corresponding arbitrary-panel additivity statement for $Q$ is asserted. |

All sharp rates take increasing graph size along the most favorable subsequences, keeping the circuit bounds fixed before taking the closure over those bounds. A prescribed small circuit depth need not reach the limiting fraction. The locally independent output test is stronger than reversal symmetry. The maximally mixed Choi reference is a calibrated input, not a measured equilibrium assumption.

## Sources of the formulas

**Geometry.** The [capacity manuscript](capacity.pdf) supplies the expansion fraction, graph peeling, local binary matrix and the classical copy/rotation method. The [bridge manuscript](bridge.pdf) supplies the fixed-delay preparation curve, its classical coding argument and the fixed-scale treatment of imperfect local observations. [Earlier comparisons](priority.md) discuss hyperfiniteness, embedded expanders and local generation of high independence. These are dependencies within the same research program. The new manuscript repeats the geometric argument in the needed form.

**Quantum communication.** The capacities on the right of Theorem 1 are the ordinary memoryless capacities from classical coding for quantum states ([Holevo](https://arxiv.org/abs/quant-ph/9611023)), [Bennett, Shor, Smolin and Thapliyal](https://arxiv.org/abs/quant-ph/0106052) and [Devetak](https://arxiv.org/abs/quant-ph/0304127). [King](https://arxiv.org/abs/quant-ph/0204172) gives the crucial Holevo additivity result for a depolarizing channel with an arbitrary partner. No evaluation of the general depolarizing quantum capacity is needed. The converse reduces communication across an arbitrary graph to a subset of wires plus a boundary, using [Winter's conditional entropy continuity bound](https://arxiv.org/abs/1507.07775). In particular one needs a continuity estimate proportional to the small output dimension even in the presence of a large entangled reference.

**Masking and quantum error correction.** [Shi, Li, Chen and Zhang](https://arxiv.org/abs/2009.12497) relate pure-state masking to uniform reductions and error correction. [Li and coauthors](https://arxiv.org/abs/1104.4750) treat transmission through fully correlated Pauli errors. The use of a common Pauli on a triangle has that precedent. We add rotation, independent final noise and a direct comparison of identical one-site observations with the globally reversed Choi experiment. The purpose of the triangle is to provide a small reproducible test. It is not evidence of the asymptotic graph theorem.

For arbitrary noise, the construction assigns two successive row bases to auxiliary output sites. A decoder uses them to recover the mask on every remaining payload site. This costs a vanishing fraction in the outer limit. These outputs are physical resources inside the graph and are created **after** the noisy layer. When all controls have to precede depolarization, covariance instead moves the uncertainty to the output in the proof. [Dupuis, Berta, Wullschleger and Renner](https://arxiv.org/abs/1012.6044) and [Uhlmann](https://doi.org/10.1016/0034-4877%2876%2990060-4) are precedents for the decoupling method. Lemma 6 spells out the finite subcode argument to keep the lower bound within one spatial use.

**Quantum reversal.** [Crooks](https://arxiv.org/abs/0706.3749) develops reversal of a quantum operation. [Fagnola and Rebolledo](https://arxiv.org/abs/1212.1366) compare forward and backward states in continuous time. [Bolaños-Servín and Quezada](https://arxiv.org/abs/1309.7091) explicitly use the relative entropy of forward and reversed Choi–Jamiołkowski states for quantum Markov semigroups. Choi comparison itself therefore has a direct antecedent. The paper fixes a discrete, tracial adjoint convention. With that convention, and for the depolarizing final layer, a normalized Pauli orbit resolves the identity even for a rectangular cone channel. [Operator Jensen](https://arxiv.org/abs/math/0204049) then reduces the reverse cross entropy to one observable effect per vertex. This step and its matching rotated Bell construction are the proposed additions. Heat, work, a bath entropy rate and a finite-temperature detailed-balance criterion are separate questions.

**Thermal example.** [Khatri, Sharma and Wilde](https://arxiv.org/abs/1903.07747) treat the generalized amplitude-damping channel as a qubit model of thermal noise. A single excitation-preserving interaction with a fresh Gibbs qubit realizes the chosen layer. The result does not assume the external controls are energy conserving. The calculation does not establish the coefficient of reversal divergence for a fully autonomous thermal dynamics.

**Preparation curve.** Theorem 3 uses the tensor-power qubit entropy statement of [Beigi and Mehrabi](https://arxiv.org/abs/2610.28902), reported as Theorem 2 and Corollary 28, equation (144). The search retrieved an abstract and indexed summaries of the theorem statements. Direct retrieval of the complete paper was unavailable in this review. Equation (14) in the manuscript states the precise input needed. The fixed-delay theorem is explicitly conditional on that inequality. Its use is only on states conditioned on classical messages. A general inequality with quantum side information is unnecessary. Theorems 1 and 2, the measurement bounds and the passive classical corollary are independent of this preprint.

**Local tests and certification.** [Liu and Wild](https://arxiv.org/abs/2603.07037) reconstruct channels under correlation structure. [Macchiavello and Sacchi](https://arxiv.org/abs/1712.06867) certify communication using probe measurements. [Huang, Kueng and Preskill](https://arxiv.org/abs/2002.08953) study simultaneous estimation of many observables. The proposed tool instead combines a known cone bound with independently repeated probes. In the one-setting experiment the witness can be nonzero even when every one-site channel is a reset. It gives a lower bound on the Choi comparison only. Full local tomography uses more settings and permits the two-sided partition estimate.

## Checks worth repeating independently

1. Verify the input-cone tensor factorization with entangled codewords. Tracing a boundary removes outputs but does not permit replacing the remaining input by a product state.
2. Check both row spans and the joint Pauli distribution conditional on observed auxiliary bits. Perfect concealment must include a reference, and the arbitrary-noise construction needs its output controls.
3. In the reversal calculation compare the **same log operator** in the two states before cutting the boundary. Removing the boundary separately in two logarithms would need another argument.
4. In Lemma 6 include every environment of the original encoder, then the extra environment of the mask. Verify the dimension loss on one restricted subspace.
5. The repeated-step result uses unitality. The passive classical corollary removes it for a single transition by conditioning an observed table using the noise floor.
6. Re-run the masked cycle and copy controls with disjoint comparison cones. A positive one-setting bound concerns reversal, and a positive coherent-information value concerns transmission. One does not establish the other.

## Search record and outside use

The search included public papers and preprints, literature-index passages, journal pages and the companion reviews. Representative queries follow. Full proofs of the cited papers were not audited. Exact-title searches for the related Kernel R manuscripts did not yield an independently documented application in the retrieved results. Unindexed work, different titles, unpublished implementations and private correspondence are outside this conclusion. A local verification script, a repository push or an expression of interest is not counted as independent uptake.

- `"local" "quantum capacity" hidden information k uniform private channels low rank masks partial quantum encryption quantum media localized channel expander codes channel capacity constrained locality hyperfinite graphs`
- `local exact masking quantum channel "k-uniform" quantum secret sharing data hiding quantum one time pad Pauli limited independence sets quantum error correction k masking channels`
- `"entropy production" time reversal quantum Markov channels Choi state relative entropy adjoint stationary detailed balance irreversibility two point state Fagnola Rebolledo quantum channels`
- `"Choi" "time reversal" entropy production quantum channels quantum channels arrow of time channel relative entropy irreversibility forward backward Choi swap transpose input output local detailed balance choi relative entropy`
- `"Choi" "local" "capacity" quantum channels marginals maximum unobservable communication noisy channel capacity local tomography depolarizing expanders qubit locally indistinguishable gates constant depth`
- `"From Qubit Tensorization" "Gerber" correction proof error quantum Beigi Mehrabi 2026 depolarizing any state arxiv qubit conjecture counterexample`
- `finite temperature qubit thermal relaxation generalized amplitude damping fixed point quantum capacity channel thermal bath generalised amplitude damping channels Khatri Wilde arxiv`
- `local channel tomography sample complexity full reconstruction capacity certification quantum communication capacity from measurements local Choi marginals certification quantum channels capacity lower bound systems hidden quantum dynamics correlations local channels conditional mutual information`
- `King Holevo depolarizing any arbitrary product channel additivity minimum output entropy Holevo capacity arxiv 0204172 theorem`
- `decoherence free subsystem 3 qubit collective Pauli errors fully correlated noise correct quantum codes collective three qubit Heisenberg quantum noiseless subsystems common Pauli mask protected logical qubit`

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
