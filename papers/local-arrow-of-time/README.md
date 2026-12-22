# Can every local observer miss the arrow of time?

## [How much irreversibility can local observations miss?](capacity.pdf)

**[Graph theorem, 20 pages](capacity.pdf)** · [Zenodo](https://zenodo.org/records/25321004) · [Theorem 1](capacity.pdf#page=5) · [LaTeX](capacity.tex) · [Priority review](priority.md) · [Search log](search-queries.md) · [Checks](check_capacity.py) · [Output](capacity.txt)

The new article gives a quantitative answer to the question below. Imagine that every small group of sites has the same two-frame distribution in either time direction. With independent final bit flips of rate $0<p<1/2$, the proposed sharp maximum of the hidden path divergence in bits per site and transition is

$$
\theta(\mathcal G)\,(1/2-p)\log_2((1-p)/p).
$$

The graph family is given. The number $\theta$ is the largest fraction of its sites that can support expansion up to a growing size cutoff, with the expansion requirement eventually relaxed to any positive constant. Take the sensor width to infinity uniformly over the family at each fixed radius, then take the supremum over finite radii. A hyperfinite family gives zero, an expander family gives one, and [joining an expander to a path](capacity.pdf#page=17) gives every intermediate value in the limit.

| Question | Sharp limit in this order | Proof |
| --- | --- | --- |
| How much one-step memory can be invisible even to movable sensors? | $\theta(1-H_{\rm b}(p))$ bits per site | [pp. 9, 12–13](capacity.pdf#page=12) |
| How large can the entropy-rate gap be between systems with identical local pair data? | The same value | [pp. 9, 13](capacity.pdf#page=9) |
| What is the minimax cost of predicting a complete outcome at Rényi order $\alpha>0$? | $\theta(1-H_\alpha(p))$ bits per site, including order infinity | [pp. 9, 14](capacity.pdf#page=14) |
| What code rate can local checks support as minimum distance grows? | $\theta$, even with linear checks | [pp. 9–12](capacity.pdf#page=10) |

The [finite estimate on page 8](capacity.pdf#page=8) tolerates imperfect local symmetry. For the matching lower bound, even adaptive sensors used for arbitrarily long movies see independent fair bits. [Page 15](capacity.pdf#page=15) gives the consequence for the nonequilibrium maximum entropy bound. [Page 16](capacity.pdf#page=16) treats local training followed by a full two-frame test.

The [priority review](priority.md) compares these claims to 22 references, including direct precedents for higher-order irreversibility, hyperfiniteness and code embedding. It records no equivalent formula found within the search scope. See [Lean 4 proofs on `main`](#lean-4-proofs-on-main) for the formal statements.

## [How much can all local observations miss?](tomography.pdf)

**[Unified article, 57 pages](tomography.pdf)** · [Main theorem](tomography.pdf#page=7) · [Joint rate region](tomography.pdf#page=21) · [One hidden bit](tomography.pdf#page=28) · [LaTeX](tomography.tex) · [Priority by claim](tomography-literature.md) · [BibTeX](tomography.bib) · [Search log](tomography-search.md)

Two devices pass the same local tests. How much could a global experiment tell us about which device we have? How many bits would someone who knows the answer need to send us to reproduce every such experiment? The paper uses the expansion fraction from [How much irreversibility can local observations miss?](capacity.pdf) and the mask construction from [The cost of hidden memory on graphs](bridge.pdf).

Consider bounded-depth circuits on a given bounded-degree graph family, with a known memoryless qubit channel $\mathcal N$ acting last. The candidates agree on every Choi panel up to a growing width. No local fairness is assumed. For a fixed number $t$ of adaptive uses the proposed sharp worst-case rate in bits per vertex is

$$
t\,\theta(\mathcal G)\,C_{\rm EA}(\mathcal N).
$$

[Theorem A](tomography.pdf#page=7) gives this rate for reliable identification, forward classical simulation cost with free quantum feedback and shared entanglement, and a common probability upper bound at fixed additive tolerance. These are worst cases over compatible families. A particular family may have no ambiguity. [Page 8](tomography.pdf#page=8) gives the zero-tolerance law, the exponent above capacity and the robustness assumption.

[Theorem E, pp. 21–24](tomography.pdf#page=21) joins reading and transmission. Suppose the small output channels all perform the same input-independent replacement across devices. In one use the receiver can recover both a device label and an independent assisted message at any nonnegative rates with $r_x+r_y\le\theta C_{\rm EA}(\mathcal N)$. With final depolarization and unital circuits, every rate pair can coexist with every allowed value of the Choi reversal divergence.

[Pages 48–53](tomography.pdf#page=48) distinguish the graph result from earlier work. Das and Wilde already obtained the reading equality for jointly covariant cells. Winter's multiple-access theorem gives the unmasked triangle. The graph result imposes growing local constraints and charges all physical sites. [Page 49](tomography.pdf#page=49) derives the exact finite prediction identity from existing process discrimination duality. [All 80 references](tomography.pdf#page=54) have a matching BibTeX entry.

- [Pages 9–11](tomography.pdf#page=9) give the three hidden transmission capacities, the reversal law and a fixed-delay preparation curve. The general transmission theorem permits local controls after the noise. Only the preparation curve uses the Beigi–Mehrabi preprint. The conversion from its Theorem 2 and Corollary 28 is on [p. 39](tomography.pdf#page=39).
- [Pages 28–29](tomography.pdf#page=28) separate bits per site from a single binary decision. A path has zero limiting rate. In a 3,208-site example every seven-site panel agrees exactly, yet the global error is below 0.036 percent. See the [reading checks](check_reading.py) and [output](reading.txt).
- [Pages 42–44](tomography.pdf#page=42) treat arbitrary capacity data and passive classical observations. The latter use stationary two-frame statistics without a fairness assumption.
- [Pages 45–47](tomography.pdf#page=45) give a three-qubit experiment and finite bounds. The [guide](tomography-guide.md), [Python tool](choi_bounds.py), [checks](check_tomography.py) and [output](tomography.txt) use synthetic data. The proofs await independent review.

## [The cost of hidden memory on graphs](bridge.pdf)

**[Version 2 revised, 43 pages](bridge.pdf)** · [Zenodo v2](https://zenodo.org/records/25330732) · [Theorem 8](bridge.pdf#page=26) · [Tanabe comparison](bridge.pdf#page=37) · [Ten-step comparison](bridge.pdf#page=27) · [Reversible example](bridge.pdf#page=36) · [LaTeX](bridge.tex) · [BibTeX](bridge.bib) · [Priority review](bridge-literature.md) · [Checks](check_bridge.py) · [Output](bridge.txt)

How much can a network remember when two successive observations of each fixed neighborhood look independent? The answer depends on the correlations allowed **within** a snapshot. Assume local updates with independent local randomness followed at every step by independent bit flips of probability $p$. Let $p_T=(1-(1-2p)^T)/2$ and let $h$ denote binary entropy.

| Stationary law | Maximum reliable bits per site at fixed delay $T$ | At $p=0.1$, $T=10$, $\theta=1$ |
| --- | --- | --- |
| [Uniform, Theorems 1 and 7](bridge.pdf#page=5) | $\theta[1-h(p_T)]$ | 0.00833 |
| [Allowed to vary, Theorem 8](bridge.pdf#page=26) | $\theta[1-h(p)]$ | 0.53100 |

The graph fraction $\theta$ comes from [the graph theorem](capacity.pdf#page=5). Under both hypotheses the optimal rate equals the largest stationary mutual information per site at the same lag. Either maximum can coexist with any stationary time-reversal divergence per site between zero and $\theta(1/2-p)\log_2((1-p)/p)$.

- [Pages 5–6](bridge.pdf#page=5) and [20–21](bridge.pdf#page=20) give the full uniform preparation curve for several deadlines, its inverse and the waiting exponent. [Pages 22–25](bridge.pdf#page=22) distinguish single bits, time symmetry and independence in spatial average.
- [Pages 26–35](bridge.pdf#page=26) extend [the one-step passive bound](tomography.pdf#page=43). If spatial correlations are allowed, local correction can maintain the one-step rate through any fixed list of deadlines. At vanishing error the sum of rates is bounded by the smaller of the preparation budget per site and $\theta[1-h(p)]$. With the stationary reference the optimal rate admits exact detailed balance.
- [Page 36](bridge.pdf#page=36) exhibits a reversible rule using three-site blocks, a mask and global coding. It already gives 0.02855 bit per site in the example above. Each bit is fair, yet two sites in a block agree with probability 0.82.
- [Pages 37–38](bridge.pdf#page=37) credit [Tanabe's earlier coded memory](https://borowiecki.dev/pdf/2611.35518#page=6) for autonomous linear coding, aggregate detailed balance and exact preparation by stationary conditioning. Corollary 10 pairs two reversible devices with the same full stationary law and identical local records. One resets and the other can approach the full hidden rate.
- [Pages 39–40](bridge.pdf#page=39) give local tests for continuous-time dynamics. At fixed rates and fixed sampling lag, even one bit retains a detectable correlation in Tanabe's reversible construction. Theorem 8 uses fixed-radius discrete correction and global final readout. It leaves the question of a physical decoder and its maintenance cost open.

The comparison optimizes over devices. It keeps the update radius fixed along each graph sequence and takes the closure over finite radii. It gives no guarantee for growing delays at a fixed radius. The [priority review](bridge-literature.md) distinguishes established coding and correction methods from the proposed joint result. See [Lean 4 proofs on `main`](#lean-4-proofs-on-main) for the uniform case.

## [What does a reliable memory require?](records.pdf)

**[Companion paper, 25 pages](records.pdf)** · [Model-free result](records.pdf#page=2) · [Storage theorem](records.pdf#page=5) · [LaTeX](records.tex) · [Literature and priority check](records-literature.md) · [Checks](check_records.py) · [Output](records.txt)

A fair toss can be remembered. What does its reliable recall establish about the joint randomness of two times? [Pages 2–3](records.pdf#page=2) give a sharp conditional Fano bound and an equality example at every lag. For instance, any 100 consecutive signs can be independent fair coins even though the next one predicts the first with 90% accuracy.

The rest of the paper asks a more constrained question. A uniform-preserving update ends with independent flips of rate $0<p<1/2$. For **every input**, any $k$ new sites are independent fair bits. Put $q=(1-2p)^2$. What resources let a prepared $m$-bit word survive for $T$ steps at fixed error in $(0,1/2)$?

| Resource or test | Unrestricted interactions | Fixed-radius path |
| --- | --- | --- |
| [Best success for a balanced stationary past bit](records.pdf#page=6) | $(1+(1-2p)^{(k+1)T})/2$ | Same |
| [Minimum initial relative entropy or number of sites](records.pdf#page=5) | $\Theta((m+k)q^{-T})$ | $m\exp(\Theta(kT))$ |
| [Worst-case mixing time at fixed tolerance](records.pdf#page=19) | $\ln(1+n/k)/\ln(1/q)+O(1)$ | $\Theta(1+(\ln n)/k)$ |

[Page 8](records.pdf#page=8) converts the preparation cost to a bound on the frequency of eligible starting events. Eligibility must be decided before the delay. [Pages 14–17](records.pdf#page=14) prove the path contraction for arbitrary input laws. [Page 18](records.pdf#page=18) gives an exactly reversible construction. [Page 21](records.pdf#page=21) treats a single question chosen after storage.

The conditional observation hypothesis is stronger than local time symmetry. Uniform invariance is an additional assumption. The preparation cost is in bits. Its physical interpretation and the limits of any inference about observers are discussed on [pp. 23–24](records.pdf#page=23). These proofs await independent review.

## [How rare is a reliable record?](eligibility.pdf)

**[Research article, 17 pages](eligibility.pdf)** · [Theorem 1](eligibility.pdf#page=3) · [Frequency bound](eligibility.pdf#page=9) · [Numerical comparison](eligibility.pdf#page=14) · [LaTeX](eligibility.tex) · [Priority review](eligibility-literature.md) · [Independent checks](check_eligibility.py) · [Output](eligibility.txt)

A device declares that it can remember one of two equally likely messages. How often can that declaration be made before the delay if the subsequent answer must be reliable? A two-law testing problem determines a bound on this frequency.

A score $h\in[-1,1]$ has mean $a$ and variance at most $v(1-a^2)$ at a reference law $\mu$. Two alternative laws must separate its expectations by at least $2\delta$. When the maximizing $t$ satisfies $v(\sinh t-t)\ge1$, the least possible value of the larger of their two KL divergences from $\mu$, in nats, is

$$
\sup_{t\ge0}\{t\delta-\ln[1+v(\cosh t-1)]\}.
$$

[Sason (2013)](https://arxiv.org/abs/1201.0533) obtained this transform and its three-point witness for conditionally symmetric martingales. The proposed result here allows the reference mean to vary freely in the testing problem. [Pages 4–7](eligibility.pdf#page=4) show why a common exponential tilt can fail and how to account for the two different distances to the endpoints. [Page 8](eligibility.pdf#page=8) gives the equality conditions.

For the [earlier example](records.pdf#page=22) with independent 10% final flips, ten steps, uniform stationarity and 90% recall, entropy contraction alone gives an upper bound of $2.732\times10^{-14}$. If every three new sites are jointly uniform **given each input**, the [direct hypercontractive bound](eligibility.pdf#page=12) is $4.963\times10^{-26}$. Combining entropy contraction for eight steps with the variance bound for the final two gives **less than $2.035\times10^{-45}$**. These bounds concern a preselected event at a specified time. Sharpness for the full chain remains open. The proof and priority assessment await independent review.

## Earlier papers and extensions

[Original paper, 28 pages](arrow.pdf) · [LaTeX](arrow.tex) · [Related work and repository sources](related.md) · [Main checks](check.py) · [Observation protocols](check_panels.py)

Imagine watching a network through movable sensors. Pick any sites, change them at every step, watch for as long as you like. Every observed pattern has exactly the probability it would have under independent fair coins. **Can the system keep an extensive memory of its past and still reveal the direction of time in just two complete frames?**

Yes, on some networks. The paper proposes a geometric criterion for when this can happen, and proves the converse for an entire class of local dynamics.

What if two observers see every site but receive alternating frames? [The communication cost of seeing time's arrow](../seeing-times-arrow/README.md) studies how many bits they must exchange to identify the direction of a single movie.

## Can local data predict a global experiment?

The answer depends on what the instrument records and what the prediction must preserve. The three earlier papers here have distinct observation models.

| Training data | What must be predicted? | Where to start |
| --- | --- | --- |
| Local records of a stationary process | How much information survives a step and how much time asymmetry the whole movie contains | [Can every local observer miss the arrow of time?](arrow.pdf) · 28 pages |
| Independent trials with a limited number of simultaneous sensors | Probabilities of complete outcomes, including rare events, or the direction of a new movie shown in full | [How many sensors suffice to learn a noisy system?](inference.pdf) · 19 pages · [Source](inference.tex) |
| Experiments on one output and a few input references per marginal | A physical channel acting correctly even on entangled inputs | [When do local experiments determine a quantum channel?](channels.pdf) · 14 pages · [Source](channels.tex) |

### Learning from a small number of simultaneous sensors

- **[A line with independent flips, pp. 3–10](inference.pdf#page=3).** The question left open in the first version of the main paper has a sharp answer. With independent final flips at fixed rate $0<p<1/2$ and fixed interaction range, the worst-case sensor budget for learning whole-word probabilities to log error $\epsilon$ is $\Theta(\min\{n,\log(n/\epsilon)\})$ sites per trial. The order also holds for total variation. There is a polynomial algorithm, with constants that can be large. On bounded-degree graphs a second argument works under a stated strong-noise condition.
- **[What a sensor can miss, pp. 11–13](inference.pdf#page=11).** One set of training tables supports adaptive single-qubit measurements of a shallow circuit with final depolarization in the stated regimes. On paths, uncertainty in both rates falls exponentially with sensor width under independent flips. The $1/k$ law in the main paper is for the larger class with only a conditional probability floor.
- **[The direction of an unseen movie, pp. 14–18](inference.pdf#page=14).** Local training attains any prescribed accuracy in normalized log Bayes risk on long complete movies exactly on hyperfinite families, with the quantifiers of Theorem 8. On other families, two chains can mix in two steps, have identical local training laws and the same optimal error exponent, yet require opposite labels. A change of variables reduces the known-system test to independent draws for every movie length.

### Learning a physical channel

- **[Reconstruction and copy cost, pp. 2–7](channels.pdf#page=2).** For a unitary with small input light cones followed by arbitrary independent single-site channels, the channel can be assembled from estimated one-output maps. The diamond error is linear in the local errors, even for singular maps or incompatible estimates. With known bounded supports the worst-case cost is $\Theta(n^2/\epsilon^2)$ independent normalized Choi copies at fixed confidence, counting full copies. This does not bound coherent reuse of a device.
- **[What can go wrong, pp. 8–10](channels.pdf#page=8).** General channels of bounded depth can agree on every proper output marginal at diamond distance two. For a unitary circuit with product output noise on a line, a sufficiently wide contiguous buffer gives zero conditional mutual information in the Choi state. Skipping alternate sites can leave a whole bit.
- **[When missing sites are safe, pp. 11–13](channels.pdf#page=11).** A positive independent final reset component gives exponential decay for all ordered subsets, including on circuits with earlier irreversible gates. This addresses an assumption in [Liu and Wild](https://doi.org/10.1103/51mt-ghpn). The example with holes does not contradict their reconstruction theorem.

## Three ways to enter the original paper

- **[Six bits, page 8](arrow.pdf#page=8).** A single moving sensor sees fresh fair bits forever. Jointly comparing two parities detects the direction. The complete system has 5.215 bits of time asymmetry per transition.
- **[Ninety-six bits, page 18](arrow.pdf#page=18).** Three observed sites per frame give exactly chance accuracy. A test on two full frames has error below 0.025% with equal priors. Four well-chosen sites per frame already suffice with repeated independent pairs.
- **[One incomplete frame per hundred, pages 21–22](arrow.pdf#page=21).** A finite-memory extension lets an observer see 99 complete frames of every 100, plus a limited view of the remaining frame. The observed movie still looks exactly like fresh noise. One complete window of 100 frames can reveal the direction with exponentially small error. This example uses 99 previous frames and a fixed larger alphabet.

## The criterion

For a known graph $G$ on $n$ sites let $a_k(G)$ be the minimum number of cut edges divided by $n$ over partitions into blocks of at most $k$ sites. A bounded-degree family is hyperfinite if $\sup_G a_k(G)$ tends to zero as $k$ grows. Paths and fixed-dimensional grids qualify. Expander families do not.

The main model is a stationary discrete-time Markov chain on binary sites. Each rule reads the old state and fresh random sources within a fixed graph radius. Sources are independent across sites and times. Nearby outputs can use the same source. The probability of either output bit given the input and all other output bits has a fixed positive lower bound. Labels stay fixed under time reversal.

**The proposed equivalence** identifies hyperfiniteness with the following guarantee. For every fixed range, probability floor and requested accuracy, some sensor budget independent of system size suffices uniformly over the model. The equivalence holds separately for each of the following tasks.

| Quantity | Access on hyperfinite families | Failure on other families |
| --- | --- | --- |
| Entropy rate per site | Two-frame distributions within blocks, error at most the boundary fraction | Fresh noise and a reversible system have the same records and different rates. |
| Path divergence from reversal per site and step | Same distributions, error at most the boundary fraction times the log inverse probability floor | The reversible and irreversible systems have the same entropy rate and mixing profiles. |
| Full transition law | A product predictor controls log loss per site for every input and output | Identical panels require incompatible likelihoods. |
| [Nonequilibrium MaxEnt bound](https://doi.org/10.1103/xgkj-dxzh) for local observations | At most twice the time-asymmetry error bound, plus an endpoint term vanishing with movie length | The bound can stay zero for all movie lengths although the true rate stays positive. |

The counterexamples on a nonhyperfinite family use **some** fixed range and floor on a subsequence. The uniform stationary law makes the information between adjacent frames equal to one minus the normalized entropy rate, in bits per site. The paper measures statistical irreversibility. A heat interpretation would require a model of the physical implementation.

## What changes with observation protocol?

| Pages | Result | What to check |
| --- | --- | --- |
| [2–7](arrow.pdf#page=2) | The criterion and the upper bounds | Only the interiors have independent noise across blocks given the old state. The local estimator and the MaxEnt bound are distinct objects. |
| [8–13](arrow.pdf#page=8) | The three systems and the geometric converse | Lemma 5 constructs a sparse matrix on the prescribed graph. The three shifted groups convert a spatial entropy deficit into path divergence. |
| [14–17](arrow.pdf#page=14) | Paths, mixing, range one and local coordination | On a path the worst ambiguity is of order $1/k$. Removing the uniform floor can keep it constant. With conditionally independent site updates all graphs admit exact local inference. |
| [19–20](arrow.pdf#page=19) | Global parity probes | A projection with at most $k$ ordinary site reads leaves at most one dual completion of each extra parity mask. Equation (15) allows exponentially many frames on expanders. |
| [21–22](arrow.pdf#page=21) | Longer visible memory | Independence of overlapping diagonal tuples yields the exact divergence at every movie length. |
| [23–25](arrow.pdf#page=23) | Anonymous tables from a common batch | All single-table laws can agree while joint fluctuations identify the full movie pairs. Distinct tables computed on independent batches lose that information. |
| [26–27](arrow.pdf#page=26) | Explicit construction | The graph is chosen here. It has very large constant degree. The existence proof for arbitrary prescribed graphs is separate. |

## Further reading

- **Where is the expanding fraction?** The [short core paper](../canonical-core/README.md) locates it in a local limit. The [cycle experiment](../cycle-observations/README.md) asks how much of that geometry can be inferred from a recording when the graph is unknown.
- **What if every site also receives a common signal?** [Shared randomness](../shared-randomness/README.md) compares a cap on fair bits, an entropy budget and a limit on the number of possible signals.
- **Can the delay grow with the network?** [Theorem C of *The continuity of lived experience*](../continuity-of-experience/continuity.pdf#page=7) rules out a positive rate at diverging delay when the stationary law admits an exact reset of bounded radius in the binary final-noise model. [Drawing one frame](../one-frame-sampling/README.md#the-sampling-question) bounds the cost of sampling intermediate states if memory does persist. The [general question](../preprints/hidden-memory-on-graphs.pdf#page=41) remains open.
- **What if each laboratory sees alternate frames?** [The two-laboratory papers](../seeing-times-arrow/README.md) compare one recording with independent pairs. On a single recording the separate optimum for hidden time asymmetry stays the same, while hidden one-step mutual information is capped at $\theta/2$ bits per site.
- **What can one use of a hidden channel replace?** [*What does the graph decide?*](../hidden-channel-replacement/README.md) uses the same graph fraction in a simulation and transmission theorem. Its [Lean guide](../hidden-channel-replacement/README.md#lean-4-proofs) separates the exact local result from the other observation rules.

## Lean 4 proofs on `main`

- [#127](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/127) proves [Theorems 1–3](../../learning-manufacture/lean/IrrevTheorem.lean) of `arrow.tex` on local inference, indistinguishable dynamics and the maximum-entropy bound.
- [#129](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/129) proves [all five equalities in Theorem 1, equation (7)](../../learning-manufacture/lean/IrrevCapTheorem.lean#L289) of *How much irreversibility can local observations miss?* The extension of the prediction limit to all movable-sensor laws remains outside this proof.
- [#130](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/130) proves upper bounds at vanishing error for [one deadline](../../learning-manufacture/lean/IrrevBridgeTheorem.lean#L56) and [several deadlines](../../learning-manufacture/lean/IrrevBridgeDeadlines.lean#L495) in *The cost of hidden memory on graphs* under uniform stationarity and exact local privacy. It also proves the [exact maximum time asymmetry](../../learning-manufacture/lean/IrrevBridgeTheorem.lean#L74) under those assumptions. [#133](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/133) supplies the matching constructions. Together they establish the vanishing-error [capacity for one deadline](../../learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L284), the [rate region for several deadlines](../../learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L190) and the [identity relating capacity to time asymmetry](../../learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L291).

Theorems 1 and 2 use uniform stationarity and exact local privacy in Lean. The relaxation in Theorem 7 and the results on pp. 26–40 of the revised second version, including the optimized stationary law in Theorem 8 and the reversible example in Corollary 10, remain outside these proofs.

For the shared-signal extension, [#147](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/147) covers parts of Theorem 1, Theorem 10 and Proposition 13. See the [statement-by-statement guide](../shared-randomness/README.md#lean-4-coverage). The geometric core and the cycle experiment have separate manuscript proofs.

## Reproduce the checks

From this directory use pdfLaTeX and Python 3.10 or later. Only the quantum checks require NumPy. Run

```sh
for paper in tomography bridge eligibility records capacity arrow inference channels; do
  for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex"
  done
done
python3 check_reading.py > actual-reading.txt
diff -u reading.txt actual-reading.txt
python3 check_tomography.py > actual-tomography.txt
diff -u tomography.txt actual-tomography.txt
python3 check_bridge.py > actual-bridge.txt
diff -u bridge.txt actual-bridge.txt
python3 check_eligibility.py > actual-eligibility.txt
diff -u eligibility.txt actual-eligibility.txt
python3 check_records.py > actual-records.txt
diff -u records.txt actual-records.txt
python3 check_capacity.py > actual-capacity.txt
diff -u capacity.txt actual-capacity.txt
python3 check.py > actual.txt
diff -u expected.txt actual.txt
python3 check_panels.py > actual-panels.txt
diff -u panels.txt actual-panels.txt
python3 check_inference.py > actual-inference.txt
diff -u inference.txt actual-inference.txt
python3 check_channels.py > actual-channels.txt
diff -u channels.txt actual-channels.txt
```

[Reading and joint coding checks](check_reading.py) · [Output](reading.txt). The program enumerates all 255 proper subsets of an eight-site segment and evaluates the majority error by integer arithmetic. It checks joint decoding of 16 label pairs, 32 Pauli shifts across two circuits, eight nonunital channels, 24 extensions with two adaptive calls, 450 sign corrections and the table on page 29.

[Quantum process checks](check_tomography.py) · [Output](tomography.txt). The NumPy script tests conditional bounds on noncommuting states, 80 Pauli effects, 24 boundary comparisons, all pairs in a 12-site mask construction, 1,536 recoveries with thermal noise and 4,800 random subcode projections. It compares exact Choi matrices and synthetic shots for four circuits. The [tool](choi_bounds.py) can also read a shot file.

[Storage and time reversal checks](check_bridge.py) · [Output](bridge.txt). The standard-library program checks 1,800 cost profiles, 72 three-deadline inversions, all plotted points, 35,700 localized entropy inequalities and 35,700 output selections for nonlinear and linear examples. It enumerates masked copy and cycle laws, verifies 288 noise inversions and 9,180 entropy estimates with approximate panels, and tests 33,788 packing inequalities. The version 2 checks add 32,768 transition entries, 240 exact parity-error comparisons, the delay figure and a six-symbol test of coset packing and preparation costs. The revision checks 750 directed flux identities and 33 conditional basin laws from Tanabe's construction, 117 one-site bounds and 495 Taylor estimates. Information quantities use floating point.

[Eligibility checks](check_eligibility.py) · [Output](eligibility.txt). The standard-library program certifies all four displayed probability bounds and the asymmetric counterexample by rational inequalities. It checks the three-point witness, 73,800 endpoint evaluations, 11,459 admissible five-point laws and 26,544 selections and kernels on eight states. The latter tests use exact Bayes biases and compare them to floating-point bounds.

[Memory checks](check_records.py) · [Output](records.txt). The standard-library script checks 27 stationary eligibility examples, optimizes over 38,838 balanced targets and horizons on small parity blocks, constructs two masked stages at two noise rates, tests 1,280 posteriors of a nonlinear six-site path, checks the parameter inequalities for 2,368 stages and recomputes the numerical example. The tiny masked stages test the uniform completion. They can have substantial decoding errors at these lengths.

[Common limit checks](check_capacity.py) · [Output](capacity.txt). Standard-library enumeration checks removal, optimal cut costs and triple packing on all 1,099 labeled simple graphs through five vertices. It tests subspace projection and entropy formulas, 24,480 translated Rényi comparisons, 262,144 nine-site pairs, a correlated but locally time-symmetric extension, and the independent-copy step in (10). The tests use exact counts and floating point for information quantities.

[Sensor and risk checks](check_inference.py) · [Output](inference.txt). These compare 256 two-copy likelihood exchanges using fractions, 768 connected expansions against the full log series, 147 total variation bounds and 69,888 complete movies against the independent-residual calculation.

[Quantum checks](check_channels.py) · [Output](channels.txt). These assemble two complex three-qubit examples in all six orders, test a perturbation with incompatible local estimates, compare 651 pairs of phase labels, compute entropies of a seven-site Choi vector and test 240 ordered subsets of a measured circuit with resets. The numerical comparisons are for matrices and Choi states. The proof of the diamond bound is analytic.

For the original paper, the [first output](expected.txt) covers direct transition sums, the nonuniform path estimator and a feasible dual score at four horizons, sparse matrix dependence probabilities, the parity path and the 96-bit experiment. The [second output](panels.txt) covers the coordination inequality, conditional parity biases, time windows, anonymous counts and spectral constants. Probability counts, finite-field calculations and reconstruction use integers or fractions. Entropy calculations and the transfer matrices use floating point. The small rational test for three-frame reconstruction enumerates sign lines to check the eigenvectors. The polynomial algorithm in the paper instead intersects eigenspaces.

**Review status.** Independent review of the manuscripts remains welcome. The finite checks do not establish priority. See [related work](related.md) for the search scope and the links between drafts.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
