# What seems to be new?

[Overview](README.md) · [Real coefficients](real-histories.md) · [Restart counts](restarts.md) · [Same-data lower bounds](sharpness.md)

**Review date: 14 December 2026.** This is a targeted comparison, including preprints, rather than a systematic review. The search covered the phrases *SGD unforgeability*, *exact data forging*, *training order identifiability*, *training trajectory uniqueness*, *retrain equivalence*, *neural network identifiability*, *analytic finite witnesses* and *stable sampling*. We screened a 60-record academic search and followed up with targeted searches and primary texts. Abstracts and theorem statements were used to screen scope. We checked the proof mechanisms of the closest mathematical results. The absence of a match is not a priority certificate.

**Assessment.** Several central tools and even a scalar subproblem are already covered by earlier results. The contribution to review is the separation and full rank of the **training-history response**, and sharp lower bounds **within mean-gradient training with a fixed catalogue and a single removal**. We found no direct match for that combination.

## 1. Training histories, unlearning and memory

| Source | Object studied | Distinction that matters here |
|---|---|---|
| [1. Baluta et al., CCS 2023](https://www.comp.nus.edu.sg/~prateeks/papers/Unforge.pdf), Section 2 and Theorem 4.4 | Sufficient conditions for exact one-step unforgeability at a concrete checkpoint | We compare whole finite histories through a scalar at the end, for generic shared initialization. We supply no efficient checkpoint test. |
| [2. Thudi et al., USENIX Security 2022](https://www.usenix.org/conference/usenixsecurity22/presentation/thudi) | Auditable unlearning, possible replacement of training examples and approximate agreement | Exact real separation on a prescribed catalogue is consistent with approximate agreement under a tolerance. |
| [3. Suliman et al., USENIX Security 2025](https://www.usenix.org/conference/usenixsecurity25/presentation/suliman) | Reproduction error and the feasibility of matching gradient updates | Allowing new input vectors is different from reweighting a fixed finite catalogue of distinct inputs. |
| [4. Cherapanamjeri et al., The Space Complexity of Learning-Unlearning Algorithms](https://arxiv.org/abs/2506.13048) | Memory for learning tasks subject to deletion guarantees | Our count conditions on known original groups and charges only for hidden permutations under a particular exact replay policy. |
| [5. Cohen et al., FORC 2026](https://doi.org/10.4230/LIPIcs.FORC.2026.17) | Privacy of remaining records even under retraining | The random variable in our Digits experiment is internal order. All records and their labels are public. |
| [6. Nikolaou et al., Language Models are Injective and Hence Invertible](https://arxiv.org/abs/2510.15511) | Analytic separation of discrete model inputs in representation space | We fix the input probe and vary the sequence of training updates. Analyticity is useful in both settings. |
| [7. Yu et al., On the Impossibility of Retrain Equivalence in Machine Unlearning](https://arxiv.org/abs/2510.16629) | Dependence of local unlearning on the order of training stages | We specify the order-preserving counterfactual and study exact equality and additional order memory. |
| [8. Albertini and Sontag, Identifiability of Discrete-Time Neural Networks](https://www.math.unipd.it/~albertin/8.pdf) | Identifying feedback network structure from input-output behavior | In our comparison the classifier architecture is fixed. The unknown object is its finite update history. |
| [9. Dixit, Hui and Saab, The Measure of Deception](https://arxiv.org/abs/2509.05865) | Size of sets giving gradients within a tolerance | The almost-everywhere statement is over initial parameters. It gives no quantitative estimate for approximate collisions. |
| [10. Eisenhofer et al., SaTML 2025](https://arxiv.org/abs/2210.09126) | Cryptographic proofs of prescribed training and removal operations | A uniqueness theorem does not authenticate a run, bind a deployment or certify physical erasure. |

## 2. A scalar subproblem already follows from tanh identifiability

[11. Vlačić and Bölcskei, Affine Symmetries and Neural Network Identifiability](https://arxiv.org/abs/2006.11727), Definition 3, Lemma 1 and Proposition 2, cover regular general feedforward tanh networks including skip connections, up to permutations and sign changes. Their result is particularly close to [equation (1)](real-histories.md#3-two-scalar-recursions).

To see the overlap, set $h_j=\tanh(z_j/2)$ and use $\sigma(z_j)=(1+h_j)/2$. The hidden units and scalar readout become

$$
h_j=\tanh\left(\frac z2+\frac{b_j}2-\sum_{k<j}\frac{a_{jk}}4-\sum_{k<j}\frac{a_{jk}}4 h_k\right),
\quad b_0=0,
$$

$$
z_T-z=b_T-\sum_{j<T}\frac{a_{Tj}}2-\sum_{j<T}\frac{a_{Tj}}2h_j.
$$

For a nonempty history each hidden node has a distinct parent set, consisting of the input and every earlier node. Every hidden node has a nonzero readout coefficient. Thus no two are clones up to sign, and there are no unused units. The graph fixes the ordering by depth. The direct input weights $+1/2$ fix the signs. Proposition 2 therefore gives another route to identifying this scalar array and its offsets. We do not claim priority for this part. The shifted-line proof also handles its first variations and provides the singularity estimates used in the next step.

Identifying the scalar array still leaves a problem. The offsets only encode the batch means of the effective targets. Every batch can have the same label. The **second** response in [equation (2)](real-histories.md#3-two-scalar-recursions) separates the per-example frequencies. Deriving it while training all layers, and showing that each step's frequency vector and its variation survive in the terminal response, are the SGD-specific arguments.

## 3. Generic sampling and stability already have general theorems

- [12. Sontag, For Differential Equations with r Parameters, 2r+1 Experiments Are Enough for Identification](https://arxiv.org/abs/math/0111135), Theorem 2 and Section 3.2, proves the generic count for analytic responses and gives sharp abstract examples. His general result does not by itself establish distinguishability of different training histories. Once this is established, it explains the separate-rate upper bound. The shared-rate comparison has only one copy of the parameter vector.
- [13. Amir et al., Neural Injective Functions for Multisets, Measures and Graphs via a Finite Witness Theorem](https://arxiv.org/abs/2306.06529) develop finite analytic witnesses for aggregation. Identifying a measure at one step leaves the order across many steps to be established.
- [14. Grohs and Trödler, Full Rank and Stable Sampling of tanh Networks](https://arxiv.org/abs/2611.25867), preprint, Setting 1.1 and Theorems 2.8–2.9, give a general sampling framework and a full-rank theorem for regular layered tanh networks. Their sampling argument assumes the relevant function family has the required rank and identifiability. Our unknowns are the triangular coefficients and training frequencies. The sampling variables are the initial parameters. We check the rank and identifiability for that family directly.
- [15. Mityagin, The Zero Set of a Real Analytic Function](https://arxiv.org/abs/1512.07276) supplies the standard null-set step for countable families.

The number $2d+1$ alone is therefore established mathematics. The [lower construction](sharpness.md) shows that the obstruction at $2d$ can occur inside ordinary SGD, with dimension three, two hidden units and the same surviving data. It also gives the $d$-experiment obstruction for shared schedules. The lower bounds are about failure on an open set. They do not assert that every smaller experiment tuple fails.

## 4. Scope still open

The distinction between unknown constant rates and rates selected from a finite machine representation is fundamental. A predeclared countable menu falls back to one exact observation almost surely. The larger counts concern uniform quantifiers over continua. The [small-rate analysis](resolution/README.md) also handles initial biases set to zero for a restricted input catalogue and proves a uniform spacing bound for two fixed alternatives per epoch under specified schedules. Its constants depend on the instance. General finite-rate conditioning, the full exact-history problem with zero initial biases and adaptive optimizers such as Adam remain open here.
