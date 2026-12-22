# Prior work and questions for review

Kernel R · 20 December 2026 · [Manuscript](paper.pdf) · [Search record](search-log.md)

## Assessment

The model builds on a previous graph theorem, and several of the tools are standard. The sources examined did not supply the same combination of a budget on fresh internal randomness, exact finite-panel observations, the order of optimizations used here and the main conclusions below. This is a limited search. It does not establish priority or validate a proof.

## What is inherited

- [How much irreversibility can local observations miss?](../local-arrow-of-time/capacity.pdf) supplies the graph fraction and the no-common-signal optima. In particular, see Theorem 1 for the lower bounds, Lemma 2 for the partition, Sections 7–8 for the noise estimates and Section 13 for translations. The new paper keeps the old geometric constant and changes the class of dynamics.
- [What does the graph decide?](../hidden-channel-replacement/paper.pdf) allows assistance shared by external laboratories. The present signal is an unobserved variable shared by the internal update rules. It is freshly drawn at each step.
- [Csóka, Harangi and Virág](https://arxiv.org/abs/1811.09560) bound entropy for outputs produced from prescribed independent seeds. [Hutchcroft, Rospuskova and Tamuz](https://arxiv.org/abs/2602.12571) study local coordination and network geometry. [Balliu et al.](https://arxiv.org/abs/2407.05445) show the power of shared randomness for the round complexity of locally checkable labelling. These provide relevant context for changing a source of randomness while keeping a graph fixed.

## Theorem 1 and Proposition 5

The distinction between coding a random variable on average and bounding the number of fair bits per draw has precedents in synthesis. [Wyner](https://doi.org/10.1109/TIT.1975.1055346) studies the common information of two dependent variables. [Kumar, Li and El Gamal](https://arxiv.org/abs/1402.0062) define common entropy through an auxiliary variable that allows conditional generation of a specified target pair. [Yu and Tan](https://arxiv.org/abs/1810.00295) compare exact and Rényi common information. Here the target transition is itself optimized and the observer sees a restricted collection of laws. Independence on small sets and the row-sum argument are standard. See [Alon et al.](https://www.mit.edu/~andoni/papers/kwise.pdf) for local and global distinctions in testing limited independence.

At fixed input, equation (6) uses [Watanabe’s total correlation](https://doi.org/10.1147/rd.41.0066). The estimate follows from [Austin, Lemma 4.13 and Proposition 8.1](https://arxiv.org/pdf/1809.10272) because the signal mixes products across block interiors. For the mask in Lemma 7, [Gavinsky and Pudlák, Theorem 3.6](https://arxiv.org/pdf/1503.08154) bound the min-entropy required for limited independence. Their bound applies directly when the mask is generated solely from shared fair bits. General updates may also use local inputs and randomness.

The claim to scrutinize is the threshold for each risk and source order. The proof of the reversal upper bound uses a scaled log moment over the whole source law. The empirical score must use at most $k$ sites **in total** across the components. Check the sample comparison on pages 9–10 and the order of limits on page 11. For the strict bit witness, the block length grows as the desired positive ratio decreases but stays fixed while $k$ tends to infinity. This leaves a separate fixed-radius problem.

## Theorem 2

The paper uses the order monotonicity and largest likelihood ratio in [van Erven and Harremoës, Theorems 3 and 6](https://arxiv.org/pdf/1206.2459). [Nakiboğlu](https://arxiv.org/abs/1608.02424) treats the Rényi radius and center, and [Yagli, Altuğ and Verdú](https://arxiv.org/abs/1701.01103) study minimax redundancy. No general novelty is claimed for a uniform center under translation, the power-sum estimates or a mixture predictor.

For finite orders above one, [Śmieja and Tabor, Theorem 4.1, inequality (7)](https://arxiv.org/pdf/1204.0075#page=12) implies the entropy estimate on page 16 by taking the singleton partition. The estimate also follows from pointwise domination by retaining the rare component. At infinity the largest atom suffices.

The specific proposed equality is the maximum of the old geometric cost and the discounted rare-component cost on page 5. For the upper bound, check the use of one predictor for every compatible rule. For the lower bound, fix the sensor width **before** sending the graph size to infinity. The argument does not provide the same equality along an arbitrary prescribed relation between size and width.

## Theorem 10

[Lynn et al.](https://arxiv.org/abs/2112.14721) decompose local time asymmetry by interaction order in multipartite dynamics. The synchronous update here can change many sites in one step. [Ye and Qian, Theorem 4.6](https://arxiv.org/pdf/1804.08174#page=22) compare a permutation law with its inverse in a doubly stochastic representation. Their use of a log-sum bound is particularly relevant to the first of our two comparisons.

[Aguilera, Ito and Kolchinsky](https://doi.org/10.1103/xgkj-dxzh) derive lower bounds using trajectory observables without requiring multipartite dynamics. Our optimization asks how large the stationary time asymmetry can be under symmetric panels. [Nishiyama and Hasegawa](https://arxiv.org/abs/2306.15251) give an upper bound for jump processes in terms of activity and transition-rate ratios.

Here a coordinatewise binary map is either constant or a permutation. The second comparison uses the preceding map, and its information cost is covered by the current map's conditional information. The upper bound allows a nonuniform stationary law. Check the identity involving the previous orientation on page 18 and the independence of the two words in the reverse residual on page 20. The matching examples in the two families yield separate maxima.

## Proposition 13

[Chen and Moitra, Lemma 3.2 in the full version](https://arxiv.org/pdf/1803.06521#page=18) give the moment bound for mixtures of products. For two laws with at most $m$ components each, test one target word per interior. Agreement on up to $2m-1$ tests determines the joint law. Page 22 proves this step and applies it to the blocks of the graph.

Check that the union of the input blocks fits in one panel and that conditioning on those inputs gives the same interior law as conditioning on the complete input. The predictor uses the identified law without estimating mixture parameters. The argument requires exact observations.

A sublinear number of possible values suffices. A sublinear logarithm of that number is necessary for universal preservation above order one by the fair-bit path examples. The gap between these conditions includes $m(k)=k$.

## Quantum comparison

[Poem-Kalogerakis, Section V.3, after (45)](https://arxiv.org/abs/2612.14608v1) identifies the same total-correlation functional for a pure state. The quantum bound uses [relative entropy of coherence](https://arxiv.org/abs/1311.0275) to control a failure of temporal composition. The complete configuration here evolves by a Markov kernel. The observational constraint concerns which joint laws can be seen.

## Search limits

The [finite checks](check.py) can reveal errors in the examples. They cannot establish asymptotic statements or priority. The search was targeted and may miss unpublished or unindexed work. The strict radius-one question on page 21 and the support-size question on page 23 remain open in this manuscript.
