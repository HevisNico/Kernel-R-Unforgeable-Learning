# Prior work and questions for reviewers

Review date 31 December 2026. This is a targeted search, with no assertion of priority. The most useful comparison would be an earlier construction with simultaneous recursive writing, an expanding two-branch reader and arbitrary size-dependent perturbation budgets.

## What is classical

- **Tree words.** [Zaks (1980)](https://doi.org/10.1016/0304-3975(80)90073-0) and [Davoodi, Raman and Satti](https://arxiv.org/pdf/1410.4963) give the binary-tree background. The latter explicitly describes the traversal of internal and external vertices as Zaks' sequence. Catalan counts and the reflection argument are elementary. We use exactly one prescribed word per history.
- **Recursive representations.** [Pollack (1990)](https://doi.org/10.1016/0004-3702(90)90005-K) studies recursive auto-associative memory for variable-sized structures. We prescribe the grammar and construct maps. No learning result is claimed. [Maass and Orponen (1996)](https://papers.neurips.cc/paper_files/paper/1996/hash/33ceb07bf4eeb3da587e268d663aba1a-Abstract.html) study noise in discrete-time analog computation. Our precision depends on size, and the parser has temporary storage.
- **Packing and extension.** Disjoint intervals give a direct volume bound analogous to a prefix budget. The extension from constant rectangles is [McShane's real-valued extension](https://doi.org/10.1090/S0002-9904-1934-05978-0). The bit shift and its interval conjugates are classical.
- **Word lengths.** For quasi-Bernoulli measures, [Heurteaux (2007), Corollary 5.5](https://doi.org/10.5565/PUBLMAT_51207_01) gives a rigidity argument using conditional cylinder weights. The fair-law argument on page 8 is a relative entropy version of that method. [McDiarmid (1989)](https://doi.org/10.1017/CBO9781107359949.008) supplies concentration. [Jenkinson's survey](https://arxiv.org/abs/1712.02307) covers related maximizing-measure rigidity. [Holanda and Santana](https://arxiv.org/abs/2307.11322) study cohomology and regularity for nonadditive potentials. These are relevant antecedents for the equality criterion. A specialist may know an equivalent constrained optimization theorem.
- **Cyclic identification.** [Dershowitz and Zaks (1990)](https://www.cs.tau.ac.il/~nachumd/papers/CL.pdf) discuss the cycle lemma. The unknown-size upper bound is an application of [Fine and Wilf (1965)](https://doi.org/10.2307/2034009). We include matching tree examples. We do not suggest that the general overlap bound is new.

## What to challenge

1. Is there a previous realization of the volume criterion at all sizes for a scalar recursively assembled code, with secant slopes as close to two as desired? A one-shot assignment of intervals needs no reader dynamics. Here bound (1) controls the reader and the incomplete-prefix count in Lemma 2 controls the cost of the change of coordinates.
2. Can the complete typical-versus-worst classification be deduced from a published constrained-pressure result under just the word inequality (3)? The argument uses balanced circular cuts and a one-dimensional separating slope. A fully supported optimum for unconstrained words is a related but different hypothesis.
3. The lower bound concerns a scalar at handoff with no other history-dependent state. The tree grammar, stored pending children, error model and full branches are explicit. Changing those rules can change the answer. In particular, the regularity obstruction is specific to the prescribed exact word.
4. Related Kernel R work includes [reader feedback](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/158), [hidden order and actions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/167) and [repeated recall](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/169). This note uses identical leaves. It does not derive its join from [the hybrid cell](https://github.com/HevisNico/kernel-R/blob/main/model/CELL.md).

## Search notes

Public web searches covered the following term groups. Results were checked against bibliographic records, abstracts or accessible text. The searches did not include a systematic citation crawl or a subscription index.

| Area | Representative search terms |
| --- | --- |
| Recursive representations | recursive auto-associative memory, trees, error correcting, fractal representations, Lipschitz, precision |
| Tree encoding | Zaks sequence, extended binary tree, Dyck prefixes, preorder, tree ranking |
| Scalar reading | interval coding, recursive representation, expanding maps, adversarial noise, bounded precision, arithmetic coding |
| Distortion | quasi-Bernoulli cylinder comparison, full dimension, rigidity, Gibbs measures, maximizing measures, bounded distortion |
| Timing | cyclic phase detection, periodic words, Fine and Wilf, cycle lemma, Catalan rotations |

The search found related components and no exact match for Theorem 1. This is an invitation to independent review. There is no claim to a new account of cognition or consciousness.
