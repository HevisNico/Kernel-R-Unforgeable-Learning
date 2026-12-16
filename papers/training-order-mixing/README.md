# When audits miss slow mixing in training orders

[Read the paper](training-orders.pdf) · [LaTeX source](training-orders.tex) · [Finite checks](check_histories.py) · [Expected output](expected.txt)

How can we tell whether a random walk on training orders has mixed? On the explicit family in this paper, a computationally unbounded auditor can see every training score in visit order and name a linear number of examples adaptively. After polynomial time every such audit sees the stationary distribution up to exponentially small error, from **every** compatible starting order. Yet from **almost every** compatible start the full law stays at total variation distance at least $1-\exp(-\Omega(M))$ from stationarity for exponentially many steps.

Theorems 1 and 2 give the joint statements. Corollary 6 treats quantum queries. Theorem 7 gives an explicit variant whose lazy adjacent walk has mixing time $e^{\Theta(M)}$. Every nonzero eigenvalue of the walk Laplacian in the slow band is exponentially small, with exponential bounds on both sides.

The proofs are proposed for independent review. The finite checks are not Lean formalizations.

## Companion paper

[Sampling separated distributions with trees and shallow circuits](sampling.pdf) · [LaTeX source](sampling.tex) · [Restriction checks](check_restrictions.py) · [Expected output](restrictions.txt)

The companion asks how hard direct generation is. Each output symbol can read a common tape of independent fair bits. Queries can adapt to prior answers within the same output tree. The trees share no intermediate computation.

- Theorem A bounds overlap with a distribution whose labels are separated in Hamming distance. It covers adaptive probes and gives a version charging total probes on the realized seed.
- Theorem B treats depth $D$ circuits of size $S$ with unbounded AND and OR gates. For a uniform good binary code of length $N$, overlap is at most $2^{O_D(1)-\Omega_D(N/(\log S)^{D-1})}$. These two theorems do not require the training construction.
- For the winner indicators indexed by example name, the size threshold for constant overlap at fixed depth $D\ge 2$ is $2^{\Theta_D(M^{1/(D-1)})}$. The upper bound samples exactly.
- Theorem C gives optimal $\Theta(M)$ bit-probe depth per output symbol for the complete permutation to fixed total variation error bounded away from one. Either an example name at a given position or the rank of a named example can be used as the symbol. This is a probe bound for separate outputs. A joint algorithm can reuse intermediate computations.

## Experiment

Each of the $M$ distinct positive examples uses four binary features. Each feature occurs in at most four examples. Start at zero and use one pass of unit-step hinge-loss SGD, updating exactly when the score is strictly below one.

An order is exact when every final weight is one. The target law is uniform on the full permutations with that property, including all examples that failed to update. The lazy walk proposes a random adjacent swap and rejects a proposed order if it fails the final-weight test.

The log names the group at each time and includes update flags, the Gram matrix and all scores indexed by visit times. It omits the identities at those positions. The auditor can ask the questions specified in Section 1. It may know the initial permutation. It does not get the intermediate logs of the random walk before the audit time.

## Proof guide

| Sections | Main step |
| --- | --- |
| 1–2 | The exact quantifiers for the two time scales, spectrum and sampling algorithms |
| 3–6 | Translate a sparse binary code into updates. A uniform hidden label stays uniform given any allowed transcript. |
| 7–10 | Connect orders in quadratic diameter. Bound the chance of a large change in any permitted edit, conditional on any greedy outcome. |
| 11–13 | Treat missing final weights, a soft penalty and exact sampling given a log. |
| 14–18 | Integrate out the priority variables along fixed equality paths. A common conditional draw permits coupling from the past and exact full-order sampling in expected polynomial time given only the final vector. |
| 19–22 | Compare auxiliary block updates and sparse code translations to adjacent swaps. Prove a polynomial gap in each label and count the exponentially slow modes. |
| 23–24 | Use translation symmetry to prove fast convergence of every audit from every start. A single uniform shift from a linear complement gives fast convergence of the full order as well. |
| 25 | Allow coherent superpositions of the permitted queries using the same public log. |
| 26–28 | Use independent bits and a balanced tree to count enough orders permitting a prescribed change of label. Prove matching exponential bounds on the mixing time for this variant. |
| 29–31 | Derive a separate conditional hardness result for a three-color construction assuming [the proposed result in PR #115](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/115) at revision `d8fb8a81`. |
| 32–33 | Finite checks, sources and limitations |

The results on the binary family are independent of PR #115. The walk samples histories of a trained model. The mixing lower bound concerns this sampling task. Training itself still takes one pass. The constants in the constructive proof are large.

## Reproduction

Run these commands in this directory with Python 3.10 or later, the standard library and assertions enabled.

```sh
python3 -B check_histories.py > actual.txt
diff -u expected.txt actual.txt
python3 -B check_restrictions.py > actual-restrictions.txt
diff -u restrictions.txt actual-restrictions.txt
```

The checks include all orders of six examples, exact subset recurrences on 12 and 14 examples, and all 1,024 labeled simple graphs on five vertices. The recurrence appends each unused prescribed winner or already blocked loser. On 14 examples the counts sum to $14!$.

The seven-bit test includes a fully subdivided instance with 2,168 examples. One adjacent swap replaces 271 updating examples and preserves every final weight. The path integral test uses rational arithmetic and compares two methods of integration. It prints a rounded value only for the final diagnostic.

On a separate 10,018-example instance, the script checks 16 changes of word for the tree variant. The companion script decodes small restriction witnesses and tests interval selection against direct sorting.

These checks do not implement the full asymptotic exact sampler or certify the large-length coding and spectral results. The conditional three-color application depends on a separate proof.

To reproduce both papers, use TeX Live with pdfLaTeX, PSNFSS, mathpazo, Latin Modern, microtype, titlesec, enumitem, fancyhdr, hyperref and bookmark installed.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error training-orders.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error training-orders.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error sampling.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error sampling.tex
```
