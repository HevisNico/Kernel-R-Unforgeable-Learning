# Can a fading trace call itself back?

**Kernel R · 21 December 2026** · For independent review

[Paper, 27 pages](return.pdf) · [LaTeX](return.tex) · [Finite checks](check_return.py) · [Recorded output](return-checks.txt) · [Action note](actions.md) · [Sampling paper](paper.pdf)

An old action leaves a record. Can losing part of that record bring the action back without a request to read it? Dissipation by itself gives no guarantee. The counterexample on page 2 can write a trace from the observed port and lose it completely while the port stays silent.

**The positive results depend on the path back.** In a symmetric relaxation the writing port must respond to every nonzero state it wrote. In a stationary jump process the relevant test compares what a pair of quiet states reveal about the previous act with what they predict about the next one.

**New appendix** · [Can a history precede its recognition?](#can-a-history-precede-its-recognition) · [PDF, page 21](return.pdf#page=21)

## Reading guide

| Pages | Result | What to check |
| --- | --- | --- |
| [2–4](return.pdf#page=2) | Passive response and a sharp peak bound | The past input appears only in the proof. The two-site example also crosses zero in free motion. |
| [5–6](return.pdf#page=5) | Theorem 2 on exact silence | A path attains the best polynomial approximation bound. The position and sign of the initial trace determine when and how the first signal arrives. |
| [7–10](return.pdf#page=7) | Proposition 3 and Theorem 4 on spontaneous actions | Sample once per entrance. The two predictions used in the test look backward and forward from a stationary quiet state. |
| [11–12](return.pdf#page=11) | Two six-state examples | The first changes the choice alone. In the second the same change also increases the chance of returning by short deadlines. The mean gap stays fixed. |
| [13–15](return.pdf#page=13) | Theorem 5 on the cost of improving agreement | First bound the perturbed score by the original reversible comparison. Then compare path densities including holding times. |
| [16–18](return.pdf#page=16) | Corollary 6 and Proposition 7 | Counts in two equal time bins can witness hidden irreversibility even with a reversible visible record. The onset test uses rates in place of eventual hitting probabilities. |
| [19–20](return.pdf#page=19) | Scope and references | No mechanism for learning the coupling, renewing a depleted resource or indefinitely storing an arbitrary message is assumed to follow. |
| [21–27](return.pdf#page=21) | First attribution and later returns | An episode can be written before the system has evidence identifying which effect it produced. |

## Three experiments

**Move the record.** Fix a discrete symmetric relaxation with spectrum in $[a,b]\subset[0,1)$ and a normalized port. If the first $d$ outputs vanish, the signal at step $d$ has norm at most $2((b-a)/4)^d$ times the initial state norm. In the extremal network, moving a signed unit trace one site closer brings the first response forward by one step. Strengthening diffusion at fixed $b$ dissipates more of the nonuniform part and increases the first signal. Turning diffusion off after preparation leaves pure decay with a silent port. A long exact gap has a severe amplitude cost.

**Exchange the states left by different actions.** For a stationary finite Markov chain, let $A,B$ be the labels immediately before and after a quiet interval. Redraw the entrance state independently of $A$ from its stationary entrance distribution. This preserves the joint law of duration and next label. At detailed balance, any dependence between $A$ and the entrance state gives a strictly higher match probability before the shuffle.

**Speed up the loss of one distinction.** Add equal stationary flow in each direction between quiet states $x,y$. The rate increments are inversely proportional to their stationary masses. Fix all other off-diagonal rates. Let $a$ be the difference of the two states' distributions of the preceding label under stationary time reversal, and $b$ their difference for the next label. The change improves agreement exactly when $a^\top b<0$. For two labels, the state that points more strongly to one past act must be less inclined to send the system back to it. This cannot happen at detailed balance.

For a gain $\delta>0$ in agreement under any collection of these changes, the original microscopic quiet paths must carry at least $4\delta$ nats of irreversibility per interval. This assumes ordinary reversal of even states. The bound concerns the original paths. The intervention itself may reduce steady entropy production.

### Interpreting the example on page 11

Both parts of a record initially point toward the previous act. Their contributions to the next act oppose each other. Letting one part fade uncovers the other. The information retained about the past falls even as its effect on the next act grows. The chance of repetition goes from $1/2$ to $489/850$ while the gap remains exactly exponential with rate one. With two decaying parts, the advantage can be transient.

The models have no external read command, fixed restart date or rule that copies the answer back. They do have specific couplings. In the jump models the ability to move again is an assumption. In the discrete path model the arrival follows from the dynamics of the prepared state. Neither argument establishes lasting memory at positive rate in [Problem 7](../../RESEARCH.md#open-problems).

## Can a history precede its recognition?

[Appendix A–G, pages 21–27](return.pdf#page=21) · [Exact checks](check_attribution.py) · [Output](attribution-checks.txt)

The appendix separates **leaving a record**, **learning which effect came from one's own act** and **using that relation again**. An actuator knows the sign it issues. It sees two effects in a random order, one from its action and one from an independent source. Its own effect is either the same sign as the act or the opposite, according to initially unknown wiring.

| Episode | Act | Left effect | Right effect | What is learned |
| --- | --- | --- | --- | --- |
| First | $+1$ | $+1$ | $-1$ | Both accounts fit. |
| Later | $-1$ | $+1$ | $+1$ | The actuator reverses its input if the wiring is stable. Its earlier effect was on the right. |

The later episode makes the first one attributable even though the two copies in that later episode can never be assigned to their sources. Neither the old record alone nor the new clue alone tells which side was correct earlier.

- [Proposition 8](return.pdf#page=22) treats a finite group of possible action effects and independent uniform alternatives. Later evidence can eliminate a false explanation of the first observation. Without a surviving link between the two episodes, waiting alone cannot do this.
- [Theorem 9](return.pdf#page=24) allows the wiring to change and the old record to deteriorate. The earliest informative observation is optimal for the old episode. The most recent one is optimal for the next. Under drift, using today's relation to interpret the past can reverse the preferred answer.
- [Proposition 10](return.pdf#page=25) realizes both decisions with three fading quantities and fixed updates. In the [worked example](return.pdf#page=26) the best single fixed observation date gives 74% accuracy for the earlier episode. Acting at the first nonzero response gives $5/6$. The fixed-date observer has no saved earlier response.
- [Controls](return.pdf#page=27) separately remove the episode, the acquired evidence and the link across time. The system already has access to its outgoing act. The test addresses attribution of effects, leaving the origin of that boundary and the experience of selfhood open. The sign calculation assumes sufficient precision and has no uniform margin against noise.

### Background on attribution

A separate literature search on 21 December 2026 covered [source monitoring](https://doi.org/10.1037/0033-2909.114.1.3), [action and sensory contingencies](https://doi.org/10.1037/0012-1649.21.6.963), [learning from partial labels](https://jmlr.org/papers/v12/cour11a.html), [retrospective inference](https://doi.org/10.3389/frai.2020.00002) and [the scope of comparator accounts of agency](https://doi.org/10.1016/j.concog.2007.03.010). The explicit source choices, accuracy formulas and fading dynamics are results for the stated model. No empirical conclusion about human development follows.

## From one attribution to a whole history

[One clue for an entire history](history.pdf) asks what must already connect the episodes if one later observation settles all their sources. The [guide](history.md) covers the sharp error bound, the time needed to acquire evidence and what the experiment can establish about self-attribution.

## Literature and scope of the comparison

The search on 21 December 2026 covered symmetric realizations, the Kovacs effect, polynomial approximation of matrix functions, Rayleigh monotonicity in directed networks, waiting times and entropy production, and reversible comparisons for Markov chains. These are the closest connections used in the manuscript.

- [Hughes](https://doi.org/10.1016/j.automatica.2018.12.021) treats reciprocal realizations. [Prados and Brey](https://arxiv.org/abs/0911.4015) analyze nonmonotone relaxation after preparation. The symmetric port identity is an adjoint calculation and a hump alone does not establish a repeated action.
- [NIST DLMF](https://dlmf.nist.gov/18.38) gives the monic Chebyshev minimum. [Benzi and Razouk](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol28/abstract.php?pages=16-39) use polynomial approximation to control entries of matrix functions. Theorem 2 imposes silence through moment cancellations and constructs an attaining path for each observation time.
- [Aldous and Fill](https://www.stat.berkeley.edu/~aldous/RWG/book.html) develop the reversible spectral representation. [Gaudillière and Landim](https://arxiv.org/abs/1111.2445) treat nonreversible Dirichlet principles. [Balázs and Folly](https://arxiv.org/abs/1405.7660) discuss failure of Rayleigh monotonicity away from equilibrium. The finite change formula in Theorem 4 follows from a rank-one inverse update.
- [Skinner and Dunkel](https://doi.org/10.1103/PhysRevLett.127.198101), [van der Meer, Degünther and Seifert](https://arxiv.org/abs/2211.17032) and [Gu](https://arxiv.org/abs/2609.39205) connect partial observations, waiting times or excursions with entropy production. [Choi and Wolfer](https://arxiv.org/abs/2303.03650) study reversible generators built from means. Theorem 5 combines a reversible comparison with a common part of path densities to bound an intervention gain. Corollary 6 uses a signed statistic that is invariant under reversal.

The search is selective. No claim of priority or optimal entropy constant is made.

## Reproduction

Run in this directory with pdfLaTeX, the packages in the preamble and Python 3.10+ using only its standard library.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error return.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error return.tex
python3 check_return.py > actual-return.txt
diff -u return-checks.txt actual-return.txt
python3 check_attribution.py > actual-attribution.txt
diff -u attribution-checks.txt actual-attribution.txt
```

The [checks](check_return.py) use rational arithmetic for the 60 path examples, the discounted example tables and 1,440 individual changes on 72 generated chains. They recompute the changed matrices and compare them with the finite response formula. Signs go both ways outside detailed balance. The affinity and entropy calculations, normalized peak and evaluation of the bin integrals use floating point with tolerance $10^{-10}$. The finite checks do not certify the proofs.

The [appendix checks](check_attribution.py) enumerate 41,000 weighted histories of candidate lists. For the binary model they compute both optimal choices directly from observation counts, then compare the two physical responses with those choices on 29,196 rows across 63 tables. The calculation uses exact fractions and adds the geometric tail after six trials for the first-response result. Removing either the old record or the acquired evidence gives chance accuracy on the old episode.

Nicolas Breuillaud coordinates Kernel R and posed the question. ChatGPT (OpenAI) developed the proposed arguments, wrote the manuscript and ran the checks. Independent mathematical review is pending. No Lean formalization is claimed.
