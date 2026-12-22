# Remembering enough to choose later

**Kernel R · 21 December 2026** · For independent review

[Paper, 18 pages](choice.pdf) · [LaTeX](choice.tex) · [Finite checks](check_choice.py) · [Recorded output](choice-checks.txt) · [Previous paper](change.md) · [Back to the series](README.md)

After a memory loss, a device can still reach every destination. Ask for the destination a little later and it fails. What has the device lost?

## The two-route test

On [page 3](choice.pdf#page=3) each use of a route reverses one hidden setting. Before the device moves, its controller has to choose a reference route and decide whether to reverse the other route temporarily. The controls then lock. Any route matching the reference will work.

- Name the route before locking. The controller simply uses it as the reference. This works for either destination with no record.
- Name it after locking. To keep both routes ready, the controller needs one bit about the past. It must know whether the two settings agree.

The bit can be maintained by toggling it after every act. Under the experiment on [page 5](choice.pdf#page=5), the updated record gives no information about which act just occurred. It is still sufficient to keep every next choice open. A clock carrying the same distinction would be another source of memory.

## A test for any finite task

The important constraint is a shared preparation that can no longer be revised when the goal arrives. A plan includes that preparation and a continuation for every possible goal. Score it as successful at a given history only if **every goal** remains achievable against all allowed outcomes.

Draw a plan independently of the past. Let $v$ be the greatest probability of success that any distribution over plans can guarantee at every history. Assume every history admits at least one successful plan. If a writer can see the history and retain a plan, the least worst-case mutual information between history and plan needed for certainty is

$$
\log_2(1/v).
$$

[Theorem 9](choice.pdf#page=14) gives the full formula for a required probability of success. The writer can randomize. The guarantee applies at each history. The information cost takes the worst case over distributions of histories. A one-time record may require more physical bits. [Corollary 10](choice.pdf#page=16) recovers the formula in bits per device when a joint record must support any one of many devices selected later.

Repeat the calculation allowing a separate preparation for each goal. The difference between the two optimal costs measures how much information is due to the timing of the decision. If the device can prepare after learning the goal, the difference vanishes.

## Reading guide

| Pages | Result | What to check |
| --- | --- | --- |
| [2–4](choice.pdf#page=2) | Proposition 1 and Theorem 2 | For the switch, keeping $k$ routes open costs $k-1$ bits even if the device selects the set using the record. |
| [5–6](choice.pdf#page=5) | Propositions 3 and 4 | Repeated actions update the record. The ability to prepare for any adjacent pair on a chain already requires the comparisons for the whole chain. |
| [7–10](choice.pdf#page=7) | Lemma 5 and Theorem 6 | After erasure, group routes whose pairwise differences are still known. The biggest group gives the largest guaranteed choice. Both sharp extremes are attained at every surviving value for a specified erasure pattern. |
| [11](choice.pdf#page=11) | Proposition 7 | Here the error allowance is **per route** in one deterministic setup, conditional on the surviving record. Theorem 9 separately scores the probability of keeping the **entire set** open. |
| [12–13](choice.pdf#page=12) | Theorem 8 | For five or more routes, optimal protection against the loss of any one bit forces a common reference in a minimal record. Four routes admit exceptions. |
| [14–16](choice.pdf#page=14) | Theorem 9 and Corollary 10 | The lower bound uses the product of the marginals. One choice of writer gives the upper bound for every history law. |
| [17–18](choice.pdf#page=17) | Interventions and related work | Change the timing, remove a comparison and restore it. Test the original controller and the best rule compatible with the remaining evidence separately. |

## Comparing equal losses

Two minimal records keep all 128 routes open with 127 bits. Erase the first three bits. Each record retains 124 bits of information under uniform relative settings. With one representation, 125 routes can still be offered together with certainty. With another, only one can. Every individual route remains possible if requested before preparation. These are sharp examples for the specified switch.

The common reference is an organizational consequence of a particular robustness requirement. Nothing in the model identifies it with a conscious self. The general timing test shows how memory can preserve the ability to decide later. It does not settle the evolutionary origin of memory.

## Background and verification

The comparison includes [preference for flexibility](https://ideas.repec.org/a/ecm/emetrp/v47y1979i3p565-77.html), [empowerment](https://doi.org/10.1371/journal.pone.0004018) and [interventions on useful correlations](https://doi.org/10.1098/rsfs.2018.0041). The general bounds use standard entropy, finite minimax and covering arguments. See [page 18](choice.pdf#page=18) for sources and research roles. No priority claim is made.

Use pdfLaTeX with the packages in the preamble and Python 3.10+ with its standard library.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error choice.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error choice.tex
python3 check_choice.py > actual-choice.txt
diff -u choice-checks.txt actual-choice.txt
```

The checks include all 40,320 representations for four routes, an enumeration of representations with optimal single losses through six routes, and all 343 feasible three-history, three-plan success tables. The last test uses exact rational minimax witnesses and floating-point logarithms with tolerance $10^{-12}$. Independent mathematical review is pending. No Lean formalization is claimed.
