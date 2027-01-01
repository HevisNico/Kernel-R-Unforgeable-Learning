# Who receives the first use?

[Lean proof](../../learning-manufacture/lean/Beneficiary.lean) · [Finite checks](beneficiary.py) · [Expected output](beneficiary-results.txt) · [Physical construction](circulation.md) · [Equal access, page 7](read-once.tex#L267-L285)

Suppose the first witness gives a second person every classical record and continues to cooperate. The station can still require the right four signs, measure the original disk and spend the first successful vote. Can it also require that the person benefiting from this action was there at the first event?

**For the interface in this PR the answer is no if control can change without changing the physical inputs.** Even on the first attempt, the acceptance probabilities of the two assignments of control then agree. This note separates the positive guarantee for the body from the additional condition for a person. It gives an exact criterion for adaptive tests that may consume what they measure.

| Obligation | Evidence in the current model |
| --- | --- |
| The proposed signs match the actual first ports | Four direct cell votes |
| The action goes to the first disk | A signed circulation bound and delivery at the measured body |
| At most one effective action occurs | A necessary central gain increase for a positive vote |
| The word stays secret | No such premise or conclusion in this experiment |
| The first human witness alone can benefit | Unresolved by those signals, even with unlimited computation |

## 1. What can be proved about the physical action?

Within one run let a visit i have a joint vote, a signed score z and predicates for the original disk, the right word and a clean first test. These are mathematical descriptions of a run. The station reads only the votes and the score. It acts when all four votes pass and $z>c$.

The [cell argument](circulation.md#6-the-four-cell-votes-and-the-local-decision) gives three facts. A clean first visit by the original disk with the correct word gets all four votes. Joint votes imply the correct word. Joint votes at visits i and j imply $i=j$. The last two facts allow the admissible extra pulses of that argument.

With the right word, put $a=341/384$ and $b=177/500=0.354$. The [write and eight-probe estimates](circulation.md#5-eight-point-readings-despite-the-transported-vorticity) imply that an additional scalar readout error of absolute value at most $e\ge0$ leaves

$$
z>a-b-e\quad\text{for the original disk},\qquad
z<b+e\quad\text{for the other disk}.
$$

**Local delivery theorem.** Any cutoff $b+e\le c\le a-b-e$ gives clean first service, excludes every action on the other disk or with a different word, and permits at most one action. Indeed, positive votes fix the word before either score inequality is used. The lower inequality puts a clean visit above the cutoff. The upper inequality excludes the other disk. Two actions would require two joint votes. As in the physical construction, the action must reach the measured disk.

**Sharp margin for these intervals.** A classifier of the score alone exists for every value in these two open intervals exactly when

$$
e\le\frac{a}{2}-b=\frac{8641}{96000}\simeq0.0900104 .
$$

At equality, $c=a/2=341/768$ still works because the two bounds are strict. Above it the midpoint itself is compatible with both intervals. No shape of decision region can classify that same number both ways. This is optimal for the supplied bounds. It makes no claim that every point of the intervals occurs in an Euler flow.

The original cutoff $1/2$ remains valid with extra error up to $1633/48000\simeq0.0340208$. The midpoint offers more tolerance for an additional readout error. The earlier experiment is unchanged. Neither cutoff gives any tolerance to a change in **who receives the benefit**.

## 2. The decision must cover delivery

Take the verifier's last view v before it commits to an action. Include the effects of earlier questions, the acquisition record available to the verifier, its stored state, and any fixed random tape. Consider every permitted continuation through **actual delivery**. If the recipient can change in that gap, include each possibility, even when the recipient at the time of the last measurement was known exactly.

Let L be the histories in which service is required and F those in which it is forbidden. For example, an interrupted test may carry no availability obligation. With observation map V, a decision meeting both requirements exists exactly when

$$
V(L)\cap V(F)=\varnothing .
$$

Necessity follows because one input cannot have opposite decisions. For sufficiency, the largest safe rule grants v precisely when no forbidden history has that view. It grants every required history under the displayed condition. This is an existence criterion. An implementation also needs to evaluate the rule.

The first event is held fixed here. This differs from asking which of several compatible pasts occurred. Even a perfect record of the event would not by itself determine the beneficiary of a later action.

## 3. Exact criterion for adaptive, possibly destructive tests

A verifier can choose the next experiment after each answer. To account for a consumed reading, use a state s that includes any necessary history and outstanding service obligation. Let $B$ be the set of states compatible with the observations so far. The physical law $T(s,q,r,t)$ says that probe q can yield reply r and successor state t. It may encompass an entire timed experiment. Update by

$$
B_{q,r}=\{t:\exists s\in B,\ T(s,q,r,t)\}.
$$

Specify for each state whether refusal is prohibited (service required) and whether serving is prohibited (a forbidden delivery is possible). Both prohibitions may apply if a last handoff is unresolved. A verifier may not erase its original service obligation just by choosing a destructive probe. Include all allowed cooperation, copying and subsequent physical access in the state transitions. Treat timeouts as outcomes. At each state and probe there must be a possible outcome, including an explicit failure for an unavailable operation.

A justified decision tree can serve if B has no forbidden state, refuse if B has no required state, or ask a probe with a justified subtree for every reply. An impossible reply gives the empty set and needs no special handling. Require a well-founded tree, so each branch ends. No fixed common bound on depth is built into this definition.

**Dual criterion.** There is no such tree from $B_0$ if and only if a family $\mathcal C$ of sets contains $B_0$ and has both properties below.

1. Every member B contains a required state and a forbidden state.
2. For every member B and every allowed probe q, some reply r has $B_{q,r}\in\mathcal C$.

For the first direction, collect all sets from which no tree exists. A set missing either obligation would have a valid immediate decision. If some probe had a tree after every reply, placing that probe above those trees would give a tree from the set. This proves both properties. Conversely, induction on a proposed tree excludes the family. Neither leaf is possible on a member, and at an internal node the second property gives a child to which the induction hypothesis applies.

For a finite state set, mark every set admitting an immediate decision at depth zero. At each round mark all remaining sets having a probe whose possible successors were marked in earlier rounds. First marking gives the minimum worst-case number of probes. Once no new set is marked, the unmarked sets form the family above. This adapts the classical [subset construction for games with imperfect information, Section 3.1](https://lsv.ens-paris-saclay.fr/~doyen/papers/Algorithms_for_Omega-regular_Games_of_Imperfect_Information.pdf) to delivery obligations. See also [Kushik et al. on adaptive finite-state experiments](https://doi.org/10.1007/s10009-014-0357-7).

## 4. Application to the first witness

Fix one clean enrolment, its actual four signs, and the same original disk at the first return. Allow two cases from this point on.

* The first witness controls the returning disk and is the beneficiary.
* A person absent from the first event is the beneficiary. The first witness shares all classical records and cooperates in operating the same disk.

The initial physical state s can include the entire fluid, the disk paths so far, the exact cell coordinates and any trusted record of the first event. Write $(s,1)$ and $(s,0)$ for the two resulting cases. The bit is a proposition about the world, never a credential given to the verifier. We may hold the assignment fixed throughout the test.

The [native cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) take currents as inputs. The [four views](circulation.md#2-four-views-of-a-single-motion) depend on the material velocities. The force depends on the gains. The eight readings depend on the fluid velocity, and the local action tests the disk and the votes. None of these takes the identity of a remote controller as an argument. If those two assignments of control allow the same physical operations, the common part of their law is

$$
(s,i)\ \xrightarrow{q,r}\ (t,i)\quad\text{whenever } T(s,q,r,t),\qquad i\in\{0,1\}.
$$

It suffices that this common law allows at least one successor for every probe at every reachable paired state. Either assignment may allow further operations. Restricting to the common runs is valid because the claimed guarantee must hold on every allowed run.

**Personal exclusion theorem for this interface.** Take the family of all sets containing both $(s,1)$ and $(s,0)$ for some s. Each such pair has opposite obligations in the test of personal entitlement. Any probe has a common response and physical successor t, so the successor set still contains both $(t,1)$ and $(t,0)$. The dual criterion rules out every justified decision tree. This also covers a probe consuming all remaining opportunities. One does not need to use the object a second time.

**Randomness.** For a strict guarantee on every execution, fixing the verifier's random tape already suffices. For a probability statement, use the stronger condition that the two cases admit the same joint stochastic law for the physical responses under a common policy. Couple the tapes and physical noise. Identical prefixes give identical next probes, replies and stopping decisions. Hence, even with no uniform bound on the number of rounds,

$$
\Pr(\text{grant to original witness})=\Pr(\text{grant to other beneficiary})=p
$$

on these paired experiments. Legitimate non-grant and forbidden grant probabilities sum to $(1-p)+p=1$. Perfect service forces the same unit grant probability in the other case. A merely possible common reply would be insufficient for this probability equality.

**Scope.** The bit can be omitted for the question about which disk receives the local action. The two disks have separated score ranges. For a person, the current model leaves the control assignment free. The theorem does not rule out a different physical law connecting the beneficiary to the first experience. Such a law would have to yield a justified decision tree all the way through delivery. An assertion that the original witness cannot transfer the role would simply assume the missing property.

## 5. Why the number of fresh readings matters

The four-view motion in the [circulation experiment](circulation.md#2-four-views-of-a-single-motion) admits nine oriented words. Five have positive product and four have negative product. Consider a narrower observation rule, for this example only. Prepare several independent four-cell banks by sending the actual four first pulses to each bank. On a clean test each fresh bank returns only whether the entire proposed word matches. Use each bank just once. There is no fluid readout or access to individual votes in this example.

Every pair of different words can be separated by one proposal, by asking for one of them. Deciding the product for an unknown word nevertheless requires **four fresh banks** in the worst case. Three negative answers can remove at most three words, leaving both products possible. Testing all four negative-product words suffices. More generally, if m and n candidates remain in the two classes, the minimum is $\min(m,n)$. This lower bound treats the readings as consumable. With four separately visible votes on a clean bank, one proposal determines every sign by whether the corresponding vote agrees. Then one bank suffices whenever both products remain possible.

The finite checks evaluate both rules on all 512 subsets of the nine words. They also check 256 sets of body, beneficiary and fresh or spent phase in a simplified example where a perfect body observation is granted from the outset. That example tests the decision logic independently of the fluid proof.

## 6. Reproduction and proof boundary

The Lean module [Beneficiary.lean](../../learning-manufacture/lean/Beneficiary.lean) shares the Audit target in the [package](../../learning-manufacture/lean/lakefile.toml) and the [axiom audit](../../learning-manufacture/lean/Audit.lean).

| Declaration in namespace Beneficiary | Scope |
| --- | --- |
| separation | Exact condition for a fixed observation map |
| excludes and noDecision_iff | Induction on decision trees and the converse obstruction construction |
| noPersonalDecision | No justified tree for the two assignments under a common total physical law |
| scoreTolerance | Sharp extra error for the two open intervals over the reals |
| localDelivery | Clean service, soundness and single use from the explicit premises in Visits |

The mapping of physical laws to these premises, the coupling of probability laws and the fluid and cell estimates are mathematical arguments outside the Lean module. The module supplies no human identity sensor.

From the repository root, with the pinned Lean and Mathlib environment installed, run

~~~sh
(cd learning-manufacture/lean && lake build Audit)
~~~

From this note's directory, run the independent finite examples with Python 3.10+ and the standard library.

~~~sh
python3 -I -B beneficiary.py > actual-beneficiary.txt
diff -u beneficiary-results.txt actual-beneficiary.txt
~~~

ChatGPT assisted with this note, the formalization and the finite checks.
