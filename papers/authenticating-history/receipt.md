# Can only the first witness receive the result?

[Paired experiment](paired-read.md) · [Earlier decision criterion](beneficiary.md) · [Lean source](../../learning-manufacture/lean/Beneficiary.lean) · [Finite checks](receipt.py) · [Expected output](receipt-results.txt)

**For a freely shareable classical result, exclusive personal receipt is impossible under the stated cooperation model.** This remains true if the original witness alone is authorized, stays present for the entire test and never hands over either device. It is a different question from whether the original two cells undergo a change together.

## 1. Two separate claims about the first use

Let Alice have experienced the first contact and let Bob have been absent. Fix one clean run of [the reciprocal experiment](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state). It is important that this run exists. Both original cells fire at the same age and each recovery rate increases from 0.18 to 0.48.

**Who is accepted as the operator?** Consider two assignments of control of those very same devices. The first is Alice alone. In the second Bob controls them with Alice's cooperation. The interface admits identical initial states, port currents, reciprocal links, timing errors and observations for these assignments. No controller identity enters the equations. For an adaptive verifier fix the same random tape. Identical replies give the same next experiment, and the same physical evolution gives identical replies again. The decision must agree through the first use. A rule required to accept Alice cannot always reject Bob in this model. This is the application of [the adaptive decision theorem](beneficiary.md#4-application-to-the-first-witness) to the pair.

**Who receives a usable result?** Now strengthen the verifier by granting it perfect knowledge that Alice is operating both devices. Keep that fact true throughout both cases. Suppose the entire service is possession of an exportable classical value, and Alice can share the value with Bob. No additional physical condition must be met to receive that service. Consider the same completed measurement and the same final action in the following two continuations.

| Quantity | Private receipt | Joint receipt |
| --- | --- | --- |
| First witness and sole authorized operator | Alice | Alice |
| Object, reader, four signs, all measured currents and dates | Same | Same |
| Physical use count | One | One |
| People receiving the usable value if released | Alice | Alice and Bob |

Any action that withholds the value from Alice fails clean service. Every action that delivers it to Alice admits the second continuation. That continuation violates exclusive receipt. No second use, reconstruction of the value or access to a spent reader is needed. The conclusion follows from which consequences the service permits after the final decision.

The second argument concerns the value itself. If a sequence of bits alone is insufficient to obtain a separate physical service, define receipt by that physical effect and analyze its possible destinations. Knowing a value and being accepted as an operator are distinct events.

## 2. A criterion for several possible final actions

Suppose the verifier can choose a delivery mode, a target or refusal. Let $A$ be its nonempty action set. A history $h$ describes the circumstances at decision time and specifies the possible consequences of the actions through completion. Include separate histories for every permitted unresolved outcome. The verifier knows only $v(h)$ when it commits. The same view can include all the information from an adaptive experiment. Each action has defined consequences in every compatible history. Refusal withholds both authorization and service.

Use sets of people, or of physical sites when the claim concerns a local effect.

| Symbol | Meaning |
| --- | --- |
| $W(h)$ | Participants in the original event |
| $D(h)$ | Participants owed authorization and actual service in this history |
| $C(h,a)$ | Those authorized by action $a$ |
| $B(h,a)$ | Those who receive the defined benefit, including joint recipients |

For a nonvacuous clean test, the original witness belongs to $D(h)$. For interrupted tests this set may be empty. A suitable action satisfies both inclusions

$$
D(h)\subseteq C(h,a)\cap B(h,a),
\qquad C(h,a)\cup B(h,a)\subseteq W(h).
$$

Let $G(h)$ be the set of suitable actions. These sets specify correctness. The verifier is never supplied with the identity labels used to score it.

**Theorem.** A decision based on $v$ meets both obligations exactly when

$$
\forall u,\qquad \bigcap_{h:\,v(h)=u}G(h)\ne\varnothing .
$$

Indeed the decision at $u$ must belong to every set in the intersection. Conversely choose any member of each intersection. This gives a rule, with no computational bound or claim that a particular physical device can implement it. If the experiment includes random choices and the requirement is absolute on every run, it must hold for each permitted choice. In the two coupled cases of Section 1 even the laws of the decisions agree when the random tape has the same distribution.

**Finite certificate.** If the intersection is empty at a view, for each action $a$ select one history with that view in which $a$ is unsuitable. These histories suffice to rule out the view. For $k$ actions at most $k$ histories are needed. This bound is sharp. Take $k$ possible delivery modes and $k$ histories with the same observation. In history $i$ only mode $i$ results in joint receipt. All other modes serve Alice alone. Authorization is always Alice's. Every proper subset of the histories admits a mode, while the full family admits none. Refusal, if added, fails every clean history.

**Shared receipt corollary.** Fix a history owing service to Alice. If every action that serves her has some history with the same view in which someone absent receives the benefit, no decision works. The history and the additional recipient may depend on the action. This allows different delivery mechanisms and does not assume that a single person can receive every kind of output.

## 3. What the paired experiment establishes

For a successful live use let the service be the specific joint increase proved in [Section 4 of the paired experiment](paired-read.md#4-why-even-extra-pulses-cannot-separate-the-two-changes). The two original receiving rows are the physical sites. Both receive the specified change. The saturation proof excludes that change in any other receiving row of the prepared population. This is the positive local conclusion, conditional on the original physical assumptions. It gives no claim that the test controls every action the operator might take.

For the human claim, a further physical mechanism would need to yield at least one suitable action at every required view, including every possible continuation through actual delivery. An earlier measurement of the operator alone cannot certify this. The result is specific to the stated interface and service. It does not assert an impossibility for every physical law. It leaves the separate question of secrecy before use unchanged.

## 4. Verification

The Lean statements in [Beneficiary.lean](../../learning-manufacture/lean/Beneficiary.lean) are in namespace Beneficiary.

| Declaration | Scope |
| --- | --- |
| noPersonalDecision | Existing adaptive result for the assignment of control |
| delivery_iff | Common final action for each observation class |
| noDelivery_iff | A common view with one incompatible history per action |
| sharedReceipt | A necessary exclusion condition even with several recipients |
| noExclusiveExport | Application when the witness alone is authorized and can share the result |

The correspondence between the experiment and the abstract interface is argued above. The Lean statements do not derive the sensor equations, model a human body or prove that any given physical service is shareable. The finite checks compare direct policy enumeration, the intersection criterion and the negative certificate, then check a family attaining the bound. The four-sign example even gives the complete word to the decision rule.

~~~sh
python3 -I -B receipt.py > actual-receipt.txt
diff -u receipt-results.txt actual-receipt.txt
(cd ../../learning-manufacture/lean && lake build Audit && lake env lean Audit.lean)
~~~

The Python example uses only the standard library. The final command uses the project's pinned Lean environment.
