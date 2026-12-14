# Reading enough to choose one safe deletion

**Author** — Nicolas Breuillaud

*Research note for review. Free-order M2. No repair is supplied.*

There are [valid recordings](../../safe-deletion/README.md) with a **unique repair** on which choosing even one safe blocked lesson takes superlinear reads if the algorithm has sublinear working memory. It may read any lesson at each step, revisit it later, and use randomness. All supports are explicit. The claim concerns a time–space tradeoff. It leaves P versus NP open.

**General adaptive programs.** A [quartic construction](quartic/README.md)
gives the following bound on a separate sequence of templates for
$1\le S=o(L)$ and any fixed positive advantage over $2/3$.

$$
 T=\Omega\left(L\log(L/S)\right).
$$

The [odd-cycle version](quartic/README.md#5-safe-deletion) gives
this order above $1/2$ on a family depending on the advantage.
The same proof gives a [uniform Boolean problem](quartic/forms.md#3-an-explicit-boolean-problem)
with one bit per probe and a single final output. Neither result
requires a hypothesis on query counts or stability. The
[earlier cubic argument](cubic/README.md) gives a factor of
$\log(L/S)/\log\log(L/S)$ over a scan on different templates.

The [two-colour partition](profiles/colouring.md) gives an additional
[logarithmic bound](profiles/README.md) when $D$, the average retained
information plus one and the joint entropy of the physical read counts
conditional on the random tape, is $o(L)$. At constant advantage the
bound is $\Omega_\epsilon(L\log(L/D))$. Adaptive order is allowed.
For the quadratic family, the bound below applies when the
counts are unconstrained. The
[Cauchy form bound](profiles/cauchy.md) removes the count condition
for a separate model in which each probe returns a large field element.

## Statement

Let L count lessons, including the final singleton. A probe returns one whole support at a specified position of the reference order. Give the algorithm a clock and at most $2^S$ states per step. A state may choose any address and the transition may be an arbitrary function of the returned support. Randomness gives a distribution of such layered programs. Count worst-case probes T. The output is a lesson index. Any invalid answer counts as a failure.

For the quadratic construction there is a sequence of fixed templates of length L tending to infinity with the following property. For each fixed $\epsilon>0$, $1\le S=o(L)$, average success at least $2/3+\epsilon$ on the template's uniform input requires

$$
T = \Omega_\epsilon\left(L\sqrt{\frac{\log(L/S)}{\log\log(L/S)}}\right).
$$

This includes algorithms that guarantee the same success on every instance. For $S\le L^{1-\gamma}$ with constant $\gamma>0$, the factor over a linear scan is at least of order $\sqrt{\log L/\log\log L}$. With a constant number of scans' worth of adaptive reads one needs $\Omega(L)$ bits. L counts records. A conventional binary representation of their port identifiers can take $\Theta(L\log L)$ bits.

The algorithm may know the entire template, its decoder, the varying positions and which three switches to use. It can even be given direct random access to the underlying trits. It gets no preprocessing of the particular input for free. Every reference writer except the last is a pair. Conflicts among blocked lessons form disjoint pairs, with both members of size two.

The baseline $2/3$ is attainable on this family without reading anything. Pick one of the three known switches uniformly. Exactly two can be deleted. **The bound covers every possible safe answer**, including auxiliary lessons and choices outside the switches.

## How much information must actually be retained?

There is a stronger distributional conclusion. Let X be the uniform trit word, R all independent coins of the algorithm, and $Z_t$ the entire persistent state after read t, including any data-dependent control information. The clock and fixed template are free. Use a fixed horizon $T\ge1$, retaining at most the output after early termination. Put

$$
A=1+\frac{1}{T}\sum_{t=1}^T I(X;Z_t\mid R).
$$

For $A=o(L)$ the same bound holds with A in place of S, even with no limit on the number of possible states. Conditioning on the full random tape is part of the definition. This counts information carried from one read to the next, including the repeated cost of retaining the same bit. It does not measure encoded program size or the number of bits in a single message.

**In linear time the required cumulative information is $\Theta(L^2)$** for constant advantage on this family. To see the lower bound, pad a linear schedule to a fixed linear horizon using just the output after stopping. This adds at most $O(L\log L)$ bit-steps. An $o(L^2)$ subsequence would have sublinear average information, contradicting the read bound. Each state carries at most $H(X)=O(L)$ bits about X, so a linear number of steps must each retain a linear amount on average over inputs and coins. The upper bound follows by reading the trits once, storing them and evaluating the answer in the unrestricted final transition. This upper bound concerns the fixed template model.

## How the pieces fit

1. [Linear-size arithmetic](quadratic.md) gives a fixed ternary quadratic form with high rank across all sufficiently large disjoint coordinate sets. It has a circuit with O(n) gates on n trits. The circuit is selected by an existence argument and may be hardwired in the algorithm.
2. [Adaptive reads](partition.md) shows that a short small-memory program has essentially no advantage at naming a value **different** from this form. It can choose its next address based on everything retained so far. The proof uses disjoint rectangles, so an input on which the algorithm errs is counted only once. The [information bound](information.md) replaces the state count by the entropy of selected boundary states.
3. The compiler below turns each of the $3^n$ input words into an ordinary recording with $L=\Theta(n)$ lessons. Every probe costs at most one trit query and the answer translates without any further queries. The circuit and decoder are public. The three-way reduction is lossless at the level of optimal success probability.

[Related work and scope](comparison.md) compares the partition argument to Beame, Saks, Sun and Vee, including a separate implication for their explicit Boolean function. The finite checks exercise the constructions. They cannot establish an asymptotic lower bound.

## A local translation with a unique repair

Use [wiring.py](wiring.py). The input is a fixed straight-line circuit over the field of three elements, using addition and multiplication. It computes a trit $f(x)$. Compute three predicates, one per output value. In each predicate, represent a trit by three Boolean indicators. For an operation introduce a Boolean 3 by 3 table whose row sums give the left indicators and whose column sums give the right ones. Sum the cells with the same result to obtain each output indicator. These are integer sums with Boolean partial values. Exactly one cell is selected and all internal signals are unique. Test that the final rail for the predicate equals one.

A trit is a residue modulo three. The inner bit system uses a unit, a zero forced by $1+0=1$, and equations $a+b=c$. For input h the three equations are $z_{a+x_h}+0=c_a$ for $a=0,1,2$ with indices modulo three and $(c_0,c_1,c_2)=(1,0,0)$. They force the indicators of $x_h$.

### Three switches

Take a global unit U and require

$$
d_0+d_1=p,\qquad p+d_2=U=1.
$$

For predicate i let j and k be the next two indices cyclically. Replace every bit y by a pair of positive signals. Impose

$$
y^+ + d_k = y^- + d_j,\qquad 1_i^+ + d_k = U,\qquad
a^+ + b^- = c^+ + d_k.
$$

Use the first equation per bit, the second once per branch and the last per gate. Both sides of every equation must be at most one. Under $d_i=1$ the copies agree and implement the predicate. Under $d_j=1$ all plus copies are one and all minus copies zero. Under $d_k=1$ the pattern reverses. These inactive patterns satisfy all the equations independently of x. Exactly one switch can yield a repair, namely $d_{f(x)}$, and every internal choice is then fixed.

### Physical supports

At a port owned by an original writer, its displacement bit is the sum of the incident blocked activation bits in a repair. This is just the exact-cover equation for that port. Use a fresh writer pair for each equality of sums. One port receives the alternatives of the left side, the other those of the right side. The common value is the displacement of the pair, so it creates no blocked target.

Attach every signal occurrence to its equation port by a blocked pair whose other port belongs to a fresh private writer pair. Put a blocked copy on the remaining private port. Tie consecutive such copies of the same signal by giving them opposite ports of another fresh writer pair per link. The interior copies have size three. At these private and link ports there is only one blocked alternative, so all copies of the signal agree. A further occurrence of U attaches to the port of the final singleton D and forces U after D is lost.

Play all writer pairs first, then all blocked supports, then D. Even the U occurrence at D is blocked on its private port. Distinct private ports and the separate equation and link ports give distinct supports. A port has at most three incident lessons. Collisions occur only at two-term equation ports and each participant is a pair with just that collision. The construction permits fixed permutations of the ports, writer pairs and blocked supports.

### Why one read stays local

Build the order for the all-zero word once. For each input h in each predicate, rotate the equation endpoints of the three blocked pairs carrying $c_a^+$ so that occurrence a goes to the equation for rail $a+x_h$. Keep the private endpoints, the copy paths, all writer pairs, every lesson index and all other incidences fixed. This implements the three input equations above. Each trit affects exactly nine positions. Each of those positions depends on just that trit. A table of three possible supports for each varying index is part of the template. The same locality holds for the alternatives at a particular port.

Label all copies of a plus signal by j, all copies of a minus signal by k, each switch by its own index, and p and U by zero. Every blocked lesson of label i writes whenever branch i is selected, including the rotated occurrences. The index-to-label map never changes with x. On a unique repair a deletion is safe exactly when its lesson does not write. Therefore any successful answer decodes to a trit different from $f(x)$. Conversely any such trit gives a safe switch. If the interface returns a support instead of an index, a fixed lookup also suffices. Each rotated pair has a permanent private endpoint identifying its occurrence.

Thus a program for the recording yields an avoidance program on n trits with the same number of layers and states. Simulate a constant support locally or query the one trit on which the requested support depends. Map invalid outputs to an arbitrary trit. This can only increase the avoidance success. In the other direction one of the varying positions reveals each requested trit. The circuit has O(n) gates and the wire translation has linear overhead, giving the stated substitution of L for n.

## Reproduce the finite checks

Run from this directory with Python 3.10+ and assertions enabled.

~~~sh
python3 -B check_reads.py
python3 -B check_partition.py
(cd cubic && python3 -B check_cubic.py)
(cd quartic && python3 -B check_quartic.py)
~~~

[Recorded output](results.txt) covers all assignments to four small templates. The first script calls the repository Recording validator. It uses only exact-cover propagation on the physical ports for the three switch cases and the no-switch case. It fails on an unresolved case. It checks every blocked index against the unique cover and compares the varying supports across words. The second script checks the disjoint decomposition and prediction identity on an adaptive example and enumerates a small matrix distribution by exact convolution.

The [cubic checks](cubic/results.txt) include the two-tree estimate
on a small example and a physical M2 test for a cubic monomial.
The [quartic checks](quartic/results.txt) test four translated words,
two ways of selecting blocks and all 81 inputs to a four-trit circuit.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
