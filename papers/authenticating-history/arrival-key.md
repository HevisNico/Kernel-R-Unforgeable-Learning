# A 256-bit key when both earlier recordings are public

[Python implementation](contact_key.py) · [Verification program](check_arrival_key.py) · [Results](arrival-key-results.txt) · [Earlier experiment](contact-key.md)

**Claim for review.** Under the source and observation assumptions below, the new key has perfect information-theoretic secrecy before use. The observer may have both original recordings, the old output, all downstream cell data, all the unlabelled arrival times and the complete timing assignments in any 13 of 50 groups, chosen adaptively. For each accepted observation of positive probability, each of the $2^{256}$ keys has exactly the same probability.

This requires a **new physical observation at first contact**. The private information is the assignment of times to labelled inputs. The earlier two recordings alone determine their old key. No deterministic computation on those public recordings alone can make it secret again.

## What changes during acquisition

Use the same 401 named cells and the same two input formats as in the [earlier experiment](contact-key.md). Fix the physical labels and wiring before the event. Cells 0 through 399 participate in 50 consecutive groups of eight. Cell 400 participates only in the original protocol.

1. In front of each of the first 400 cells, a private reader observes the tick of the first incoming event and its direction. It preserves the assignment of the tick to the physical label. All eight ticks in a group must be distinct. A tie refuses the episode.
2. A new input stage holds the direction and sends the corresponding canonical pulse to the cell on a fixed public schedule, independent of the tick. It does this for both possible directions. The original charge sampling and later excursions take place downstream. The timing reader thus sees information that the cell need never store. This stage is a proposed addition to the experiment. The existing cell equations do not implement it.
3. The downstream charge pairs and later onsets may both be copied in full. Even the sorted list of ticks for each group may be published. Keep the correspondence between ticks and labels private. A direction or other marker attached to each tick can disclose part of that correspondence, so the public lists contain just times.
4. Derive a single key. Keep the timing share, the labelled map and the result out of logs. No reuse across episodes is covered.

For example, the same public times $2,19,36,\ldots,121$ could correspond to labels in order $0,1,\ldots,7$ or $0,1,\ldots,5,7,6$. The downstream directions can be identical. In this example the two orders give distinct private symbols.

The information comes from the incoming event order at the new reader. If an instrument simply adds predictable labels to a sorted list, it supplies no private entropy. A physical reader, a verified source of order variation and a secure boundary around the timing path are **not supplied** by this repository.

## Exact observation model

Let $V$ contain the complete old charge and onset recordings, the old key, calibration, all downstream observations, the public timing lists and all other available side information before group disclosures. Condition on accepted acquisition, including both earlier rank tests and all timing checks. Within each group let $\Pi_i$ denote the permutation of its eight labels in order of arrival.

**Source assumption.** Conditional on $V$ and acceptance, the vector of 50 permutations is uniform on $(S_8)^{50}$. Equivalently, its conditional law is invariant under every independent relabelling within groups. For continuously valued side information these conditions and conclusions hold almost surely.

One sufficient model uses independent identically distributed ticks within each group, independent across groups and independent of all directions and downstream noise, with no side channel except the groupwise sorted times. The distributions can differ between groups. Given distinct sorted values all assignments have the same product probability. This argument works with discrete ticks. It needs no infinitesimal measurement. The magnitude of the refusal probability from ties depends on the source.

The observer can ask for the full tick assignment in up to 13 distinct groups. Each choice can depend on $V$, previous replies and independent coins. Let $D$ include the questions, replies, the stopping decision and the observer's coins. This model does not permit unbounded extra functions of the private assignments, access to the key in memory, or active changes to the reader.

## Derivation

The code implements the following fixed conventions.

1. For group $i$, take the zero-based lexicographic rank of $\Pi_i$ on local labels $0,\ldots,7$ and reduce it modulo 128 to get $u_i$. There are $8!=40{,}320=315\cdot128$ permutations. Every seven-bit value occurs exactly 315 times. There is no incomplete block to reject.
2. Use the field $F=\mathbb F_2[t]/(t^7+t+1)$, with the low bit representing the constant term. Use points $a_i$ encoded by integers $1,\ldots,50$ in group order. In this field compute

$$
z_j=\sum_{i=1}^{50} a_i^j u_i,\qquad 0\le j<37.
$$

3. Pack $z_j$ at bit position $7j$, keeping the low 256 of the resulting 259 bits. Call the resulting 32 big-endian bytes $P$. The key is

$$
K_{\rm new}=P\oplus K_{\rm old}.
$$

Here $K_{\rm old}$ is treated as public episode data. XOR binds the output to the earlier calculation by a public translation. It provides no authentication of these data. All 256 bits of conditional secrecy in this claim come from the private timing assignment.

## Proof of perfect secrecy

Fix $V$ and one possible transcript $D$ exposing $d\le13$ groups. Once the observer's coins and earlier replies are fixed, its next choice gives no additional constraint on any group it has not queried. The same holds for stopping. Consequently the remaining $50-d$ permutations are still independent and uniform. Their symbols are independent uniform field elements.

At least 37 groups remain. Choose any 37 and fix even the assignments in all other groups. The contribution of the chosen symbols to the 37 output coordinates is a square Vandermonde matrix. Its determinant is a product of differences of distinct field elements, hence nonzero. The map is a bijection. The already fixed groups contribute a constant translation. The 259 output bits are therefore exactly uniform. Each 256-bit string has eight preimages under truncation. Translation by the known earlier output preserves uniformity.

Equivalently, each proposed key has exactly

$$
8\cdot315^{37}\cdot(8!)^{13-d}
$$

compatible private assignments after the transcript. The count is independent of the key. Thus, writing $A$ for acceptance,

$$
\Pr(K_{\rm new}=k\mid V,D,A)=2^{-256},\qquad H(K_{\rm new}\mid V,D,A)=256\text{ bits}.
$$

The observation and the new key are independent in this experiment. Unlimited computation cannot improve the probability of one correct guess. A list of at most $q$ candidates based on the same record contains the true key with probability at most $\min(1,q/2^{256})$. This is a statement before any use of the key or access to a service that tests guesses.

**Sharp threshold for these inputs.** If 14 complete groups are revealed, 36 permutations remain. With the public view fixed there are $(8!)^{36}$ equally probable assignments. Since $8!=2^7\cdot315$, this integer is divisible by $2^{252}$ but not $2^{256}$. No deterministic procedure that uses every one of these assignments, with no further rejection and no extra secret, can partition them equally among $2^{256}$ outputs. The threshold concerns exact uniformity under this source and acceptance rule. It does not imply full disclosure at group 14.

**What if the source is imperfect?** Suppose the joint law of the public record and assignments, conditional on acceptance, is within total variation distance $\epsilon$ of the ideal law with the same public marginal. The average optimal one-guess probability is then at most $2^{-256}+\epsilon$. Fix any observer and guessing rule. Its success is an event after the same possibly random processing under both laws, so its probability changes by at most $\epsilon$. This bound is averaged over records. No numerical value of $\epsilon$ has been established for a device.

## What the proof cannot certify

- A copy of all three inputs or of the final key is sufficient to reproduce it. This construction cannot prove that a particular human witnessed the event.
- A timestamped direction, label-dependent delay, replay, instrumentation of the private reader or a record of the routing order may invalidate conditional uniformity. A favourable histogram of one group cannot establish the joint conditional law.
- The guarantee is conditional on acceptance. The old refusal bound excludes timing ties and must not be used as the new overall refusal probability.
- This is a mathematical reference implementation. Python memory, sorting, timing, erasure, source quality, tick provenance and episode binding have no implementation guarantee. It is not a production key service or a hardware certification.

The definition follows [Shannon's independence criterion](https://web.eecs.umich.edu/~zmao/eecs589/papers/shannon1949.pdf). The linear construction uses the same principle as [wiretap channel II](https://comlab.ecs.syr.edu/private/wiretap/Ozarow1.pdf) and [codes for limited observations](https://arxiv.org/abs/0807.0821). The source would need separate characterisation and validation. See [NIST SP 800-90B](https://csrc.nist.gov/pubs/sp/800/90/b/final) for the distinction between an entropy source and a deterministic conditioning operation.

## Interface and checks

In a trusted research process use the following interface. No live measurements are included.

~~~python
from contact_key import NoKey, derive_with_arrivals

try:
    private_key = derive_with_arrivals(charges, onsets, arrival_ticks)
except NoKey:
    # Refuse the whole episode. Never fall back to the public old result.
    raise
~~~

The private input is a dictionary from integer physical labels 0 through 399 to unsigned 64-bit ticks in that group. The capture system must validate identities and detect duplicates before creating the dictionary. A sorted list is rejected. The code cannot tell whether supplied labels are genuine. The earlier two-argument function remains available to reproduce the earlier experiment.

Run from this directory with Python 3.10+ and assertions enabled.

~~~sh
python3 -I -B check_arrival_key.py > actual-arrival-key.txt
diff -u arrival-key-results.txt actual-arrival-key.txt
python3 -I -B check_contact_key.py > actual-contact-key.txt
diff -u contact-key-results.txt actual-contact-key.txt
~~~

The checks enumerate all eight-label orders, compare every field product against polynomial long division, verify that every nonzero multiplier is a permutation and check all differences of the 50 points. This verifies the field and the nonzero factors in the determinant argument. An independent projection checks all 350 binary basis vectors. The code samples 250 sets of 13 disclosures out of 354,860,518,600 possible sets. The general proof covers every set. An exhaustive smaller example checks an adaptive second disclosure. Integration tests cover the original recordings, refusal, changed private assignments with identical public data and the limit imposed by a complete copy.

Research extension for independent review, prepared with ChatGPT assistance. No claim of novelty or formal verification is made.
