# A 256-bit key from first contact and a later reference

[Implementation](contact_key.py) · [Independent checks](check_contact_key.py) · [Results](contact-key-results.txt) · [Cell dynamics and observation model](memory.pdf)

**Disclosure boundary.** If both recordings on this page are public, so is this output. The [new acquisition with private arrival assignments](arrival-key.md) studies a different key that tolerates publication of both old recordings under additional source assumptions. An existing episode cannot be upgraded from these recordings alone.

**Research prototype for review.** Two readers can derive the same 32 bytes from the same measured episode. The key is never sampled beforehand. Its inputs are a spatial record at first contact and a temporal record on one of the same cells after learning. The only private randomness comes from the actual orders. A deterministic cell, read twice, supplies no such guarantee.

The first reader can keep a 32-byte share and leave before the second experiment. Later, the entire reference recording can be public. If the first recording satisfies the conditions below, an observer given that reference and the permitted object record still has probability exactly $2^{-256}$ of naming the key in one guess, given acceptance. This statement is about the key before use.

Alternatively keep the two shares apart until use. If both secrecy conditions hold, either one recording may be completely disclosed. They must never both be disclosed. A copy of the necessary information works just as well as the original reader.

## Interface

The Python module takes measurements in memory. It does not generate sample directions, read files, log shares, print a key or silently replace a failed measurement. The code below belongs in a trusted process with real data already available. Do not send those measurements to a chat or commit them to the repository.

~~~python
from contact_key import NoKey, first_share, later_share, combine

def key_for_episode(first_charges, later_onsets):
    try:
        private = first_share(first_charges)
        reference = later_share(later_onsets)
        return combine(private, reference)
    except NoKey:
        return None
~~~

For separate readers, call the first two functions in their respective acquisition environments. The caller must enforce object identity, episode identity, sequence order, completeness and single use. The module cannot recognise substituted recordings. If either call refuses, no key is issued. Do not reuse the surviving share with another episode.

The output of each share function is 32 bytes. The message sent to a reader that only needs the reference can be the 32-byte reference share. The paper's original registration and public proof are separate experiments. No verifier, proof transcript or public check value for this key is assumed here.

## What to measure

| Record | Physical input | Samples supplied in order | What the observer can retain |
| --- | --- | --- | --- |
| First contact $X$ | 401 initially fresh cells, with fixed public physical indexing before acquisition | One simultaneous pair of named charges $(m_A,m_B)$ per cell at age $.010\pm.001$ from its first arrival | Known initial state, calibration, main charge paths, exact complete states after the echo, work and pump totals |
| Later reference $Y$ | 401 excursions on one predesignated cell from that array, prepared as on [page 5](memory.pdf#page=5) | Named onset ages $(u_A,u_B)$ relative to that excursion's FIRE | Total time, terminal state and the complete unlabelled measure of all clips of a fixed width no longer than a short excursion, including internal clip timing |

The first bit of each word can be disclosed along with both sets of directed transition counts. These summaries alone need not identify the array's private share. The direction at a single cell, on its own, contains at most one bit.

**First contact.** Use [Proposition 2](memory.pdf#page=4) independently on each cell with its own fixed calibration. The first pair has gap $.1$. The controller repeats the opposite order at $1.4$ with gap

$$
\delta=\frac{\ln(1+e^{-14}(e-1))}{10}.
$$

Every cell receives both outer doses twice. The second pair exactly cancels the order dependence of the final reserve in the real-valued model. The two outer gains have changed permanently. The full early sensor paths, controller commands, individual work waveforms and intermediate energy samples must remain private to rely on this equality. Rounding the echo gap can invalidate it. Sampling the first direction itself is much less demanding. Before MARK, the active sensor lies between $.466$ and $.568$ and the other equals $.025$. Even with absolute charge error at most $.020$, exactly one named input lies in the reader's high band.

**Later reference.** Both possible excursions return to the same section. Use fixed delays for each type within the boxes of [Proposition 3](memory.pdf#page=5). With B at $.25$, A is either at $.09$ to $.11$ or at $.39$ to $.41$. The reader tolerates absolute onset errors up to $.03$ in model time units. The acceptance bands include a small rounding margin. These are reading errors, not changes to the repeated paths. For the later share to stay private, no global clock, cycle index, ordered output meter or controller log may survive. If the whole reference is intentionally public, rely on the first recording alone for secrecy.

The bits of either word are zero for A first and one for B first. All operations below use the observed words, in the predeclared order. The order source and protection of acquisition are physical hypotheses. No hardware source is included in this repository.

## Exact conversion of a word to a share

Let $x$ be a word of length $n=401$. Reveal its first bit and its four counts of adjacent ordered pairs. Call this the type $t(x)$. The last bit, numbers of zeros and ones and numbers of runs are all determined. For the excursion experiment these counts suffice to reconstruct the allowed clip measure, since each clip meets at most two excursions almost everywhere. For the array, the counts can be released as additional information.

1. Express every direction relative to the first, $d_i=x_i\oplus x_1$. This gives one list of run lengths for each of the two relative directions.
2. For a list of $r$ positive lengths summing to $m$, record the $r-1$ internal cut positions $c_j$. Its zero-based colexicographic rank and count are

$$
a=\sum_{j=1}^{r-1}\binom{c_j-1}{j}, \qquad B=\binom{m-1}{r-1}.
$$

An absent direction gives $(a,B)=(0,1)$. The rank formula follows by counting subsets with smaller last cut and then recursing on the remaining cuts. The run lists interleave uniquely from the known starting direction, so the two ranks give a bijection onto the interval $[0,M)$ via

$$
R=a_0+B_0a_1,\qquad M=B_0 B_1.
$$

3. Set $Q=2^{256}$. Accept precisely when $R<Q\lfloor M/Q\rfloor$. On acceptance the share is the 256-bit big-endian encoding of

$$
S(x)=(R\bmod Q)\ \mathbin{\oplus}\ \big(x_1(Q-1)\big).
$$

4. The key is $K=S(X)\oplus S(Y)$. Complementing the port convention on one entire recording preserves acceptance and complements the result. Complementing both leaves it unchanged. The relative orientation is measurable. It contributes no extra entropy once the two first bits are given.

The complete blocks of $Q$ ranks are essential. Using a remainder on an arbitrary number of histories without the cutoff would generally bias the output. This is an application of [universal random number generation for sources with memory](https://arxiv.org/abs/1412.2192).

## What is actually guaranteed?

Fix the public setup. Let $V$ contain both types, the permitted physical observations and any published metadata. Write $A$ for acceptance by both readers.

**First-record condition.** Given $V$ and the entire later word $Y$, before the rank test the first word $X$ is uniform over its type. The same condition must hold after including any other disclosed data, such as a copy of the other reader's complete acquisition. This includes any measurement or retry behaviour that an observer can see.

**Later-record condition.** Exchange the roles of $X$ and $Y$ in the first condition.

Independent time-homogeneous binary Markov sources, conditional on the public setup, are sufficient under the stated observation model with no other leaks. The unknown initial and transition probabilities may differ between the two recordings. For a word of a fixed type, the likelihood is constant, since it is $\pi_{x_1}\prod_{ij}p_{ij}^{n_{ij}}$. For the array the order is spatial. This assumption must hold along the declared indexing. Independent position-dependent biases need not have this property. More generally the proof needs only the indicated conditional uniformity, which allows the later experiment to depend on the released types.

**Theorem.** Under the first-record condition, for almost every accepted $(v,y)$ and every 256-bit $k$,

$$
\Pr[K=k\mid V=v,Y=y,A]=2^{-256}.
$$

Under the later-record condition the same equality holds given $(V,X,A)$. In each case the corresponding conditional Shannon entropy is 256 bits and the optimal one-guess success probability is $2^{-256}$, irrespective of computing power.

**Proof.** Fix the exposed record. Its acceptance and share are determined. In the remaining type, the first rank calculation enumerates all $M$ histories exactly once. Each share has precisely $\lfloor M/Q\rfloor$ accepted preimages. The known orientation and the other share just permute the output labels. This also proves optimal acceptance within a given type for deterministic extraction with exact uniformity and public success. Each output must have the same number of accepted preimages, which cannot exceed $\lfloor M/Q\rfloor$. If both conditions hold, an observer may choose which one recording to receive using $V$, acceptance and independent coins.

**A quantitative qualification.** If the largest and smallest conditional probabilities of individual words in the protected type have ratio at most $\rho$ with positive minimum, the same count gives a maximum posterior probability at most $\rho/(\rho+Q-1)$. The bound compares the mass of one output class with those of all other classes of equal size. No finite $\rho$ is assumed for arbitrary devices.

## How often does it issue a key?

For fair independent bits within a recording, sum the discarded ranks over every type. The probability of refusal is exactly

$$
f_n=2^{-n}\sum_t(M_t\bmod 2^{256}).
$$

| Directions per record | Number of types | Exact fair refusal probability per record |
| ---: | ---: | ---: |
| 399 | 158,804 | $11867/2^{141}$ |
| 400 | 159,602 | $5961/2^{141}$ |
| 401 | 160,402 | $6057/2^{142}$ |

At 401 the two-record refusal probability is at most $6057/2^{141}<2^{-128}$ by a union bound, assuming valid readings. This is a yield bound. It does not measure compromise risk. Under other Markov laws the probability of refusal can be much larger, including one. A constant source supplies no key.

The single-record threshold of 400 is minimal for this public type, deterministic extraction and a fair refusal target of $2^{-128}$. Extending any type by a fixed last bit maps into a single new type. When several old classes merge, the remainder of their combined size is at most the sum of their remainders. Consequently $f_{n+1}\le f_n$. The exact counts at 399 and 400 settle the single-record threshold.

## Limits and reproduction

An aligned copy of both recordings reproduces the key. If the recordings are identical, the two shares cancel. A reader that sees a surviving share and the other recording can compute the same result. Once combined, the key is ordinary copyable information. The protocol cannot distinguish a person from a perfect copy of the information they retained. Authentication of a person or device, a protected execution boundary, a measured entropy source and a proof about subsequent use require independent work.

Python integer arithmetic is variable-time. Sample decoding, process memory, logs, file handling, erasure and resistance to instrumentation have no implementation guarantee here. A live deployment would require source characterisation and independent validation, as discussed in [NIST SP 800-90B](https://csrc.nist.gov/pubs/sp/800/90/b/final). This research code has no such validation.

From this directory, with Python 3.10+ and assertions enabled, run

~~~sh
python3 -I -B check_contact_key.py > actual-contact-key.txt
diff -u contact-key-results.txt actual-contact-key.txt
~~~

The checks enumerate all 32,766 binary words of lengths 1 through 14. They test bijectivity, exact biased Markov weights, rejection and all offsets for small outputs. The large counts use integer arithmetic across all types. A deterministic public fixture exercises both physical input formats, changes of orientation, duplicated records and failure cases. The measurement check uses the cell response and returning excursion equations at four threshold and delay settings, with limiting sensor errors. It starts the later simulation at the trained section. The exact echo and preparation guards are separately checked in [memory.py](memory.py). It has no secret entropy. No live key is published.

This is a research extension of PR 85 prepared with ChatGPT assistance. It does not modify the proof of Theorem 26.
