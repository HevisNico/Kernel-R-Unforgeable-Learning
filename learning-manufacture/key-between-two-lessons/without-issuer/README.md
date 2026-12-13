# Kernel R · Six readers without a key issuer

*13 December 2026 · Research experiment and proposed proofs for independent review*

**Six processes generated the same 256-bit result.** They had no preloaded common key. Each process contributed its own local randomness. The process coordinating the experiment received the sums of pairs of contacts, public messages, verification tags and masked comparisons. It received neither the key nor a digest of it.

The key issuer has been removed. An assumption about what an outside observer can measure remains. In the discrete model the observer can retain every summed contact, including those at the decisive instant. On a private link the observer cannot attribute every pulse to an endpoint. This distinction can be tested, and it can fail.

**Exact boundary in the stated observation model.** Draw a line between two participants when their link masks remain private. The key stays uniform exactly when these lines connect all six participants. If the lines fall into separate components, the observer can determine the key. Any four complete link disclosures are tolerable. Revealing all five incident links of one participant suffices for complete disclosure.

This is a software experiment on one Linux host. The six processes use the same operating system and its random service. They are separate callers, with no evidence of six physically independent noise sources. The model assumes honest endpoints, private local inputs, correct acquisition and fresh data per run. It gives no protection against the host inspecting the processes or individual writes. It provides no secure erasure, physical proof of attendance, denial-of-service defence or production security assurance.

## 1. What the existing components do

[PR 64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/37e0b5856499042ded53bfd03bb7bee020b4de21/learning-manufacture/key-between-two-lessons) has two readers share a private ordering. The [six-reader extension in PR 65](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/six-readers) uses disjoint private strips and an issuer who can see all of them. Here every endpoint chooses its **own** order. A joint observation supplies the correlation. The public coordinator never receives a contribution in the clear. Once the key is released, each authorized participant can recover all six contributions.

| Existing component | How this experiment uses it |
|---|---|
| [First difference](../first-difference/network.py) | `pulses.py` runs the crossed circuit on the 64 possible ordered inputs in a fixed count class. Its release table drives the full `--crossed` run. |
| [Transient contact](../interval.py) | Every mode runs `ordered` and `observe`. The biased mode also calls `select_pairs`. |
| [Byte field and moments](../moments.py) | `matrix` and `dot` project the three blocks using the parent experiment's field. |
| [Six-reader comparison](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/six-readers/readers.py) | The same XOR of six 32-byte contributions and one-use polynomial checks are used here. No checkout of that branch is required. |

The part specific to this composition is the passage from private local orders to summed contacts, then from pairwise masks to a six-party result. The tests ask exactly which disclosures destroy that result. There is no assumption about the cost of solving group-product equations.

The aggregate channel is essential. With independent private random tapes and only ordinary public discussion, fixing any public transcript restricts each tape separately. At each step the sender's announced value constrains its own tape given the earlier transcript. The sets of possible tapes therefore form a Cartesian product. Vary one tape while holding another participant's tape fixed. Exact agreement forces the common result to stay unchanged. It is determined by the public transcript. A jointly observed sum of one, on the other hand, leaves the two possibilities $(0,1)$ and $(1,0)$. These do not form a Cartesian product.

## 2. A public observation that both readers can interpret

For each of the fifteen pairs $i<j$, both run their **own** copy of the M2 ring. A ring of $n$ choices has $6n$ ports, indexed modulo $6n$. Let

$$
R_j=\{3j,3j+1,3j+2\},\qquad
L_j=\{3((j+1-d)\bmod 2n)+d: d=0,1,2\}.
$$

Each attempted triple writes all three ports if all are empty. In block $k$, present $R_{2k}$, then the two $L$ triples with indices $2k,2k+1$ in the locally chosen order, then $R_{2k+1}$. A one puts the even $L$ first. The gated learner skips only $R_0$. Sample port $6k+1$ just after the first $L$.

The reference accepts the $R$ triples and blocks both $L$ triples. In the gated learner the first omission lets both $L$ triples write. Each next even $R$ is blocked by an earlier $L$, and all the $L$ triples are disjoint. Thus the contact gives the choice. The two possible gated states agree after the second $L$. Both learners finish full. This statement concerns the learning ports. It does not erase sampled contacts or processor memory.

Let $a,b$ be the two local contacts at the same instant. Reveal their arithmetic sum $c=a+b$. The two participants know their own contacts.

| $a$ | $b$ | Public sum | Lower endpoint retains | Upper endpoint retains |
|---:|---:|---:|---|---|
| 0 | 0 | 0 | discard | discard |
| 0 | 1 | 1 | 0 | 0 |
| 1 | 0 | 1 | 1 | 1 |
| 1 | 1 | 2 | discard | discard |

A split means $c=1$. The lower endpoint takes $a$ and the upper takes $1-b$. Given independent fair choices, both split orientations have the same probability conditional on the sum. Even the complete summed occupancy of every port at every slot is determined by the sums. At a midpoint the six variable ports have values $a$ or $1-a$ on one side and $b$ or $1-b$ on the other. The corresponding summed values are $c$ or $2-c$. Outside the midpoint both individual states are independent of the order. The reference trajectories and write flags can be public as well. A labelled local attempt log is extra information.

For each complete vector of public sums with $d$ splits there are exactly $2^d$ equally likely assignments, one for each retained bit string. The masks of successful positions and the decision to abort for insufficient length are determined by those sums. Given enough splits, use the first 4,096 on each link. Keep a separate 32-byte local contribution $Q_i$ at each endpoint, independent of all link observations and other contributions.

### Biased input control

The second live mode generates local Bernoulli choices with probability $1/4$ at even endpoints and $3/4$ at odd endpoints. It first groups local choices in nonoverlapping pairs. Keep the first of each unequal pair. The two unequal orders both have probability $p(1-p)$ for independent choices with fixed $p$. More generally, suppose that conditional on available prior observations, the law is invariant under every independent selection of within-pair swaps. Each swap preserves the acceptance mask and reverses the corresponding retained bit, proving joint uniformity conditional on the mask. This also covers fixed batch sizes and stopping by mask counts. The biased experiment uses the resulting bits for $Q_i$ as well as the contacts.

Equal marginal frequencies alone fail. A stream of six copies of the same fair unequal pair yields only two possible retained words. A persistent correlation or a sensor that labels the unequal orientation requires a different analysis.

### A full run through the first-difference circuit

In `--crossed` mode each endpoint starts with simulated pairs of firing flags. In the one-pulse test the left and right flags are independent with probabilities $1/2$ and $1/4$. The public count is zero, one or two. Keep all count-one pulses in order. The two orientations now have conditional probabilities $3/4$ and $1/4$. Group six consecutive such observations without looking at their directions. Each group gives the three matched repeats of the [crossed circuit](../first-difference/README.md#3-combining-three-results).

The circuit has 58 cells. Evaluate it once per possible six-orientation input and read its actual first release. Only eight of 64 inputs pass. On every accepted input the aggregate circuit view is identical, and each accepted input has three orientations of each kind. Consequently

$$
\Pr[0]=\Pr[1]=4(3/4)^3(1/4)^3=108/4096,
\qquad \Pr[\text{reject}]=3880/4096.
$$

These probabilities are per group of six count-one pulses. Rejection never changes the grouping. The truth table accelerates a discrete simulation of this restricted input class. Each use models a fresh circuit in its initial state. The cache holds only the public truth table. It supplies no entropy. Fresh simulated inputs come from the OS. Each process takes 48,256 accepted local bits, 256 for its contribution and 48,000 for its own five sets of midpoint trials. This mode assumes private local release and scheduling and makes no claim about resetting real cells or wiring the arithmetic observation.

### An existing recording must fail

[The fixed T4 fixture](../first-difference/t4.tsv) already has named, publicly readable inputs. Running the direct circuit on the 45 fixed groups reproduces 19 releases. For a small integration check, alternate those accepted readings between two local rings in chronological order, dropping the unmatched final reading. The nine pairs give five splits. The actual link input function rejects this record because it needs 4,096 splits. Independently of length, replaying public data yields zero private entropy. The live program never pads, repeats or supplements these data to produce a key.

## 3. What the link supplies

Each link packs its retained bits into 512 bytes, most significant bit first. Use three disjoint blocks. Arithmetic is in the byte field with modulus $x^8+x^4+x^3+x+1$. Point $i+1$ refers to the corresponding byte in the polynomial basis, numbering columns from zero. For a block of $n$ bytes $b$ compute

$$
m_j=\sum_{i=0}^{n-1}(i+1)^j b_i,\qquad 0\le j<n-16.
$$

| Input bytes | Output bytes | Role |
|---:|---:|---|
| 176 | 160 | Link mask $P_e$ for six-party agreement |
| 160 | 144 | Four independent authentication pairs |
| 176 | 160 | Independent diagnostic mask $N_e$ for the lab only |

On every link still called private, allow the observer to read up to **16 retained bytes per block**, including their positions. The positions can be chosen adaptively. On every fully disclosed link give it all the bytes. This is a budget on named positions. General analogue measurements spread over many positions are outside this model.

For any fixed permitted answers at least $n-16$ columns in each private block remain free. Any $n-16$ columns form an invertible Vandermonde matrix. Even after fixing all other bytes, the output is uniform. Disjoint blocks give independent outputs. This fact will allow every adjustment of a mask in the proof below while preserving all observed bytes. The diagnostic block can be omitted from the mathematical agreement protocol if the lab comparison is omitted.

## 4. Computing the key without collecting the inputs

The result is the XOR of all six contributions, $K=\sum_{i=0}^5Q_i$. Multiplication by $2$ or $3$ below means bytewise field multiplication by $x$ or $x+1$. Define a five-word vector $L_i(q)$ by

$$
[L_i(q)]_j=(2+\mathbf 1_{i=j})q,\qquad 1\le j\le5.
$$

Each endpoint publishes exactly one 160-byte row computed from its private contribution and its five link masks,

$$
Y_i=L_i(Q_i)+\sum_{e\ni i}P_e .
$$

Every mask occurs twice, so it cancels in characteristic two. The public sum is the five-word message $M$ with $M_j=Q_j+2K$. Reader $i>0$ recovers $(M_i+Q_i)/2$. Reader zero recovers $(Q_0+\sum_{j=1}^5M_j)/3$. A trusted issuer with all the inputs could send just the five words $M$. Here six separate 160-byte rows implement that sum. A participant who learns the key can recover the other contributions from the message. There is no secrecy of contributions inside the authorized group.

The accounting matters. The six rows take 960 bytes. The two rounds of directed authentication take another 1,080 bytes. This excludes acquisition, framing, synchronization and the separate 960-byte diagnostic. The live test also makes every aggregate count available to the parent. There is no claim of a bandwidth advantage.

### Why the five-word comparison is useful

Consider only a hypothetical issuer sending a single public message $J$ to six readers with independent private strips $S_i$. Write $S$ for the tuple. Assume perfect agreement, no other private channel and an exactly uniform 256-bit result independent of $J$. Then

$$
5\cdot256 \le \sum_i H(S_i\mid J)-H(S\mid J) \le I(S;J) \le H(J).
$$

For the first inequality expand each conditional entropy using the fact that $K$ is determined by $S_i,J$, then apply conditional subadditivity given $K,J$. The second uses independence of the strips. The five 32-byte words attain this 160-byte lower bound before authentication, since $Q\leftrightarrow(M,K)$ is a bijection. The real six-party protocol has an additional joint observation channel and a different communication budget.

## 5. Exact privacy threshold

**Theorem.** Under the source and exposure model above, an outside passive observer sees all acquisition sums, all six rows, all directed tags, the optional honest diagnostic, and the declared link disclosures. Conditional on any attainable view whose remaining private graph is connected, every 256-bit result has probability $2^{-256}$. With a disconnected remaining graph, the view determines the result exactly.

**Connected case.** Fix the public sum $M$. For a desired key difference $\Delta$, change the six contributions by

$$
\delta Q_0=3\Delta,\qquad \delta Q_i=2\Delta\quad(1\le i\le5).
$$

Their sum changes by $\Delta$, while every $M_j$ stays fixed. The resulting six changes in $L_i(Q_i)$ have sum zero. Choose any spanning tree of the private edges. For a leaf, add the outstanding change of its row to the mask on its incident tree edge. The two copies of that mask cancel the change at the leaf and pass the discrepancy to its parent. Remove the leaf and continue. The last discrepancy vanishes because the sum was zero. This preserves **each** published row, including those held by participants incident to disclosed links.

The tree adjustment only changes the first block on private links. It can be lifted by an invertible linear translation of unobserved input bytes in that block. To flip a retained bit, interchange $(0,1)$ and $(1,0)$ at the corresponding split. Every aggregate and every individual state after the pair is unchanged. The authentication blocks remain fixed. The same zero-sum construction applies independently to the diagnostic block as shown below.

All these translations are reversible and preserve the uniform weights conditional on the public counts. They take completions with any one key bijectively to completions with any other. For an adaptive observer, fix its coins and the final transcript of choices and answers. All completions preserving the answers and public messages cause exactly those same choices. The proof therefore holds on that transcript, even if the choice of fully exposed edges was adaptive.

**Disconnected case.** Choose any nonempty proper connected component $C$ of the remaining graph. Sum the public rows in $C$. Internal masks cancel. Every crossing mask is known, so the observer obtains $\sum_{i\in C}L_i(Q_i)$. Put $B=\sum_{i\in C} Q_i$. Coordinate $j$ equals $2B+\mathbf 1_{j\in C}Q_j$.

- If any $j$ from 1 through 5 is absent, its coordinate gives $2B$. This gives every included $Q_j$ and also $Q_0$ when present, by subtraction from $B$.
- Otherwise $C=\{1,2,3,4,5\}$, and the sum of its five coordinates gives $3B$. Again all included contributions follow.

One recovered contribution and $M$ determine the result. In the complete graph on six nodes a cut isolating $r$ nodes contains $r(6-r)$ edges. Its minimum is five. Thus all choices of four exposed edges are safe under the model, while exactly six choices of five suffice for disclosure.

### What changes with analogue leakage

The graph theorem treats each mask as fully known or still uniform under a specified observation budget. There is also an exact criterion for intermediate cases. It identifies the quantity that hardware measurements would have to constrain.

Assume $Q$ is uniform and independent of all link material and of extra observations $W$ taken from that material. Give the observer the authentication keys for this passive calculation. Include them in $W$, so all tags can be calculated from known data. Write $Z$ for the six sums of incident link masks, concatenated with the six sums of the independent diagnostic masks if that test is used. Write $D(\Delta)$ for the corresponding change of unmasked rows induced by $(3\Delta,2\Delta,\ldots,2\Delta)$, including changes to the unmasked diagnostic. The linear map $D$ is injective since its first row contains the nonzero multiplier $2\cdot3$.

The transformation $Q\leftrightarrow(M,K)$ is bijective, so $M$ and $K$ are uniform and independent. Subtract the unmasked rows for the known $M$ and hypothetical key zero from the observed rows. The remainder is $Z+D(K)$. Choose one canonical representative $r(C)$ for each coset of the image of $D$. Write

$$
C=Z+\operatorname{im}D,\qquad Z=r(C)+D(S).
$$

The observation is now equivalent to $(M,W,C,S+K)$. The last term is a uniform mask of $S$, independent of $(W,C,S)$ because $K$ was independent and uniform. For a fixed view the posterior distribution of $K$ is a translate of the conditional distribution of $S$ given $(W,C)$. In particular,

$$
p_{\rm guess}(K\mid\text{view})=p_{\rm guess}(S\mid W,C).
$$

Here guessing probability is averaged over views. The analogous equality holds for statistical distance from an independent uniform word. This is a characterization, not an estimate of those quantities on hardware. It requires the independence of the private contributions from link leakage. A side channel on the contributions themselves needs a different model.

## 6. Integrity and an honest-run equality check

The active game starts **after correct acquisition**. The attacker may know the contents of up to four whole links and the limited observations on other links. Endpoints are honest. A run uses fresh independent authentication material. Use one attempt per ordered pair per round with no retries, fixed roles and fixed message sizes. A missing or malformed required packet rejects. An attacker may suppress traffic, change messages and present different rows to different endpoints. The bound concerns accepting a board different from the honest six rows.

Split each link's 144 authentication bytes into four independent pairs of 18-byte elements, one pair for each direction and phase. A pair $(u,v)$ authenticates a fixed-length string by padding with implicit zeros on the right, reading 18-byte big-endian words $m_j$ and computing

$$
v+\sum_{j=1}^b m_j u^{b+1-j}
$$

in the binary field with modulus $x^{144}+x^7+x^4+x^2+1$. The low bit is the constant coefficient. The tests verify irreducibility. The method is a one-use polynomial hash with a fresh mask.

1. Each origin sends its 160-byte row with a different tag for each other endpoint. Verify all five incoming tags and keep one's own row fixed.
2. Only a reader that passed the first round sends five new tags, one per peer, on its complete ordered 960-byte board. Each recipient checks all five tags against its own board. Release a key only after success.

There are five edge-disjoint paths of length one or two between any two endpoints. At most four complete link exposures leave one of these paths private. Without a successful forgery, a direct clean path authenticates the origin's row. On a two-step clean path, the middle reader must first have authenticated that origin's row. Its second tag requires the recipient to have exactly the same board. A recipient cannot accept a different row in either case.

On an unexposed direction, the honest tag leaves the point $u$ uniform because of the independent $v$. A changed message gives a nonzero polynomial condition of degree at most nine or 54. An unchanged message with a changed tag fails. If the sender aborted before tagging, the unknown mask alone gives a $2^{-144}$ bound. For each verification use the view before the first attempted forgery under that particular fresh pair. Other independent pairs and the permitted positional observations do not disclose the point. A union bound over the 30 directions in each phase gives

$$
\Pr[\text{an honest endpoint accepts a changed board}]
\le 30(9+54)/2^{144}<2^{-133}.
$$

This does not authenticate physical membership, handle a malicious endpoint or guarantee that all participants accept. The live program exercises an honest broadcast. It does not empirically test a probability of this size.

### Checking equality without sending keys to a comparator

For an honest run, reader zero forms five copies of its result $K_0$. Each other reader $i$ puts $K_i$ in coordinate $i$ and zeros elsewhere. Mask each vector with the sum of its five fresh diagnostic masks $N_e$. The parent sums the six vectors to obtain the five differences $K_0+K_j$. All are zero exactly when all six keys agree. If the common key changes by $\Delta$, the unmasked changes sum to zero. The same tree adjustment as above keeps all six diagnostic vectors fixed. This extra step is a lab check on an honest run. Never use agreement masks again for this comparison.

## 7. What the machine actually did

On Linux, `live.py` starts six endpoint processes. The launcher creates the counters, closes all its copies before allowing local sampling, and never draws a participant's contribution. Children close unrelated descriptors. For every 30 measured contacts $a_i$, an endpoint writes the integer

$$
4^{30}+\sum_{i=0}^{29} a_i4^i .
$$

Two such integers add without a carry between contact positions. The leading digit must equal two. Both endpoints write to two identical [Linux eventfd counters](https://man7.org/linux/man-pages/man2/eventfd.2.html). After a barrier they each drain one counter. Another barrier precedes reuse. The parent receives both copies of every sum and checks that they match. It relays the public packets and compares the masked outputs.

The ring is simulated in software. The integer additions and the process communication are real operating-system operations. The operating system sees the arguments to individual writes. An observer with unrestricted access to those arguments, individual midpoints, saved endpoint data or the first partial sum and writer identities is outside the anonymous-sum model. A compromise of this shared host may expose all fifteen links at once. There is no claim of independence of physical failure domains. Sensitive Python objects can remain in memory.

### Recorded checks

| Test | Result |
|---|---|
| Fresh Linux runs | 20 ordinary, 20 biased and 20 crossed sessions completed |
| Joint contact trials across those runs | 8,640,000 |
| Directed tag checks | 3,600 accepted on honest traffic |
| Public aggregate model | 1,360 input pairs, lengths 2 through 5, all slot-by-slot sums matched |
| First-difference releases | All 64 crossed inputs matched the selection and parity rule. The public T4 replay rejected. |
| All sets of exposed links | 26,704 connected private graphs, 6,064 disconnected |
| Negative control | The five masks incident to node zero revealed the key |
| Bit changes | 256 single-bit changes preserved the six public rows, all tag inputs and masked comparisons |
| One full alternative history | All 144,000 sums, all tags and all selected exposures stayed fixed |

For the last two tests, expose the four links from node zero to nodes 2 through 5. Use the private star centred at node one. For each desired single-bit change, the test changes the corresponding masks on this star. It then lifts one change to actual simulated private inputs by solving the two independent Vandermonde systems, freezing the first 16 bytes of every block and switching the two orientations only at selected splits. It reruns those M2 streams and recalculates all tags. The remaining links were never changed. This is a deterministic check of equal public evidence. The uniformity conclusion uses the probability assumptions in the proof.

## 8. Why physical evidence is still needed

An exact counterexample demonstrates the limit of public diagnostics. In both worlds draw a sum $c$ with probabilities $(1/4,1/2,1/4)$ and an independent fair public sensor bit $w$. When $c$ is 0 or 2 the inputs are fixed. When $c=1$, in the first world the lower input is a fresh independent fair bit. In the second it is $w$. In either world the higher input is $c$ minus the lower input. The public law of $(c,w)$ is identical. Even the unconditional joint distribution of the two inputs is identical. Yet the best observer guesses the retained bit with probability $1/2$ in the first world and one in the second. No test of the public distribution alone can distinguish them.

The companion repository already contains reasons to take this seriously. Its [single-cell simulation](https://github.com/HevisNico/kernel-R/blob/4159a77d9a67fed3dd0b401d50d04538d70d832c/research/noise-decided-key/RESULTS.md) found a latency signal. In a separate [post hoc development analysis](https://github.com/HevisNico/kernel-R/blob/04cc044cca51dc4c5ab0ddc812988a502f63b9b6/research/order-campaign/dev_tests/10_r_only_analysis/README.md) the record cell alone identified the outcome in 103 of 103 counted rehearsal runs. Those are different simulated devices. Neither result evaluates the two-contact adder proposed here.

[A two-cell implementation of the joint count](../private-sum/README.md) uses the hybrid Kernel R equations. It keeps the public output waveform identical under a split reversal and tests all 256 single-bit changes of the six-reader result against the complete waveform records. Measuring the receiver's work during acquisition can distinguish the same two histories. This defines a specific comparison for the hardware test below.

[The four-cell experiment](../reservoir-pairs/README.md) also uses the retained bits to supply each reader's contribution. Two additional 48-byte blocks per link bring the total to 608 bytes, one block for each direction. The proof for the external supply traces requires isolation during both trials and repeatable work profiles. The private input choices still supply the randomness.

### A falsifiable hardware test

1. Build one pair first. Map the two independently sampled contacts to the same arithmetic observation. Keep a separate, controlled ground-truth record of the two inputs only in sacrificial evaluation runs. Never use those runs to protect data.
2. Compare split orientations at matched public counts. Include labelled wire timing, individual currents, which input arrives first, any stored samples, and the complete readout after convergence in the candidate observer record. Predefine the allowed measurement access.
3. Separate calibration from held-out boards, sessions, temperatures and restarts. Measure disagreement and leakage separately. If the record identifies an orientation on the held-out runs, classify its link accordingly. A classifier failing to predict is insufficient to establish a lower bound against all observers.
4. Test shared causes. A common supply, controller or event log can expose several links together. Validate the joint conditional law, or supply an independent bound on the guessing probability in Section 5. A connected drawing alone offers no assurance of independent masks.
5. Check the entropy source and retention of local contributions separately. A participant stores the output. Convergence of the learning ports says nothing about secure destruction of that output.

[Entropy-source evaluation guidance](https://csrc.nist.gov/pubs/sp/800/90/b/final) and channel-leakage evaluation address different questions. This package has no hardware validation. Prior work includes [Jain and Guajardo on physical group agreement](https://www.iacr.org/archive/ches2016/98130239/98130239.pdf) and [secret generation from pairwise independent networks](https://arxiv.org/abs/1007.3518). No claim of priority is made for simultaneous transmission, pairwise masks, or polynomial authentication.

## 9. Reproduce

No third-party packages are needed. All tests require Python 3.10 or later. From `learning-manufacture/key-between-two-lessons/without-issuer/` run with assertions enabled. Keep the parent modules and `first-difference/` in place.

```sh
python3 -BS check.py
python3 -BS source_check.py
```

[Source controls](source-checks.txt) cover the crossed input law, the T4 rejection and the two public observation models. [Protocol checks](checks.txt) cover the full exposure enumeration, equality tests and alternative histories.

The live tests require Linux, `fork`, `eventfd`, multiprocessing synchronization and enough open descriptors for 480 counters plus the pipes. Run only on a test machine. They print sizes and verification outcomes, never the key. Abort means no usable output.

```sh
python3 -BS live.py
python3 -BS live.py --biased
python3 -BS live.py --crossed
python3 -BS repeat.py
```

`repeat.py` runs 60 fresh sessions. [Recorded results](repetitions.txt) report the ranges by input mode. Counts vary between live runs. The prototype is variable-time research code. Do not deploy it to secure real data.
