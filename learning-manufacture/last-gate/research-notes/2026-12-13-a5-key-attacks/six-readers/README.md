# Kernel R · Six readers of one private history

*Research note and reproducible experiment · 13 December 2026 · Proposed proofs for review*

**Before release**, even the holders of five complete strips of private events have no information about the 256-bit result. **After release**, any one of the six strips suffices to obtain it. **From the public record alone**, every 256-bit result is equally likely. The last statement survives inspection of the complete inputs to 16 adaptively chosen groups of four product rows, as defined below.

The [original experiment](../README.md) in [PR 65](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/65) studies the cost of finding a past that fits an output. Here the host is chosen so that a compatible past is easy to construct. What a public computation cannot determine is **which past was sampled**. In the proposed model, we can count those pasts and vary one key bit at a time without changing the public evidence.

This is a **one-use key distribution experiment with a trusted issuer**. The issuer sees all private inputs and knows the key. It computes a joint message that the readers could not produce by public discussion of independent private inputs alone. There is no public-key encryption, hardness claim, priority claim or resolution of P versus NP here.

## 1. What changed after checking PR 65

The [pinned experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/846815e10941866c09027017ad5f2781828eb4e3/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks) uses ordered triples, a group of order 60, and four occurrences of each position. The public products are the constraints. The two examples at size 12 exceeded the 400-second limit of the chosen algebraic solver.

The [counting program](pr65_control.py) regenerates the six public fixtures using the pinned generator, seeds and flags. In each row, knowing two of the three letters determines the third, in its given order. It enumerates the smallest sets of positions from which this rule fills the host. For one such set per fixture, it counts every assignment that extends to all rows. Each solution has exactly one restriction to that set, and extension, when possible, is unique. The count uses the public equations only. It never uses the sampled solution to prune or score an assignment.

| Size | Seed | Repeated vertex pairs | Minimum starting positions for this rule | Starting sets of that size | Assignments checked | Solutions in $A_5$ |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 6000 | 12 | 2 | 12 | 3,600 | 1 |
| 6 | 6001 | 8 | 2 | 15 | 3,600 | 1 |
| 9 | 9000 | 7 | 2 | 21 | 3,600 | 1 |
| 9 | 9001 | 7 | 2 | 26 | 3,600 | 1 |
| 12 | 12000 | 0 | 3 | 198 | 216,000 | 1 |
| 12 | 12001 | 0 | 3 | 201 | 216,000 | 1 |

The last two counts took 67.13 and 46.90 ms in one local run including the schedule search, excluding imports, group tables and fixture generation. The original log and this count use different algorithms and environments. A solver timeout is poor evidence of security here. The cost on large random hosts remains open. The group-theoretic test proposed in PR 65 is also a separate question.

There is a second experimental issue. The [driver](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/846815e10941866c09027017ad5f2781828eb4e3/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/alg_attack.py) turns on linearity only for $n\ge12$. A linear host has no repeated pair. Degree four needs eight distinct neighbours per vertex, impossible at size six. Both nine-vertex cases also reuse pairs. Size and sampling regime change together.

The propagation rule is already in [HOST-MAP §1.8](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d3573af57224a9e1c34fef7560fb06b563c950b5/learning-manufacture/last-gate/HOST-MAP.md). Section 1.13 considers random simple regular hosts. The following family is deliberately structured. It does not challenge a typical-host statement.

## 2. A host whose entire public record can be solved

Let $G=A_5$, let $s\ge4$, and use indices modulo $s$. Join left vertex $i$ to right vertex $j=i+t$ for each $t\in\{0,1,2,3\}$. This connected bipartite graph is the union of four perfect matchings. Sample $12s$ independent uniform group elements

$$
A_{i,a},\qquad B_{i,t},\qquad C_{j,a},
\qquad a,t\in\{0,1,2,3\}.
$$

Publish the following $16s$ ordered products, or their compact representation defined below.

$$
Y_{i,t,a}=A_{i,a} B_{i,t} C_{i+t,a}.
$$

Every letter occurs four times. A pair of types $AB$ or $BC$ fixes the edge and layer. A pair $AC$ fixes them too, since the four shifts are distinct. Hence two different rows share at most one position. The rows for a given edge meet at $B$, and successive edges with a common endpoint meet through the boundary letters. The host is connected.

### What the published values leave undetermined

Write $X_i=A_{i,0}$ and $W_j=C_{j,0}$. Define

$$
D_{i,a}=A_{i,a}X_i^{-1},\qquad
E_{j,a}=W_j^{-1}C_{j,a},\qquad
P_{i,t}=X_i B_{i,t} W_j.
$$

The zero layers of $D,E$ are identities. Call the $10s$ remaining coordinates $(D,P,E)$ the frame $F$. It gives every product by $Y_{i,t,a}=D_{i,a}P_{i,t}E_{j,a}$. The inverse map is

$$
A_{i,a}=D_{i,a} X_i,\qquad
B_{i,t}=X_i^{-1} P_{i,t} W_j^{-1},\qquad
C_{j,a}=W_j E_{j,a}.
$$

These equations give a bijection between the original word and $(F,X,W)$. Uniform input therefore makes all $12s$ coordinates of this description independent and uniform. For **every** frame, exactly $60^{2s}$ private histories remain, with equal weights. This count is before the authentication tags and probes. Section 5 proves the separate statement for the final key after those disclosures.

### Six disjoint readings

Each table entry denotes a whole lane of length $s$. A reader receives only its two listed lanes, the public payload and its own tag.

| Reader | First lane | Second lane | First roots available |
|---:|---|---|---|
| 0 | $A_{i,0}$ | $C_{j,0}$ | $X,W$ |
| 1 | $C_{j,1}$ | $A_{i,1}$ | $W,X$ |
| 2 | $A_{i,2}$ | $B_{i,0}$ | $X$ |
| 3 | $A_{i,3}$ | $B_{i,1}$ | $X$ |
| 4 | $C_{j,2}$ | $B_{i,2}$ | $W$ |
| 5 | $C_{j,3}$ | $B_{i,3}$ | $W$ |

An $A$ gives $X=D^{-1}A$ and a $C$ gives $W=CE^{-1}$. On one perfect matching the missing side follows from $W=B^{-1}X^{-1}P$ or $X=PW^{-1}B^{-1}$. Thus each strip determines **the entire original word** with the correct frame. This is also a limitation. An authorized reader can recover every other reader's inputs. The design offers no isolation between authorized readers.

Two bounds explain the numbers. For a fixed frame, identifying the full word requires at least $2s$ private letters because there are $60^{2s}$ candidates. Six disjoint readings attain this bound. Conversely, someone holding one strip has $10s\log_2 60$ bits of uncertainty about the rest before release. A message that always permits full recovery needs at least that much entropy. The compact frame attains it before authentication. Neither bound applies to recovery of a shorter key alone.

## 3. Reading only the products

The product representation needs a public check. Read $P$ from layer zero. For each of the other three layers, try all 60 values of $D_{0,a}$. Propagate on the tree formed by the $s$ edges of shift zero and the first $s-1$ edges of shift one, using

$$
E_j=P_{i,t}^{-1}D_i^{-1}Y_{i,t,a},\qquad
D_i=Y_{i,t,a}E_j^{-1}P_{i,t}^{-1}.
$$

Check every remaining row. Accept the frame only if there is exactly one choice for each layer. This takes $O(60s)$ group operations for the fixed four layers. The all-identity input is a useful negative control. It gives 60 choices in each nonzero layer. The compact frame works on every word and itself suffices to regenerate the complete product list. On ambiguous inputs it can convey extra information about the normalization.

**Exact ambiguity calculation.** Fix a consistent product list and one frame. Write an alternative in one layer as $D'_i=D_i g_i$, $E'_j=h_j^{-1}E_j$. Equality of products means $g_i=P_{i,t}h_j P_{i,t}^{-1}$. On the tree all $g_i,h_j$ are conjugates of one free root $k$. More explicitly, choose $l_0=1$ on the left and propagate $l_i=P_{i,t}l_j$ on the tree, distinguishing left and right vertices. Then $g_i=l_i k l_i^{-1}$ and $h_j=l_j k l_j^{-1}$. Every remaining edge says that $k$ commutes with $l_i^{-1}P_{i,t}l_j$.

Let $c$ be the size of the common centralizer of these $r=2s+1$ residual products. The same condition applies independently to each nonzero layer, so a consistent $Y$ has exactly $60^{2s}c^3$ preimages. Given the tree labels the residuals are independent uniform group elements. The distinct centralizers of nonidentity elements in $A_5$ are five of size 4, ten of size 3 and six of size 5. Their pairwise intersections are the identity, as verified exhaustively in `check.py`. A nontrivial common centralizer occurs exactly when all residuals belong to one of these 21 subgroups. Counting the all-identity tuple once gives

$$
\Pr[\text{ambiguous}]=
\frac{1+5(4^r-1)+10(3^r-1)+6(5^r-1)}{60^r}.
$$

At $s=4$ this is about $1.31\cdot10^{-9}$. At $s=1008$ it is below $2^{-7228}$. This is an exact model calculation. The acceptance event depends only on the frame, so it leaves the roots uniform. In the product mode abort the run on ambiguity. A deterministic check of a public record alone provides no authentication.

## 4. Giving the readers a key and a way to check the release

Fix $s=1008$. Use the lexicographic ranks 0 through 59 of even permutations of five points. Multiplication composes the right permutation first. PR 65 uses different numeric IDs. The comparison program converts through its action on the projective line.

| Quantity | Value |
|---|---:|
| Independent private letters | 12,096 |
| Private letters per reader | 2,016 |
| Products | 16,128 |
| Compact frame bytes | 10,080 |
| Total tag bytes | 108 |
| Key bytes | 32 |

The issuer and each reader have identical, exact copies of that reader's strip. This is the private acquisition assumption. The trusted issuer computes the joint release from all six strips. Fix the role, parameters, encoding and run in advance. Consume the run on the first verification attempt, including a failed attempt. Use fresh private inputs for each run.

### Six separate sources for the checks

For each reader select a block of 336 consecutive letters of the **first** lane in the table. Use starting offsets $(0,0,336,672,336,672)$ for readers 0 through 5 respectively. Given $F$, the selected blocks are bijective, letter by letter, to disjoint root blocks. Readers 0, 2, 3 partition $X$. Readers 1, 4, 5 partition $W$.

Each rank modulo 4 is exactly uniform on four possibilities since $60=4\cdot15$. Pack four such values into one byte, most significant pair first. For each 84-byte block $b$ compute 68 moments in $\mathbb F_{256}$ using the polynomial $x^8+x^4+x^3+x+1$. The points $p_i=i+1$ are distinct bytes in the polynomial basis.

$$
m_j=\sum_{i=0}^{83}p_i^j b_i,\qquad 0\le j<68.
$$

Use bytes $[0,18)$ as $U$, $[18,36)$ as $V$ and $[36,68)$ as the 32-byte contribution $Q$. The key is $K=Q_0\oplus\cdots\oplus Q_5$. Even before any public message is computed, a holder of five strips is missing one independent uniform $Q$. This statement assumes no release information, including tags or any selection on acceptance.

### The message

Serialize the three nonzero $D$ layers in layer order, then $P$ in $(i,t)$ order, then the three nonzero $E$ layers. Each rank occupies one byte. Encode the 10,080 bytes as 560 consecutive, big-endian, 18-byte words $M_1,\ldots,M_{560}$. Use the field with modulus $x^{144}+x^7+x^4+x^2+1$. For both fields the coefficient of $x^i$ is bit $i$ from the least significant end. The test suite checks irreducibility.

Compute a separate, one-use polynomial authentication tag for each role

$$
T_r=V_r+\sum_{j=1}^{560} M_j U_r^{561-j}.
$$

Release the frame and the six tags. Alternatively send the ordered products and those same tags, with the public normalization check above. Each reader verifies **its own** tag using the first lane of its original strip. Only then does it reconstruct the word and compute the XOR. An unrelated reader's tag is outside that reader's acceptance condition.

Polynomial hashing with a fresh mask is an established [Carter–Wegman technique](https://securitybook.eecs.berkeley.edu/chapters/lec04.html). The particular claim below concerns how the six pairs of inputs to this check remain independent after disclosing the products and local observations.

## 5. What can be proved in this model

**Observation budget.** An outside observer gets the full public transcript. One probe chooses an edge $(i,t)$, with $j=i+t$, and sees all nine letters

$$
\{A_{i,0},\ldots,A_{i,3},\ B_{i,t},\ C_{j,0},\ldots,C_{j,3}\}.
$$

That covers all inputs of the four rows over this edge. Permit 16 such probes, chosen adaptively. This also covers any 16 individual letters at arbitrary positions, since each belongs to some edge. It does **not** cover 144 arbitrary positions, a whole strip, or a function of many hidden letters such as a bit of the final key.

**Privacy claim.** In a successful honest run, for every positive-probability observer view $v$ and every 256-bit string $k$,

$$
\Pr[K=k\mid\text{view}=v]=2^{-256}.
$$

*Proof.* First fix $F$ and a set of at most 16 edges. Each probe is a function of $F$ and only two roots $X_i,W_j$. Give the observer both roots. In any one of the six blocks, this reveals at most 16 positions. Give away even the other symbols of every touched byte in the selected lane. Each block retains at least 68 untouched uniform bytes. They are jointly independent across the six blocks.

Any 68 columns of the 68-row moment matrix form an invertible Vandermonde matrix. Even after fixing all extra untouched bytes beyond 68, the block's full 68-byte output is uniform. Thus all six triples $(U_r,V_r,Q_r)$ are jointly independent and uniform conditional on $F$ and the fixed probe answers. Once all six tags are disclosed, each $V_r$ is fixed by its tag and $U_r$. The points $U_r$ and contributions $Q_r$ are still independent and uniform. The XOR is therefore exactly uniform.

For adaptivity, fix the observer's coins and one transcript of choices and answers, including the public data. For those fixed public values and answers, the observer follows exactly the recorded path. The path adds no constraint beyond the corresponding fixed answers. Applying the same argument to each path proves the claim. In particular, even if $K$ is deliberately disclosed for an integrity test, the points $U_r$ remain independent and uniform. $\square$

**Single-use integrity claim.** Give the outside observer the honest release, the same observation budget, and even the original $K$. Allow at most one submitted payload and local tag per reader. Require all choices to be made without receiving any verification feedback. The probability that any reader accepts a different payload or a changed local tag is bounded by

$$
\frac{6\cdot560}{2^{144}}<2^{-132}.
$$

*Proof.* With the same frame a changed local tag fails deterministically. Two distinct accepted product lists must give distinct frames because a frame regenerates every product. For different frames, subtract the two tag equations. The mask cancels. Some positive-degree coefficient differs, so for the fixed transcript and proposed substitution the resulting polynomial in the still-uniform $U_r$ is nonzero and has degree at most 560. At most 560 field elements solve it. Sum the six bounds. This argument concerns acceptance of a changed message by an honest reader. It provides no protection against denial of service, a compromised issuer, an authorized reader, run reuse or private measurement faults. $\square$

### A directly checkable experiment

`histories.py` starts with a synthetic word. It makes 16 edge probes covering 144 distinct letters. In the first reader's selected block these touch exactly the first 16 packed bytes. Invert the remaining 68 columns once. Prescribe zero change in the 36 authentication bytes and a change of one chosen bit in the 32-byte contribution. Applying the inverse gives the required byte differences. Each desired pair of bits can be lifted to a valid rank by keeping the old quotient on division by four.

Rebuild the word with the same frame. The program reruns the entire issuer for each of the 256 basis changes. It checks every product, every exposed letter, the full frame and all six tags against the original. It also reruns all six readers on four of those histories. All 24 reads give the corresponding new keys. Linearity allows every XOR of basis changes. The proof of equal probabilities comes from the bijection and the uniform source assumption.

### Why there are exactly this many freely moving roots

Consider the specific class of universal cancellations obtained by writing $z_v\mapsto g_{L_v}^{-1}z_vg_{R_v}$, with two formal positions per letter. In a row $(a,b,c)$ pin $L_a,R_c$ to the identity and identify $R_a=L_b$ and $R_b=L_c$. A free connected component of these identifications carries one group element.

For $n$ letters and $m=4n/3$ rows, the $2m$ pin occurrences involve at least $2m/4=2n/3$ distinct positions. At most $4n/3$ positions remain free. Each unpinned component is bipartite, with every position of degree four. Linearity prevents repeated edges, so at least four positions on each side are needed. There are at most $n/6$ free components. The construction above has exactly $2s=n/6$ copies of the complete bipartite graph on four plus four positions. Their actions are free because they change the boundary letters. This bound concerns these cancellations only. It gives no general bound on all possible solution counts.

## 6. What the private history costs

The [PR 64 experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/37e0b5856499042ded53bfd03bb7bee020b4de21/learning-manufacture/key-between-two-lessons) supplies a way to model a letter as an observation of private order. Run six separate streams. In each stream, take six independent fair order bits at a time. Interpret them as an integer, discard 60 through 63 and keep 0 through 59. Under the assumed bit law the accepted ranks are independent and uniform even conditional on the rejection pattern. The expected total cost is $12096\cdot6\cdot64/60=77414.4$ private order bits. The public record must exclude the choices of order, sampled contacts, raw strips, working memory and incidental leakage.

The pinned comparison ran 77,472 synthetic bits through PR 64's actual midpoint sampler. PR 65's projective action agreed on all 3,600 products of two group elements. Its matrix model then reproduced every one of the 16,128 three-letter products. Six calls with those products, one local tag and one private strip each gave the same key. This checks compatibility of the discrete models. Software randomness and deterministic test vectors cannot establish that a physical source is private, unbiased or repeatable at the trusted taps.

**Engineering assessment.** If the only requirement is to distribute a short secret from a trusted issuer, independent private pads and an authenticated broadcast offer a much simpler baseline. The reason to study this construction is the simultaneous requirement of ordered triple products, degree four, no repeated pairs, six disjoint readouts, and exact ambiguity after public disclosure. The compact frame argument even works in other finite groups. The particular $A_5$ centralizers explain why the original product representation can recover that frame so reliably.

An instrumented experiment should next measure what an outside observer can record at the moment of acquisition, whether the issuer and local readers agree exactly, and whether private order survives in logs or timing. Exact privacy is lost if the order becomes public. This implementation supplies no error correction, hardware isolation, secure erasure or side-channel protection. Its arithmetic is variable-time. Do not use the code or its outputs to protect data.

## 7. Reproduce

Python 3.10 or later suffices for the stand-alone demonstration and checks. The demo draws fresh simulated input and never prints any private value. The deterministic checks use public test seeds. Run from `six-readers/` with assertions enabled.

```sh
python3 -B readers.py
python3 -B check.py
python3 -B histories.py
```

The last command runs the history test separately. It is also part of `check.py`. The files `demo.txt` and `checks.txt` record example runs.

The optional comparisons require NumPy. The finite counts use the [local generator](../keylib.py). The cross-check also needs the pinned `interval.py` from PR 64. Both scripts check the digest of each imported reference file. The recorded environment was CPython 3.12.16 and NumPy 2.3.5. Differences in pseudo-random sampling between Python versions can change regenerated fixtures.

```sh
python3 -B compare.py /path/to/interval.py ../keylib.py
python3 -B pr65_control.py ../keylib.py
python3 -B pr65_control.py ../keylib.py --time
```

- [interval.py at PR 64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/37e0b5856499042ded53bfd03bb7bee020b4de21/learning-manufacture/key-between-two-lessons/interval.py) supplies the order sampler.
- [keylib.py at PR 65](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/846815e10941866c09027017ad5f2781828eb4e3/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/keylib.py) supplies the group model and fixture generator.
- `comparison.txt` records the cross-check. `pr65-results.txt` and `timings.txt` include the six public $A_5$ cases and six $S_3$ controls regenerated with the same parameters. One $S_3$ case has three solutions.
