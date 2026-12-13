# How many private draws and joint measurements are necessary?

[Receiver and results](README.md) · [Executable integer comparisons](limits.py) · [Agreement algorithms](agreement.py)

## 1. Model and claim

There are $s$ honest readers. Each has a tape of $n$ independent binary draws with its own unknown, constant probability $p_i$ of a one. Tapes are independent. There is no other private state initially. Algorithms are fixed independently of the biases. Public coins can be fixed and included in the transcript. The only other input to each reader is the common public transcript, including success or abort.

An ordinary public message depends on the sender's tape and public past. A joint call lets two readers each submit one bit privately and publishes their XOR. All messages are intact. The observer sees the whole transcript, including addresses, lengths and any flags. Timing outside this description must be fixed or included. There is no private feedback from the gate. Assume a finite protocol.

Require zero disagreement and **exact uniformity on every successful transcript for all** $(p_1,\ldots,p_s)\in(0,1)^s$. Set $m=256$ and $M=2^m$. At the benchmark where each $p_i$ is 1/4 or 3/4, also require abort probability below $2^{-128}$. The latter requirement specifies availability at that benchmark only.

**Claim.** With two readers the minimum common budget is 739 draws each. It is achievable using 256 calls. With six readers it is 741 draws each. It is achievable using at most 1,281 calls. At least 1,280 calls in the worst case are necessary for six. With 745 draws a simpler protocol attains that call bound. The proofs below leave the simultaneous pair of budgets (741, 1,280) open.

## 2. A converse that survives public interaction

Fix a successful transcript $t$ and a key value $k$. For a vector of weights $w=(w_i)$ let $c_{t,k,w}$ count the tuples of tapes with those weights producing $t,k$. All tape tuples have positive probability. The agreed value is a deterministic function of each reader's tape and $t$.

Divide the probability of $t,k$ by $\prod_i(1-p_i)^n$. The result is a polynomial in the odds $z_i=p_i/(1-p_i)$,

$$
\sum_w c_{t,k,w}\prod_i z_i^{w_i}.
$$

Uniformity says the polynomial is the same for every $k$ on the positive orthant. The coefficients therefore agree. For **each** attainable $t,w$ every key must occur. Reader $i$ has at most $\binom{n}{w_i}$ possible local tapes in this class, so a necessary condition is

$$
\binom{n}{w_i}\ge M \quad\text{for all }i.
$$

This argument allows arbitrary public transcript functions as long as each reader must recover the result from its own tape and that transcript. A private shared measurement supplied in addition to those data would change the premise. Requiring uniformity only at known biases would also change it.

Put $D=4^n$, $q_j=\binom{n}{j}$, $a_j=3^{n-j}$ and $B=\sum_{q_j<M}a_j q_j$. For bias 1/4, $a_j/D$ is the probability of one particular tape of weight $j$. Reversing the index gives the same mass for bias 3/4 because all the tests depend only on $q_j$. Independence gives the lower bound

$$
\Pr(\text{abort})\ \ge\ 1-(1-B/D)^s.
$$

At $(s,n)=(2,738)$ the negative base-two logarithm of this bound is about 126.686. At $(6,740)$ it is about 127.978. Both violate the availability requirement. A shorter protocol could ignore additional input draws, so this rules out every smaller common budget.

### Cost of joint calls

For the independent tapes $X_i$ write $C=\sum_i H(X_i)-H(X_1,\ldots,X_s)$ in bits. It starts at zero. At a node of the public protocol tree condition on the past, then reveal $Y$. The expected change in $C$ is

$$
I(X_1,\ldots,X_s;Y)-\sum_i I(X_i;Y).
$$

For an ordinary deterministic message, one summand already equals $H(Y)$, so the change is nonpositive. A binary joint reply increases $C$ by at most one bit in expectation. Choices of speakers or branches must be public functions of the past or communicated in the same model.

At a successful leaf, each $X_i$ determines the common $m$-bit word $K$ when that leaf is fixed. Expanding each entropy with $K$ included gives $C=(s-1)m+C(X_1,\ldots,X_s\mid K)\ge(s-1)m$. On failure $C\ge0$. Summing changes over nodes with their reach probabilities gives

$$
\mathbb E[\text{calls}]\ \ge\ (s-1)m\Pr(\text{success}).
$$

Rounding the worst-case count up gives 256 or 1,280. No bound on processor time or ordinary public message length follows.

## 3. Local extraction followed by a star

At fixed weight $j$ the rank $r$ of a tape in increasing binary order is uniform in $[0,q_j)$. Use the largest initial interval of length divisible by $M$. Abort on the remainder. Output $r\bmod M$ locally. Given the weights and local successes the words $U_i$ are independent uniform $m$-bit strings. The rejection mass for one tape is $R=\sum_j a_j(q_j\bmod M)$. This gives exact abort probability $1-(1-R/D)^s$.

Use one star with center 0. For every other reader release $d_i=U_0\oplus U_i$ through $m$ calls, and let $d_0=0$. Each reader recovers $U_0=U_i\oplus d_i$. For fixed public differences there are exactly $M$ equally likely tuples, one per center word. A convenient agreed result is bitwise majority of all the words with a tie decided by reader 0. If $f$ denotes that majority, simultaneous complementation of a coordinate complements its answer, so

$$
K=U_0\oplus f(0,d_1,\ldots,d_{s-1})
$$

is uniform for every public star. With two readers this is $U_0$. With six readers the XOR of all six words would instead be a public function of the differences. All readers can reconstruct the whole tuple. There is no security against a participating reader.

The negative log abort probability is 128.686 at two readers and 739 draws. For six it is 127.517 at 744 and 128.019 at 745. At fixed local weight the accepted count of a separately uniform $m$-bit word must be divisible by $M$, so the local rule is optimal for separate extraction with all readers required to pass. The next protocol permits a different local output alphabet.

## 4. Recover the final block with one extra call

For a tape with $q=q_j\ge M$, let

$$
b=M(\lfloor q/M\rfloor-1),\qquad h=q-b,\qquad M\le h<2M.
$$

The first $b$ ranks are in full blocks. The last $h$ ranks form one final block, even if $h=M$. Announce the weights and the block class of each reader, keeping all ranks private. Abort if any $q<M$ or if two or more readers are in final blocks.

**All full.** Apply the ordinary star to the residues modulo $M$.

**Exactly one final block.** Call its reader J and let $r$ be its rank minus $b$. Pick the first full reader in the agreed order as sponsor. The sponsor keeps the largest initial multiple of $2M^2$ within its full region, aborting on the remainder. The low $m$ bits of its rank give the usual local word. The next $m+1$ bits give an independent uniform integer $V$ in $[0,2M)$. The other full readers use the usual low $m$ bits.

1. The five full readers agree on $K$ by their own star in $4m$ calls.
2. J and the sponsor publish $P=r\oplus V$ via $m+1$ calls. The sponsor learns $r$ using $V$.
3. The sponsor sends $L=(r-K)\bmod h$ as an ordinary public integer. J obtains $(r-L)\bmod h=K$, since the integer $K$ lies in $[0,M)$.

**Privacy.** Fix weights, classes, sponsor success and the five-reader star. Then $K,r,V$ are independent uniform integers in ranges of sizes $M,h,2M$. For every fixed $K$, the map $(r,V)\mapsto(P,L)$ is bijective. Its inverse is $r=(L+K)\bmod h$ followed by $V=P\oplus r$. Thus even both messages together leave $K$ uniform. The pad is fresh and additional to the sponsor's star word. Reusing the star word for the pad would invalidate the proof.

**Availability.** Set $b_j=0$ on short classes and otherwise use $b$ above. The three disjoint or nested one-reader masses in units of $1/D$ are

$$
S=\sum_j a_j b_j,\qquad
W=D-B-S,\qquad
U=\sum_j a_j(2M^2)\left\lfloor b_j/(2M^2)\right\rfloor.
$$

Here $S$ counts full ranks, $W$ final ranks, and $U$ full ranks that can also sponsor. The sponsor is the first of the other readers, with no search for a favorable rank. Success has probability

$$
\frac{S^s+sWU S^{s-2}}{D^s}.
$$

For six readers and $n=741$ the abort exponent is **128.296761**. Combined with §2 this proves the claimed minimum draw budget. Test fixtures explicitly enter the rare branch. An ordinary Monte Carlo run would miss the very events that determine this threshold.

## 5. What changes if inputs are sent raw?

Use two readers with biases 1/4 and 3/4, in that order. Send the actual draws through one fixed public interface per draw. There is no prior encoding of the inputs. Each reader can reconstruct the other tape. Within each set of fixed public outputs and both weights, rank the possible tapes jointly, retaining the largest multiple of $M$. The coefficient argument of §2 makes the divisibility condition necessary too. Splitting a class into more public transcripts cannot increase the total number accepted.

**Old arithmetic output.** A reply $1+A-B$ other than one fixes both bits. For $c$ equal positions and $u$ equal ones, the class size is $\binom cu$. Each equal pair has probability $3/16$, and the two unequal values have total probability $10/16$. The exact abort numerator over $16^n$ is

$$
\sum_c \binom nc 3^c 10^{n-c}\sum_u\big(\binom cu\bmod M\big).
$$

**XOR output.** Let $d$ denote the number of differing pairs. Let $u$ count 11 among the equal positions and $v$ count 10 among the different ones. The two tape weights are $u+v$ and $u+d-v$, so they determine both counts. With a fixed XOR vector the class has size $\binom{n-d}u\binom dv$. The corresponding numerator is

$$
\sum_d \binom nd 3^{n-d}\sum_{v=0}^{d}9^{d-v}
\sum_{u=0}^{n-d}\left(\binom{n-d}u\binom dv\bmod M\right).
$$

[limits.py](limits.py) tests the two sides of each threshold using integers. For speed the default XOR calculation keeps $v\le14$, and bounds every remaining residue between zero and $M-1$ using a geometric sum. The entire unresolved probability is below $2^{-160}$ at both sizes. Passing cutoff $n$ computes the full numerator. The abort exponents at 924 and 925 are 127.906499 and 128.255504. For the arithmetic interface at 1,301 and 1,302 they are 127.710286 and 128.004978. Omitting an independent last draw and its answer preserves privacy, so both thresholds are minimal in their raw-input models.

The [tests](test_keys.py) compare both counts to direct enumeration through seven input pairs at two output bits. They also enumerate 65,536 pairs of eight-draw tapes with two-bit keys, conditioning on weights and every successful transcript. For the six-reader final block they check both possible block sizes with a one-bit key in each of the six roles.
