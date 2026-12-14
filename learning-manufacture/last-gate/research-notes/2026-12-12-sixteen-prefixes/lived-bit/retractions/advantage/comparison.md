# What the odd cycle adds

**Author** — Nicolas Breuillaud

Targeted comparison, 14 December 2026. These connections explain which
parts of the argument are standard. This is not a priority claim.

## One choice and one witness

[Sheldon and Young, *Hamming Approximation of NP Witnesses*](https://theoryofcomputing.org/articles/v009a022/v009a022.pdf)
discuss fixing even one freely chosen SAT variable correctly in their
introduction. Their Observation 4.1 gives the randomized inverse-polynomial
bias implication for a **specified first variable**. Repeating that
experiment and taking the majority estimates the same bit. Here a sampler
may switch among unrelated lesson indices, including every wire of the
construction. Taking the most frequent individual answer can fail even
if the total mass of safe answers is high.

For example, one unsafe lesson could have probability $2/5$ while two
safe lessons have probability $3/10$ each. The mode is unsafe. The
[cycle](README.md) instead bounds failure on each possible sole
feasible branch by adding the masses of an entire set of labels.
Its average over branches is exactly $(p-1)/(2p)$ irrespective of the
sampler. Moreover in M2 even an arbitrarily large **fixed** multiple
of $1/L$ advantage is achievable unconditionally. The power improvement
requires tracking both the auxiliary outputs and the physical lesson
count.

[Ogihara, *Polynomial-Time Membership Comparable Sets*](https://epubs.siam.org/doi/10.1137/S0097539793258131)
and the recent preprint by [Ben Daniel, *Consequences of Polylogarithmic
Membership Comparability for SAT*](https://arxiv.org/abs/2609.34952)
are relevant to excluding possibilities. Membership comparability asks
to exclude an entire membership vector, with the randomized benchmark
expressed relative to $2^{-t}$ for arity $t$ in the latter work. Our
list only needs to keep **some** feasible prefix. When several prefixes
work, any single deletion is acceptable. Only the sole feasible prefix
needs protection, which is why the row-sum identity suffices here.

## The same exponents in a different isolation problem

The closest numerical comparison we found is the October 2026 preprint
[Ben Daniel, *Near-Inverse-Linear Barriers for Explicit Affine Witness Isolation*](https://arxiv.org/abs/2610.11432).
Its abstract gives the analogous power and superlogarithmic scales for
the probability of isolating a single solution with an explicit affine
filter. The parameter there counts witness variables, the satisfying
set is promised affine on positive inputs, and the conclusions concern
nonuniform circuits. One cannot infer priority from the exponents here.

In M2 the quantity is a **gain over one half**, the parameter counts
physical lessons, and the sampler outputs one deletion index. On the
unique-repair promise the witness has already been isolated. The cycle
uses the output to prune a list of prefixes. This yields the uniform RP
implication without any need to read a filter or enumerate the sampler's
randomness.

There is also a direct comparison for circuits. If polynomial-size
randomized selector circuits achieve the power improvement on unique
repairs, the polynomial reduction can use them as subcircuits, one
family for each possible query length up to the polynomial bound.
Amplify the resulting SAT solver on length $s$ to error below $2^{-s-1}$
by independent repetition. A union bound fixes coins that work on
every length-$s$ input, giving $\mathrm{NP}\subseteq\mathrm{P/poly}$.
Conversely that containment gives perfect nonuniform selectors by
composing polynomially many cover extendibility circuits. This circuit
variant makes no uniformity claim.

## Isolation, decoding and exponential rates

* [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf)
  give the randomized link between general SAT and uniqueness. We use
  an elementary affine hash and check the final answer. The compiler
  must preserve uniqueness down to the physical writer set.
* The [single-batch argument](extensions.md) follows the
  [Goldreich–Levin list-decoding idea](https://www.dsteurer.org/complexity12/notes/listdecoding-hadamard).
  Its observations are sets of $(p+1)/2$ field values. An independent
  shift makes the score of the wrong bit average to exactly the set
  density, even when the distribution of replies depends on the query.
* [Impagliazzo, Paturi and Zane](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/ImpagliazzoPaturiZane_2001_jcss.pdf)
  supply sparsification. [Calabro, Impagliazzo, Kabanets and Paturi](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/CalabroImpagliazzoKabanetsPaturi_2008_jcss.pdf)
  transfer a vanishing exponential rate for Unique 3-SAT to ordinary
  fixed-width SAT. The M2 part of the rate argument is the linear
  $O(pm)$ recording size even for exponentially wide prefix lists.

## Beyond the logarithmic factor in M2

The [masked path argument](endpoint/README.md) improves the M2 hypothesis
for arbitrarily small randomized 3-SAT exponents from
$\omega(\log L/L)$ to $\omega(1/L)$. This says nothing about removing
the logarithm for affine filters. It uses three specific features of the
recording. A common direction hides the forced endpoints of the
[earlier paths](parameter.md). Every cut outside a named row observes
at most one bit in addition to the parity of the tuple. Finally, a
short list of plausible rows can be expanded by copying bits of other
tables without increasing the number of row slots.

The parity decoder is an application of
[Goldreich–Levin list decoding](https://www.dsteurer.org/complexity12/notes/listdecoding-hadamard).
The proof uses the [positive-rate version of randomized ETH](https://arxiv.org/pdf/1206.1775)
and gives the grouping and hash implementation directly. The rate
statement concerns a uniform polynomial sampler. It does not extend
the earlier deterministic P versus NP equivalence to every diverging
factor over $1/L$.

## Time and memory

The [earlier comparison](../reads/comparison.md) covers the block
partition and the bounds of Beame, Saks, Sun and Vee. The odd cycle
changes the success threshold by testing a constant number of independent
quadratic values. It makes no improvement to the exponent of the read
bound. Results for oblivious read schedules, such as [Doron and Lang,
ECCC TR26-210](https://eccc.weizmann.ac.il/report/2026/210/), address a
different model. In this experiment a retained state may choose the
next address.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
