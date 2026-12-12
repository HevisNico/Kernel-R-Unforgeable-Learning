# Kernel R · Predicting whether a swap changes a product

*Research note for review · 12 December 2026*

Two letters trade places in every row. Can the original array predict which products change?

**Result.** With high probability over the host, a single extra comparison per row gives all identity flags simultaneously for every promised word. Using only the original products, predicting the vector of comparisons within a sufficiently small constant fraction of errors on **each** promised word is equivalent to exact inversion up to polynomial overhead. The extra pass supplies a control experiment. Constructing the predictor from the original observations remains open.

## 1. The observation

Use [the raw nine-position host](indicator-support.md), with $m=100n^2$ independent uniform ordered nine-tuples of distinct indices. The hidden word $z\in A_5^n$ is balanced (each letter occurs $n/60$ times) or eligible as defined there. Write $Y$ for the array of ordered products. Inversion here means recovery of $z$ on this promise. [Choosing initial letters, §1.1](choosing-initial-letters.md) also gives the identifiability argument. In particular at least $n/120$ positions hold the identity and the letters occurring at least $k=\lceil n/54000\rceil$ times generate $A_5$.

**Controlled experiment.** Keep $z$ fixed. In every row swap the first two positions, leaving the other seven in their original order. Compare the old and new outputs. Retain a single change bit per row. This is a new observation. The input to the prediction problem supplies only the original products. In [the swap price experiment](swap-price.md) a hidden order selects a single rounded observation. The comparison here holds the word fixed and evaluates both orders on the raw host.

If the two leading letters are $a,b$ and the remaining product is $R$, then

$$
d_r=[abR\ne baR]=[ab\ne ba].
$$

For a pivot $i$, take the OR of the change bits of rows with $i$ in the leading pair. Negating the result gives the identity flag on a good host. The instrument can accumulate just one bit when the pivot is known in advance. All pivots can share the same comparison pass.

## 2. All pivots and all promised words

With probability tending to one over $H$, this experiment recovers **every identity flag of every promised word**. For a fixed $i$ and a set $B$ of $k$ other indices, the number of rows with leading pair joining $i$ to $B$ in either order is binomial of mean

$$
100n^2\,\frac{2k}{n(n-1)}\ge 200k.
$$

The probability of fewer than $100k$ such rows is at most $\exp(-25k)$ by the half-mean binomial tail. A union bound over $n\binom{n-1}{k}\le n(54000e)^k$ choices tends to zero. This event depends only on the host.

An identity changes no row. A nonidentity cannot commute with every generating letter, since the centre of $A_5$ is trivial. The [multiplication table check](checks/check_swap_comparison.py) gives five as the largest size of a nonidentity centralizer. Choose $k$ positions carrying a frequent noncommuting letter. At least $100k$ rows witness the change. This proves the OR rule uniformly. On balanced words one can take $k=11n/12$ for this bound, since at most five of the sixty possible letters commute with a nonidentity.

For comparison, the expected number of ordered pairs of different row addresses for which the second already equals the first with the first two positions exchanged is $m(m-1)/(n)_9=O(n^{-5})$. Here $(n)_9$ is a falling factorial. This only rules out direct lookup of a transposed row. A circuit can combine many original products.

## 3. Predicting the comparisons with errors

The following implication uses only the original products at decoding time. Suppose a procedure on $(H,Y)$ **predicts** the comparison vector with at most $\epsilon m$ errors on each promised word, where $\epsilon=10^{-10}$ on eligible words, or $10^{-5}$ on balanced words. The errors can be adversarial. Then one can invert on the same host in polynomial time given that procedure, with high probability over $H$ simultaneously for all promised inputs. The statement also works for polynomial-size circuits. These are sufficient constants. The predictor uses the same fixed host for all rows, with one shared budget. Its inputs contain no second evaluation.

**Step 1.** Put $i$ in $S$ when fewer than $50k$ predicted changes are incident to it, with $k$ as above for the relevant promise. Misclassifying one position costs at least $50k$ incident errors. Each row has only two endpoints, so at most $2\epsilon m/(50k)<n/20000$ positions are misclassified. Thus $|S|\ge n/121$ and at least 99 percent of its positions hold the identity.

**Step 2.** For each $i$, vote for its letter using the raw products of rows starting at $i$ whose eight other positions belong to $S$. Use arbitrary tie breaking. These votes are exact when all eight are identities. Uniformly over all such sets $S$ and all subsets $U\subseteq S$ of size at least $0.99|S|$ consisting of identity positions, only a constant number of positions can lack a strict majority of all-$U$ rows among their voting rows.

To see this, fix $S,U$ and a set $B$ of $b$ purported bad positions. In a row starting in $B$ with the other eight entries in $S$, the conditional chance that all eight belong to $U$ is at least $0.9$ for all sufficiently large $n$, even after excluding the first position. This follows by sampling eight distinct positions and bounding the probability of hitting $S\setminus U$. The probability $p$ of a qualifying row is at least $(b/n)242^{-8}$. Give the row score $+1$ for an all-$U$ vote, $-1$ for another qualifying vote and zero otherwise. For row score $X$,

$$
\mathbb E[2^{-X}]\le 1-p+0.45p+0.2p=1-0.35p.
$$

If all $b$ positions lack a strict clean majority, the total score is nonpositive. Independence gives probability at most $\exp(-35bn/242^8)$. Union bound over $3^n n^b$ choices with any fixed integer $b>242^8\log(3)/35$. This proves the uniform claim. The constant here is enormous. The small-instance experiment below tests the comparison rule alone.

**Step 3.** Correct the remaining errors in one simultaneous round. For each position $i$, use every row starting at $i$ to vote for $Y_r$ times the inverse of the ordered product of the other eight tentative letters. With high probability every position starts at least $50n$ rows and each ordered pair of distinct positions occurs as first and later in at most $\lceil\log n\rceil$ rows. The first bound follows from a binomial mean of $100n$ and a union bound over positions. For the second, the mean is $800n/(n-1)$ and the bound $(e\mu/t)^t$ at $t=\lceil\log n\rceil$ beats the $n^2$ choices asymptotically. At most $b\lceil\log n\rceil$ votes at any position are corrupted. A strict majority gives the true letter. Both voting rounds count at most $m$ votes over a fixed alphabet. They have polynomial running time and admit polynomial-size circuits, including the fallback for a tied vote.

These arguments hold without independence between the guessed set and the data. Conversely an inverter computes every swap bit exactly. Thus on typical hosts, a polynomial-size **per-input approximate prediction of the whole change vector** and polynomial-size exact inversion imply one another. The result requires a worst-case guarantee over promised inputs. Mean error over words is a different condition. It gives no method of producing the predictions from the public array. The [sparse pivot note](sparse-pivots.md) studies a different, much sparser type of input to a decoder.

## 4. Finite controls

Run `python3 -B checks/check_swap_comparison.py` from this directory. The [program](checks/check_swap_comparison.py) imports the same multiplication table as [the prediction checks](checks/check_prediction.py). It computes both products explicitly. The identity decoder sees just the two leading indices and the change bit for each row.

In the [recorded run](checks/swap_comparison_results.txt), the program drew 360,000 ordered nine-tuples for a balanced word at $n=60$. All 60 identity decisions were correct. The least multiplicity of an unordered leading pair was 153. No transposed row was present by direct lookup. This is a balanced finite test outside the large-$n$ eligible regime. On a cyclic group all changes disappear.

If one keeps both products in full, their quotient is the commutator of the two leading letters. The program also checks that the 60 sets of possible commutators with the first letter fixed are distinct. This control uses more data than the one-bit prediction problem. The checks do not test the asymptotic voting thresholds or supply a passive predictor.
