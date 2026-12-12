# Kernel R · Recovering a word from shared ordered blocks

*Finite experiments and independent replay · 12 December 2026*

Can the same sequence of deductions recover two different words from the same host? In the first example below the identity moves from position 4 to position 19. All row choices, block offsets and guessed positions remain unchanged. With the host and schedule fixed, only the public products change.

## 1. What the decoder receives

Use the eligible law of [Two closures, §1](two-closures.md). The host has $100n^2$ independent ordered nine-tuples of distinct positions. Each answer gives the ordered product of the nine letters of a word in $A_5^n$. In the range $30\le n<60$ eligibility forces exactly one identity, since its count lies in $[n/120,n/30]$. Every letter present exceeds the frequency threshold for generation. We check that the letters used generate the group.

The [host generator](checks/ordered-blocks/host.cpp) and [word generator](checks/ordered-blocks/generate.py) are separate from the [decoder](checks/ordered-blocks/invert.cpp). We record all eligible preimages when every identity location admits a complete schedule. An unresolved location leaves the full list open. The balanced law at $n=60$ is outside this experiment.

## 2. A step involving two rows

Try a location $p$ for the identity and erase it in every row. Suppose two remaining rows have the same consecutive ordered block of positions. Write $W$ for its unknown product. The equations

$$
 y=L W R,\qquad y'=L' W R'
$$

give

$$
 L^{-1}yR^{-1} R'(y')^{-1}L'=e .
$$

No letter of $W$ needs to be known. If all exterior positions except one are known and the last position occurs exactly once outside the block, this relation determines its letter. The exterior parts may share known positions. The [scheduler](checks/ordered-blocks/ordered.hpp) excludes a repeated unknown from this step. It also uses direct solution of a single row with one unknown.

For each identity location the scheduler groups equal windows of length five, extends each match to a maximal aligned run and tries small sets of guessed positions. If this fails it retries with length four. With $h$ guessed positions it runs every one of the $59^h$ assignments of nonidentity letters. It rejects a second identity, checks the original public rows and tests generation.

**Exhaustion.** Every eligible preimage fixes one of the tested identity locations and one seed tuple. At each step the determined letter agrees with the preimage by uniqueness of solution for a single occurrence. Induction recovers the entire word. Checking the original equations excludes spurious candidates satisfying only the derived relations. A complete family of schedules therefore works on any new table on this host. Uniqueness is tested separately for each table.

The [Python replay](checks/ordered-blocks/replay.py) checks every match and the known positions at each step. It obtains $W$ by stripping the known factors from the reference answer, then inserts that product into the other row and solves for the remaining letter. The C++ implementation compiles a signed expression for the same step. The two implementations also enumerate even permutations independently, one by cycle count and the other by inversion parity.

## 3. Complete lists at size 30

The [reproduction script](checks/ordered-blocks/run.sh) uses the seeds below. Each host has 90,000 public rows. Positions are numbered from zero.

| Host seed | Word seed | Guesses across all 30 pins | Eligible words | Identity position |
|---|---|---|---|---|
| 1741 | 935 | 6,161,370 | 1 | 4 |
| 1 | 1 | 5,353,778 | 1 | 23 |
| 2 | 2 | 5,555,676 | 1 | 29 |
| 3 | 3 | 5,757,574 | 1 | 7 |

On the first host, the five-position comparison alone left pin 17 open at three guesses. Four-position runs closed that gap. For the second word on this host, keep only the schedule lines and discard the words, counts and verdicts. The [reuse check](checks/ordered-blocks/reuse.py) recovers the new word with seed 457, including the new identity position 19. The test compares the result with the separately generated word. See the [transcript](checks/ordered-blocks/results.txt).

## 4. One pin and the first failures

With host seed 1741, the [three-guess search](checks/ordered-blocks/sizes.txt) leaves position zero open at sizes 32 and 35. The [four-guess search](checks/ordered-blocks/sizes4.txt) gives a schedule in both cases. With word seed 935, running all 12,117,361 assignments excludes identity at that position on both tables. The [independent check](checks/ordered-blocks/check_pin.py) verifies the exclusion before checking an eligible witness on the opposite side. These runs settle one bit each. Full word uniqueness at those sizes remains untested.

With the same host seed and position, the search found no schedule through four guesses at sizes 40, 45, 50, 55 and 59. These are individual hosts.

**Why the small examples do not extrapolate.** Suppose a single identity and three other letters are initially supplied. A nine-position row cannot yet determine a letter. If a pair with a shared block of length $k$ supplies the first new letter, the union of the two original rows has size at most $k+5$, including the identity. Their intersection therefore has size at least $\max(k,13-k)\ge7$. Two independent random rows have this much overlap with probability $O(n^{-7})$. Even after counting $O(n^4)$ row pairs the probability tends to zero. This argument concerns the same four initially supplied positions and this two-row inference as the host grows. Eligibility also ceases to specify a single identity. The experiment gives no general polynomial-time decoder or circuit lower bound.

## 5. Reproduction

Run the following command from this research directory with Bash, GNU C++17, Python 3.10 or later and NumPy. The script regenerates the data in a temporary directory, runs the independent replays and compares the three transcripts. It is separate from the Python suite.

~~~sh
bash checks/ordered-blocks/run.sh
~~~

For one complete table use the following commands in [the program directory](checks/ordered-blocks/). The first decoder argument caps the seed size. An optional second argument restricts enumeration to one location, as in `./invert 4 0`. Exit status 2 reports an unresolved location.

~~~sh
g++ -std=c++17 -O3 host.cpp -o host
g++ -std=c++17 -O3 invert.cpp -o invert
./host 30 1741 > tuples.txt
python3 -B generate.py tuples.txt 935 private-word.txt > public.txt
./invert 3 < public.txt > proof.txt
python3 -B replay.py public.txt proof.txt
~~~

A public file begins with the number of positions and rows, followed by nine indices and one product per line. Letter IDs index the even permutations of five points in lexicographic order, with $ab(i)=a(b(i))$. The identity is zero. Each plan gives a pin and a bit mask of seed positions. Each step gives the target, two zero-based row IDs each followed by a start offset after identity deletion, then the common length. Length zero means direct solution from the first row. The [size probe](checks/ordered-blocks/probe.cpp) uses only the tuples.
