# Counterexamples to the F-conjecture in positive characteristic

This repository contains the computer verifications and two supplements
to Valery Alexeev’s paper *Counterexamples to the F-conjecture in positive
characteristic*. References to the paper follow `fp2.tex`. The coefficient
tables and lists of centers are part of the definitions of the divisors.

## Supplements

- **A.** [A logarithmic bound for the number of marks](asymptotics/proof.pdf)
  proves the estimate for $n_0(p)$ in Remark 1.4(2).
  [LaTeX source](asymptotics/proof.tex)
- **B.** [Nonlifting of the counterexamples to the F-conjecture](nonlifting/proof.pdf)
  proves that the maps in Theorems 1.1 and 1.2 do not lift to characteristic
  zero, even after a finite cover. Proposition B.1 also gives the criterion
  used for the projected curves in Supplement A.
  [LaTeX source](nonlifting/proof.tex) · [Lean proofs and hypotheses](nonlifting/README.md)

Each supplement compiles independently. From the repository root, run

~~~sh
latexmk -pdf -cd asymptotics/proof.tex
latexmk -pdf -cd nonlifting/proof.tex
~~~

## Lean formalization

The [Lean 4 project](lean/) verifies the numerical assertions of
Theorems 1.1 and 1.2 and the bounds on $n_0(p)$ in Corollary 1.3.
This includes the finite F-nefness checks in characteristics 3, 5, 11
and 13. The proofs assume the standard geometric facts used to compute
intersections on $\overline{M}_{0,n}$ and on the families of curves.
Lean verifies every numerical result in Table 1. In characteristic
three, [ThreeNative](lean/compiled/ThreeNative.lean) verifies (5.4) and
[the descent argument](lean/Descent.lean) proves the bound $31{,}107$
of Lemma 5.2 (`FP.Descent.four_flagsOfSquares`).

The nonlifting verification is separate. Lean checks the sign and rank
computations and proves the nonlifting implications under additional
geometric hypotheses. The [nonlifting guide](nonlifting/README.md)
describes these hypotheses and links to their definitions. The
[audit log](nonlifting/lean.log) records the theorem signatures and
axiom dependencies. The geometric arguments have not been formalized
in full.

| Numerical result | Lean declaration |
| --- | --- |
| Theorem 1.1 | [`FP.Paper.Checked.theorem_1_1`](lean/compiled/Results.lean) |
| Theorem 1.2 | [`FP.Paper.Checked.theorem_1_2`](lean/compiled/Odd.lean) |
| Corollary 1.3 | [`FP.Paper.Checked.corollary_1_3`](lean/compiled/Results.lean) |
| Remark 1.4(2) | [`FP.Sample.logarithmic_bound`](lean/LogBound.lean) |

Five finite computations use Lean’s `native_decide`, which also trusts
the Lean compiler. The [audit report](lean/logs/compiled.log) lists the
hypotheses and axiom dependencies of the three main results. The
[project guide](lean/README.md) explains the scope of the kernel-only
proofs and gives instructions for running individual checks.

With Lean installed via Elan, Python 3.9 or later and a C++17 compiler,
run the following from the repository root to check the paper and the supplements.

~~~sh
cd lean
lake exe cache get
sh check.sh --compiled
sh check.sh --nonlifting
~~~

The `lake` command fetches the pinned dependencies and the mathlib
cache. The build regenerates large auxiliary files locally.
The Python and C++ driver below runs independently of Lean.

## Python and C++ checks

Use Python 3.9 or later and a C++17 compiler such as GCC or Clang. Python
uses only its standard library. The input data are included in the repository.
All calculations use integers, rational numbers or finite fields.

From the repository root, run

~~~sh
python3 run.py
~~~

The [driver](run.py) runs nine Python programs and compiles and runs four
C++ programs in a temporary directory. It uses `c++` by default. To choose
another compiler, set `CXX`, for example `CXX=clang++ python3 run.py`.
Keep assertions enabled and run Python without `-O`.

A successful run ends with `All requested verifications passed.` Compare
the output with [expected.log](expected.log). The order of entries in a
printed dictionary may vary. The full run took about 15 minutes on the
machine used to check the paper. The 40-mark calculation takes most of
that time.

To check selected groups, pass their names as arguments. For example,

~~~sh
python3 run.py p7 asymptotics
~~~

To run only the Python programs, use `python3 run.py --python-only`.
This skips the C++ enumerations for `p3`, `p5` and the orders 11 and 13 in
`odd`. All four are needed for the full verification.

## Guide to the calculations

The degrees in the last column are the degrees of the pullbacks of the
divisors to the parametrizing line.

| Paper | Groups for `run.py` | Curve or estimate | Degree |
| --- | --- | --- | ---: |
| §4 | [`p2`](p2/) | Characteristic 2, 33 marks | −2 |
| §5 | [`p3`](p3/) | Characteristic 3, 28 marks | −4,248,000 |
| §6 | [`p5`](p5/) | Characteristic 5, 40 marks | −96 |
| §7 | [`p7`](p7/) | Characteristic 7, 17 marks | −1 |
| §8 | [`odd`](odd/) | Full paired power curves for $q=11,13,17,25$ | $-2(q+1)$ |
| Supplement A | [`asymptotics`](asymptotics/) | Numerical estimates for the logarithmic bound | — |
| [Supplement B](nonlifting/) | [`p2`](p2/), [`p3`](p3/) | Sign cancellation and matrix ranks | — |

The notation below follows the corresponding section of the paper. A subset
of labels is stored as a nonnegative integer. Bit $i$, starting with the
least significant bit at index zero, is one exactly when label $i$ belongs
to the subset.

### §4. Characteristic two

[`p2/check.py`](p2/check.py) reads [`centers.txt`](p2/centers.txt) in the
order of the table in §4.2, from top to bottom. Each row gives
the mask, radius, cardinality and orbit size. The program constructs the
5,376 permutations of the finite labels and the 13 orbits. It checks that
the blocks together with two copies of each group contain every pair of
finite labels twice.

For a subset $I$ of finite labels, the program minimizes $|I|$, $33-|I|$
and $r_X+\min(w,33-w)$ over the orbit elements $X$, where
$w=|I\triangle X|$. This includes the complements of the centers. For the
two tests it fixes $X$ to a representative and varies $Y$ in its orbit and
the subsequent orbits. The size bounds for the two orientations of (4.2)
are $33-|X\triangle Y|$ and $|X\triangle Y|$. Among 201,152 pairs these
leave 3,983 and 1,637 tests, respectively. The condition $r_X+2r_Y<33$
leaves 14,416 tests of (4.3), of which 4,886 give equality.

### §5. Characteristic three

Write $\mathbf F_{27}=\mathbf F_3[\theta]/(\theta^3-\theta+1)$ and encode
$a_0+a_1\theta+a_2\theta^2$ by $a_0+3a_1+9a_2$, with digits 0, 1, 2.
Use the side of each split omitting the extra mark. The header of
[`p3/weights.txt`](p3/weights.txt) gives $28,w,\tau,\gamma,c$ and the
number of orbits. Each remaining row gives the least mask in an orbit and
its value of $h$ **before** subtracting $c=32,000$.

The failure of submodularity in §5.2 can be read directly from four rows.
For $I=\lbrace 0,2,\theta,2+\theta,\theta^2\rbrace$ as in the paper, put
$X=I\cup\lbrace 1\rbrace$ and $Y=I\cup\lbrace 1+2\theta\rbrace$.
The masks of $X$ and $Y$ are 559 and 685, so those of $X\cap Y$ and
$X\cup Y$ are 557 and 687. The table gives

$$
h(X\cap Y)+h(X\cup Y)-h(X)-h(Y)
=1867866050+2615012465-2241439260-2241439252=3.
$$

[`p3/verify.cpp`](p3/verify.cpp) expands the 64,200 orbits for Lemma 5.2.
Translation by the span of $1,\theta$ minimizes the low nine bits, with
ties broken by the least translation code. The program checks the orbit
assignment of all $64\cdot 2^{18}$ resulting masks. Single-label changes
identify the $\gamma$-centers for $\gamma=550$. Second differences give
$\sum_k\sigma_k=265$. Complementation exchanges base sizes $k$ and $26-k$.

The nonempty proper $\gamma$-centers omitting the extra mark $\ast$
form 32,768 orbits. This choice of side accounts for each split once.
The program orders the orbits by $h$ and then by their
least masks. It fixes $X$ at the representative of each orbit and
lets $Y$ range over that orbit and all later orbits. It tests the
1,566,926,901 pairs satisfying $h(X)+2h(Y)<\omega(V)$, where
$\omega(V)=27w+\tau$. The bounds by subset size leave 1,170,214,172 pairs for
which the program looks up $h(X\triangle Y)$. After this lookup,
63,207,141 pairs require evaluation of the four positive terms in (5.4).
The largest defect among these pairs is 137.

When label $i$ moves from $A$ to $C$, put $A'=A\setminus\{i\}$.
By symmetry we can apply (5.3) to the first and last inclusions in
the chain $\emptyset\subseteq A'\subseteq A'D\subseteq A'BD$.
The two sums use disjoint ranges of cardinalities, so together they
contribute at most $\sigma=265$. Each move decreases the defect by at
most $\gamma+\sigma=815$. With at most 38 moves, Lemma 5.2 gives the bound

$$
137+38(550+265)=31{,}107.
$$

Subtracting $c=32{,}000$ on nonempty proper subsets gives F-degree at
least $32{,}000-31{,}107=893$ and changes the degree on the constructed
curve from −15,000,000 to −4,248,000.

### §6. Characteristic five

In [`p5/centers40.txt`](p5/centers40.txt) the first line gives the number
of deletions, the deleted labels and $c=1081$. Subsequent rows give a
representative mask, the radius and the orbit size. Number the remaining
labels in increasing order from zero. Under the group of order 24 the
480,070 rows give 11,472,372 centers before complementation.

[`p5/support.py`](p5/support.py) checks the 1,300 crossings of blocks of
different directions, the group action and the block values. Only exact
matches with centers of radius at most 14,053 need be tested. The least
listed radius is 14,029 and changing one label costs at least 1,081.

[`p5/verify.cpp`](p5/verify.cpp) checks all orbit sizes and the two
hypotheses of Lemma 6.2. It orders the families by increasing radius,
breaking ties by file order. It takes the family indices in nondecreasing
order, allowing repetitions, and fixes the first center to its representative.
In (6.2) it tries both orientations of $Y$ and in (6.3) both orientations
of $Z$. In (6.3), complementing $X$ or $Y$ permutes the four terms on
the left by symmetry of $h$. Complementing $Z$ at the same time preserves
the symmetric difference on the right.

Let $R$ be the sum of the radii. Write $d=w(X\triangle Y)$ in (6.2) and
$d=w(X\triangle Y\triangle Z)$ in (6.3). The inequalities are automatic
if $R+d\ge 52c$. For $R<52c$ the search radius in units of $c$ is
$b=\lfloor(52c-1-R)/c\rfloor$. At most $\lfloor b/2\rfloor$ bits on
the 12 single marks can differ. For rows sharing the same value of
$\lceil r_X/c\rceil$ the program first uses the least radius, then checks
each candidate at its actual radius.

| Test | Candidates with $R<52c$ | Tested with $R+d<52c$ |
| --- | ---: | ---: |
| (6.2) | 5,513,293,940,116 | 86,352,154 |
| (6.3) | 1,908,591,100,240 | 427,008 |

The program reports the full boundary and cotangent contributions,
$1{,}093{,}876-1{,}093{,}972=-96$. Each of the 14 complete pairs $P_j$
is recorded 12 times and satisfies $h(P_j)=2c$. The proof of Theorem 6.1
cancels the contribution of these pairs against the corresponding part
of the cotangent contribution. Subtracting $14\cdot12\cdot2c=363{,}216$
from both totals gives $730{,}660-730{,}756=-96$.

### §7. Characteristic seven

[`p7/check.py`](p7/check.py) evaluates $g$ on all $2^{16}$ subsets and
checks invariance under the generators of the group. There are 168 orbits
of subsets $U$ with at least three labels. For each representative the
program enumerates partitions $U=A\sqcup B\sqcup C$ into three nonempty
parts, putting the first label in $A$ and the first remaining label in $B$.
The program performs 13,122,077 direct tests of (7.1). Weighting each
test by the orbit size of $U$ gives 694,337,290 partitions, of which
13,832,176 give equality. The minimum and maximum of the left side
of (7.1) are 0 and 18.

### §8. Odd prime powers

The uniform construction in Theorem 8.16 covers $q>25$ and $q=19,23$
without a computer calculation. The four remaining orders use the
following checks.

- [`odd/q25.py`](odd/q25.py) and [`odd/q17.py`](odd/q17.py) construct the
  weighted families of Theorem 8.19 and check the applicable incidences
  (C1)–(C5) of Proposition 8.20. The corresponding
  [Lean declarations](lean/IncidenceProposition.lean)
  retain the earlier names `proposition_8_19_25` and `proposition_8_19_17`.
  Simultaneous complementation reduces the tests to pairs with at
  least one small center. The two Python programs also check the local
  inequalities for sets crossing nested centers in Lemma 8.9 and the
  bounds and necessary conditions in Lemma 8.10. The values of $M$ are
  15,611,703 and 183,746,885,511, and the degrees are −52 and −36.
  In the output of `q17.py`, `T` denotes the 4,896 sets in $\mathcal L$.
  The full family $\mathcal T$ in §8.3 contains $612+612+4896=6120$ sets.
- [`odd/tables.py`](odd/tables.py) checks that the hexadecimal digits in
  [`q11.txt`](odd/q11.txt) and [`q13.txt`](odd/q13.txt) agree with the
  coefficients embedded in the C++ programs. The digits give the
  corrections in order of increasing least orbit mask, as in §8.4.
- [`odd/q11.cpp`](odd/q11.cpp) and [`odd/q13.cpp`](odd/q13.cpp) expand
  3,412 and 31,882 orbits, check the symmetry reductions and evaluate
  the F-inequalities in the proof of Theorem 8.21. The four `Checks`
  lines follow families (a)–(d) of Proposition 8.4(2) in that order.
  These families cover all critical partitions and also include some
  noncritical ones. The degrees are −24 and −28.

### Supplement A. Logarithmic bound

[`asymptotics/check.py`](asymptotics/check.py) enumerates the 11 isomorphism
types of simple graphs with five edges, maximum degree at most two and
no isolated vertices. It checks that each contains four vertex-disjoint
edges or one of the four graphs in Lemma A.4. For those four graphs it
computes the Fourier coefficients by summing over sign vectors. The
smallest lower bound is $72413/32000>2.26$.

The same program checks the numerical bounds in Proposition A.7 and the
sampling estimates in §A.5 using rational arithmetic. It uses 60 terms of
the series for $\exp(25)$ to bound the logarithm at $q=140,000,000$.
The final comparison is $50759/9000000<57/10057$. The proof of existence
is probabilistic. This check uses no random trials.

### Supplement B. Nonlifting

The driver runs the sign check in the `p2` group and the rank check
in the `p3` group. To run just these two checks from the repository root, use

~~~sh
python3 p2/sign.py
python3 p3/nonlift.py
~~~

[`p2/sign.py`](p2/sign.py) checks the table in Proposition B.3 and
independently multiplies all 42 bracket identities (B.2). Once the
arguments are ordered, the exponents of all 112 brackets vanish and
the remaining sign is $-1$.

[`p3/nonlift.py`](p3/nonlift.py) constructs the matrix of Lemma B.6 over
$\mathbf F_{27}$ from (5.1) in the paper and (B.4) in the supplement.
Its 702 rows are indexed by triples $(z,b,i)$. The first 513 columns
comprise 351 monomials and 162 vectors defining the quotients. The next
11 columns are the $Q_k$, and the last is the error column. The ranks
at 513, 524 and 525 columns are 488, 499 and 500, respectively.

For the hypotheses, Lean declarations and commands for verifying
these results, see the [nonlifting guide](nonlifting/README.md).
