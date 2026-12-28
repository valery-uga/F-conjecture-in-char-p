# Checking the representative inequalities in §8.4

[TableLoopGlobal](TableLoopGlobal.lean) proves that the elementary two-label squares imply submodularity everywhere. It transfers squares from orbit representatives and their complements to arbitrary masks. For a partition into four flags, submodularity gives

$$
h(AC)+h(AD)\ge h(A)+h(B).
$$

If $h(AB)\ge h(C)+h(D)$, adding the two inequalities proves the required F-inequality. The same argument applies to the other two orders. The remaining cases in `Loop.Global.Residual` therefore require three strict inequalities simultaneously.

## The four families

* **Ordinary masks.** [TableResidualDescent](TableResidualDescent.lean) takes a hypothetical violation on three disjoint flags and shrinks the flags to a violation minimizing their total cardinality. In each of the six ordered pairs, shrinking the first flag must now strictly decrease the submodularity gap. [TableCriticalSort](TableCriticalSort.lean) orders these flags by size and reduces the verification to two pair unions. Each label in either union must have marginal height strictly less than the singleton height.
* **One center.** Put $L=Z\setminus A$. The signed-center distance bound limits $|L|$ to at most two or three for order 11 and three or four for order 13, depending on the choice of $Z$. The kernel enumerates these lost sets, checks a permutation fixing $Z$ and carrying each nonempty $L$ to a listed representative, and then covers every nonempty $B\subseteq L$. The two remaining flags can be any disjoint subsets of $(Z^c\cup L)\setminus B$. The proof uses the binary subdivision described below.
* **Nested centers.** Write $R=X\setminus A$. A residual inequality requires a nonzero correction on $R$. The two distance bounds give $|R|\le6$ at order 11 and $|R|\le8$ at order 13. The population count across all orbit representatives leaves one possible rank at order 11 and seven at order 13. [TableResidual11](TableResidual11.lean) excludes the former. At order 13, [TableResidualRoutes](TableResidualRoutes.lean) verifies the placements of both centers. The correction is exactly one whenever the placement is possible. The resulting intervals reduce, up to a permutation and reversal, to four. [TableResidualTrees](TableResidualTrees.lean) gives a spanning tree on the labels of each interval, with a strict two-label square somewhere in its cube for every edge. An additive split would place both ends of each such edge on the same side, so no nontrivial split is additive. Integrality makes the strict submodularity gap at least one, which covers the correction in [TableResidual13](TableResidual13.lean).
* **Different directions.** [TableLoopCross](TableLoopCross.lean) uses two additivity identities with disjoint increments inside the two differences of the centers. [TableLoopCorners](TableLoopCorners.lean) proves that it suffices to check each identity with both increments as large as possible. [TableEndpoint11](TableEndpoint11.lean) and [TableEndpoint13](TableEndpoint13.lean) establish both equalities on each of the eight normalized center pairs, using five orbit ranks per field order.

## The one-center decision trees

Fix $B$ and write $G(Y)=h(B)+h(Y)-h(B\cup Y)$. Submodularity implies that $G$ is increasing on sets disjoint from $B$. The F-inequality for flags $B,C,D$ and their remaining complement is

$$
G(C)+G(D)\le G(C\cup D).
$$

At each node the checker maintains $C\subseteq U$, $D\subseteq V$ and $E\subseteq C\cup D$. A leaf is valid if $G(U)\le0$, $G(V)\le0$, or $G(U)+G(V)\le G(E)$. Otherwise a label can be excluded from $C$, or placed in $C$ and hence excluded from $D$. In the latter branch it is adjoined to $E$. The roles of the two flags may be reversed. If $U=V$, symmetry reduces the two possibilities to a single branch.

[TableResidualCover](TableResidualCover.lean) proves the rules, [TableResidualRun](TableResidualRun.lean) checks their composition, and [TableResidualForest](TableResidualForest.lean) proves coverage. [TableResidualFast](TableResidualFast.lean) proves an equivalent evaluation order. [TableResidualData11](TableResidualData11.lean) and [TableResidualData13](TableResidualData13.lean) store the proposed trees as sequences of 24-bit instructions. The kernel checks the instructions against the height tables, including every selected permutation. The two certificates have 3,985 and 40,232 nodes respectively.

## Independent computations and regeneration

Run in `lean` with a C++17 compiler supporting the GCC bit-count builtins. For a separate exhaustive check against the hexadecimal tables, use

```sh
c++ -O3 -std=c++17 table_loop.cpp -o /tmp/fp-table-loop
/tmp/fp-table-loop ../odd >/tmp/fp-table-loop.txt
diff -u table_loop_expected.txt /tmp/fp-table-loop.txt
```

The progress messages go to standard error. The program regenerates the orbits and evaluates all four original loop families as well as the reduced tests. It reports margins and counts of equalities. A negative margin terminates the run with an error.

For an additional check of the minimal triples, use

```sh
c++ -O3 -std=c++17 table_residual.cpp -o /tmp/fp-minimal
/tmp/fp-minimal
```

The ordinary test reports one representative at order 11 and none at order 13. The one-center test uses all disjoint subsets of the enlarged ambient set above and counts occurrences over all normalized lost sets. It reports zero for both centers at order 11 and four per center at order 13.

To compare the one-center certificates with a fresh run of the generator, use

```sh
c++ -O3 -std=c++17 table_residual_branch.cpp -o /tmp/fp-branches
python3 table_residual_generate.py /tmp/fp-branches --check
```

Removing `--check` regenerates both `TableResidualData` files in place.

Neither program is needed by Lean once the certificates are present.

