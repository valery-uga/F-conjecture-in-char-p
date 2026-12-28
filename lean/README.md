# Lean proofs for the positive-characteristic paper

**All finite F-nefness tests for the stated bounds are now proved in Lean 4.** [Results](compiled/Results.lean) and [Odd](compiled/Odd.lean) give the numerical assertions of Theorems 1.1 and 1.2 and the bounds in Corollary 1.3. They assume the geometric rules for the constructed families. They have no remaining numerical hypotheses. Five closed finite checks use `native_decide`, so these results trust Lean's compiler as well as its kernel. These numerical results make no claim about nonlifting. Some separate, conditional results on nonlifting are described below.

[MainResults](MainResults.lean) contains `FP.Paper.failure` and `FP.Paper.failure_above`. They need no unverified numerical inputs. [AllPrimes](AllPrimes.lean) chooses extensions of degree 3 at 3 and degree 2 at 5, 11 and 13. It uses the dedicated examples at 2 and 7. The middle column records the bounds obtained from the kernel proofs and the geometric rules alone. The last column includes the compiler-assisted checks. Each entry is an upper bound on the first failure.

| Characteristic | Kernel-only bound given geometric rules | Bound in the paper |
| --- | ---: | ---: |
| 2 | 33 | 33 |
| 3 | 56 | 28 |
| 5 | 52 | 40 |
| 7 | 17 | 17 |
| 11 | 244 | 24 |
| 13 | 340 | 28 |
| $p\ge17$ | $2(p+1)$ | $2(p+1)$ |

The proofs of the negative degrees, integral coefficient presentations and geometric map properties are independent of the finite F-nefness tests. See [SmallPositive](SmallPositive.lean), [ThreeMapFinal](ThreeMapFinal.lean), [PairedMapOdd](PairedMapOdd.lean) and [OddDegrees](OddDegrees.lean). These are conditional on the stated moduli, surface and curve facts. The proof uses abstract spaces with intersection pairings. It does not build the moduli scheme in Lean.

## The bound in the introduction

[LogBound.lean](LogBound.lean) proves the bound in the [supplement](../asymptotics/proof.pdf) as `FP.Sample.logarithmic_bound`. For a prime $p\ge 140\,000\,000$ the conclusion, expressed using the least failure in [Numerical.lean](Numerical.lean), is

$$
 n_0(p)\le 2\left\lceil\frac{2}{(0.0105)^2}\log(420p)\right\rceil.
$$

Here `Real.log` is the natural logarithm. The geometric input `FP.Sample.StandardPairing` gives the flag, boundary and cotangent intersection rules for arbitrary symmetric heights with integral scaled coefficients on the projected sections. It supplies neither a choice of pairs nor any F-inequality or sign of a degree.

* [Asymptotic](Asymptotic.lean) proves the character identities, estimates for sampling without replacement, tail bounds, deletion estimate and the strict numerical inequalities. [Four](Four.lean) supplies the cubic character estimate.
* [Sample](Sample.lean) implements the sample space, the bad events, the projection and its contacts. It proves the required intersection bounds, sign separation over the quadratic extension, integrality after multiplication by $10^4n$ and strictly negative contact degree, including contacts at the discarded parameters.
* [SampleEdges](SampleEdges.lean), [SampleClique](SampleClique.lean) and [SampleGraph](SampleGraph.lean) prove the activity bounds of §A.3. The proof uses direct intersection estimates for adjacent and disjoint edges. It avoids the graph enumeration in the written proof. [Walsh](Walsh.lean) separately verifies the four Walsh identities and their numerical consequences under the stated moment bounds.
* [BinaryF](BinaryF.lean) and its dependencies handle every choice of minimizing entries. [SampleF](SampleF.lean) assembles these results as `FP.Sample.supplement` over an arbitrary odd finite field in the stated range. [LogBound](LogBound.lean) checks the contact hypotheses over extensions, applies the geometric pairings, and specializes to the prime field.
* [ProjectLift](ProjectLift.lean) also proves nonlifting for the **same sample**, relative to the additional geometric hypotheses described below. These are unnecessary for the upper bound.

## Nonlifting after finite covers

[Supplement B](../nonlifting/proof.pdf) contains the geometric arguments.
Its [guide](../nonlifting/README.md) matches the proofs with Lean declarations,
identifies their additional geometric hypotheses, and gives the correspondence
with the earlier numbering in the Lean source comments.
The [separate entry point](../nonlifting/Verify.lean) includes both forgetful
arguments without requiring the F-nefness of the divisors.

## Reproduction

Use Lean 4.33.1 with the compiled mathlib dependencies pinned in [lake-manifest.json](lake-manifest.json). Run the desired command from this directory.

```sh
sh check.sh --bound
sh check.sh --nonlifting
sh check.sh
sh check.sh --compiled
```

* `--bound` builds just the logarithmic bound and its dependencies.
* `--nonlifting` builds the dependencies of Supplement B, checks the two
  forgetful arguments, prints the types of the nonlifting results and
  audits the axioms of every declaration in these modules.
  [Recorded output](../nonlifting/lean.log)
* The default command builds every top-level Lean file in a fresh directory with warnings as errors. [Audit.lean](Audit.lean) checks all local declarations using `Lean.collectAxioms`. The only permitted axioms in this part are `propext`, `Classical.choice` and `Quot.sound`. Audit success for a conditional theorem verifies its implication. The hypotheses are visible in [MainResults](MainResults.lean).
* `--compiled` also builds the [compiler-assisted proofs](compiled/) in that same fresh directory. These use Lean's `native_decide`, which trusts the compiler and its evaluation of the specified closed Boolean tests. The kernel checks the proofs relating these tests to the paper. [The second audit](compiled/Audit.lean) checks all declarations in this directory and requires exactly the five named decisions in the corollary. [The second build script](compiled/check.py) uses code generated from the listed Lean modules by the pinned toolchain to accelerate the largest loops.

[lean-local.sh](lean-local.sh) uses the dependencies in `.lake/packages`. With Elan installed, run `lake exe cache get` in this directory to prepare the mathlib cache. If you already have the pinned dependencies compiled elsewhere, set `MATHLIB_PACKAGES` to that project's `.lake/packages` directory.

[check.py](check.py) uses Python 3.9 or later and a C++17 compiler. It defaults to two workers. Set `FP_JOBS=1` to reduce peak memory. The larger calculations take substantial time and memory. The script reads the original inputs in [p2](../p2/), [p3](../p3/), [p5](../p5/) and [odd](../odd/) and verifies their SHA-256 digests together with those of the two orbit witnesses. Once the dependencies are installed, all computations run locally.

The [kernel audit](logs/lean.log) and [compiler-assisted audit](logs/compiled.log) record the staged verification and source digests. The full clean-build command repeats the computations from source.

On a fresh checkout the scripts generate the large auxiliary tables as needed. [three_test_routes.cpp](three_test_routes.cpp) and [three_test_pairs.cpp](three_test_pairs.cpp) propose switch settings, [three_split.cpp](three_split.cpp) proposes a candidate list, and [table_squares.py](table_squares.py) produces the two dense height tables. The [pair hints](compiled/five_hints.cpp) supply candidate indices. The correctness proofs check the relevant properties of these inputs. None of the external programs is called from the mathematical decision procedures.

## Finite F-nefness calculations

* **Characteristic three.** [ThreeSquareFinite](ThreeSquareFinite.lean) proves all 5,636,112 finite and 866,700 mixed squares. [ThreeTestCenters](ThreeTestCenters.lean) verifies the 32,768 active rows. The kernel checks all 7,820 pairs on a reduced list and their sharp maximum loss of 137 in [ThreePairReduceCovered](ThreePairReduceCovered.lean). Using this list alone would require a coverage proof. [ThreeNative](compiled/ThreeNative.lean) instead proves the original pair condition by exhaustive evaluation with the verified dictionary and group action. Its proof is independent of the candidate list.
* **Characteristic five.** The kernel verifies the pair region and initial triple cases in [FiveTripleCombined](FiveTripleCombined.lean). It checks a book of 1,055 first pairs giving price witnesses. [FiveComplete](compiled/FiveComplete.lean) supplies the full result. The [pair check](compiled/FivePair.lean) verifies its price witnesses using 9,774,337 proposed indices. The [triple check](compiled/FiveTriple.lean) exhausts the remaining domain from index 43. Lean also proves that the optimized [loop](compiled/FiveSweepCore.lean) agrees with the [mathematical test](compiled/FiveSweepEquiv.lean).
* **Orders 11 and 13.** [TableSquaresVerify11](TableSquaresVerify11.lean) and [TableSquaresVerify13](TableSquaresVerify13.lean) establish the values on the entire Boolean cubes from the orbit leaders, group generators and complementation. They verify every elementary square. The endpoint, [one-center and nested cases](table_residual.md) all use kernel proofs. For an ordinary partition, [descent](TableResidualDescent.lean) and [strict deletion](TableCritical.lean) reduce a minimal violation to two short lists of critical unions. [TablePairProof](TablePairProof.lean) proves that one relative group element suffices. [Sweep11](compiled/Sweep11.lean) checks 19 ordered pairs of types at all 2,640 group elements. [Sweep13](compiled/Sweep13.lean) checks 20 at all 4,368 elements. These last two computations use `native_decide`.

### Independent verification

The original external checks have also passed. They use different enumerations, so their iteration counts need not agree with the Lean decision procedures.

| Case | Object checked | Independent check |
| --- | --- | --- |
| §5 | `Three.SquareTests` and `Three.Pairs` | [three_test.cpp](three_test.cpp) checks all 6,502,812 squares and all 1,584,560,718 eligible group images, including repetitions, without skipping any defect calculation. The maximum pair defect is 137, giving the bound 31,107 in Lemma 5.2. [Output](logs/three-test.log) |
| §6 | `Five.Test.Reduced` | [five_witness.cpp](five_witness.cpp) verifies explicit price witnesses on the larger domain of 86,352,154 pairs and 427,008 triples. [Output](logs/five-witness.log) |
| §8.4 | `Table.Loop.Global.Remaining` at orders 11 and 13 | [table_loop.cpp](table_loop.cpp) checks all four original families, elementary squares and residual inequalities. For 11 it counts 472,578 squares and 19,336 residual tests. For 13 it counts 6,031,775 squares and 73,565 residual tests. [Output](logs/table-loop.log) |

The original programs have their own [reference output](../expected.log). To reproduce the additional independent checks from this directory, run

```sh
python3 table_positions.py
python3 table_count.py --check
for name in three_test five_witness table_loop
do
  c++ -std=c++17 -O3 -UNDEBUG "$name.cpp" -o "/tmp/fp-$name" && "/tmp/fp-$name"
done
```

[table_positions.py](table_positions.py) reports zero-based indices using the original C++ loops. [table_count.py](table_count.py) regenerates candidate orbit witnesses. The kernel separately verifies the witnesses including coverage and ranks. The numerous tests in [table_loop.cpp](table_loop.cpp) for different directions serve as an independent comparison with the endpoint argument.

## Proofs and geometric inputs by section

### §§1–3

* [Numerical](Numerical.lean) models a test curve by a morphism, with degree zero on constant morphisms. It proves the implication from a negative F-nef witness, the least-failure bound, the number-theoretic case split, and passage to more marks under the standard projection formula, section and pushforward rules for F-curves. [Intersection](Intersection.lean) counts repeated collisions. [Surface](Surface.lean) proves the F-criterion and contact formula using individual split intersections, local smoothing orders, the drop in self-intersection at a blow-up, and forgetful pullback. [StarSurface](StarSurface.lean) treats the extra section in §§4 and 7. [BaseChange](BaseChange.lean) proves preservation of F-nefness under extension and the negative-component argument for an effective specialization cycle from constancy of split degrees.
* [Blocks](Blocks.lean) verifies the normalized signed forms, incidences, root multiplicities, and absence of additional collisions over extensions. [IncidenceContacts](IncidenceContacts.lean) uses these computations with the geometric flag, boundary and cotangent formulas. [Immersion](Immersion.lean), [SpecialMap](SpecialMap.lean) and [ProjectLiftContacts](ProjectLiftContacts.lean) supply coordinate and tangent tests. [PairedMap](PairedMap.lean) proves point and tangent separation and meeting the interior, applying the proper immersion criterion. [PairedMapSurface](PairedMapSurface.lean) checks successive strict transforms in the blow-up chart. [PairedMapPrime](PairedMapPrime.lean) transports the actual two prime-field examples through field isomorphisms.
* [ProjectLiftForms](ProjectLiftForms.lean) passes from arbitrary independent forms to the normalized labels. [ProjectLift](ProjectLift.lean), [Projected](Projected.lean), [Nonlifting](Nonlifting.lean) and their dependencies prove the algebra in the specialization argument, through the characteristic-zero resultant contradiction. The geometric data in `Geometry`, `Component`, `Divisors`, `Image` and `Graph` include the valuative chart and boundary degrees, normality and divisor pullbacks, the flat graph and Cartier image, the genus-zero parametrization and proper pushforward of the cycle. The project does not construct these families as schemes. These are additional hypotheses beyond the basic numerical intersection laws.

### §§4–7

* **Characteristic two.** [TwoField](TwoField.lean) and [TwoGeometry](TwoGeometry.lean) check the field of eight elements, the two charts, factorization of all section differences and the cross-ratio. [TwoPrices](TwoPrices.lean) checks the thirteen table rows, sizes and heights. [TwoDegree](TwoDegree.lean) proves the F-inequalities and computes degree −2. [TwoRealization](TwoRealization.lean) proves the pair counts, cotangent contributions and numerical conclusion. [SmallMaps](SmallMaps.lean) derives the immersion and interior conclusions from the forgetful and interior tests. [Obstruction](Obstruction.lean) verifies the bracket argument, including the sign and cancellation of all 42 identities. It uses explicit hypotheses on the realization of the boundary divisors, bundles and evaluation maps.
* The kernel uses the packed orbits in [TwoOrbits](TwoOrbits.lean) and upper-bound witnesses in the thirteen `TwoCase` files. [TwoShuffle](TwoShuffle.lean) verifies closure under two permutations and reduction to the seeds. [TwoSound](TwoSound.lean) proves the packed tests imply the ordered pair and triple inequalities of [Centers](Centers.lean). This proves the required inequalities using a different enumeration from [check.py](../p2/check.py). The group-order and diagnostic loop counts of that Python program are external. The optional [certificate generators](two-certificates/) are unnecessary to compile the proofs.
* **Characteristic three.** [Three](Three.lean) uses the exact table. [ThreeCover](ThreeCover.lean) proves coverage of all $2^{27}$ masks using 64,200 minimal representatives and stabilizer bounds. [ThreeContacts](ThreeContacts.lean) computes the block and singleton values. The corrected degree −4,248,000 is independent of the residual F-inequality tests. [Descent](Descent.lean) and [ThreePairs](ThreePairs.lean) prove the descent implications. [Rank](Rank.lean) and [RankExtension](RankExtension.lean) prove the three ranks 488, 499 and 500 of the 702-row matrix, the error-column obstruction, and preservation under field extension. The lifting argument uses cohomological, local lifting, splitting and projection hypotheses. [ThreeMapSurface](ThreeMapSurface.lean) and [ThreeMapDegrees](ThreeMapDegrees.lean) identify all centers, the boundary degrees and the cotangent degrees. [ThreeMapField](ThreeMapField.lean) proves that the cross-ratios generate the function field by interpolation. [ThreeMapFinal](ThreeMapFinal.lean) also proves the boundary degree argument. The [descent in Lemma 5.2](ThreeTest.lean) uses the square errors jointly. The verified square and pair bounds give defect at most 31,107 and corrected F-degree at least 893.
* **Characteristic five.** [FiveField](FiveField.lean) identifies the restricted labels over a field of order 25. [FiveAction](FiveAction.lean), [FiveBoundary](FiveBoundary.lean) and [FiveRealization](FiveRealization.lean) check the action, block contact degree one and total degree −96. [FiveBuckets](FiveBuckets.lean) proves the reduction to the remaining witnesses, including duplicate images, sorted radii, the weight budget and the twelve-coordinate key. [SurfaceApplications](SurfaceApplications.lean) verifies that empty and singleton contacts disappear under restriction. [FiveRealization](FiveRealization.lean) explicitly requires zero height at the empty set in the general restriction rule and proves it for this divisor. [SmallPositive](SmallPositive.lean) computes boundary degree one and deduces birationality from the projection formula on all integral divisors. [FiveTestReduced](FiveTestReduced.lean) reduces the pair and triple domains, and [FiveTestFirst](FiveTestFirst.lean) proves all instances with both initial indices zero. [SmallMaps](SmallMaps.lean) handles the additional forgetful argument for nonlifting.
* **Characteristic seven.** [SevenCheck](SevenCheck.lean) verifies the full inequality over all partitions in fifteen batches, without an external computational premise. [SevenGeometry](SevenGeometry.lean) combines the cubic contacts, degree −1, flag rules, map tests and nonlifting after forgetting the exterior mark. It uses explicit intersection, immersion, forgetful and specialization laws. The kernel verification works directly with the sixteen finite labels. The per-orbit diagnostic counts in Python are checked separately.

### §8

* [Four](Four.lean), [Costs](Costs.lean), [Ties](Ties.lean) and [Uniform](Uniform.lean) give the character-sum estimate, the prescribed signs, the minimum over entries, the cost and correction comparisons, and the uniform theorem.
* [IncidenceFinal](IncidenceFinal.lean) and [IncidenceProposition](IncidenceProposition.lean) verify the two exceptional weighted cases, including the normalized incidence counts and scales. For every odd field order at least 17 the numerical conclusion now requires only the geometric pairings.
* [TableDigits](TableDigits.lean) checks the 3,412 and 31,882 correction digits against the C++ arrays and proves the coefficient bounds. [TablePrime](TablePrime.lean) checks the binary numbering, small ranks, block leader codes and reductions for orders 11 and 13. [TableMasks](TableMasks.lean) and [TableOrbit](TableOrbit.lean) cover the submask and orbit reductions. [TableCount](TableCount.lean) and [TableCountTotals](TableCountTotals.lean) verify the two ranks 3,365 and 31,726, both total orbit counts and the actual maximum corrections. [OddDegrees](OddDegrees.lean) verifies degrees −24 and −28 without a positivity hypothesis. [TableLoopGlobal](TableLoopGlobal.lean) proves the reduction to elementary squares and residual partitions. [TableEndpoint11](TableEndpoint11.lean) and [TableEndpoint13](TableEndpoint13.lean) verify all 32 endpoint equalities in the kernel. Using the verified squares, [TableLoopCorners](TableLoopCorners.lean) deduces the entire different-direction family.
