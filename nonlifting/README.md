# Nonlifting after finite covers

The [supplement](proof.pdf) ([LaTeX source](proof.tex)) gives the geometric
proofs for the maps in the paper. The source curve may deform with the
map, and the finite cover may be inseparable.

Lean verifies the sign cancellation and matrix ranks and proves the
nonlifting implications under the geometric hypotheses described below.
**The geometric formalization is partial.** Constructing all the required
data from a hypothetical lift remains outside the Lean proofs. The
numerical counterexamples to the F-conjecture are independent of these
additional hypotheses.

Some Lean comments and declaration names use the earlier numbering in
the paper. The proof statements are now in Supplement B.

| Supplement B | Earlier reference | Result |
| --- | --- | --- |
| Proposition B.1 and Corollary B.2 | Proposition 3.5 and Corollary 3.6 | Projection criterion and automatic signs |
| Proposition B.3 and Corollary B.4 | Proposition 4.2 and Corollary 4.3 | Characteristic two and proportional boundary intersection numbers |
| (B.1) and (B.2) | (4.4) and (4.5) | Differences and bracket identities |
| Theorem B.5 | Nonlifting in Theorem 5.1 | The 27 finite marks, with or without the mark at infinity |
| Lemma B.6 and (B.3)–(B.4) | Lemma 5.3 and (5.5)–(5.6) | Evaluation map, error vector and ranks |

## Paired power curves and their projections

Let $q\ge 7$ be an odd prime power and retain $m\ge 8$ pairs.
The [separation argument](../lean/ProjectLiftSigns.lean)
uses either the sign condition of Proposition B.1 or the numerical
criterion $m>(q+1)/2$ of Corollary B.2.

* [FP.ProjectLift.no_specialization and FP.ProjectLift.no_lift](../lean/ProjectLift.lean)
  exclude specialization to a positive multiple of the image cycle
  and lifting after a finite cover, respectively. In the same file,
  `full` treats the full curve for $q\ge 7$ (Corollary B.2), and
  `supplement` treats the projection used in the [logarithmic bound](../asymptotics/proof.pdf).
* [FP.ProjectLift.arbitrary_forms](../lean/ProjectLiftForms.lean)
  allows arbitrary representatives of the projective directions.

The proofs use the specialization and pushforward laws in `Geometry`,
the [component and image data](../lean/ProjectLiftData.lean),
[divisor pullbacks](../lean/ProjectLiftDiv.lean), and the
[flat graph, adjunction and genus-zero parametrization](../lean/ProjectLiftGraph.lean).
Lean derives the [contradiction for a component](../lean/ProjectLiftComponent.lean),
including the [resultant argument](../lean/Nonlifting.lean).

Two applications also require compatibility of lifting with forgetting marks.

* **Characteristic five.** [FP.Five.projected](../lean/FiveField.lean)
  identifies the 14 complete pairs among the 40 marks.
  [FP.Five.nonlifting](Verify.lean) assumes that a lift induces one
  after forgetting the 12 single marks and applies the criterion
  $14>13$ for $q=25$.
* **Characteristic seven.** [FP.Seven.nonlifting](Verify.lean) applies
  the full-curve result for $q=7$ assuming that a lift projects to one
  after forgetting the mark at infinity. In the full project,
  [FP.Seven.Geometry.forget_star and FP.Seven.Geometry.no_lift](../lean/SevenGeometry.lean)
  derive this conclusion from the geometric data in `ForgetFacts`.

## Characteristic two

For Proposition B.3, [FP.Obstruction](../lean/Obstruction.lean) checks
the incidences (`row_check`), proves the bracket identities (`triangle`),
and verifies cancellation up to sign $-1$ in their product (`sign_check`).
The theorem `obstruction` derives $2=0$ in the deformation ring from
`Boundary` and `Sections`. These describe boundary pullbacks, cross-ratio
divisors, line bundles, sections and evaluations.

For Corollary B.4, `no_lift` gives the obstruction to lifting even
after a finite cover. Over an algebraically closed field of characteristic
different from two, `no_ray` gives the contradiction for an integral
curve in $\overline M_{0,33}$ whose boundary intersection numbers are
positively proportional to those of $\widetilde f_{\ast}[\mathbf P^1]$.
The argument assumes that the curve lies in a boundary divisor with
the prescribed disjointness or that its normalization supplies the
required geometric data.

## Characteristic three

For Lemma B.6, [FP.Rank.Cubic.computed](../lean/Rank.lean) gives ranks
488, 499 and 500 for the first 513, 524 and 525 columns of the 702-row
matrix. [FP.Rank.Cubic.extended_ranks](../lean/RankExtension.lean)
proves that the rank jump from 499 to 500 persists under extension of
the residue field. In the same file, `extended_no_lift` applies the
[mixed-characteristic induction](../lean/Descent.lean) of Theorem B.5.
It assumes the cohomology sequence, the interpretation of the columns as
sections, the bundle splittings and projection on the cover, and the
local lifting step that produces the error class and permits correction
when it vanishes.

## Reproducing the checks

Run these commands from the repository root after following the
[Lean setup instructions](../lean/README.md#reproduction).

~~~sh
python3 p2/sign.py
python3 p3/nonlift.py
cd lean
sh check.sh --nonlifting
~~~

[The sign check](../p2/sign.py) verifies both the six-row table and
the product of all 42 identities. [The rank check](../p3/nonlift.py)
constructs the matrix and error column over $\mathbf F_{27}$.
Both Python checks run independently of Lean. [Verify.lean](Verify.lean)
lists the results in the focused build. The [Lean log](lean.log)
includes their types, the axiom audit and the source digests.

To rebuild the PDF from the repository root, run
`latexmk -pdf -cd nonlifting/proof.tex`.
