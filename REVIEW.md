# Guide for the mathematical referee

The claim to check is an upper bound for arbitrary bounded Euclidean sets of positive diameter. Start with [Audit.lean](Audit.lean), then examine the named declarations in [Borsuk47.lean](Borsuk47.lean). All names below are relative to the namespace `Borsuk47`. Line ranges refer to the source in this package.

## Start from the four claims

The [paper](two-contacts.pdf) gives the proof for all four dimensions. Read pages 2–5 for the shared argument. In dimensions 5–7, closed orthants finish the construction. In dimension 8 add the rule on page 6. Page 7 treats finite generation and strictness for all four. Pages 8–9 extend the theorem to arbitrary closed nonobtuse cells. The last two pages explain the formalization and attribution.

| Dimension | Coloring theorem | Bound on the minimum | Uniform gap | Local dependency count for the minimum |
|---:|---|---|---|---:|
| 5 | [`borsuk5`](Borsuk47.lean#L3174) | [`b5_le_11`](Borsuk47.lean#L4302) | [`uniform5`](Borsuk47.lean#L3375) | 278 |
| 6 | [`borsuk6`](Borsuk47.lean#L3177) | [`b6_le_19`](Borsuk47.lean#L4303) | [`uniform6`](Borsuk47.lean#L3376) | 278 |
| 7 | [`borsuk7`](Borsuk47.lean#L3180) | [`b7_le_35`](Borsuk47.lean#L4304) | [`uniform7`](Borsuk47.lean#L3377) | 278 |
| 8 | [`borsuk8`](Borsuk47.lean#L3165) | [`b8_le_47`](Borsuk47.lean#L4300) | [`uniform47`](Borsuk47.lean#L3371) | 353 |

Each row is a theorem of existence. The colorings are not executable algorithms. The shared proof uses `Frame.shorter` and `Tight.cover` for the two cases. The first three paths must contain `orthant_bound` and must exclude `Six.fan`. The fourth path requires `Six.fan`. A fifth path, [`b8_via_N`](Borsuk47.lean#L4373), instead reaches the abstract cover result. The two eight-dimensional paths share much of their proof.

## First checks

1. For example, in dimension eight the input is `Set (EuclideanSpace ℝ (Fin 8))`. The only hypotheses of `borsuk8` are boundedness and positive metric diameter. The function is defined on all of Euclidean space. Disjointness and coverage follow from taking fibers on the input.
2. At lines 257–258, `PartitionBound` uses strict inequality for `Metric.diam` on each actual fiber. The earlier pointwise predicate `Safe` is used on compact witnesses. `Safe.diam_lt` proves the passage to supremal diameter and includes the empty class.
3. The two literal numerical expressions `b 8 ≤ 47` are `b8_le_47` at line 4300 and `b8_via_N` at line 4373. Their dependency paths share geometric lemmas. The paths differ at the treatment of closed horizontal cells.
4. `b` and `N` are natural-number infima. `admissible_exists`, `b_works` and `N_works` prove existence and attainment. In particular, the numerical statements cannot hold vacuously through an empty infimum.

## Map from the [five-section proof](PROOF.md)

| Section | Lean source | What to inspect |
|---|---|---|
| 1. Closure and contacts | 236–1048, 2544–2667 | `compact_hull`, `enclosing_contacts`, `wide_pair`, `reduce_to_ball`, `place_pair`, `BallData.orient`, `antipodes` |
| 2. Forty-four horizontal cones | 1666–2138, 2742–3161 | `cut_generators`, `Poly.pieces`, `Six.count`, `Six.covers`, `Six.poly_cell`, `Six.axis_acute`, `Six.word_acute`, `Six.fan` |
| 3. Shorter pair | 48–235, 1049–1195, 2618–2648 | `quartic_pos`, `side_margin`, `no_large_t`, `gap_clip`, `core_pos`, `Frame.shorter`, `wide_eighth` |
| 4. Diameter pair | 1196–1665, 2017–2543, 3390–3562 | `Tight.classify`, `Barrier.insert_good`, `avoid_all`, `Fan.separate`, `Tight.absent`, `Tight.present`, `Tight.cover`, `contact46` |
| 5. Strictness and a common gap | 260–340, 3185–3378 | `Safe.diam_lt`, `Covered.partition`, `limit_approx`, `common_unit`, `uniformize`, `uniform47` |

The revised paper orders the cap argument before the 44-cell construction. Its Section 6 gives two ways to obtain generators. Appendix A covers arbitrary closed cells and Appendix B explains the formal checks.

## Answers to the five audit questions

**1. Interior points and the three cap boundaries.** In `Frame`, the variable `a` denotes the paper's $\alpha$, and the contact parameter of the paper is $s^2-r^2$. The inputs to `Frame.from_contact` and `Frame.dist_gap` retain $d_x,d_y$. The proof clips the first contact line. The second line already bounds the unmodified coordinate by the side cut. The comparison in `core_one`, `core_small` and `core_pos` uses affine estimates on either side of $u$ and avoids solving for the intersection of the lines. `persist_closed` and `Frame.short_apply` keep all boundaries. The case $\alpha=1/3$ is included in the small-parameter branch. The case $D=2$ is handled before choosing a nondegenerate contact frame.

**2. Zero slack.** `tight_below`, `tight_end` and `Tight.classify` leave just the low and high families, up to order, once the two contacts are excluded. `Frame.exact_cross` gives the exact half-gap for such a pair. `Tight.high_ne` rules out a zero high projection after the tilt. `Tight.axial_formula` identifies the presence of the exceptional low point with membership of $(r-\sqrt{3}s,0,0)$.

**3. One rotation for the full finite family.** `cut_generators` creates finitely many rays after a weak linear cut. `Pieces.support` and `Fan.spans` reduce the bad cases to finitely many subspaces, even for labels formed from unions of chambers. Lean takes a closed spherical polar and its polar as compact supersets of the two nonzero direction families. This preserves cross nonnegativity. `Barrier.insert_good` minimizes the intersection dimension while retaining all earlier constraints. A first small rotation within the span of the first compact direction set makes any remaining orthogonal witness annihilate a basis sum. A second small rotation would make the intersection a strict subspace by `meet_drop`. This packages the two dimension cases in the original argument into a single minimization. The implementation writes each rotation as a product of two line reflections. `avoid_all` applies finite induction. No integration over rotations is used.

**4. The exceptional point.** In the absence case `Tight.absent_one` handles the limiting height, including when both projected heights approach the cut. In the presence case `Tight.above` uses the distance to the exceptional point, `Tight.tilt_clear` excludes equality in the first label, and `Fan.thicken` adds a closed band to that label while excluding the zero projection from every other label. All remaining comparisons are made on compact sets. The first label absorbs the band at no extra color cost.

**5. Uniform strictness.** No assumption of diameter attainment on the input is needed. The labels on the closure are compact, and restricting the classes can only lower their diameters. Lean uses an arbitrary available label for ties. The proportional result uses an ultrafilter and a compact unit ball to prove the needed one-sided approximation. The existential quantifier for $\eta$ precedes the universal input quantifier in `UniformBound` and in the explicit example in `Audit.lean`.

## Additional points to check

- **Choice of center.** The main Lean proof maximizes the variance on the compact convex hull of the lifts $(x,\lVert x\rVert^2)$. It obtains a containing ball and contact weights with zero centered mean directly. The proof of the conditional contact result starts from the given minimum ball and derives $2R^2<D^2$ in `minimum_lt`.
- **Antipodal case.** Lean uses the scores $0,x_1,\ldots,x_d$. A common maximizing score for $x,-x$ forces all scores to be zero. This works in place of the regular-simplex scores in the original write-up.
- **Dimension cutoff.** `wide_eighth`, `side_strict` and `threshold_comparison` give the lower threshold, monotonicity, and exact margins $1/48$ and $0$ at the indicated endpoints. The zero at $d=9$ concerns this strict estimate only.
- **Cell count.** `Six.Label` is a disjoint sum of 12 signed axes and 32 even words. Membership permits both signs at zero, every minimizing coordinate and every equality in a weak comparison. Nonnegative products hold for all real vectors in each cell. The argument never requires convexity of the whole label.
- **General closed cells.** Lines 3563–4192 use one subspace, a small displacement in the lower half, and a shared label set on the two halves. `SphereCover.parts` and `SphereCover.two_caps` eliminate the auxiliary cardinality premise via `SphereCover.min_labels`. Lines 4353–4377 then specialize to the minimum. For $d\ge4$ the contact version has no upper dimension restriction.
- **Arithmetic.** The two quartic expansions are polynomial identities at lines 57–78, proved on closed intervals with their endpoint signs. `GridCheck` independently clears denominators in all 256 interval checks. `RayCheck` verifies the two integer lists by kernel reduction, supplies witnesses of real label membership, transports each list by signed permutations and counts the real pairs. The totals are 91,980 ordered comparisons, 13,560 orthogonal and none negative.
- **Scope of the comparison.** The Python programs reconstruct rays by two methods. Lean avoids a completeness assumption about that enumeration by proving finite generation abstractly and checking every real same-label pair. The Python elimination algorithm itself has not been translated line by line. The proof is self-contained over Mathlib.

## Review procedure

Read the 17 examples in `Audit.lean` before the named dependency reports. Then compare the replay output in [verification.txt](verification.txt) to a fresh run. The expected concrete path for dimension eight visits 353 local declarations and the arbitrary-cell path visits 393. These numbers count local dependencies in this build.


## Questions for an independent report

1. Do the public statements agree with the usual Borsuk number for arbitrary bounded sets? In particular, check `b_works` and the strict metric diameter of every fiber.
2. Can the three cuts be relaxed while retaining all ties? Check the endpoint $1/3$ and the case of interior points in the enclosing ball.
3. In the equality branch, does the rotation handle the whole family of labels at once? Check the distinction between a cell and the cone generated by all its chambers.
4. Does the parity rule on page 6 cover every possible zero and every tied minimum? Check the diameter argument separately when a horizontal projection vanishes.
5. Is there a smaller earlier general bound or an earlier instance of this exact assignment rule? Please include a stable citation.

For reproducibility, please include the Git commit, the declaration or page in question, the Lean version and the first failing command if applicable. A successful replay and a positive assessment of the paper are separate findings.
