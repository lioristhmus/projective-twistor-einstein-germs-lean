# The 19 arguments of the closed proof

[Proof blueprint](../BLUEPRINT-9.12.md) · [Manuscript index](manuscript.md) · [Dependencies](dependencies.md)

The [closed theorem](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean#L28) applies one proof to 19 earlier theorems. This guide follows their **argument order** in the [proof signature](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L34-L52). The first one supplies the four choices. Its assertions appear last in the conclusion. The remaining 18 arguments give the new clauses in order.

**Clause** links to the relevant lines in the final proposition. **Use** links to the line where the proof applies the argument or retains the earlier result. In each entry, **T** opens the prerequisite's proposition, **S** its proof and **C** the application that supplies its own prerequisites. The paper numbers link to manuscript v1.1.

Jump to [shared choices](#shared-choices), [moving objects and comparisons](#moving-objects-and-comparisons), [optics and reconstruction](#optics-and-reconstruction), [descent and naturality](#descent-and-naturality) or [finite operations](#finite-operations).

## Shared choices

### 01 · Keep the four witnesses

[`prior`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L34) · [Clause 3291–3292](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3291-L3292) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L85) · Paper [9.12](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L2011)

The first argument (`prior`) supplies `P`, `src`, `Can` and `β` from the preceding formulation of Theorem 9.12. Extract the unit, generated return and shared naturality results through the earlier predicates. The [destructuring step](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L54-L65) explains how those results are available at the required choices. The last conjunct retains the entire earlier assertion at these same choices.

`C_9_12_main_correspondence_v5` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v5.lean#L85) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v5_v1.lean#L36) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v5.lean#L30)

## Moving objects and comparisons

### 02 · Construct the moving supports and compare framed modules

[`moving`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L35) · [Clause 102–1038](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L102-L1038) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L67) · Paper [H.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4647), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [9.12](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L2011)

From a relative contact seed and central simple data with the prescribed compatibility and analyticity, obtain [one support family with the given center](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L105-L114). Read the later hypotheses on its calibration and root frames before applying the return construction. Follow [regeneration from the records](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L508-L531) through to the two glued maps. The [cone frame](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L210-L216) and [local coefficients of the vector](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L764-L772) each have an explicit regularity premise.

`C_h_4_framed_return_on_open_base_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_framed_return_on_open_base_v6.lean#L49) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_framed_return_on_open_base_v6_v1.lean#L15) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_framed_return_on_open_base_v6.lean#L11)

### 03 · Check the second overlap equation

[`triangle`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L36) · [Clause 1039–1070](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1039-L1070) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L68) · Paper [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [G.5](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4460)

Take three actual moving squares. Compare both products on the triple domain. On a common operator neighborhood with joint regularity of the original associator, the symbol equations also compare all mixed jets, including the adjoints.

`C_h_4_uniform_mixed_associator_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_uniform_mixed_associator_v6.lean#L18) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_uniform_mixed_associator_v6_v1.lean#L131) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_uniform_mixed_associator_v6.lean#L13)

### 04 · Find a shared domain for the associator

[`jointC`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L37) · [Clause 1071–1083](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1071-L1083) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L69) · Paper [H.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4546), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703)

The original algebra and inverse edge conditions with the position tests give joint analyticity of the associator and its adjoint locally on the open triple overlap. This provides the type of regularity needed in the preceding calculation.

`C_h_4_origin_joint_associator_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_origin_joint_associator_v6.lean#L17) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_origin_joint_associator_v6_v1.lean#L168) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_origin_joint_associator_v6.lean#L15)

### 05 · Compare the two paths on sections

[`paths`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L38) · [Clause 1084–1136](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1084-L1136) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L70) · Paper [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [F.8](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4160)

Use the same vertical quantizers and horizontal transitions on a smaller common domain. Retain the three comparison units and both original associators. The two products act alike on sections and analytic families, and the products and their adjoints agree to all orders.

`C_h_4_mixed_origin_associators_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_mixed_origin_associators_v6.lean#L19) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_mixed_origin_associators_v6_v1.lean#L512) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_mixed_origin_associators_v6.lean#L15)

### 06 · Factor the assigned comparison at moving marks

[`factor`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L39) · [Clause 1137–1274](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1137-L1274) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L71) · Paper [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [J.6](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5275)

Use the assigned `β` at the given object and follow its actual legs through the intermediate quantization. The comparison with another lift is over the same base germ. For the moving original root, [the order-zero symbol law](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1254-L1256) is a premise of the implication.

`C_j_6e_moving_rho_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_moving_rho_v6.lean#L19) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_j_6e_moving_rho_v6_v1.lean#L129) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_6e_moving_rho_v6.lean#L16)

### 07 · Recover the original transition in moving frames

[`moduleJet`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L40) · [Clause 1275–1306](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1275-L1306) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L72) · Paper [G.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4386), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703)

On a compatible common product, transport the original transition using the vertical maps in the mixed square. The resulting transition is joint in parameter and point. Recover the original one with all mixed jets using the specified vertical map.

`C_h_4_joint_mixed_transition_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_joint_mixed_transition_v6.lean#L21) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_joint_mixed_transition_v6_v1.lean#L231) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_joint_mixed_transition_v6.lean#L10)

### 08 · Identify the affine germ in both directions

[`anchored`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L41) · [Clause 1307–1341](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1307-L1341) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L73) · Paper [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [J.6](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5275)

Restrict to a moving chart and compare the vertical maps with the affine comparison and inverse. These are identities of germs in the indicated variables. The domain of an arbitrary representative can shrink.

`C_h_4_moving_affine_identification_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_moving_affine_identification_v6.lean#L19) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_moving_affine_identification_v6_v1.lean#L175) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_moving_affine_identification_v6.lean#L12)

### 09 · Check the return before and after refinement

[`returnSq`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L42) · [Clause 1342–1411](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1342-L1411) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L74) · Paper [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [J.6](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5275)

Evaluate one assignment at the returned object and its reindexing. Transport the endpoint root first. The affine arrows recover the old germs, and the squares on the old and refined charts give normalized comparisons of the rooted lifts on common refinements.

`C_j_6e_origin_return_square_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_origin_return_square_v6.lean#L23) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_j_6e_origin_return_square_v6_v1.lean#L128) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_6e_origin_return_square_v6.lean#L15)

### 10 · Follow the coupled square in the returned charts

[`realSquare`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L43) · [Clause 1412–1641](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1412-L1641) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L75) · Paper [G.5](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4460), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703), [J.7](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5326)

Use the shared choices and the specified compatible root data. The comparison includes the actual swap, arrow and square on the returned lifts, with the moving module maps on their compatible windows. For the separate rank-four statement see [the duality theorem](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_7_lorentz_antilinear_duality_v1.lean#L69).

`C_h_4_moving_real_charts_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_moving_real_charts_v6.lean#L23) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_moving_real_charts_v6_v1.lean#L17) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_moving_real_charts_v6.lean#L11)

### 11 · Check a paired diagram on both sides

[`paired`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L44) · [Clause 1642–1792](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1642-L1792) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L76) · Paper [G.5](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4460), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703)

Start with two compatible presentations and the corresponding relation between square units. The opposite inverse uses the paired square unit. Conjugating the second frame gives the antilinear maps. A pair over conjugate parameters need not lie on the fixed real locus.

`C_h_4_paired_origin_square_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_paired_origin_square_v6.lean#L23) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4_paired_origin_square_v6_v1.lean#L113) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4_paired_origin_square_v6.lean#L14)

### 12 · Keep the original algebra on the moving atlas

[`atlas`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L45) · [Clause 1794–1869](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1794-L1869) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L77) · Paper [H.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4647), [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703)

One finite atlas serves the designated points and their images on the stated retained domain. In the atlas application, [the equality at the center and the root conditions](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1820-L1825) occur before the implication. Compare the quantifier order with [the support construction](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L111-L114).

`C_h_3_origin_atlas_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_3_origin_atlas_v6.lean#L24) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_3_origin_atlas_v6_v1.lean#L44) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_3_origin_atlas_v6.lean#L12)

## Optics and reconstruction

### 13 · Trace optical data over connected overlaps

[`optics`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L46) · [Clause 1871–2482](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1871-L2482) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L78) · Paper [8.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1517), [J.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5182)

Use the same representative for clocks, roots, affine comparison, evaluation and Wronskian. Compare [the chosen joint frame](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2111-L2117) with [a test in another joint frame](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2131-L2134). On the [two ray families](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2284-L2297) the generated contact form has a proved regularity statement, whereas the independent comparison requires the displayed regularity hypothesis.

`C_8_1_traced_connected_optics_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_traced_connected_optics_v6.lean#L38) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_1_traced_connected_optics_v6_v1.lean#L56) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_1_traced_connected_optics_v6.lean#L10)

### 14 · Compare several optical pencils at once

[`pencils`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L47) · [Clause 2484–2647](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2484-L2647) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L79) · Paper [8.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1517), [J.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5182)

Give all legs the same source calibration. On moving images of a common domain, targets with different atlases can be compared using those lifts. Keep the common neighborhood when following finite derivatives and restrictions.

`C_8_1_shared_optical_pencils_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_shared_optical_pencils_v6.lean#L31) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_1_shared_optical_pencils_v6_v1.lean#L123) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_1_shared_optical_pencils_v6.lean#L13)

### 15 · Separate reconstruction from the normality test

[`rawRay`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L48) · [Clause 2649–2671](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2649-L2671) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L80) · Paper [2.2](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L176), [4.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L607)

The first stage supplies a reconstruction frame on the given incidence. The metric germ is independent of that frame, with uniqueness of position and connection in a fixed frame. The second stage tests the germ and gives the Einstein conclusion with the prescribed marked value.

`C_4_3_raw_ray_frame_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_3_raw_ray_frame_v6.lean#L17) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_4_3_raw_ray_frame_v6_v1.lean#L20) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_4_3_raw_ray_frame_v6.lean#L16)

## Descent and naturality

### 16 · Test the selected tensor on null rays

[`descent`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L49) · [Clause 2673–2798](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2673-L2798) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L81) · Paper [I.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4841), [J.2](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5117), [J.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5157)

On the regular affine domain, transport the prescribed tensor before applying admission. On admission, the transported forms are defined on the same flagged holomorphic bundle. This includes the zero value of the numerical label.

`C_j_2_regular_selected_descent_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_2_regular_selected_descent_v6.lean#L15) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_j_2_regular_selected_descent_v6_v1.lean#L21) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_2_regular_selected_descent_v6.lean#L12)

### 17 · Identify the bundle using the assigned map

[`bundle`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L50) · [Clause 2800–2955](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2800-L2955) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L82) · Paper [J.2](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5117), [J.6](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5275)

Use the actual θ from the assigned `β` and the original normal spin transport. The cocycle, flags and sky trivializations are chosen independently of the auxiliary scale. The disk used for the comparison may depend on it.

`C_j_6_theta_selected_bundle_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6_theta_selected_bundle_v6.lean#L19) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_j_6_theta_selected_bundle_v6_v1.lean#L18) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_6_theta_selected_bundle_v6.lean#L12)

## Finite operations

### 18 · Register the finite data against one background

[`registered`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L51) · [Clause 2957–3054](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2957-L3054) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L83) · Paper [7.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1437), [7.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1476)

Separate the common amplitude from the variation of the negative record. At each order the free part and lower jets prescribe the recurrence. The linearized field supplies the solution and the same registered representative is compared on that jet. Extensions through the given order agree on the normal coefficients.

`C_7_3_same_finite_registration_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_7_3_same_finite_registration_v6.lean#L20) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_7_3_same_finite_registration_v6_v1.lean#L15) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_7_3_same_finite_registration_v6.lean#L12)

### 19 · Use a single execution for the prescribed overlaps

[`finite`](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L52) · [Clause 3056–3290](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3056-L3290) · [Use](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L84) · Paper [9.7](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1937), [F.7](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4127), [H.5](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4768)

Follow [the equality of stored jets](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3088-L3094), [the symbol test](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3163-L3182) and [the two directions of comparison](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3232-L3253). The [last construction](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3273-L3290) replaces the finite component of the old selection, retaining its analytic response and operators. The new selection satisfies the specified comparison and inherits the stated counit implication. No equality of complete transcripts is asserted.

`C_9_7_prescribed_edge_and_comparison_v6` · [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_7_prescribed_edge_and_comparison_v6.lean#L45) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_7_prescribed_edge_and_comparison_v6_v1.lean#L57) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_7_prescribed_edge_and_comparison_v6.lean#L19)
