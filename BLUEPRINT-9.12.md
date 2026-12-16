# A proof blueprint for Theorem 9.12

**Paper 1 · local analytic gravitational googly problem · manuscript v1.1**

[Manuscript index](blueprint/manuscript.md)  ·  [The 19 proof arguments](blueprint/arguments.md)  ·  [Dependencies and checks](blueprint/dependencies.md)  ·  [Theorem 6.3](BLUEPRINT.md)  ·  [Finite Laurent example](#a-finite-laurent-example)

[Theorem 9.12](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L2011-L2025) asks a question about identity. Starting with two classes on one twistor space, can one recover the marked Einstein germ, pass to operators and back, and still recognize the **same** optical section, point modules and local twistors under the comparisons? Merely producing isomorphic objects separately would leave open which maps identify these structures.

The shortest route through the code is the [choice of data](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L97-L100), the [proof using those choices](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L54-L86), then the [closed theorem](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean#L28). The short proof assembles a long conclusion. The conclusion spells out the common domains, the maps on overlaps and the equalities to be checked.

**Reading by theorem number.** The [manuscript index](blueprint/manuscript.md) follows the paper in order. In each row, a named link leads to a statement or definition, **S** to its proof and **C** to the theorem obtained by applying that proof to its prerequisites. The [argument guide](blueprint/arguments.md) follows the order in which the final proof uses the 19 inputs.

## 1. Read the comparison in both directions

The diagram shows how the presentations are compared. A two-headed arrow indicates constructions in both directions, up to the local equivalences specified in the paper. The [dependency index](blueprint/dependencies.md) records the actual Lean proof arguments.

```mermaid
flowchart TB
  A["Two source classes"] <-->|"§§3–4 · records"| G["Marked Einstein germ"]
  A -->|"§§5–6 · finite rule"| C["Calibrated affine data"]
  A -->|"§9 · source operators"| O["Admitted operator data"]
  G <-->|"§4 · incidence"| R["Ray presentation"]
  R <-->|"5.7, 8.1"| C
  C <-->|"H.4 · return maps"| O
  R -->|"J.2 · descent"| L["Rank-four bundle, flag and optical planes"]
  O -->|"J.6 · naturality"| L
  classDef input fill:#e7efff,stroke:#315a9b,color:#172e54
  classDef geometric fill:#e4f4ec,stroke:#257957,color:#153e32
  classDef operator fill:#fff0de,stroke:#a85c12,color:#572e04
  class A input
  class G,R,C geometric
  class O,L operator
```

For the [original input](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L149-L175), fix a numerical $\Lambda\in\mathbb C$, including zero. The two analytic Čech classes belong to

$$
\mathcal A_\Lambda=\mathscr H_2(T_0)\oplus\mathscr H_{-6}(T_0).
$$

Both live on the same $T_0$. The opposite chirality enters the operator description through derivative variables. The [projective formulation](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_11_main_correspondence_v1.lean#L86) and the [mixed bracket calculation](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_1_mixed_bracket_nonclosure.lean#L20) explain why one must keep the coupled action. The result concerns local analytic germs with the stated markings and comparisons. It places no algebraic-type restriction on the Weyl curvature.

### Forward route · why the formal series gives an analytic object

1. **Extract and realize both records.** The [two-chart normal form](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_3_1_cech_normal_form.lean#L16) gives coefficient data. The [ordered bounds](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_b_4_ordered_coefficient_bounds.lean#L18) and [record flow](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_3_3_record_flow_convergence.lean#L11) lead to convergent local geometry. The [Cartan realization](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_cartan_realization_einstein_germ.lean#L23) gives a marked Einstein germ. For the converse read the [extraction of data from a germ](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_general_germ_converse.lean#L16) and the [coverage statement](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_covers_all_germs.lean#L19) together. The [theorem for the geometric correspondence](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_2_4_main_correspondence_v1.lean#L47) collects the marked comparisons.
2. **Correct the finite construction before comparing it with its analytic target.** At a trial stage compute the [actual optical defect](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_5_actual_defect_to_schouten_class_v1.lean#L44) and identify its class. The [fixed-rule transcript](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_9_fixed_rule_canonical_transcript_v2.lean#L27) connects that computation to the successive corrections. The choice of the finite rule precedes the analytic comparison. This order matters because choosing the truncations of an already known analytic solution would bypass the assertion about the prescribed source construction.
3. **Identify the stored data.** The [uniform Cartan geometry](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_1_cartan_family_uniform_geometry_v1.lean#L73) and the [prescribed representative](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_2_prescribed_stored_representative_v1.lean#L44) supply the analytic side. The [integrated comparison for Theorem 6.3](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_public_candidate_v2.lean#L59) identifies the finite tuple with its Taylor jet. Under the common-domain and norm hypotheses of [Theorem 6.3](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L1289-L1305), for $1<T_{\ast}<T_c$ the comparison yields

$$
X_N=j_\varepsilon^N Y_C,\qquad
\left\lVert X(1)-X_N(1)\right\rVert\leq
\frac{M_C T_{\ast}^{-N-1}}{1-T_{\ast}^{-1}} .
$$

The [6.3 blueprint](BLUEPRINT.md) follows the 14 stored component families and their inverses. In Theorem 9.12 the [finite execution clause](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3088-L3094) relates the stored values of two finite constructions at the same analytic representative. The [transfer of the return comparison](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3273-L3290) specifies how to change the finite part. Equality of the stored jets leaves the execution histories free to differ.

### Reverse route · why the independent input matters

Read the [single-object predicate](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_h_1_operator_domain_v2.lean#L371-L421) and the [affine admission predicate](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_5_6_calibrated_affine_v1.lean#L201-L220) before the [operator correspondence](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_10_main_correspondence_v1.lean#L96). The reverse comparison starts with specified local algebras, transitions and units, supported modules and calibrated data. A pre-existing identification with an object built from source records would make this direction circular.

- **Recognize points.** Begin with a central simple module and its compact characteristic. The [open-base construction](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L102-L114) produces a moving support family with the prescribed center. The remaining hypotheses about calibration and frames must hold on this family. [The companion atlas statement](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1794-L1825) explicitly takes a center identification as input.
- **Recover the geometry.** Full symbols, the supports and the first-unit torsor lead to the calibrated affine object. Recover the germ and read off both curvature records. Follow [H.4](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L4703-L4761) and the [framed return](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_framed_return_on_open_base_v6.lean#L49) to see which data accompany the comparison with the requantized object and which accompany the regeneration from the records.
- **Compare the return maps.** On the source side the decoder recovers the original classes. On the independent side the return is expressed by actual comparisons with compatible module maps, units and refinements. The [composition result for moving roots](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4c2c_moving_rooted_composition_and_coherence_v1.lean#L83) and [naturality for a shared assignment](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_shared_beta_naturality_v1.lean#L15) explain what is retained when passing to physical Hom classes. Germ equality, normalized isomorphism and equality of stored coefficients play different roles.

## 2. Where the same comparison is used

In the [opening quantifiers](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L97-L100) the order is $\exists\hspace{0.167em}P,\mathrm{src},\mathrm{Can},\beta$. The presentation and source determine `pick`. The assignment `Can` supplies canonical models and $\beta$ gives comparisons to them. Thus an object that appears in two squares has one assigned comparison. A new existential choice of $\beta$ inside each square would lose precisely that constraint.

The [first part of the proof](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L54-L65) takes its four witnesses from the [preceding statement](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v5.lean#L85) and extracts earlier results at those choices. The [second part](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L66-L85) uses them where needed, inserts general results where they suffice and keeps the [previous assertions](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L3291-L3292) at the same choices. The [predicate for the shared choices](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_9_12_v5_at_same_choices_v6.lean#L65) in turn retains the [predicate for the generated projective return](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_9_12_v4_at_same_choices_v5.lean#L95). The [argument guide](blueprint/arguments.md) identifies each use.

| What must survive in [the four preservation clauses](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L2013-L2019) | Where to examine the comparison |
| --- | --- |
| Both input classes, the nonlinear operations and six normalizations | [Actual finite trial](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_5_d9_executed_finite_trial_v1.lean#L20) · [six modes](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_5_source_obstruction_six_modes_v1.lean#L61) · [prescribed overlap](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_7_prescribed_edge_and_comparison_v6.lean#L45) |
| Compact point modules, the rank-four bundle, volume, flag and optical planes | [Moving modules](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_framed_return_on_open_base_v6.lean#L49) · [raywise descent](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_2_regular_selected_descent_v6.lean#L15) · [bundle comparison](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6_theta_selected_bundle_v6.lean#L19) |
| The selected infinity pair, evaluation, Wronskian and affine slice | [Infinity and tractor data](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_i_3_projective_infinity_tractor_equivalence_v1.lean#L64) · [optical columns](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_traced_connected_optics_v6.lean#L38) · [common pencils](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_shared_optical_pencils_v6.lean#L31) |
| The two returns and the physical point and full-spin comparisons | [Physical Hom classes](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_3_ray_affine_physical_hom_v1.lean#L52) · [factorization of the assigned comparison](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_moving_rho_v6.lean#L19) · [return square](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_origin_return_square_v6.lean#L23) · [mixed maps and jets](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_joint_mixed_transition_v6.lean#L21) |

### A geometric check on the identification

The point plane is $K_{x,\gamma}=\ker \mathcal F_{\mathrm{spin}}(X(x))$. The calibrated data single out an infinity pair and hence an affine slice $H(I,v)=1$. A comparison of dimensions would leave open which plane and which slice were transported. Start with [J.2](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5117-L5144) for the bundle along the ray, then use [J.4](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_4_optical_point_pencil_and_affine_slice_v1.lean#L62) for evaluation and the slice. The compact evaluation uses $X/\sigma$ on its prescribed domain. Read the [comparison using the selected bundle](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6_theta_selected_bundle_v6.lean#L19) together with the [naturality square](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_origin_return_square_v6.lean#L23) to follow the same maps.

The [projective definition](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_i_2_projective_infinity_structure_v1.lean) fixes what admission means. The [descent test](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_2_regular_selected_descent_v6.lean#L15) concerns the form selected by the data before admission. In the Lorentz restriction keep two statements separate. The [moving real charts](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_moving_real_charts_v6.lean#L23) and [paired squares](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4_paired_origin_square_v6.lean#L23) concern operators and modules. [Proposition J.7](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_7_lorentz_antilinear_duality_v1.lean#L69) compares a rank-four fiber antilinearly with the **dual** fiber over the conjugate point.

## 3. Two comparisons in coordinates

### Follow a moving point through H.3, H.4 and J.6

Let $b$ be the passive parameter and $x$ the moving point. Write $\mu=(b,x)$. Three choices that look similar in a diagram occur at different stages in the proof.

1. **The center.** The [support construction](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L103-L163) yields $Q(b,0)=S_b.\mathrm{sky}$ and classifies images locally. The [subsequent inputs](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L164-L230) specify the calibration, square identification, root coordinates and frames on this $Q$. A point on a new support is not automatically equipped with the initial module's chart data.
2. **The two returns.** The [first comparison](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L231-L438) relates the original presentation to its requantization after taking classical data. The [second construction](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L439-L617) uses the recovered metric and both records to generate a new family and evaluate it at amplitude one. Inspect [the assigned comparison at that object](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L879-L910). The underlying maps agree as germs, allowing restriction.
3. **The common neighborhood.** After the [fiberwise comparisons](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L618-L716), the [normalization on a neighborhood](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L717-L765) chooses an open $S_0$ around $(p,0)$ and a finite cover of the cone before varying $\mu$ there. On an overlap the ratio $r_{ij}$ of the two root transitions, including the comparison multipliers, is locally constant in the angular variable and holomorphic in $\mu$.

The issue is whether these local identifications can carry a specified vector. Choose a reference chart $o$ and direction $z_0$. In the notation of [the normalization equations](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L766-L782), the scalars must satisfy

$$
b_i r_{ij}=b_j,\qquad
b_o\hspace{0.167em}\mathrm{gain}_o\hspace{0.167em}\mathrm{root}_o
  = \mathrm{native}_o\hspace{0.167em}\mathrm{vector}.
$$

The second equation fixes the common scalar freedom. With the analytic vector hypothesis, the comparison gives nonzero holomorphic coefficients and uniqueness subject to that calibration. Changing the calibration changes the question.

For the actual module maps let $F_j$ and $G_i$ be the vertical maps in the chosen frames, $U_{ij}$ the comparison unit and $\tau^O_{ij}$ the original transition. Suppressing the domain restrictions, the [transported transition](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1295-L1306) acts by

$$
Q_{ij}(v)=G_i\bigl(U_{ij}\cdot\tau^O_{ij}(F_jv)\bigr).
$$

The equality after applying $F_i$ is tested with the mixed jets of the same representative. The [comparison with the regenerated transition](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L806-L837) uses the prescribed frame factors. On triples, the [equation involving both associators](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1048-L1070) has the order

$$
U_{ij}\hspace{0.167em}\varphi^O_{ij}(U_{jk})\hspace{0.167em}C^O_{ijk}
  = k_i(C^Z_{ijk})\hspace{0.167em}U_{ik}.
$$

Here $Z$ is the regenerated object and $k_i$ transports the second associator. The ordered products and their adjoints are compared on the stated intersections. The [local analyticity result](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1071-L1083) explains the use of an open common triple domain. The [return square](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1342-L1411) then tracks the given assignment at the object and its reindexing.

### Check the optical normalization in §8.1

In a [joint optical frame](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_8_1_optical_frame_v6.lean#L27-L45) take the two columns $\sigma$ and $\sigma\tau$, with vertical derivative $\partial_t$. Their Wronskian is

$$
\sigma\hspace{0.167em}\partial_t(\sigma\tau) - (\partial_t\sigma)\sigma\tau
=\sigma^2\partial_t\tau=1.
$$

For a clock change $\tau'=\tau/d+u$, choose the prescribed local root $r^2=d$ and put $\sigma'=r\sigma$. The [second column](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2228-L2238) then transforms as $\sigma'\tau'=(\sigma\tau)/r+ru\sigma$. This triangular change of basis has determinant one. The [initial root](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2325-L2330) fixes the local branch. For a finite restriction the vertical derivative is taken before pulling the evaluated columns back along an analytic arc. This is the order used in the [finite readout](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1871-L1898).

## 4. How far the family assertions go

- **Domains.** For a bounded input, inspect the [projective family](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_h_1_projective_family_v2.lean#L18) and its [relative conditions](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_h_1_projective_family_v2.lean#L132). Keep the retained compact set, allowed shrinkings, overlap parents, separation and compatible frames in the clause being used. Compare [entry from the generated side](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_generated_projective_entry_v1.lean#L26) with the [generated return](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_generated_projective_return_v4.lean#L16). A statement beginning with a given family has a different logical role.
- **Optics.** A selected family and an arbitrary comparison family have different regularity premises. For example, compare [the generated contact form](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2284-L2290) with [the independent contact form](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L2295-L2297). The [ordinary atlas jets](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_7_4_joint_ordinary_atlas_jets_v5.lean#L46) and [finite registration](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_7_3_same_finite_registration_v6.lean#L20) describe the ordinary side. The short-leaf and parameter arguments have their own hypotheses in [E.2](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_e_2_integrable_separated_quotient_v5.lean#L21) and the [filtration construction](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_e_5_finite_parameter_reduction_v5.lean#L15).
- **Scope.** The formalization concerns the specified projective model, with its local equivalences. No claim here extends it to every unreduced presentation, arbitrary nonlinear changes of trial presentation, all finite local rings, or the Schwarzschild application in §10 and Appendix K. The [manuscript index](blueprint/manuscript.md) distinguishes a corresponding result from a component or contextual reference.

## 5. Check a claim

For example, start at [J.6](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L5275-L5288), read [the return square](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L1342-L1411), inspect [the shared arguments](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L74) and follow the [closed proof of the square](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_6e_origin_return_square_v6.lean#L15). Its application lists further closed theorems in order. The [dependency guide](blueprint/dependencies.md) shows how to trace those steps in either direction. The source files give the types of the maps and all mathematical premises.

See the [reproduction instructions](README.md#source-and-build) for the package build and axiom checks. The blueprint describes the formal results and their relation to the paper. The kernel checks the Lean statements.

## A finite Laurent example

The [AxiomMath/Stacks supplement](README.md#supplement-using-axiommaths-formalization-of-the-stacks-project) gives a second way to check one step in [Theorem 3.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md?plain=1#L295-L306). It uses the projective-line calculation from [AxiomMath's Lean formalization of the Stacks Project](https://github.com/AxiomMath/Stacks).

Take a Laurent polynomial in the overlap coordinate $\zeta$ at weight $m$ and fiber degree $n$. A change of representative on the north chart removes powers with exponent $h\geq 0$. The south chart removes those with $h\leq m-n$. This leaves the [middle range](ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L55-L57)

$$
m-n+1\leq h\leq -1.
$$

For $m=2$ and $n=4$, the only surviving power is $\zeta^{-1}$. For instance, $3\zeta^{-2}+5\zeta^{-1}+7$ has the unique middle representative $5\zeta^{-1}$.

The [uniqueness proof](ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L77-L97) uses the direct sum decomposition from AxiomMath/Stacks. The paper takes the chart difference in the opposite order. [Reversing the sign](ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L38-L53) preserves the space of coboundaries, so the same representative works in the paper's convention.

For the two weights $m=2$ and $m=-6$, the [analytic statement](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_3_1_cech_normal_form.lean#L10-L33) also treats convergent series and controls the two tails on a smaller neighborhood. Its [proof](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_3_1_cech_normal_form_v1.lean#L12-L29) is independent of the [six supplementary modules and their 17 checks](blueprint/dependencies.md#finite-laurent-checks-using-axiommathstacks).
