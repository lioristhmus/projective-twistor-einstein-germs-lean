# Proof dependencies and axiom queries

[Proof blueprint](../BLUEPRINT-9.12.md) · [Manuscript index](manuscript.md) · [Argument guide](arguments.md)

There are two useful counts here. The [main entry point](../ProjectiveTwistorEinsteinGerms.lean) imports 44 selected modules. Their full import graph contains **9,397 project modules** with the entry point excluded. The final Theorem 9.12 module accounts for 9,213, including itself. Definitions, proofs and supporting library modules all contribute to these counts.

The main project has 36,876 direct internal imports. The separate [AxiomMath/Stacks supplement](#finite-laurent-checks-using-axiommathstacks) has six modules and five direct internal imports. These counts exclude the package entry file, query scripts and external libraries.

The proof dependency graph focuses on the **2,728 closed applications** of the form `C = S C₁ … Cₙ` in the main package. Its 10,233 arrows point from a theorem to the closed theorems supplied to its proof. The graph records the order of arguments in each application, checked against the corresponding imports in `Cards/Closed`. A node with an empty list (510 cases) can still use definitions, library theorems and the resources of its proof module.

The union reached by queries 1–20 contains 1,058 nodes. Query 44 alone reaches 2,668, including itself. The remaining 60 nodes are reached by other queries. These are counts of source-level applications. They do not measure how many premises are logically indispensable or which constants survive kernel reduction.

## Two paths through the graph

Every arrow below is a **direct argument**. The diagram selects a few paths and omits other arguments. Numbers refer to the query table. Queries 42–44 trace successive formulations of Theorem 9.12 within this one release. The suffixes `v4`, `v5` and `v6` distinguish their Lean declarations. In the [mathematical overview](../BLUEPRINT-9.12.md) arrows instead describe how to construct the objects.

```mermaid
flowchart TD
  V6["44 · 9.12 integrated proof"]
  V5["43 · Shared choices"]
  V4["42 · Projective return"]
  Shared["Earlier results at shared choices"]
  Move["39 · Moving composition"]
  Real["40 · Real family"]
  Beta["41 · Naturality"]
  Edge["9.7 · Prescribed edge"]
  Launch["01 · Finite to launch"]
  Jets["04 · Comparison"]
  Th63["20 · 6.3"]
  Th24["34 · 2.4"]
  Th910["36 · 9.10"]
  V6 --> V5
  V5 --> V4
  V4 --> Shared
  Shared --> Move
  Shared --> Real
  V4 --> Beta
  V6 --> Edge
  Edge --> Launch
  Edge --> Jets
  Th24 --> Th63
  Th910 --> Th63
  Th63 --> Launch
  Th63 --> Jets
  classDef shared fill:#e6f4ef,stroke:#237259,color:#163f36
  classDef other fill:#edf1fc,stroke:#385a9b,color:#172e54
  class Launch,Jets shared
  class Th63,Th24,Th910 other
```

For example, [the integrated proof of Theorem 9.12](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean#L28) takes [the 9.7 result](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_7_prescribed_edge_and_comparison_v6.lean#L19) directly. That result uses queries 01 and 04. The [retained 6.3 proof](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_public_candidate_v2.lean#L22) uses these two results as well. Queries 34 and 36 take query 20 directly. In the other branch the [proof at query 42](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v4.lean#L73) uses the [earlier results at shared choices](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_v2_on_same_selections_v1_projective_v1.lean#L30). The final proof thus retains results from earlier steps through its arguments.

## Main queries

**Query** opens the exact line in [checks/Main.lean](../checks/Main.lean). **T** gives the statement, **S** the proof and **C** the closed application. **Reach** counts distinct nodes reachable from that query, itself included. **From 44** marks membership in the closure of the final query. A dash in this column denotes a separate check. All names are in `ProjectiveTwistorEinsteinGerms.Cards`.

### Original twenty

| Query | Reading target | Lean | Reach | From 44 |
| ---: | --- | --- | ---: | :---: |
| [01](../checks/Main.lean#L3) | From finite source to launch data | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_9_to_launch_forgetful_v1.lean#L27) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_5_9_to_launch_forgetful_v1_v1.lean#L25) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_5_9_to_launch_forgetful_v1.lean#L10) | 38 | yes |
| [02](../checks/Main.lean#L4) | Stored representative of the prescribed normalization | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_2_prescribed_stored_representative_v1.lean#L44) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_2_prescribed_stored_representative_v1_v1.lean#L1369) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_2_prescribed_stored_representative_v1.lean#L24) | 151 | yes |
| [03](../checks/Main.lean#L5) | Common geometry of the Cartan family | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_1_cartan_family_uniform_geometry_v1.lean#L73) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_1_cartan_family_uniform_geometry_v1_v1.lean#L1185) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_1_cartan_family_uniform_geometry_v1.lean#L32) | 223 | yes |
| [04](../checks/Main.lean#L6) | Comparison for any admissible presentation | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_universal_comparison_any_presentation_v1.lean#L27) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_universal_comparison_any_presentation_v1_v1.lean#L254) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_universal_comparison_any_presentation_v1.lean#L22) | 355 | yes |
| [05](../checks/Main.lean#L7) | Metric-level generation and recovery | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_2_4_metric_level_generated_strict_v2.lean#L25) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_2_4_metric_level_generated_strict_v2_v1.lean#L20) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_2_4_metric_level_generated_strict_v2.lean#L11) | 893 | — |
| [06](../checks/Main.lean#L8) | Finite-source execution | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_9_finite_source_execution_v1.lean#L53) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_5_9_finite_source_execution_v1_v1.lean#L78) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_5_9_finite_source_execution_v1.lean#L15) | 659 | — |
| [07](../checks/Main.lean#L9) | Coefficient comparison and convergence | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_coefficient_comparison_convergence_v2.lean#L69) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_coefficient_comparison_convergence_v2_v1.lean#L292) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_coefficient_comparison_convergence_v2.lean#L26) | 912 | — |
| [08](../checks/Main.lean#L10) | Ordered coefficient bounds | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_b_4_ordered_coefficient_bounds.lean#L18) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_b_4_ordered_coefficient_bounds_v1.lean#L9) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_b_4_ordered_coefficient_bounds.lean#L9) | 1 | — |
| [09](../checks/Main.lean#L11) | Record-flow convergence | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_3_3_record_flow_convergence.lean#L11) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_3_3_record_flow_convergence_v1.lean#L9) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_3_3_record_flow_convergence.lean#L9) | 1 | yes |
| [10](../checks/Main.lean#L12) | Converse for a general marked germ | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_general_germ_converse.lean#L16) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_4_1_general_germ_converse_v1.lean#L63) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_4_1_general_germ_converse.lean#L16) | 19 | yes |
| [11](../checks/Main.lean#L13) | Uniform normal and spin domains | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_uniform_normal_spin_domains.lean#L22) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_4_1_uniform_normal_spin_domains_v1.lean#L15) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_4_1_uniform_normal_spin_domains.lean#L10) | 19 | yes |
| [12](../checks/Main.lean#L14) | Coverage of marked germs | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_covers_all_germs.lean#L19) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_4_1_covers_all_germs_v1.lean#L16) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_4_1_covers_all_germs.lean#L13) | 26 | — |
| [13](../checks/Main.lean#L15) | The Cartan realization is Einstein | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_4_1_cartan_realization_einstein_germ.lean#L23) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_4_1_cartan_realization_einstein_germ_v1.lean#L12) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_4_1_cartan_realization_einstein_germ.lean#L12) | 33 | yes |
| [14](../checks/Main.lean#L16) | Radial spin-frame lifts | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_radial_spin_frame_lift_v1.lean#L49) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_radial_spin_frame_lift_v1_v1.lean#L1850) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_radial_spin_frame_lift_v1.lean#L12) | 5 | yes |
| [15](../checks/Main.lean#L17) | The actual defect and its Schouten class | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_5_actual_defect_to_schouten_class_v1.lean#L44) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_5_5_actual_defect_to_schouten_class_v1_v1.lean#L2059) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_5_5_actual_defect_to_schouten_class_v1.lean#L26) | 303 | yes |
| [16](../checks/Main.lean#L18) | The six-component finite section | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_finite_six_component_section_v1.lean#L50) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_finite_six_component_section_v1_v1.lean#L4267) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_finite_six_component_section_v1.lean#L29) | 263 | yes |
| [17](../checks/Main.lean#L19) | First integrated 6.3 statement | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_public_candidate_v1.lean#L78) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_public_candidate_v1_v1.lean#L116) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_public_candidate_v1.lean#L21) | 950 | — |
| [18](../checks/Main.lean#L20) | The fixed-rule transcript with actual trials | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_5_9_fixed_rule_canonical_transcript_v2.lean#L27) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_5_9_fixed_rule_canonical_transcript_v2_v1.lean#L5342) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_5_9_fixed_rule_canonical_transcript_v2.lean#L36) | 394 | yes |
| [19](../checks/Main.lean#L21) | Analytic comparison of the six components | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_analytic_six_component_comparison_v1.lean#L59) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_analytic_six_component_comparison_v1_v1.lean#L1662) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_analytic_six_component_comparison_v1.lean#L19) | 92 | yes |
| [20](../checks/Main.lean#L22) | Retained Theorem 6.3 | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_public_candidate_v2.lean#L59) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_6_3_public_candidate_v2_v1.lean#L106) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_public_candidate_v2.lean#L22) | 951 | — |

### Geometric comparisons

| Query | Reading target | Lean | Reach | From 44 |
| ---: | --- | --- | ---: | :---: |
| [21](../checks/Main.lean#L23) | Coboundary invariance | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_coboundary_invariance_v1.lean#L38) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_1_coboundary_invariance_v1_v1.lean#L146) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_1_coboundary_invariance_v1.lean#L19) | 484 | — |
| [22](../checks/Main.lean#L24) | Contact-affine comparison | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_1_prop81_contact_affine_comparison_v1.lean#L43) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_1_prop81_contact_affine_comparison_v1_v1.lean#L1931) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_1_prop81_contact_affine_comparison_v1.lean#L24) | 293 | yes |
| [23](../checks/Main.lean#L25) | Chiral limits | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_2_chiral_limits_core_v1.lean#L24) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_2_chiral_limits_core_v1_v1.lean#L1216) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_2_chiral_limits_core_v1.lean#L25) | 107 | yes |
| [24](../checks/Main.lean#L26) | Curved chiral cotangent atlas | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_2_curved_chiral_cotangent_atlas_v1.lean#L64) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_2_curved_chiral_cotangent_atlas_v1_v1.lean#L2372) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_2_curved_chiral_cotangent_atlas_v1.lean#L24) | 407 | yes |
| [25](../checks/Main.lean#L27) | Physical maps of ray and affine models | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_3_ray_affine_physical_hom_v1.lean#L52) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_3_ray_affine_physical_hom_v1_v1.lean#L1586) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_3_ray_affine_physical_hom_v1.lean#L16) | 305 | yes |
| [26](../checks/Main.lean#L28) | Real spin arrows | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_4_real_spin_arrows_v1.lean#L54) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_4_real_spin_arrows_v1_v1.lean#L2024) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_4_real_spin_arrows_v1.lean#L17) | 90 | yes |
| [27](../checks/Main.lean#L29) | Reality on the ray and affine sides | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_4_ray_affine_reality_v1.lean#L59) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_4_ray_affine_reality_v1_v2.lean#L1499) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_4_ray_affine_reality_v1.lean#L18) | 365 | yes |
| [28](../checks/Main.lean#L30) | Ordinary registration | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_7_3_ordinary_registration.lean#L44) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_7_3_ordinary_registration_v1.lean#L890) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_7_3_ordinary_registration.lean#L24) | 271 | yes |
| [29](../checks/Main.lean#L31) | Conditioned diagrams with one presentation | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_2_1_single_P_conditioned_diagrams_v1.lean#L26) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_2_1_single_P_conditioned_diagrams_v1_v1.lean#L69) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_2_1_single_P_conditioned_diagrams_v1.lean#L16) | 229 | yes |
| [30](../checks/Main.lean#L32) | Real and chiral families with one presentation | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_2_1_single_P_real_and_chiral_families_v1.lean#L28) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_2_1_single_P_real_and_chiral_families_v1_v1.lean#L327) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_2_1_single_P_real_and_chiral_families_v1.lean#L19) | 116 | yes |
| [31](../checks/Main.lean#L33) | Ordinary returns and cross-inverses | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_7_4_ordinary_counits_and_cross_inverses.lean#L51) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_7_4_ordinary_counits_and_cross_inverses_v1.lean#L462) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_7_4_ordinary_counits_and_cross_inverses.lean#L19) | 468 | yes |
| [32](../checks/Main.lean#L34) | Physical arrows of the ordinary model | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_3_ordinary_physical_arrows_v1.lean#L57) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_3_ordinary_physical_arrows_v1_v1.lean#L1797) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_3_ordinary_physical_arrows_v1.lean#L20) | 490 | yes |
| [33](../checks/Main.lean#L35) | Coupled reality of ordinary data | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_8_4_ordinary_coupled_reality_v1.lean#L57) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_8_4_ordinary_coupled_reality_v1_v1.lean#L982) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_8_4_ordinary_coupled_reality_v1.lean#L24) | 501 | yes |
| [34](../checks/Main.lean#L36) | Theorem 2.4 | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_2_4_main_correspondence_v1.lean#L47) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_2_4_main_correspondence_v1_v1.lean#L46) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_2_4_main_correspondence_v1.lean#L25) | 1,234 | — |

### Operators and the integrated correspondence

| Query | Reading target | Lean | Reach | From 44 |
| ---: | --- | --- | ---: | :---: |
| [35](../checks/Main.lean#L37) | One presentation for diagrams and rooted inverses | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1.lean#L41) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1_v1.lean#L32) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1.lean#L17) | 1,416 | — |
| [36](../checks/Main.lean#L38) | Theorem 9.10 | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_10_main_correspondence_v1.lean#L96) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_10_main_correspondence_v1_v1.lean#L58) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_10_main_correspondence_v1.lean#L35) | 1,610 | — |
| [37](../checks/Main.lean#L39) | Theorem 9.11 | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_11_main_correspondence_v1.lean#L86) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_11_main_correspondence_v1_v1.lean#L47) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_11_main_correspondence_v1.lean#L32) | 1,576 | — |
| [38](../checks/Main.lean#L40) | First integrated statement of Theorem 9.12 | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v1.lean#L112) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v1_v1.lean#L497) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v1.lean#L53) | 1,644 | — |
| [39](../checks/Main.lean#L41) | Coherent composition for moving roots | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4c2c_moving_rooted_composition_and_coherence_v1.lean#L83) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4c2c_moving_rooted_composition_and_coherence_v1_v1.lean#L433) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4c2c_moving_rooted_composition_and_coherence_v1.lean#L16) | 559 | yes |
| [40](../checks/Main.lean#L42) | Projective Lorentz family | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_h_4c2d_lorentz_real_family_v3_projective_v1.lean#L17) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_h_4c2d_lorentz_real_family_v3_projective_v1_v1.lean#L380) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_h_4c2d_lorentz_real_family_v3_projective_v1.lean#L15) | 1,065 | yes |
| [41](../checks/Main.lean#L43) | Naturality with a shared assignment | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_j_6e_shared_beta_naturality_v1.lean#L15) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_j_6e_shared_beta_naturality_v1_v1.lean#L52) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_j_6e_shared_beta_naturality_v1.lean#L19) | 720 | yes |
| [42](../checks/Main.lean#L44) | Theorem 9.12 with the generated projective return | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v4.lean#L111) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v4_v1.lean#L116) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v4.lean#L73) | 2,286 | yes |
| [43](../checks/Main.lean#L45) | Theorem 9.12 with the earlier common choices | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v5.lean#L85) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v5_v1.lean#L36) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v5.lean#L30) | 2,402 | yes |
| [44](../checks/Main.lean#L46) | Theorem 9.12, current formulation | [T](../ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L97) · [S](../ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean#L33) · [C](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean#L28) | 2,668 | yes |

## Finite Laurent checks using AxiomMath/Stacks

The [six-module supplement](../README.md#supplement-using-axiommaths-formalization-of-the-stacks-project) checks the finite Laurent step in Theorem 3.1. The main graph above has no dependency on these modules. The [17 axiom queries](../checks/Stacks.lean) fall into three groups.

- **01–05** check the unique middle representative and the range of exponents in the paper's notation.
- **06–14** check the chart difference, its evaluation and the analytic properties of the finite sums.
- **15–17** check the projective-line lemmas adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks). These lemmas supply the decomposition used in the first two groups.

See the [worked example](../BLUEPRINT-9.12.md#a-finite-laurent-example), [upstream attribution](../THIRD-PARTY.md#axiommathstacks) and [build commands](../README.md#building-the-axiommathstacks-supplement).

| Query | Module | Declaration |
| ---: | --- | --- |
| [01](../checks/Stacks.lean#L3) | `FiniteLaurentMiddle` | [`exists_unique_middle`](../ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L77) |
| [02](../checks/Stacks.lean#L4) | `FiniteLaurentMiddle` | [`middle_zero_of_degree_ge_neg_one`](../ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L99) |
| [03](../checks/Stacks.lean#L5) | `FiniteLaurentMiddle` | [`original_middle_exponents`](../ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L55) |
| [04](../checks/Stacks.lean#L6) | `FiniteLaurentMiddle` | [`positive_record_index`](../ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L65) |
| [05](../checks/Stacks.lean#L7) | `FiniteLaurentMiddle` | [`negative_record_index`](../ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L71) |
| [06](../checks/Stacks.lean#L8) | `SourceCechDifferential` | [`sourceDifferential_apply`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L38) |
| [07](../checks/Stacks.lean#L9) | `SourceCechDifferential` | [`range_sourceDifferential`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L44) |
| [08](../checks/Stacks.lean#L10) | `SourceCechDifferential` | [`source_middle_from_backend`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L48) |
| [09](../checks/Stacks.lean#L11) | `SourceCechDifferential` | [`overlapEval_north`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L96) |
| [10](../checks/Stacks.lean#L12) | `SourceCechDifferential` | [`overlapEval_south`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L115) |
| [11](../checks/Stacks.lean#L13) | `SourceCechDifferential` | [`analyticAt_northTerm`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L175) |
| [12](../checks/Stacks.lean#L14) | `SourceCechDifferential` | [`analyticAt_southTerm`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L182) |
| [13](../checks/Stacks.lean#L15) | `SourceCechDifferential` | [`analyticAt_overlapEval`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L146) |
| [14](../checks/Stacks.lean#L16) | `SourceCechDifferential` | [`source_point_difference_eq`](../ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean#L205) |
| [15](../checks/Stacks.lean#L17) | `ProjectiveLine` | [`lineCechDiff_sup_lineNegativePart`](../ProjectiveTwistorEinsteinGerms/Ports/StacksS3a/ProjectiveLine.lean#L199) |
| [16](../checks/Stacks.lean#L18) | `ProjectiveLine` | [`lineCechDiff_disjoint_lineNegativePart`](../ProjectiveTwistorEinsteinGerms/Ports/StacksS3a/ProjectiveLine.lean#L209) |
| [17](../checks/Stacks.lean#L19) | `ProjectiveLine` | [`lineNegativePart_eq_bot_iff`](../ProjectiveTwistorEinsteinGerms/Ports/StacksS3a/ProjectiveLine.lean#L215) |

## Reproduce the lookup

Both check files use `#print axioms`. The expected set per queried theorem is `propext`, `Classical.choice` and `Quot.sound`. A successful build and the contents of the axiom output are separate checks. Follow the [build and check procedures](../README.md#source-and-build).

To follow the proof forwards, open the [closed application for query 44](../ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean#L28). The proof name begins with `S_`. The 19 names following it begin with `C_` and match the [argument guide](arguments.md) in order. Each names another file in [Cards/Closed](../ProjectiveTwistorEinsteinGerms/Cards/Closed).

To find the proofs that use a particular theorem, search the import lines of the closed applications in a local checkout. For example, this command finds direct uses of the framed return theorem.

```sh
git grep -n -E '^public import ProjectiveTwistorEinsteinGerms[.]Cards[.]Closed[.]C_h_4_framed_return_on_open_base_v6$' -- ProjectiveTwistorEinsteinGerms/Cards/Closed
```

One match is the file for query 44. The [second argument](arguments.md#moving-objects-and-comparisons) explains which conclusion it supplies. To trace the use of a definition, search for its module name in the entire project directory. Such a search also reaches statements and supporting modules.
