module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_framed_local_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v4_at_same_choices_v5
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Basic

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import Mathlib.Analysis.Calculus.VectorField
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology TopologicalSpace
open scoped BigOperators Matrix

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
/-- Theorem 9.12, fifth integrated statement. The initial clauses
give the relative H.3 construction, ordinary and ray comparisons, and
the analytic filtration at the very same choice of source. The remaining
clauses retain the entire previous correspondence at those choices. Fix one rooted source, its induced selection, the
canonical models and the rooted comparisons before choosing any bounded
family or physical diagram. Keep the full correspondence at these choices.
The prescribed paths retain all prefix images and skies on common
refinements. The local laws apply to the very windows of these covers,
including changes of quantization and physical arrows. The generated
operators use the same source at amplitude one and on the retained disk.
A common regenerated input gives mixed contact and clock graphs over
the retained family, with the original roots and moving module frames.
Every realized comparison can be read on the reversed graph. The original
action has the joint standard formula there for holomorphic inputs.
Mixed jets come from the indicated holomorphic representatives. No
regularity of arbitrary pointwise choices of presentations is required.
The forward H.1 family uses genuine projective overlaps, with an explicit
flat disk. The same rule is used for independent ordinary and ray inputs.
The geometric deformation starts with one compact simple module.
The support is classified on the same incidence family. Moving edge generators,
module estimates, finite jets and relative whole-cone framing are recorded
with their explicit analytic hypotheses. -/
def T_9_12_main_correspondence_v5 : Prop :=
  ∃ (P : GenerationPresentation) (src : TracedRootedClockSkySource P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    let pick := tracedRootedSourceSelection src
    -- H.3 with original descent and the comparison with the given simple module.
    (let Extension := fun {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
          (O : B → IndependentOperatorTuple ι) (marks : Set B) =>
          ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] B) (W : Set B) (r : ℝ) (g₀ : B → MetricField)
            (a : GenerationInput k),
            IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
            0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
            (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
            (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O b)) (g₀ b) ∧
              IsMarkedEinsteinGerm (L b) (g₀ b)) ∧
            IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
            (∀ b, a.label (e.symm b) = L b) ∧
            (∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g₀ b) ∧
              generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g₀ b)) ∧
            ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
              (v : SameSourceOverlapRequest u.Tc) (W' : Set (GenerationParam k))
              (Tin d : ℝ) (N m : ℕ) (γ : Type) (fin : Fintype γ)
              (Δ : ConditionedDiagramData k Empty Empty Empty Empty)
              (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
              letI := fin
              let a₀ := {a with base := W'}
              let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
              1 < Tin ∧ 0 < d ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
              IsConditionedFiniteDiagram a₀ Tin Δ ∧
              ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
                  a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
                IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
                H.base.pointCore = sites ∧
                H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
                let Z := fun b => Y (e.symm b) 1
                (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
                  OpIsLocallyStandardModuleAtV2 (Z b) x ∧ h4HasOrder0SymbolLawAt (Z b) x) ∧
                ∃ (ρ : ℝ) (g₁ : B → MetricField), 0 < ρ ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
                  (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                    CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                    IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                    germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                    germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                    ∃ hp : e.symm b ∈ pick.domain a ha u v,
                      HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
                  ∃ (s : Finset K) (U : K → Set B) (ε η lo hi : ℝ),
                    0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧
                    (K ⊆ ⋃ t ∈ s, U t) ∧ ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                      IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                      ∃ F G : B × MPt → MPt,
                        (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                          AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                          G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                          ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                            h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                        (∀ (V : Set B) (s : ℝ) (F' G' : B × MPt → MPt),
                          IsOpen V → V ⊆ W → 0 < s →
                          (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g₀ b) (g₁ b)) →
                          (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
                            G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
                          ∀ y ∈ (U t ∩ V) ×ˢ ball (0 : MPt) (min ε s),
                            F y = F' y ∧ G y = G' y ∧
                            F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
                            (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
                            ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
                              (read : B × MPt → X),
                              AnalyticAt ℂ (fun q : B × MPt => read (q.1,F q)) y →
                              ∀ n, h5JetEq n y (fun q => read (q.1,F q)) (fun q => read (q.1,F' q))) ∧
                        (∀ b ∈ closure (U t), ∀ x ∈ ball (0 : MPt) η,
                          let A := H.base.rootAtlas
                          let s : H1PassivePointV1 k := ((e.symm b,1),0)
                          let t : H1PassivePointV1 k := ((e.symm b,1),F (b,x))
                          let Zb := Z b
                          t ∈ H.base.pointParent ∧ OpIsLocallyStandardModuleAtV2 Zb t.2 ∧
                          ∀ l m (q : ℂ × ℂ), ∃ (c : γ) (u : H3ModQ),
                            let i := A.index c
                            let Z := (A.line c).frame
                            (s,u) ∈ H.base.rootCore c ∧
                            (Zb.modPatch i = (Y s.1.1 s.1.2).modPatch i) ∧
                            P1P1Same l m q (Zb.modPatch i).1 (Zb.modPatch i).2 (u 0,u 1) ∧
                            t ∈ A.X c ∧ u ∈ A.V c ∧ ((u 0,u 1),(1 : ℂ)) ∈ Zb.modDom t.2 i ∧
                            opModPrincipal 0 (A.standard c t (H.base.localGenerator c t)) (u 0,u 1) 1 ≠ 0 ∧
                            lo ≤ ‖Z.line (t,u) 1‖ ∧ ‖Z.line (t,u) 1‖ ≤ hi ∧
                            lo ≤ ‖Z.relativeSquare (t,u)‖ ∧ ‖Z.relativeSquare (t,u)‖ ≤ hi ∧
                            lo ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi) ∧
                        let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                        (∃ S : Set (B × MPt),
                          IsOpen S ∧ S = U t ×ˢ ball (0 : MPt) η ∧
                          MapsTo ξ S H.skyParent ∧
                          (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                          AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                          ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                              (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
                            R.flat = H.base.rootAtlas.flat ∘ ξ ∧
                            ∀ c, R.index c = H.base.rootAtlas.index c ∧
                              R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
                              (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
                              (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
                              (∀ p q, (R.line c).frame.relativeSquare (p,q) =
                                (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
                              (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
                              (∀ p ∈ R.X c, ∀ q ∈ R.V c,
                                opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
                              h4JointModuleFamilyV1 (R.X c) (R.V c) 0
                                (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
                              AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                              ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                        ∀ b ∈ closure (U t),
                          let O1 := O b
                          let O2 := Z b
                          let C := opToCalibratedAffine O1
                          let D := opToCalibratedAffine O2
                          let Lam := L b
                          IsFixedMarkIsometryVia (fun x => F (b,x)) (g₀ b) (g₁ b) ∧
                          ∃ (h : CalibratedAffineHom ι (Fin N)) (g : CalibratedAffineHom (Fin N) ι)
                            (R : H4OriginalRootAtEndpointV1 (α := γ) O2 0),
                            h4EndpointKeepsRootAtlasV1 H.base.rootAtlas ((e.symm b, 1), 0) R ∧
                            IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
                            h.base =ᶠ[𝓝 (0 : MPt)] (fun x => F (b,x)) ∧
                            g.base =ᶠ[𝓝 (0 : MPt)] (fun x => G (b,x)) ∧
                            (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                            (
                              let Y := h4ReindexPointV1 O2 (fun x => F (b,x))
                              let D' := opToCalibratedAffine Y
                              let h' := {h with base := id}
                              let g' := {g with base := id}
                              IsIndependentOperatorObjectV2 Lam Y ∧
                              IsCalibratedAffineComparison C D' h' ∧ IsCalibratedAffineComparison D' C g' ∧
                              CalibratedAffineComparisonGermEq C C (h4CompAffHom D' h' g') (idCalibratedAffineHom C) ∧
                              CalibratedAffineComparisonGermEq D' D' (h4CompAffHom C g' h') (idCalibratedAffineHom D') ∧
                              h4ReindexPointV1 Y (fun _ => 0) = h4ReindexPointV1 O2 (fun _ => 0) ∧
                              (∀ x, h4ReindexPointV1 Y (fun _ => x) = h4ReindexPointV1 O2 (fun _ => F (b,x))) ∧
                              ∀ x, Y.Q x = O2.Q (F (b,x)) ∧ Y.tau x = O2.tau (F (b,x)) ∧
                                Y.modDom x = O2.modDom (F (b,x)) ∧ Y.modAct x = O2.modAct (F (b,x)) ∧
                                Y.tauMod x = O2.tauMod (F (b,x)) ∧
                                (∀ i j, Y.rootTrans i j x = O2.rootTrans i j (F (b,x)) ∧
                                  Y.rootSquareId i j x = O2.rootSquareId i j (F (b,x)) ∧
                                  Y.baseCanonFactor i j x = O2.baseCanonFactor i j (F (b,x)) ∧
                                  Y.totalCanonCocycle i j x = O2.totalCanonCocycle i j (F (b,x))) ∧
                                Y.coneLocSys x = O2.coneLocSys (F (b,x)) ∧ Y.coneFrame x = O2.coneFrame (F (b,x)) ∧
                                Y.skyFrame x = O2.skyFrame (F (b,x)) ∧
                                (OpIsLocallyStandardModuleAtV2 Y x ↔ OpIsLocallyStandardModuleAtV2 O2 (F (b,x)))) ∧
                            let rt := fun (_ : MPt) (i : Fin N) (q : H3ModQ) =>
                              (∃ a, (id : Fin N → Fin N) a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
                            ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N × γ)
                                (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
                              h4RootSliceStandardAtV1 Ct ∧ (∀ s, Ct.flat s = R.atlas.flat 0) ∧
                              (∀ i b, Ct.index (i,b) = i) ∧
                              Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
                              ∀ _ : b ∈ marks,
                              ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
                                 (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
                                 h4RootSliceStandardAtV1 Cs →
                                 (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
                                 Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
                               ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
                                 (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
                                 (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
                                 (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
                                 (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
                                 (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
                                 (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
                                 let C' := opToCalibratedAffine R1.object
                                 let D' := opToCalibratedAffine R2.object
                                 IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
                                 h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
                                 h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
                                 h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
                                 h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
                                 hTo.base = h.base ∧ hFrom.base = g.base ∧
                                 CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
                                   (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
                                 CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
                                   (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
                                 CalibratedAffineComparisonGermEq C' C'
                                   (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
                                 CalibratedAffineComparisonGermEq D' D'
                                   (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
                                 ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
                                   (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
                                   letI := fa
                                   letI := fb
                                   let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
                                   let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
                                   ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                                     (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                                     (old1 : α' → α) (old2 : β' → (Fin N × γ)),
                                     let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                                       hTo0.symm ▸ N2
                                     let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                                       hFrom0.symm ▸ N1
                                     (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                                     (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                                     (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                                     (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                                     (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                                     h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                                     IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                                     h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                                     h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom;
      let Descent := fun {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
          (seed : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) =>
        ∀ (α : Type) [Fintype α] (H : Set D)
          (raw : D → IndependentOperatorTuple ι),
          let O := fun b =>
            let y := H.indicator id b
            { raw y with
              UY := seed.U y, OY := seed.O y, phiY := seed.phi y,
              alphaY := seed.alpha y, cY := seed.c y, Q := fun x => Q (y,x) }
          ∀ (R : ∀ b, H3GeometricRootV4 (O b))
            (ref : α → ι) (X K : α → Set ((D × MPt) × H3ModQ)),
          let same := fun b => (O b).UY = seed.U b ∧ (O b).OY = seed.O b ∧
            (O b).phiY = seed.phi b ∧ (O b).alphaY = seed.alpha b ∧ (O b).cY = seed.c b ∧
            (O b).Q = fun x => Q (b,x)
          (∀ a, ∀ p ∈ X a, p.1.1 ∈ H) →
          let square := fun a (p : (D × MPt) × H3ModQ) =>
            (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
          let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let s := (O μ.1).modPatch (ref a)
            let t := (O μ.1).modPatch (ref b)
            let u := p1p1Coord s t (q 0, q 1)
            (![u.1, u.2] : H3ModQ)
          let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let A := O μ.1
            let s := A.modPatch (ref a)
            A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
          let edge := fun a b (p : (D × MPt) × H3ModQ) =>
            ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
          (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
            AnalyticOnNhd ℂ (square a) (X a) ∧
            ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
              ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) →
          (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
            let A := O p.1.1
            let s := A.modPatch (ref a)
            let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
            AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
            root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
            A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
              r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) →
          ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
          let β := Σ a, ↥(S a)
          ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
            (g : β → (D × MPt) → H3ModQ → ℂ),
            let U := fun i => Ω i ×ˢ V i
            let χ := fun (i j : β) => move i.1 j.1
            let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
              root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
            let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
              ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
                ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
            (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
              i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
            (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
            frame g ∧
            (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
              MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
              (∀ p ∈ W, edge i.1 j.1 p) →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
              ∀ p ∈ W,
                let μ := p.1
                let q := p.2
                let A := O μ.1
                let a := ref i.1
                let b := ref j.1
                let s := A.modPatch a
                value g i j μ q ≠ 0 ∧
                value g i j μ q ^ 2 =
                  (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
                   fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
                A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
                  value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
            (∀ f, frame f →
              let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
              (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
              ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
                value f i j p.1 p.2 =
                  value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)) ∧
            (∀ a, ∀ p ∈ U a, same p.1.1) ∧
            ∀ (I : Type) [Fintype I]
              (lift lower : β → (D × MPt) → F1ZSym → F1ZSym)
              (back : D → ι → ι → F1ZSym → F1ZSym)
              (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
              (zs ts zt tt : I → ℝ)
              (Φ ΦInv : I → (D × MPt) → F1PhasePt → F1PhasePt)
              (χInv : I → (D × MPt) → H3ModQ → H3ModQ) (scale : I → (D × MPt) → H3ModQ → ℂ)
              (K : I → Set ((D × MPt) × H3ModQ)),
              let ref := fun i : β => ref i.1
              let send := fun a b (μ : D × MPt) P =>
                lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
              let rev := fun a b (μ : D × MPt) P =>
                lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
              let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let s := (O μ.1).modPatch (ref a)
                let t := (O μ.1).modPatch (ref b)
                let u := p1p1Coord s t (q 0, q 1)
                (![u.1, u.2] : H3ModQ)
              let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let A := O μ.1
                let s := A.modPatch (ref a)
                A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
                  g a μ q / g b μ (move a b μ q)
              let regular := fun (B : Set (D × MPt)) (U V : Set F1PhasePt) (m : ℤ)
                  (R φ L : (D × MPt) → F1ZSym → F1ZSym) =>
                ∀ μ ∈ B, ∀ q ∈ V,
                ∃ (A : Set (D × MPt)) (X Y W : Set F1PhasePt),
                  IsOpen A ∧ μ ∈ A ∧ A ⊆ B ∧ q ∈ W ∧ W ⊆ V ∧
                  (∀ Q, h2FamilyIsAnalytic m A U Q →
                    h2FamilyIsAnalytic m A X (fun p => R p (Q p))) ∧
                  (∀ Q, h2FamilyIsAnalytic m A X Q →
                    h2FamilyIsAnalytic m A Y (fun p => φ p (Q p))) ∧
                  (∀ Q, h2FamilyIsAnalytic m A Y Q →
                    h2FamilyIsAnalytic m A W (fun p => L p (Q p)))
              let Old := fun (μ : D × MPt) =>
                let Y := O μ.1
                f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
                  (opClassicalSymbolMap Y.phiY Y.cY) ∧
                (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
                  (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
                (∀ i j k X Z,
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
                  IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
                  MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
                  ∀ m P, f1ZIsAnalytic m X P →
                    f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
                      (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
                (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
                  Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
                    Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
                (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
                  (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
                  Y.rootTrans a b μ.2 σ.1 σ.2 w =
                    Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
              let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
                ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
                ((D × MPt) → OpModSec → OpModSec)
              let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
                let Ω' := c.1
                let V_t' := c.2.1
                let V_s' := c.2.2.1
                let V₀ := c.2.2.2.1
                let rZ' := c.2.2.2.2.1
                let rTh' := c.2.2.2.2.2.1
                let sZ := c.2.2.2.2.2.2.1
                let sTh := c.2.2.2.2.2.2.2.1
                let ρ := c.2.2.2.2.2.2.2.2.1
                let τ := c.2.2.2.2.2.2.2.2.2.1
                let τInv := c.2.2.2.2.2.2.2.2.2.2
                IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
                IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
                IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
                0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
                0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
                IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
                0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
                (∀ μ ∈ Ω',
                  Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
                  (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
                  Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
                  (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
                  Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
                  Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
                  (∀ pt ∈ h1SymbolCone V_t',
                    opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
                  (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                    opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
                  (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                    opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                    Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                      h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((χInv e) μ) V1 V2 →
                    Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                      h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
                  (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                    IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                    Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                    ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                      opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
                (∀ B, IsOpen B → B ⊆ Ω' →
                  ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                      (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                      ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                        h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                    ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                      (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                      ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                        h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
                (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
                  h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
                (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
                  h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
                (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
                  let Y := O μ.1
                  let ia := ref (i e)
                  let kc := ref (k e)
                  let Ui := h3Tube V₀ ρ ρ
                  let Uk := h3Tube V_s' sZ sTh
                  IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                  MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                  f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                  f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
                  f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
                  (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
                  h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                    (fun P => h4GermStdModAct (lift (k e) μ P))
                    (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
                (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
                  (q : H3ModQ),
                  let Ui := h3Tube Vi zi ti
                  let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                  let Uk := h3Tube Vk zk tk
                  let Wi₀ := h1SymbolCone Vi₀
                  let Wi := h1SymbolCone Vi
                  let Wk := h1SymbolCone Vk
                  Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
                  zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
                  zk ≤ (zs e) → tk ≤ (ts e) →
                  MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                  MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                  0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
                  IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                  Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                  0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                  MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
                  (∀ F : OpModSec → OpModSec,
                    h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                    opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                    ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
                  (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                    (τij τjk : OpModSec → OpModSec)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                    let Y := O μ.1
                    let ia := ref (i e)
                    let jb := ref j
                    let kc := ref (k e)
                    let χij := move (i e) j μ
                    let σ := Y.modPatch ia
                    let π := Y.modPatch jb
                    let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                    let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                    let ψij := send (i e) j μ
                    let ψjk := send j (k e) μ
                    let Jij := value (i e) j μ
                    let Jjk := value j (k e) μ
                    let Uj := h3Tube Vj zj tj
                    let Wj := h1SymbolCone Vj
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                    f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                    h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                    Φij (![0, q 0, q 1], ![1, 0, 0]) =
                      (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                    opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                    opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                    AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                    (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                    g j μ (χij q) ≠ 0 →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
              (∀ e, IsCompact (K e) ∧ K e ⊆ Ω e ×ˢ Vt e) →
              (∀ e, ∀ μ ∈ Ω e, Old μ) →
              (∀ e,
                IsOpen (Ω e) ∧
                IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
                IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
                0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
                MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
                (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e).1 (k e).1 p) ∧
                (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
                  (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
                (∀ μ ∈ (Ω e),
                  Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                    (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                    ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                      ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                  (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                    (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
                (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
                  (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
                  (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
                (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
                  IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) V2 V1) →
                  regular B V1 V2 m (lower (k e))
                    (fun μ => (O μ.1).phiOp (ref (i e)) (ref (k e))) (lift (i e))) ∧
                (∀ B, IsOpen B → B ⊆ (Ω e) → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ),
                  IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) V1 V2) →
                  regular B V2 V1 m (lower (i e))
                    (fun μ => back μ.1 (ref (i e)) (ref (k e))) (lift (k e)))) →
              let left := i
              let right := k
              ∃ (δ : ℝ) (keep : ∀ e, Finset ↥(K e)) (atlas : ∀ e, ↥(K e) → Tile),
                0 < δ ∧
                (∀ e, (∀ a ∈ keep e, Good e a.1 (atlas e a)) ∧
                  (∀ z ∈ K e, ∃ a ∈ keep e, Metric.closedBall z δ ⊆
                    (atlas e a).1 ×ˢ (atlas e a).2.2.2.1)) ∧
              ∀ {β : Type} [Fintype β]
                (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
                (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
                (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
                (u v : (D × MPt) → β → F1QuadricPt → ℂ)
                (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
                (F G : (D × MPt) → β → OpModSec → OpModSec)
                (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
                (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
                (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
                (edge : β → β → I) (patch : β → β → Tile),
                let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
                let U := fun i => f1SkyConeSet ∩ Z i
                let W := h1SymbolCone
                let p := fun i => h1RootOpMarkV1 (lab i)
                let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
                let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
                let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
                let semi := fun A B z l f H =>
                  h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
                let inv := fun A B (H K : OpModSec → OpModSec) =>
                  (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
                  (∀ d w, opModIsAnalytic d (W B) w →
                    opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
                  (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
                    opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
                  (∀ d c w, opModIsAnalytic d (W B) w →
                    opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
                let glue := fun s (testMod : β → OpModSec → OpModSec) =>
                  ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
                    opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
                let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
                  (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
                  ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
                    read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
                let carries := fun s (testMod : β → OpModSec → OpModSec) =>
                  let i := m s
                  read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
                let J := fun s a b z =>
                  let pt := p a z
                  value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
                (∀ a b, ∀ z ∈ U a ∩ U b,
                  (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
                  S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
                g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
                (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
                  0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
                (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
                (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
                (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
                  AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
                  h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
                  (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                    h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
                    h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
                (∀ s ∈ S, ∀ i,
                  semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
                  (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
                    f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
                  (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
                    read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                  let A := X s i j z
                  let B := Y s i j z
                  let L := F s i ∘ τ s i j
                  let R := T s i j ∘ F s j
                  IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
                  IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
                  ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
                    0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
                    semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
                    f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
                    (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
                      opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
                    (∀ d l w, opModIsAnalytic d (W A) w →
                      opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
                    J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
                    read i z (L opModGen0) =
                      read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
                    ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
                      g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
                ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
                  let scale := fun s i => k s * b s (lab i) / a s i
                  let N := fun s i w => opModSmul (scale s i) (F s i w)
                  let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
                  g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
                  AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
                  g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
                  (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                    (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                      h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
                      h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
                  (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
                    semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
                    inv (V i) (V i) (N s i) (M s i) ∧
                    ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
                    localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod →
                    ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
                      opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod → carries s testMod →
                    ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
                  (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
                    (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
                    (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
                    ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
                      opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
                  ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S;
      let Original := fun {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
          (s : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) =>
        let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
            (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
          ∃ (Ω : Set F) (S U : Set F1PhasePt)
            (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
            let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
            IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
            IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
            (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
            (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
            (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
            ∀ μ ∈ Ω, ∀ z ∈ U,
              let y := f1PhaseToContact z
              ∃ (B : Set F) (r : ℝ),
                IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
                AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
                AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
                AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
                c μ y ≠ 0 ∧
                (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
                  p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
                (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
                (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
        ∀ (Ω : Set D) (L : D → ℂ) (S : D → RawCentralContactSeed ι)
          (A : ∀ b, H3InitialSimpleV4 (S b))
          (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
          (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
        IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
        (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
          (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
        (∀ b ∈ Ω, (A b).Valid ∧
          (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
          (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
        (∀ i j, AnalyticOnNhd ℂ (fun p : D × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
          {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
        let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
        let O₀ := fun b => { J b with tau := lift b }
        (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O₀ b))) →
        let O := fun b => O₀ (Ω.indicator id b)
        ∀ (P : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
          IsOpen P → 0 ∈ P → (∀ μ ∈ P, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
          (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
          (∀ μ ∈ P, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
            AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
              (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
          let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
            AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
          let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
            (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
          (∀ μ ∈ P, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
            AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
            f i j μ σ w ≠ 0) →
          (∀ μ ∈ P, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
          (∀ μ ∈ P, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
            f i j μ σ w * f j k μ σ w = f i k μ σ w) →
          (∀ μ ∈ P, ∀ i j σ σ' (w : ℂ × ℂ),
            (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
            inChart μ σ w i → inChart μ σ w j →
            f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
          let Old := fun (μ : D × MPt) =>
                let Y := O μ.1
                f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
                  (opClassicalSymbolMap Y.phiY Y.cY) ∧
                (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
                  (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
                (∀ i j k X Z,
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
                  IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
                  MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
                  ∀ m P, f1ZIsAnalytic m X P →
                    f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
                      (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
                (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
                  Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
                    Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
                (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
                  (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
                  AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
                  Y.rootTrans a b μ.2 σ.1 σ.2 w =
                    Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
          (∀ μ ∈ P, Old μ ∧ O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ) ∧
          (∀ b, (b,(0 : MPt)) ∈ P →
            H3RootDataV4 (O b) ∧ IsH3PointAlgebroidV4 (L b) (O b) ∧
            let O := O b
            let x : MPt := 0
            ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → ℂ × ℂ) (r : Fin n → ℝ),
              let same := fun (β : P1P1Chart) (w : ℂ × ℂ) (l : Fin n) (y : ℂ × ℂ) =>
                P1P1Same β.1 β.2 w (O.modPatch (j l)).1 (O.modPatch (j l)).2 y
              let K := fun (β : P1P1Chart) (a : Fin 3 → Fin n) =>
                {u : H3ModQ | u ∈ closedBall 0 2 ∧ ∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)),
                  same β (u 0, u 1) (a b) y}
              (∀ l, 0 < r l ∧ ∀ y ∈ closedBall (z l) (r l), (y, (1 : ℂ)) ∈ O.modDom x (j l)) ∧
              (∀ (β : P1P1Chart) w, ∃ l, ∃ y ∈ ball (z l) (r l), same β w l y) ∧
              (∀ β a, IsCompact (K β a)) ∧
              (∀ (a : Fin 3 → Fin n) (β : P1P1Chart) w,
                (∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)), same β w (a b) y) →
                ∃ γ, ∃ u ∈ K γ a, P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
              ∀ (Rcal : H3GeometricRootV4 O) (R : ℝ), 1 < R →
              let patch := fun (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
                  (A : Set H3ModQ) (δ : ℝ) =>
                ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
                  (U X Parent : Fin 3 → Set F1PhasePt)
                  (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
                  (F FInv : Fin 3 → OpModSec → OpModSec)
                  (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
                  (frame : Fin 3 → MPt × H3ModQ → ℂ)
                  (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
                  (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q)
                  (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
                  (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ)
                  (MI : Fin 3 → Fin 3 → OpModSec → OpModSec)
                  (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
                  (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
                  (1 + δ < r ∧ closedBall (0 : MPt) δ ⊆ Ω ∧
                    ∀ z ∈ closedBall (0 : MPt) (2*δ), ∀ w ∈ A, ∀ a : Fin 3,
                      let q := ((G a).point z w).2.1
                      z ∈ (G a).W ∧ w ∈ (G a).VOld ∧
                      AtlasInChart O.OY (O.Q z β.1 β.2 (w 0,w 1)) (I a) ∧
                      q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (z,q) = w) ∧
                  (
                   let p₀ := h4ReferenceSkyPhaseV1 0 1
                   let D := Metric.ball (0 : ℂ) r
                   let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
                   let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
                   let Γ := fun a b t μ p =>
                     h4ContractionPhaseV1 (G b).contracted (-1) t μ
                       (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
                         (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
                   let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
                   let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
                   let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t,μ,q))
                   let Δ := fun a b t μ => f1ZSub (B a t μ) (ψ a b t μ (B b t μ))
                   let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
                   let M := fun a b d f =>
                     opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))
                   let raw := fun a b t μ d f =>
                     g2TangentEvol (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                       (lam a b μ) (J a b μ) (M a b d f) t
                   let point := fun a z => ((G a).point z u).2.1
                   let oldAngle := fun a z v =>
                     p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
                   let e := fun a b t μ => g3LeadingCoeff (raw a b t μ 0) (point a (x + t • μ),1)
                   let root := fun a b z q =>
                     let w := (G a).U (z,q)
                     let q' := ((G b).point z w).2.1
                     O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1) * frame b (z,q') / frame a (z,q)
                   let s := fun a b t μ => root a b (x + t • μ) (point a (x + t • μ))
                   let τ := fun a b t μ d f => g1ModSmul (s a b t μ / e a b t μ) (raw a b t μ d f)
                   let τInv := fun a b t μ d f =>
                     g1ModSmul (e a b t μ / s a b t μ)
                       (opModToH3Form d (MI a b (opModOfH3Form d
                         (g2TangentEvolInv (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                           (lam a b μ) (J a b μ) t f))))
                   IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
                   (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a)) ∧
                   (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧
                     IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧
                     0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ p₀ ∈ Nphase a ∧
                     g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
                   Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
                   IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
                   (∀ a, let χstd := fun q : H3ModQ =>
                       let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
                     let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
                     IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧
                     IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
                     OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
                     h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
                     h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                     (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
                     (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
                   (∀ a b : Fin 3, a < b →
                     IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
                     (∀ A', IsOpen A' → A' ⊆ VflowB a b →
                       let Z := h1SymbolCone A'
                       let Mraw := F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
                       h4IsOpModSemiOn (Nphase b) Z Z h4GermStdModAct h4GermStdModAct (φ a b) Mraw ∧
                       (∀ d v, opModIsAnalytic d Z v →
                         opModIsAnalytic d Z (Mraw v) ∧ opModIsAnalytic d Z (MI a b v) ∧
                         opModEqOn Z (MI a b (Mraw v)) v ∧ opModEqOn Z (Mraw (MI a b v)) v)) ∧
                     (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) opModGen0 0 (0, 0) 1 ≠ 0 ∧
                     (∀ i : Fin 2,
                       AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                       AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b)) ∧
                     AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                     AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                     (∀ μ ∈ Ω, g2IsTangentConeFlow D (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
                       (fun t => Δ a b t μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) ∧
                       ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                         g1ModEqOn (g1ConeDom (Vflow1 a b)) (raw a b 0 μ d f) (M a b d f))) ∧
                   (∀ a b : Fin 3, a < b →
                     ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                       (∀ n, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1ModPt =>
                         τ a b p.1.2 p.1.1 d f n p.2.1 p.2.2) ((Ω ×ˢ D) ×ˢ g1ConeDom (Vflow1 a b))) ∧
                       (∀ (K : Set MPt) (A : Set ℂ) (B : Set G1ModPt), IsCompact K → K ⊆ Ω →
                         IsCompact A → A ⊆ D → (∀ t ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * t ∈ A) →
                         IsCompact B → B ⊆ g1ConeDom (Vflow1 a b) →
                         ∃ M R, g1ModHasUniformGevrey (K ×ˢ A) B (fun p => τ a b p.2 p.1 d f) M R)) ∧
                   ∀ t ∈ D, ∀ μ ∈ Ω,
                     let z := x + t • μ
                     z ∈ Rcal.base ∧
                     (∀ a, point a z ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                       ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧
                         frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                           (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
                     f1IsLocalOpMap (Nphase 1) (Nphase 0) (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) ∧
                     f1IsLocalOpMap (Nphase 2) (Nphase 1) (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) ∧
                     f1IsLocalOpMap (Nphase 2) (Nphase 0) (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
                     f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
                     f1ZEqOn (Nphase 0) (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
                     f1ZEqOn (Nphase 0) (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
                     (∀ m P, f1ZIsAnalytic m (Nphase 2) P →
                       f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P))
                         (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
                     s 0 1 t μ * s 1 2 t μ = s 0 2 t μ ∧
                     (∀ q ∈ V 0, χ 0 1 μ t q ∈ V 1 →
                       root 0 1 z q * root 1 2 z (χ 0 1 μ t q) = root 0 2 z q) ∧
                     (∀ a b : Fin 3, a < b →
                       let Wsrc := g1ConeDom (Vouter b)
                       let Wtgt := g1ConeDom (Vouter a)
                       MapsTo (χ a b μ t) (V a) (Vouter b) ∧
                       (∀ q ∈ V a, χ a b μ t q = ((G b).point z ((G a).U (z, q))).2.1) ∧
                       (∀ q ∈ VflowB a b, η a b μ t q = ((G a).point z ((G b).U (z, q))).2.1) ∧
                       e a b t μ ≠ 0 ∧ s a b t μ ≠ 0 ∧
                       AnalyticOnNhd ℂ (root a b z) (V a) ∧
                       (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧
                         g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                       (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                         g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ a b t μ d f) (τ a b t μ d g)) ∧
                       (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ a b t μ d f)) ∧
                       (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                         g1ModEqOn Wtgt (τ a b t μ d (g1ModAdd f g)) (g1ModAdd (τ a b t μ d f) (τ a b t μ d g))) ∧
                       (∀ d c f, g1ModIsAnalytic d Wsrc f →
                         g1ModEqOn Wtgt (τ a b t μ d (g1ModSmul c f)) (g1ModSmul c (τ a b t μ d f))) ∧
                       (∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d Wsrc f →
                         g1ModEqOn Wtgt (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
                       (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                         g1ModIsAnalytic d (g1ConeDom (Vflow1 a b)) (τInv a b t μ d f) ∧
                         g1ModEqOn (g1ConeDom (Vflow0 a b)) (τInv a b t μ d (τ a b t μ d f)) f ∧
                         g1ModEqOn (g1ConeDom (Vflow0 a b)) (τ a b t μ d (τInv a b t μ d f)) f)) ∧
                     (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f →
                       g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f))
                         (g3ActDeg0 (C t μ) (τ 0 2 t μ d f))))
              ∃ δ : ℝ, 0 < δ ∧ 1 + δ < R ∧
                (∀ μ ∈ closedBall (0 : MPt) δ, ∀ t ∈ closedBall (0 : ℂ) (1 + δ),
                  x + t • μ ∈ closedBall (0 : MPt) (2 * δ)) ∧
                ∀ β a, ∃ (s : Finset (K β a)) (A : K β a → Set H3ModQ),
                  (K β a ⊆ ⋃ u ∈ s, A u) ∧
                  ∀ u ∈ s, IsOpen (A u) ∧ u.val ∈ A u ∧
                    patch β u (j ∘ a) (A u) δ) ∧
          ∀ (back : D → ι → ι → F1ZSym → F1ZSym), H3PassiveInvertibleEdgesV5 Ω O back →
          ∃ (G W : Set (D × MPt)) (V₀ : Set D),
            IsOpen G ∧ 0 ∈ G ∧ G ⊆ P ∧
            (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2)) ∧
            IsOpen W ∧ 0 ∈ W ∧ W ⊆ P ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧
            ∃ (γ : Type) (lab : γ → ι) (N : γ → H3JointVertexV5 (D × MPt)),
              let dom := fun j => ((N j).W ×ˢ (N j).V) ∩ (G ×ˢ (Set.univ : Set H3ModQ))
              (∀ j, H3VertexRealizesV5 O (lab j) (N j)) ∧
              ∀ B : Set D, IsCompact B →
              (∀ b ∈ B, (b,(0 : MPt)) ∈ W ∩ G ∧ b ∈ V₀) →
              let X₀ := fun i => {p : (D × MPt) × H3ModQ | p.1 ∈ W ∧
                ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 i}
              ∃ (n : ℕ) (slot : Fin n → γ) (σ : Fin n → P1P1Chart)
                (K : Fin n → Set ((D × MPt) × H3ModQ)) (r : ℝ),
                let ref := lab ∘ slot
                let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
                  P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
                let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
                  {t : (D × MPt) × H3ModQ | t.2 ∈ closedBall 0 2 ∧
                    ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
                0 < r ∧
                (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ dom (slot i) ∧ p ∈ X₀ (ref i) ∧ (O p.1.1).modPatch (ref i) = σ i) ∧
                (∀ p ∈ B ×ˢ ({0} : Set MPt), ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
                  closedBall (p,u) r ⊆ K i) ∧
                (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
                (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
                  (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
                  ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
              let X := fun a => X₀ (ref a) ∩ dom (slot a)
              let square := fun a (p : (D × MPt) × H3ModQ) =>
                (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
              let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let s := (O μ.1).modPatch (ref a)
                let t := (O μ.1).modPatch (ref b)
                let u := p1p1Coord s t (q 0, q 1)
                (![u.1, u.2] : H3ModQ)
              let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let A := O μ.1
                let s := A.modPatch (ref a)
                A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
              let edge := fun a b (p : (D × MPt) × H3ModQ) =>
                ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
              (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
                AnalyticOnNhd ℂ (square a) (X a) ∧
                ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
                  ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) ∧
              (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
                let A := O p.1.1
                let s := A.modPatch (ref a)
                let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
                AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
                root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
                A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
                  r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) ∧
              ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
              let β := Σ a, ↥(S a)
              ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
                (g : β → (D × MPt) → H3ModQ → ℂ),
                let U := fun i => Ω i ×ˢ V i
                let χ := fun (i j : β) => move i.1 j.1
                let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
                  root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
                let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
                  ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
                    ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
                (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
                  i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
                (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
                frame g ∧
                (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
                  MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
                  (∀ p ∈ W, edge i.1 j.1 p) →
                  AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
                  AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
                  ∀ p ∈ W,
                    let μ := p.1
                    let q := p.2
                    let A := O μ.1
                    let a := ref i.1
                    let b := ref j.1
                    let s := A.modPatch a
                    value g i j μ q ≠ 0 ∧
                    value g i j μ q ^ 2 =
                      (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
                       fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
                    A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
                      value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
                (∀ f, frame f →
                  let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
                  (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
                  ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
                    value f i j p.1 p.2 =
                      value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)) ∧
                let patch := fun (a : β) (p : D × MPt) => (O p.1).modPatch (ref a.1)
                let shaft := B ×ˢ closedBall (0 : MPt) r
                ∃ (M : ℕ) (index : Fin M → β) (angle : Fin M → P1P1Chart)
                  (core : Fin M → Set ((D × MPt) × H3ModQ)) (η : ℝ),
                let meets := fun (γ : P1P1Chart) w (l : Fin M) (u : H3ModQ) =>
                  P1P1Same γ.1 γ.2 w (angle l).1 (angle l).2 (u 0,u 1)
                0 < η ∧
                (∀ l, IsCompact (core l) ∧ ∀ p ∈ core l,
                  p ∈ U (index l) ∧ patch (index l) p.1 = angle l) ∧
                (∀ p ∈ shaft, ∀ (γ : P1P1Chart) w, ∃ l, ∃ u : H3ModQ, meets γ w l u ∧
                  closedBall (p,u) η ⊆ core l) ∧
                let pair := fun (a b : Fin M) => {p : (D × MPt) × H3ModQ | p ∈ core a ∧
                  ∃ y : H3ModQ, (p.1,y) ∈ core b ∧ meets (angle a) (p.2 0,p.2 1) b y}
                (∀ a b, IsCompact (pair a b)) ∧
                let N' := fun t : β => N (slot t.1)
                let lift := fun a => (N' a).up
                let lower := fun a => (N' a).down
                ∃ (I : Type)
                  (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
                  (zs ts zt tt : I → ℝ),
                  let ref := fun i : β => ref i.1
                  let send := fun a b (μ : D × MPt) P =>
                    lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
                  let rev := fun a b (μ : D × MPt) P =>
                    lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
                  let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                    let s := (O μ.1).modPatch (ref a)
                    let t := (O μ.1).modPatch (ref b)
                    let u := p1p1Coord s t (q 0, q 1)
                    (![u.1, u.2] : H3ModQ)
                  let Φ := fun e (μ : D × MPt) z => (N' (k e)).r μ
                    (f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e))) ((N' (i e)).f μ z))
                  let ΦInv := fun e (μ : D × MPt) z => (N' (i e)).r μ
                    (f1ContactSymplect ((O μ.1).phiY (ref (k e)) (ref (i e))) ((O μ.1).cY (ref (k e)) (ref (i e))) ((N' (k e)).f μ z))
                  let χInv := fun e => move (k e) (i e)
                  let scale := fun e μ (q : H3ModQ) => (Φ e μ (![0,q 0,q 1], ![1,0,0])).2 0
                  let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
                    let A := O μ.1
                    let s := A.modPatch (ref a)
                    A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
                      g a μ q / g b μ (move a b μ q)
                  let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
                    ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
                    ((D × MPt) → OpModSec → OpModSec)
                  let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
                    let Ω' := c.1
                    let V_t' := c.2.1
                    let V_s' := c.2.2.1
                    let V₀ := c.2.2.2.1
                    let rZ' := c.2.2.2.2.1
                    let rTh' := c.2.2.2.2.2.1
                    let sZ := c.2.2.2.2.2.2.1
                    let sTh := c.2.2.2.2.2.2.2.1
                    let ρ := c.2.2.2.2.2.2.2.2.1
                    let τ := c.2.2.2.2.2.2.2.2.2.1
                    let τInv := c.2.2.2.2.2.2.2.2.2.2
                    IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
                    IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
                    IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
                    0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
                    0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
                    IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
                    0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
                    (∀ μ ∈ Ω',
                      Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
                      (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
                      Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
                      (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
                      Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
                      Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
                      (∀ pt ∈ h1SymbolCone V_t',
                        opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
                      (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                        opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
                      (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                        opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
                      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                        IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                        0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                        0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                        Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                        Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                          h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
                      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                        0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                        0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                        Set.MapsTo ((χInv e) μ) V1 V2 →
                        Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                          h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
                      (∀ (V1 V2 : Set H3ModQ),
                        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                        Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                        (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
                      (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                        IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                        Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                        ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                          opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
                    (∀ B, IsOpen B → B ⊆ Ω' →
                      ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                        0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                        0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                        ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                          (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                          ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                            h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                        ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                          (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                          ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                            h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
                    (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
                      h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
                    (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
                      h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
                    (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
                      let Y := O μ.1
                      let ia := ref (i e)
                      let kc := ref (k e)
                      let Ui := h3Tube V₀ ρ ρ
                      let Uk := h3Tube V_s' sZ sTh
                      IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
                      IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                      MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                      f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                      f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
                      f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
                      (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
                      h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                        (fun P => h4GermStdModAct (lift (k e) μ P))
                        (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
                    (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
                      (q : H3ModQ),
                      let Ui := h3Tube Vi zi ti
                      let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                      let Uk := h3Tube Vk zk tk
                      let Wi₀ := h1SymbolCone Vi₀
                      let Wi := h1SymbolCone Vi
                      let Wk := h1SymbolCone Vk
                      Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
                      zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
                      zk ≤ (zs e) → tk ≤ (ts e) →
                      MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                      MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                      0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
                      IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                      Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                      0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                      MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
                      (∀ F : OpModSec → OpModSec,
                        h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                        opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                        ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
                      (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                        (τij τjk : OpModSec → OpModSec)
                        (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                        let Y := O μ.1
                        let ia := ref (i e)
                        let jb := ref j
                        let kc := ref (k e)
                        let χij := move (i e) j μ
                        let σ := Y.modPatch ia
                        let π := Y.modPatch jb
                        let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                        let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                        let ψij := send (i e) j μ
                        let ψjk := send j (k e) μ
                        let Jij := value (i e) j μ
                        let Jjk := value j (k e) μ
                        let Uj := h3Tube Vj zj tj
                        let Wj := h1SymbolCone Vj
                        IsOpen Vj → 0 < zj → 0 < tj →
                        MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                        f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                        IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                        IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                        IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                        MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                        MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                        MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                        MapsTo pa Ui A →
                        f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                        f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                        f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                        f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                        (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                        h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                        h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                        Φij (![0, q 0, q 1], ![1, 0, 0]) =
                          (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                        opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                        opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                        AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                        (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                        g j μ (χij q) ≠ 0 →
                        g5IsNormalizedUnitary Ui C ∧
                        opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                        ∀ d v, opModIsAnalytic d Wk v →
                          opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
                  (∀ a b, ∀ p ∈ pair a b, ∃ e, i e = index a ∧ k e = index b ∧
                    p ∈ Ω e ×ˢ Vt e) ∧
                  (∀ e, Ω e ⊆ G) ∧
                  (∀ e,
                    IsOpen (Ω e) ∧
                    IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
                    IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
                    0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
                    AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
                      ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
                    AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
                      ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
                    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
                    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                    ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
                    MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
                    (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e).1 (k e).1 p) ∧
                    (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
                      (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
                    (∀ μ ∈ (Ω e),
                      Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
                      (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
                      (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                        (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
                      (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                        ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                      (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                        (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
                    (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
                    (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
                    (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                      Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
                      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
                      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
                    (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vt e) (zt e) (tt e),
                      Φ e μ q ∈ h3Tube (Vs e) (zs e) (ts e) →
                      ∃ y x, Germ μ q y (lift (i e)) ∧
                        Germ μ.1 y x (fun b => (O b).phiOp (ref (i e)) (ref (k e))) ∧
                        Germ μ x (Φ e μ q) (lower (k e))) ∧
                    (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vs e) (zs e) (ts e),
                      ΦInv e μ q ∈ h3Tube (Vt e) (zt e) (tt e) →
                      ∃ y x, Germ μ q y (lift (k e)) ∧
                        Germ μ.1 y x (fun b => back b (ref (i e)) (ref (k e))) ∧
                        Germ μ x (ΦInv e μ q) (lower (i e)))) ∧
                  (∀ e, h3Tube (Vt e) (zt e) (tt e) ⊆ h3Tube (N' (i e)).V (N' (i e)).z (N' (i e)).θ ∧
                    h3Tube (Vs e) (zs e) (ts e) ⊆ h3Tube (N' (k e)).V (N' (k e)).z (N' (k e)).θ ∧
                    ∀ μ ∈ Ω e, μ ∈ (N' (i e)).W ∧ μ ∈ (N' (k e)).W ∧
                    ∀ z ∈ h3Tube (Vt e) (zt e) (tt e), (N' (i e)).f μ z ∈ (O μ.1).OOp (ref (i e)) (ref (k e)) ∧
                    f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e)))
                      ((N' (i e)).f μ z) = (N' (k e)).f μ (Φ e μ z)) ∧
                  ∃ (J : Type) (_ : Fintype J) (l : J → I) (L : J → Set ((D × MPt) × H3ModQ))
                    (t : ℝ) (keep : ∀ e, Finset ↥(L e)) (atlas : ∀ e, ↥(L e) → Tile),
                    let left := i ∘ l
                    let right := k ∘ l
                    0 < t ∧
                    (∀ j, IsCompact (L j) ∧ L j ⊆ Ω (l j) ×ˢ Vt (l j)) ∧
                    (∀ e, ∀ a ∈ keep e, Good (l e) a.1 (atlas e a)) ∧
                    (∀ a b, ∀ p ∈ pair a b, ∃ e, left e = index a ∧ right e = index b ∧
                      p ∈ L e ∧ ∃ v ∈ keep e, closedBall p t ⊆
                        (atlas e v).1 ×ˢ (atlas e v).2.2.2.1) ∧
                    (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                      a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                      left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                      let z := atlas e a
                      let z₁ := atlas e₁ b
                      let z₂ := atlas e₂ c
                      let j := right e₁
                      let τik := z.2.2.2.2.2.2.2.2.2.1
                      let τij := z₁.2.2.2.2.2.2.2.2.2.1
                      let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                      ∀ μ ∈ z.1, μ ∈ z₁.1 → μ ∈ z₂.1 →
                      ∀ (Vi₀ Vi Vk₀ Vk Vj : Set H3ModQ)
                        (zi₀ ti₀ zi ti zk₀ tk₀ zk tk zj tj : ℝ) (q : H3ModQ)
                        (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt),
                        let Ui := h3Tube Vi zi ti
                        let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                        let Uk := h3Tube Vk zk tk
                        let Uj := h3Tube Vj zj tj
                        let Wi₀ := h1SymbolCone Vi₀
                        let Wk := h1SymbolCone Vk
                        let Y := O μ.1
                        let ia := ref (left e)
                        let jb := ref j
                        let kc := ref (right e)
                        let C := lift (left e) μ (Y.COp ia jb kc)
                        Vi ⊆ z.2.1 → Vk₀ ⊆ z.2.2.1 → Vk ⊆ Vs (l e) → q ∈ Vi₀ →
                        zi ≤ z.2.2.2.2.1 → ti ≤ z.2.2.2.2.2.1 →
                        zk₀ ≤ z.2.2.2.2.2.2.1 → tk₀ ≤ z.2.2.2.2.2.2.2.1 →
                        zk ≤ zs (l e) → tk ≤ ts (l e) →
                        MapsTo (move (left e) (right e) μ) Vi Vk →
                        MapsTo (χInv (l e) μ) Vk₀ Vi →
                        MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ →
                        MapsTo (Φ (l e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                        0 < zi₀ → 0 < ti₀ → zi₀ ≤ z.2.2.2.2.1 → ti₀ ≤ z.2.2.2.2.2.1 →
                        IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                        Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                        0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                        MapsTo (Φ (l e) μ) Ui Uk → MapsTo (ΦInv (l e) μ) Uk₀ Ui →
                        Vi ⊆ z₁.2.1 → zi ≤ z₁.2.2.2.2.1 → ti ≤ z₁.2.2.2.2.2.1 →
                        Vj ⊆ Vs (l e₁) → zj ≤ zs (l e₁) → tj ≤ ts (l e₁) →
                        Vj ⊆ z₂.2.1 → zj ≤ z₂.2.2.2.2.1 → tj ≤ z₂.2.2.2.2.2.1 →
                        Vk ⊆ Vs (l e₂) → zk ≤ zs (l e₂) → tk ≤ ts (l e₂) →
                        IsOpen Vj → 0 < zj → 0 < tj →
                        MapsTo (move (left e) j μ) Vi Vj → MapsTo (move j (right e) μ) Vj Vk →
                        MapsTo (Φ (l e₁) μ) Ui Uj → MapsTo (Φ (l e₂) μ) Uj Uk →
                        IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                        IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                        IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                        MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                        MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                        MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                        MapsTo pa Ui A →
                        f1IsLocalOpMap A Ui (lift (left e) μ) (fun f q => f (pa q)) →
                        f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                        f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                        f1IsLocalOpMap Uk X (lower (right e) μ) (fun f q => f (rc q)) →
                        (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                        g5IsNormalizedUnitary Ui C ∧
                        opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                          value (left e) (right e) μ q ∧
                        ∀ d v, opModIsAnalytic d Wk v →
                          opModEqOn Wi₀ (τij μ (τjk μ v)) (h4GermStdModAct C (τik μ v))) ∧
                    (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                      a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                      left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                      let z := atlas e a
                      let z₁ := atlas e₁ b
                      let z₂ := atlas e₂ c
                      let j := right e₁
                      let τik := z.2.2.2.2.2.2.2.2.2.1
                      let τij := z₁.2.2.2.2.2.2.2.2.2.1
                      let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                      ∀ μ₀ ∈ z.1, μ₀ ∈ z₁.1 → μ₀ ∈ z₂.1 →
                      ∀ q₀ ∈ z.2.2.2.1, q₀ ∈ z₁.2.2.2.1 →
                      let qj := move (left e) j μ₀ q₀
                      let qk := move (left e) (right e) μ₀ q₀
                      qj ∈ z₂.2.2.2.1 →
                      move j (right e) μ₀ qj = qk ∧
                      let Di := h3Tube (Vt (l e)) (zt (l e)) (tt (l e)) ∩ h3Tube (Vt (l e₁)) (zt (l e₁)) (tt (l e₁))
                      let Dj := h3Tube (Vt (l e₂)) (zt (l e₂)) (tt (l e₂))
                      let Dk := h3Tube (Vs (l e)) (zs (l e)) (ts (l e))
                      ∃ (N : Set (D × MPt)) (ri₀ ri rj rk₀ rk : ℝ),
                        let Vi₀ := ball q₀ ri₀
                        let Vi := ball q₀ ri
                        let Vj := ball qj rj
                        let Vk₀ := ball qk rk₀
                        let Vk := ball qk rk
                        let Ui₀ := h3Tube Vi₀ ri₀ ri₀
                        let Ui := h3Tube Vi ri ri
                        let Uj := h3Tube Vj rj rj
                        let Uk₀ := h3Tube Vk₀ rk₀ rk₀
                        let Uk := h3Tube Vk rk rk
                        IsOpen N ∧ μ₀ ∈ N ∧ N ⊆ z.1 ∩ z₁.1 ∩ z₂.1 ∧
                        0 < ri₀ ∧ ri₀ ≤ ri ∧ 0 < ri ∧ 0 < rj ∧ 0 < rk₀ ∧ rk₀ ≤ rk ∧ 0 < rk ∧
                        Vi ⊆ z.2.1 ∧ Vi ⊆ z₁.2.1 ∧ Vj ⊆ z₂.2.1 ∧ Vj ⊆ Vs (l e₁) ∧
                        Vk ⊆ z.2.2.1 ∧ Vk ⊆ Vs (l e) ∧ Vk ⊆ Vs (l e₂) ∧
                        ri ≤ z.2.2.2.2.1 ∧ ri ≤ z.2.2.2.2.2.1 ∧
                        ri ≤ z₁.2.2.2.2.1 ∧ ri ≤ z₁.2.2.2.2.2.1 ∧
                        rj ≤ z₂.2.2.2.2.1 ∧ rj ≤ z₂.2.2.2.2.2.1 ∧
                        rj ≤ zs (l e₁) ∧ rj ≤ ts (l e₁) ∧
                        rk ≤ z.2.2.2.2.2.2.1 ∧ rk ≤ z.2.2.2.2.2.2.2.1 ∧
                        rk ≤ zs (l e) ∧ rk ≤ ts (l e) ∧ rk ≤ zs (l e₂) ∧ rk ≤ ts (l e₂) ∧
                        Ui ⊆ Di ∧ Uj ⊆ Dj ∧ Uk ⊆ Dk ∧
                        ∀ μ ∈ N,
                        let Y := O μ.1
                        let ia := ref (left e)
                        let jb := ref j
                        let kc := ref (right e)
                        let C := lift (left e) μ (Y.COp ia jb kc)
                        MapsTo (move (left e) j μ) Vi Vj ∧ MapsTo (move j (right e) μ) Vj Vk ∧
                        MapsTo (move (left e) (right e) μ) Vi Vk ∧
                        MapsTo (χInv (l e) μ) Vk₀ Vi ∧ MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ ∧
                        MapsTo (Φ (l e₁) μ) Ui Uj ∧ MapsTo (Φ (l e₂) μ) Uj Uk ∧
                        MapsTo (Φ (l e) μ) Ui Uk ∧ MapsTo (ΦInv (l e) μ) Uk₀ Ui ∧
                        MapsTo (Φ (l e) μ) Ui₀ Uk₀ ∧
                          g5IsNormalizedUnitary Ui C ∧
                          (∀ q ∈ Vi₀, opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                            value (left e) (right e) μ q) ∧
                          ∀ d v, opModIsAnalytic d (h1SymbolCone Vk) v →
                            opModEqOn (h1SymbolCone Vi₀) (τij μ (τjk μ v))
                              (h4GermStdModAct C (τik μ v))) ∧
                  (∀ d₀ ∈ B,
                    let p : D × MPt := (d₀,0)
                    let Y := O p.1
                    let x := p.2
                    let lab := fun t => ref (index t)
                    let N := fun t => N' (index t)
                    let ang := fun t => Y.modPatch (lab t)
                    let val := fun t s => value (index t) (index s) p
                    let meet := fun i j (u v : H3ModQ) =>
                      (p,u) ∈ core i ∧ (p,v) ∈ core j ∧
                      P1P1Same (ang i).1 (ang i).2 (u 0,u 1) (ang j).1 (ang j).2 (v 0,v 1)
                    let hit := fun i j (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                      ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                        p ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                        Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 p
                    (∀ i j u Q, hit i j u Q → H3FibreEdgeV5 O p (lab i) (lab j) (N i) (N j) u Q (val i j)) ∧
                    (∀ i j k u v w, meet i j u v → meet j k v w → meet i k u w →
                      ∀ Q₁ Q₂ Q₃, hit i j u Q₁ → hit j k v Q₂ → hit i k u Q₃ →
                      opModPrincipal 0 (Q₁ (Q₂ opModGen0)) (u 0,u 1) 1 = val i k u) ∧
                      ∃ (α : Type) (_ : Fintype α) (slot : α → Fin M) (A : α → H3FibreWindowV5)
                        (Z : α → Set F1QuadricPt),
                        let U := fun i => f1SkyConeSet ∩ Z i
                        let label := lab ∘ slot
                        let q := fun i z => (h1FrameConePointV1 (ang (slot i),false) z).1
                        (∀ i, H3FibreWindowFitsV5 O p (label i) (N (slot i)) (A i) ∧
                          IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                          ContinuousOn (q i) (U i) ∧ ∀ z ∈ U i, z ∈ f1SkyConeChartDom (ang (slot i)) ∧
                            q i z ∈ (A i).V ∧ (p,q i z) ∈ core (slot i)) ∧
                        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                        (∀ i j, ∀ z ∈ U i ∩ U j, h3FibreMoveV5 Y (label i) (label j) (q i z) = q j z) ∧
                        ∃ (T : Fin M → Fin M → H3ModQ → OpModSec → OpModSec),
                          (∀ i j u v, meet i j u v → hit i j u (T i j u)) ∧
                          let c := fun i j z =>
                            h3FibreRatioV5 Y x (label i) (label j) (A i) (A j) (val (slot i) (slot j)) (q i z)
                          let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
                          (∀ i j, ∀ z ∈ U i ∩ U j,
                            H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z)
                              (T (slot i) (slot j) (q i z)) (val (slot i) (slot j))) ∧
                          (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z * c j k z = c i k z) ∧
                          ∀ (o : α) (r : ℂ), r ≠ 0 → ∃ b : α → ℂ, b o = r ∧
                            (∀ i, b i ≠ 0) ∧ solves b ∧ (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
                            ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                              H3FibreEdgeV5 O p (label i) (label j) (N (slot i)) (N (slot j))
                                (q i z) Q' (val (slot i) (slot j)) →
                              let u := q i z
                              let w := h3FibreMoveV5 Y (label i) (label j) u
                              ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                                ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A i).V ∧
                                  IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A j).V ∧
                                  let Wi := h1SymbolCone X
                                  let Wj := h1SymbolCone W
                                  OpModOvPair Y x (label i) (label j) Wj Wi ∧
                                  OpModOvPair Y x (label j) (label i) Wi Wj ∧
                                  (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                                  ∀ d v, opModIsAnalytic d Wj v →
                                    opModEqOn Wi
                                      (opModSmul (b i) ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))))
                                      (Q' (opModSmul (b j) v))) ∧
    
                  (let p := fun s : D => (s,(0 : MPt))
                   let mark := fun i => ref (index i)
                   let N₀ := fun i => N' (index i)
                   let val := fun s i j => value (index i) (index j) (p s)
                   let hit := fun (s : D) (i j : Fin M) (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                     ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                       p s ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                       Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 (p s)
                   let G := p ⁻¹' G
                   ∀ {K : Type} (slot : K → Fin M) (W : K → Set D) (V : K → Set H3ModQ)
                     (F : D → K → H3FibreWindowV5),
                   (∀ k, IsOpen (W k) ∧ IsOpen (V k) ∧
                     ∀ s ∈ W k, H3FibreWindowFitsV5 O (p s) (mark (slot k)) (N₀ (slot k)) (F s k) ∧
                       V k ⊆ (F s k).V) →
                   (∀ s ∈ B, ∀ i u, closedBall (p s,u) η ⊆ core i → ∃ k, slot k = i ∧ s ∈ W k ∧ u ∈ V k) →
                   (∀ k l, ∀ s ∈ W k ∩ W l, ∀ u ∈ V k,
                     h3FibreMoveV5 (O s) (mark (slot k)) (mark (slot l)) u ∈ V l →
                     AnalyticAt ℂ (fun y => opModPrincipal 0 ((F y k).read
                       ((O y).tauMod 0 (mark (slot k)) (mark (slot l)) ((F y l).back opModGen0))) (u 0,u 1) 1) s) →
                   ∃ (L : Finset ↥B) (P : ↥B → Set D), (B ⊆ ⋃ b ∈ L, P b) ∧
                   ∀ b ∈ L, let S := P b
                     IsOpen S ∧ b.val ∈ S ∧ S ⊆ G ∧
                     ∃ (α : Type) (_ : Fintype α) (idx : α → K) (Z : α → Set F1QuadricPt),
                       let l := slot ∘ idx
                       let lab := mark ∘ l
                       let N := N₀ ∘ l
                       let A := fun s i => F s (idx i)
                       let J := fun s i j => val s (l i) (l j)
                       let q := fun i z => (h1FrameConePointV1 (angle (l i),false) z).1
                       let U := fun i => f1SkyConeSet ∩ Z i
                       let c := fun s i j z => h3FibreRatioV5 (O s) 0 (lab i) (lab j) (A s i) (A s j)
                         (J s i j) (q i z)
                       let solves := fun s (r : α → ℂ) =>
                         ∀ i j, ∀ z ∈ U i ∩ U j, r i * c s i j z = r j
                       (∀ i, S ⊆ W (idx i) ∧ IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                         ContinuousOn (q i) (U i) ∧
                         ∀ z ∈ U i, q i z ∈ V (idx i) ∧ ∀ s ∈ S, (p s,q i z) ∈ core (l i)) ∧
                       (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                       (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S ∧
                         ∀ s ∈ S, ∃ R, hit s (l i) (l j) (q i z) R) ∧
                       ∀ o : α,
                       (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
                       (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
                       ∀ f g : D → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
                         (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
                         ∃ b : D → α → ℂ,
                           (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
                           ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
                             (∀ t, solves s t → t o * f s = g s → t = b s) ∧
                             (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
                             ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                               H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                               let u := q i z
                               let w := h3FibreMoveV5 (O s) (lab i) (lab j) u
                               ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                                 ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                                   IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                                   let Wi := h1SymbolCone X
                                   let Wj := h1SymbolCone W
                                   OpModOvPair (O s) 0 (lab i) (lab j) Wj Wi ∧
                                   OpModOvPair (O s) 0 (lab j) (lab i) Wi Wj ∧
                                   (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                                   ∀ d v, opModIsAnalytic d Wj v →
                                     opModEqOn Wi
                                       (opModSmul (b s i) ((A s i).read ((O s).tauMod 0 (lab i) (lab j) ((A s j).back v))))
                                       (Q' (opModSmul (b s j) v))) ∧
                  (∀ e f : J, ∀ a ∈ keep e, ∀ b ∈ keep f,
                      left e = left f → right e = right f →
                      let z := atlas e a
                      let w := atlas f b
                      ∀ μ₀ ∈ z.1 ∩ w.1, ∀ q₀ ∈ z.2.2.2.1 ∩ w.2.2.2.1,
                      let u := move (left e) (right e) μ₀ q₀
                      ∀ X Y : Set H3ModQ, IsOpen X → q₀ ∈ X → IsOpen Y → u ∈ Y →
                      ∃ (B : Set (D × MPt)) (X' Y' : Set H3ModQ),
                        IsOpen B ∧ μ₀ ∈ B ∧ B ⊆ z.1 ∩ w.1 ∧
                        IsOpen X' ∧ q₀ ∈ X' ∧ X' ⊆ X ∧ X' ⊆ z.2.2.2.1 ∩ w.2.2.2.1 ∧
                        IsOpen Y' ∧ u ∈ Y' ∧ Y' ⊆ Y ∧ Y' ⊆ z.2.2.1 ∩ w.2.2.1 ∧
                        ∀ μ ∈ B, MapsTo (move (left e) (right e) μ) X' Y' ∧
                          ∀ d v, opModIsAnalytic d (h1SymbolCone Y') v →
                            opModEqOn (h1SymbolCone X')
                              (z.2.2.2.2.2.2.2.2.2.1 μ v) (w.2.2.2.2.2.2.2.2.2.1 μ v)) ∧
                  shaft ⊆ G ∧
                  (let p := fun s : D × MPt => s
                   let mark := fun i => ref (index i)
                   let N₀ := fun i => N' (index i)
                   let val := fun s i j => value (index i) (index j) (p s)
                   let hit := fun (s : D × MPt) (i j : Fin M) (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                     ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                       p s ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                       Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 (p s)
                   ∀ (act : D → MPt → ι → F1ZSym → OpModSec → OpModSec)
                     (maps : D → MPt → ι → ι → OpModSec → OpModSec),
                   let O := fun s => { O s with modAct := act s, tauMod := maps s }
                   ∀ B : Set (D × MPt), IsCompact B → B ⊆ shaft →
                   ∀ G' : Set (D × MPt), IsOpen G' → B ⊆ G' → G' ⊆ G →
                   (∀ s ∈ G', OpIsLocallyStandardModuleAtV2 (O s.1) s.2) →
                   let G := G'
                   ∀ {K : Type} (slot : K → Fin M) (W : K → Set (D × MPt)) (V : K → Set H3ModQ)
                     (F : D × MPt → K → H3FibreWindowV5),
                   (∀ k, IsOpen (W k) ∧ IsOpen (V k) ∧
                     ∀ s ∈ W k, H3FibreWindowFitsV5 O (p s) (mark (slot k)) (N₀ (slot k)) (F s k) ∧
                       V k ⊆ (F s k).V) →
                   (∀ s ∈ B, ∀ i u, closedBall (p s,u) η ⊆ core i → ∃ k, slot k = i ∧ s ∈ W k ∧ u ∈ V k) →
                   (∀ k l, ∀ s ∈ W k ∩ W l, ∀ u ∈ V k,
                     h3FibreMoveV5 (O (p s).1) (mark (slot k)) (mark (slot l)) u ∈ V l →
                     AnalyticAt ℂ (fun y => opModPrincipal 0 ((F y k).read
                       ((O (p y).1).tauMod (p y).2 (mark (slot k)) (mark (slot l)) ((F y l).back opModGen0))) (u 0,u 1) 1) s) →
                   ∃ (L : Finset ↥B) (P : ↥B → Set (D × MPt)), (B ⊆ ⋃ b ∈ L, P b) ∧
                   ∀ b ∈ L, let S := P b
                     IsOpen S ∧ b.val ∈ S ∧ S ⊆ G ∧
                     ∃ (α : Type) (_ : Fintype α) (idx : α → K) (Z : α → Set F1QuadricPt),
                       let l := slot ∘ idx
                       let lab := mark ∘ l
                       let N := N₀ ∘ l
                       let A := fun s i => F s (idx i)
                       let J := fun s i j => val s (l i) (l j)
                       let q := fun i z => (h1FrameConePointV1 (angle (l i),false) z).1
                       let U := fun i => f1SkyConeSet ∩ Z i
                       let c := fun s i j z => h3FibreRatioV5 (O (p s).1) (p s).2 (lab i) (lab j) (A s i) (A s j)
                         (J s i j) (q i z)
                       let solves := fun s (r : α → ℂ) =>
                         ∀ i j, ∀ z ∈ U i ∩ U j, r i * c s i j z = r j
                       (∀ i, S ⊆ W (idx i) ∧ IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
                         ContinuousOn (q i) (U i) ∧
                         ∀ z ∈ U i, q i z ∈ V (idx i) ∧ ∀ s ∈ S, (p s,q i z) ∈ core (l i)) ∧
                       (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
                       (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S ∧
                         ∀ s ∈ S, ∃ R, hit s (l i) (l j) (q i z) R) ∧
                       ∀ o : α,
                       (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
                       (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
                       ∀ f g : D × MPt → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
                         (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
                         ∃ b : D × MPt → α → ℂ,
                           (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
                           ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
                             (∀ t, solves s t → t o * f s = g s → t = b s) ∧
                             (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
                             ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                               H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                               let u := q i z
                               let w := h3FibreMoveV5 (O (p s).1) (lab i) (lab j) u
                               ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                                 ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                                   IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                                   let Wi := h1SymbolCone X
                                   let Wj := h1SymbolCone W
                                   OpModOvPair (O (p s).1) (p s).2 (lab i) (lab j) Wj Wi ∧
                                   OpModOvPair (O (p s).1) (p s).2 (lab j) (lab i) Wi Wj ∧
                                   (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                                   ∀ d v, opModIsAnalytic d Wj v →
                                     opModEqOn Wi
                                       (opModSmul (b s i) ((A s i).read ((O (p s).1).tauMod (p s).2 (lab i) (lab j) ((A s j).back v))))
                                       (Q' (opModSmul (b s j) v))) ∧              (∀ {α : Type}
                      (S : Set (D × MPt)) (Z : α → Set F1QuadricPt) (o : α)
                      (I₀ : α → F1ConeCoverIdx) (V : α → Set H3ModQ) (anchor : α → F1QuadricPt)
                      (A B : (D × MPt) → α → α → F1QuadricPt → Set H3ModQ)
                      (τ υ : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec)
                      (R Q J₀ : (D × MPt) → α → α → F1QuadricPt → ℂ) (u v : (D × MPt) → α → F1QuadricPt → ℂ)
                      (σ : (D × MPt) → F1QuadricPt) (x y : (D × MPt) → α → ℂ),
                      let U := fun i => f1SkyConeSet ∩ Z i
                      let W := h1SymbolCone
                      let p := fun i => h1RootOpMarkV1 (I₀ i)
                      let read := fun i z w => opModPrincipal 0 w (p i z).1 (p i z).2
                      let lead := fun (F : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec) s i j z =>
                        read i z (F s i j z opModGen0)
                      let e := lead τ
                      let f := lead υ
                      let semi := fun X Y r t φ F =>
                        h4IsOpModSemiOn (h3Tube X r t) (W X) (W Y) h4GermStdModAct h4GermStdModAct φ F
                      let localHom := fun (F₁ : α → OpModSec → OpModSec) =>
                        ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                          ∃ r t, 0 < r ∧ 0 < t ∧ semi X X r t id (F₁ i)
                      let glue := fun (T H : (D × MPt) → α → α → F1QuadricPt → OpModSec → OpModSec)
                          s (F₁ : α → OpModSec → OpModSec) =>
                        ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (A s i j z)) w →
                          opModEqOn (W (B s i j z)) (F₁ i (T s i j z w)) (H s i j z (F₁ j w))
                      let carries := fun s (F₁ : α → OpModSec → OpModSec) =>
                        ∀ i, σ s ∈ U i → read i (σ s) (F₁ i (opModSmul (x s i) opModGen0)) = y s i
                      let framed := fun (L : (D × MPt) → α → α → F1QuadricPt → ℂ) (w : (D × MPt) → α → ℂ) =>
                        (∀ s ∈ S, ∀ i, σ s ∈ U i → w s i ≠ 0 ∧ AnalyticAt ℂ (fun a => w a i) s) ∧
                        ∀ s ∈ S, ∀ i j, σ s ∈ U i ∩ U j → w s i = L s i j (σ s) * w s j
                      let roots := fun (L H : (D × MPt) → α → α → F1QuadricPt → ℂ)
                          (g : (D × MPt) → α → F1QuadricPt → ℂ) =>
                        (∀ s ∈ S, ∀ i, ∀ z ∈ U i, g s i z ≠ 0 ∧ AnalyticAt ℂ (fun a => g a i z) s) ∧
                        (∀ s ∈ S, ∀ i j, ContinuousOn (L s i j) (U i ∩ U j) ∧
                          (∀ z ∈ U i ∩ U j, L s i j z ≠ 0 ∧
                            L s i j z * g s j z = H s i j z * g s i z ∧
                            H s i j z ^ 2 * g s i z ^ 2 = J₀ s i j z * g s j z ^ 2) ∧
                          ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, H s i j z * H s j k z = H s i k z) ∧
                        ∀ i j, ∀ z ∈ U i ∩ U j, ContinuousOn (fun s => L s i j z) S
                      let eqMap := fun (F₁ F : α → OpModSec → OpModSec) =>
                        ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                          ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (F₁ i w) (F i w)
                      IsOpen S →
                      (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsPreconnected (U i) ∧
                        IsOpen (V i) ∧ IsPreconnected (V i) ∧
                        ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (I₀ i) ∧ p i z ∈ W (V i)) →
                      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                      AnalyticOnNhd ℂ σ S → MapsTo σ S f1SkyConeSet →
                      framed e x → framed f y → roots e R u → roots f Q v →
                      (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                        let X := A s i j z
                        let Y := B s i j z
                        let T := τ s i j z
                        IsOpen X ∧ IsPreconnected X ∧ X ⊆ V j ∧ p j z ∈ W X ∧
                        IsOpen Y ∧ IsPreconnected Y ∧ Y ⊆ V i ∧ p i z ∈ W Y ∧
                        ∃ (label : J) (a : ↥(L label)),
                          let tile := atlas label a
                          let w := l label
                          let op := send (left label) (right label) s
                          a ∈ keep label ∧ s ∈ tile.1 ∧ X = Vs w ∧ Y ⊆ tile.2.2.2.1 ∧
                          T = tile.2.2.2.2.2.2.2.2.2.1 s ∧
                          semi X Y (zs w) (ts w) op (υ s i j z) ∧
                          semi X tile.2.1 (zs w) (ts w) op (υ s i j z)) →
                      ∃ (b : (D × MPt) → α → ℂ) (k : (D × MPt) → ℂ),
                        let raw := fun s i z => b s i * u s i z / v s i z
                        let scale := fun s i => k s * b s i
                        let G := fun s i => opModSmul (b s i)
                        let N := fun s i => opModSmul (scale s i)
                        let M := fun s i => opModSmul (scale s i)⁻¹
                        (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧
                          AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                          ∀ z ∈ U i, AnalyticOnNhd ℂ (fun s => raw s i z) S) ∧
                        AnalyticOnNhd ℂ k S ∧
                        (∀ s ∈ S, b s o = 1 ∧ k s ≠ 0 ∧
                          (∀ i, b s i ^ 2 = 1 ∧ scale s i ≠ 0 ∧
                            (∀ z ∈ U i, raw s i z ^ 2 * v s i z ^ 2 = u s i z ^ 2) ∧
                            (∀ z ∈ U i, ∀ j, z ∈ U j →
                              raw s i z * R s i j z = Q s i j z * raw s j z) ∧
                            (σ s ∈ U i → scale s i * x s i = y s i ∧
                              (scale s i ^ 2 = 1 ↔ y s i ^ 2 = x s i ^ 2))) ∧
                          localHom (G s) ∧ glue τ υ s (G s) ∧
                          localHom (N s) ∧ localHom (M s) ∧ glue τ υ s (N s) ∧ glue υ τ s (M s) ∧
                          carries s (N s) ∧ (∀ i w, M s i (N s i w) = w ∧ N s i (M s i w) = w) ∧
                          (∀ F₁, localHom F₁ → glue τ υ s F₁ →
                            ∃! l : ℂ, eqMap F₁ (fun i w => opModSmul l (N s i w))) ∧
                          (∀ F₁, localHom F₁ → glue τ υ s F₁ → carries s F₁ → eqMap F₁ (N s))) ∧
                        (∀ F₁ : (D × MPt) → α → OpModSec → OpModSec,
                          (∀ s ∈ S, localHom (F₁ s) ∧ glue τ υ s (F₁ s)) →
                          AnalyticOnNhd ℂ (fun s => read o (anchor o) (F₁ s o opModGen0)) S →
                          ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧
                            ∀ s ∈ S, eqMap (F₁ s) (fun i w => opModSmul (l s) (N s i w))) ∧
                        ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
                          ∀ d w, h4JointModuleFamilyV1 S X d w →
                          h4JointModuleFamilyV1 S X d (fun s => N s i (w s)) ∧
                          h4JointModuleFamilyV1 S X d (fun s => M s i (w s)) ∧
                          ∀ F₁ F : (D × MPt) → α → OpModSec → OpModSec,
                            (∀ s ∈ S, localHom (F₁ s) ∧ glue τ υ s (F₁ s) ∧ carries s (F₁ s) ∧
                              localHom (F s) ∧ ∀ d' w', opModIsAnalytic d' (W X) w' →
                                opModEqOn (W X) (F s i (F₁ s i w')) w') →
                            h4JointModuleFamilyV1 S X d (fun s => F₁ s i (w s)) ∧
                            h4JointModuleFamilyV1 S X d (fun s => F s i (w s)) ∧
                            ∀ r n, ∀ z ∈ S ×ˢ h3ConeDom X,
                              h5JetEq n z (fun p : (D × MPt) × H3ModPt => opModToH3Form d (F₁ p.1 i (w p.1)) r p.2.1 p.2.2)
                                (fun p => opModToH3Form d (N p.1 i (w p.1)) r p.2.1 p.2.2) ∧
                              h5JetEq n z (fun p : (D × MPt) × H3ModPt => opModToH3Form d (F p.1 i (w p.1)) r p.2.1 p.2.2)
                                (fun p => opModToH3Form d (M p.1 i (w p.1)) r p.2.1 p.2.2)) ∧
                  ∀ {β : Type} [Fintype β]
                    (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
                    (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
                    (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
                    (u v : (D × MPt) → β → F1QuadricPt → ℂ)
                    (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
                    (F G : (D × MPt) → β → OpModSec → OpModSec)
                    (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
                    (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
                    (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
                    (edge : β → β → J) (patch : β → β → Tile),
                    let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
                    let U := fun i => f1SkyConeSet ∩ Z i
                    let W := h1SymbolCone
                    let p := fun i => h1RootOpMarkV1 (lab i)
                    let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
                    let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
                    let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
                    let semi := fun A B z l f H =>
                      h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
                    let inv := fun A B (H K : OpModSec → OpModSec) =>
                      (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
                      (∀ d w, opModIsAnalytic d (W B) w →
                        opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
                      (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
                        opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
                      (∀ d c w, opModIsAnalytic d (W B) w →
                        opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
                    let glue := fun s (testMod : β → OpModSec → OpModSec) =>
                      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
                        opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
                    let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
                      (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
                      ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
                        read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
                    let carries := fun s (testMod : β → OpModSec → OpModSec) =>
                      let i := m s
                      read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
                    let J := fun s a b z =>
                      let pt := p a z
                      value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
                    (∀ a b, ∀ z ∈ U a ∩ U b,
                      (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
                      S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
                    g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
                    (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
                      0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
                    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                    AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
                    (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
                    g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
                    g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
                    (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
                      AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
                      h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
                      (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                        h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
                        h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
                    (∀ s ∈ S, ∀ i,
                      semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
                      (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
                        f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
                      (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
                        read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
                    (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                      let A := X s i j z
                      let B := Y s i j z
                      let L := F s i ∘ τ s i j
                      let R := T s i j ∘ F s j
                      IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
                      IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
                      ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
                        0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
                        semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
                        f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
                        (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
                        (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
                        (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
                          opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
                        (∀ d l w, opModIsAnalytic d (W A) w →
                          opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
                        J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
                        read i z (L opModGen0) =
                          read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
                        ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
                          g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
                    (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
                    ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
                      let scale := fun s i => k s * b s (lab i) / a s i
                      let N := fun s i w => opModSmul (scale s i) (F s i w)
                      let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
                      g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
                      AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
                      g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
                      (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                        (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                          h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
                          h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
                      (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
                        semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
                        inv (V i) (V i) (N s i) (M s i) ∧
                        ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
                        localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
                      (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                        localHom s testMod → glue s testMod →
                        ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
                          opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
                      (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                        localHom s testMod → glue s testMod → carries s testMod →
                        ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
                      (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
                        (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
                        (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
                        ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
                          opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
                      ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S;
        -- Local readout for any supplied H.2 parent, including a moving physical comparison.
        (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
            {ι κ : Type} (O_s : E → IndependentOperatorTuple ι)
            (h : E → CalibratedAffineHom ι κ) (i : ι) (j : κ)
            (Ω : Set E) (Vs Vt : Set H3ModQ) (rZ rTh RZ RTh : ℝ)
            (Ubig Urev : Set F1PhasePt)
            (phase_sInv phase_t phase_tInv phase_s physicalInv : E → F1PhasePt → F1PhasePt)
            (LsInv Lt LtInv Ls K KInv Kold KoldInv : E → F1ZSym → F1ZSym)
            (A AInv B BInv : E → OpModSec → OpModSec)
            (root : E → (ℂ × ℂ) × ℂ) (J : E → ℂ),
            let Us := h3Tube Vs rZ rTh
            let Ut := h3Tube Vt RZ RTh
            let Ws := h1SymbolCone Vs
            let Wt := h1SymbolCone Vt
            let Φ := fun μ p => phase_sInv μ (opCompPhaseMap (O_s μ) (h μ) i j (phase_t μ p))
            let ΦInv := fun μ p => phase_tInv μ (physicalInv μ (phase_s μ p))
            let k := fun μ P => Lt μ (K μ (LsInv μ P))
            let kInv := fun μ P => Ls μ (KInv μ (LtInv μ P))
            let φ := fun μ P => Lt μ (Kold μ (LsInv μ P))
            let φInv := fun μ P => Ls μ (KoldInv μ (LtInv μ P))
            IsOpen Ω → IsOpen Vs → IsPreconnected Vs → Vs.Nonempty → IsOpen Vt →
            0 < rZ → 0 < rTh → 0 < RZ → 0 < RTh →
            Urev ⊆ Us → Urev ⊆ f1ConicSector → Ut ⊆ Ubig →
            h4H2FamilyLiftOnV1 Ω Urev Ut Φ k →
            h4H2FamilyLiftOnV1 Ω Ubig Urev ΦInv kInv →
            (∀ μ ∈ Ω, f1IsSheafLocalOpMap Ubig Urev (kInv μ) (ΦInv μ)) →
            (∀ μ ∈ Ω, f1IsSheafLocalOpMap Us Ubig (φ μ) (Φ μ)) →
            (∀ μ ∈ Ω, ContinuousOn (Φ μ) Ubig ∧
              (∀ p ∈ Ubig, ∀ c : ℂ, c ≠ 0 →
                Φ μ (p.1, c • p.2) = ((Φ μ p).1, c • (Φ μ p).2)) ∧
              Set.MapsTo (Φ μ) Ubig Us ∧ Set.MapsTo (Φ μ) Ut Urev ∧
              Set.MapsTo (ΦInv μ) Urev Ubig ∧ (∀ p ∈ Urev, Φ μ (ΦInv μ p) = p)) →
            (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ubig Q → f1ZEqOn Ut (k μ (kInv μ Q)) Q) →
            (∀ l : Fin 3, h2FamilyIsAnalytic 0 Ω Ubig (fun μ => φ μ (f1ZCoordY l))) →
            (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ut Q → f1ZIsAnalytic m Us (φInv μ Q) ∧
              f1ZEqOn Ut (φ μ (φInv μ Q)) Q) →
            (∀ μ ∈ Ω, h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (k μ) (A μ) ∧
              h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (φ μ) (B μ) ∧
              (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (AInv μ w) ∧
                opModEqOn Wt (A μ (AInv μ w)) w) ∧
              (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (BInv μ (B μ v)) v) ∧
              (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (BInv μ w) ∧
                opModEqOn Wt (B μ (BInv μ w)) w) ∧
              (∀ d w w', opModIsAnalytic d Wt w → opModIsAnalytic d Wt w' →
                opModEqOn Wt w w' → opModEqOn Ws (BInv μ w) (BInv μ w')) ∧
              (∀ d (c : ℂ) w, opModIsAnalytic d Wt w →
                opModEqOn Ws (BInv μ (opModSmul c w)) (opModSmul c (BInv μ w))) ∧
              root μ ∈ Wt ∧ J μ ≠ 0 ∧
              opModPrincipal 0 (A μ opModGen0) (root μ).1 (root μ).2 = J μ ∧
              opModPrincipal 0 (B μ opModGen0) (root μ).1 (root μ).2 = J μ) →
            h4JointModuleFamilyV1 Ω Vt 0 (fun μ => A μ opModGen0) →
            (∀ (d : ℤ) (w : E → OpModSec), h4JointModuleFamilyV1 Ω Vt d w →
              h4JointModuleFamilyV1 Ω Vs d (fun μ => AInv μ (w μ))) →
            ∃ P : E → F1ZSym,
              h2FamilyIsAnalytic 0 Ω Ut P ∧
              h2FamilyIsAnalytic 0 Ω Ut (fun μ => f1ZAdjoint 0 (P μ)) ∧
              (∀ μ ∈ Ω, f1FirstUnitClass Ut (P μ) ∧
                f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
                f1ZEqOn Ut (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne) ∧
              (∀ (d : ℤ) (v : E → OpModSec), h4JointModuleFamilyV1 Ω Vs d v →
                let u := fun μ => B μ (v μ)
                let w := fun μ => h4GermStdModAct (P μ) (A μ (v μ))
                h4JointModuleFamilyV1 Ω Vt d u ∧ h4JointModuleFamilyV1 Ω Vt d w ∧
                (∀ μ ∈ Ω, opModEqOn Wt (u μ) (w μ)) ∧
                (∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vt, h5JetEq n y
                  (fun x : E × H3ModPt => opModToH3Form d (u x.1) r x.2.1 x.2.2)
                  (fun x => opModToH3Form d (w x.1) r x.2.1 x.2.2)) ∧
                ∀ D : E → OpModSec → OpModSec,
                  (∀ μ ∈ Ω, h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (φ μ) (D μ) ∧
                    opModPrincipal 0 (D μ opModGen0) (root μ).1 (root μ).2 = J μ) →
                  h4JointModuleFamilyV1 Ω Vt d (fun μ => D μ (v μ)) ∧
                  (∀ μ ∈ Ω, ∀ d' z, opModIsAnalytic d' Ws z → opModEqOn Wt (D μ z) (B μ z)) ∧
                  ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vt, h5JetEq n y
                    (fun x : E × H3ModPt => opModToH3Form d (D x.1 (v x.1)) r x.2.1 x.2.2)
                    (fun x => opModToH3Form d (u x.1) r x.2.1 x.2.2)) ∧
              ∀ (d : ℤ) (w : E → OpModSec), h4JointModuleFamilyV1 Ω Vt d w →
                let u := fun μ => BInv μ (w μ)
                let z := fun μ => AInv μ (h4GermStdModAct (f1ZAdjoint 0 (P μ)) (w μ))
                h4JointModuleFamilyV1 Ω Vs d u ∧ h4JointModuleFamilyV1 Ω Vs d z ∧
                (∀ μ ∈ Ω, opModEqOn Ws (u μ) (z μ)) ∧
                ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom Vs, h5JetEq n y
                  (fun x : E × H3ModPt => opModToH3Form d (u x.1) r x.2.1 x.2.2)
                  (fun x => opModToH3Form d (z x.1) r x.2.1 x.2.2)) ∧
        (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
          (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
          H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
          K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
          (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
          ∀ marks : Set B, (∀ b ∈ Ω, b ∈ marks → H3OriginAlgebraV4 (L b) (O b)) →
          Extension Ω K V L O marks) ∧
        (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (s : RelativeContactSeed B ι) (A : H3InitialSimpleV4 s.central), A.Valid →
          ∃ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
            HasH3RelativeGeometryV4 s Q ∧
            (∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
               (ρ : R → B) (F : R → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
               AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
               (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) →
               (∀ᶠ r in 𝓝 0, IsSkyChartCompatible (s.O (ρ r)) (s.phi (ρ r)) (F r)) →
               (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
                 (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
                 AnalyticAt ℂ (fun p : R × (ℂ × ℂ) =>
                   atlasCoord (s.phi (ρ p.1)) (F p.1 a b p.2) i) (0,z)) →
               let image := fun (x : R → MPt) (r : R) =>
                 (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
                   (F r a b z) (Q (ρ r,x r) c d w)) ∧
                 (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
                   (Q (ρ r,x r) a b z) (F r c d w))
               ∃ x : R → MPt, AnalyticAt ℂ x 0 ∧ x 0 = 0 ∧ (∀ᶠ r in 𝓝 0, image x r) ∧
                 ∀ y : R → MPt, ContinuousAt y 0 → y 0 = 0 →
                   (∀ᶠ r in 𝓝 0, image y r) → y =ᶠ[𝓝 0] x) ∧
            Descent s Q ∧ Original s Q ∧
            ∀ (Ω : Set B) (L : B → ℂ) (C : B → CalibratedAffineTuple ι)
              (τ : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
              (c : ι → ι → MPt → ℂ),
            IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
            (∀ b ∈ Ω, (C b).U = s.U b ∧ (C b).O = s.O b ∧ (C b).phi = s.phi b ∧
              (C b).alpha = s.alpha b ∧ (C b).c = s.c b ∧ (C b).Q = fun x => Q (b,x)) →
            (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (C b)) →
            (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (C p.1).a i j p.2)
              {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
            (∀ i j, τ i j 0 = A.rootTrans i j) → (∀ i j, c i j 0 = A.baseCanonFactor i j) →
            let J := A.along (fun x => Q (0,x)) τ c
            let O₀ := { J with tau := (C 0).tau }
            opToCalibratedAffine O₀ = C 0 →
            h4ReindexPointV1 J (fun _ => 0) = A.central ∧ H3OriginAlgebraV4 (L 0) O₀ ∧
            (∃ O : B → IndependentOperatorTuple ι,
              O 0 = O₀ ∧ (∀ b, opToCalibratedAffine (O b) = C b)) ∧
            ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
              K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
              H1RelativeContactSkyCoordinatesV1 Ω V C Qh ∧
              ∀ O : B → IndependentOperatorTuple ι,
                O 0 = O₀ → (∀ b, opToCalibratedAffine (O b) = C b) →
                H3OriginAlgebraV4 (L 0) (O 0) ∧
                Extension Ω K V L O ({0} : Set B)) ∧
        ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (s : RelativeContactSeed B ι) (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
          HasH3RelativeGeometryV4 s Q →
          ∀ (Ω : Set B) (L : B → ℂ) (S : B → RawCentralContactSeed ι)
            (A : ∀ b, H3InitialSimpleV4 (S b))
            (τ : B → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
            (c : B → ι → ι → MPt → ℂ) (lift : B → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
          IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
          (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
            (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
          (∀ b ∈ Ω, (A b).Valid ∧
            (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
            (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
          (∀ i j, AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
            {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
          let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
          let O := fun b => { J b with tau := lift b }
          (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
          (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
            OpIsLocallyStandardModuleAtV2 (O b) 0 ∧
            H3OriginAlgebraV4 (L b) (O b) ∧
            (H3RootDataV4 (O b) → IsH3PointAlgebroidV4 (L b) (O b) ∧ HasH3PointTransportV4 (O b))) ∧
          ∃ (K : Set B) (V : Set (B × MPt)) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
            K ∈ 𝓝 0 ∧ IsCompact K ∧ (∀ b ∈ K, (b,(0 : MPt)) ∈ V) ∧
            H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh ∧
            Extension Ω K V L O univ) ∧
    -- Ordinary cochain and its inverse on the same atlas.
    (∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
        (W₀ : GenerationParam k → OrdinaryTuple ι),
        IsOrdinaryRepresentativeFamilyV4 Ω W₀ →
        ∀ K : Set (GenerationParam k), IsCompact K → K.Nonempty → K ⊆ Ω →
        ∃ (a : GenerationInput k) (r s : ℝ) (g₀ : GenerationParam k → MetricField)
          (ψ₀ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
          IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧
          closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < s ∧
          AnalyticOnNhd ℂ a.label a.base ∧
          (∀ i j, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => g₀ y.1 y.2 i j)
            (a.base ×ˢ ball (0 : MPt) r)) ∧
          (∀ i, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => ψ₀ y.1 y.2 i)
            (a.base ×ˢ ball (0 : MPt) s)) ∧
          IsResidueHoloPlusFamily k a.base (fun p => generationPlus (a.input p)) ∧
          IsResidueHoloMinusFamily k a.base (fun p => generationMinus (a.input p)) ∧
          (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n
            (generationPlus (a.input p) n) b j) a.base ∧
            AnalyticOnNhd ℂ (fun p => residueMinusComp n
            (generationMinus (a.input p) n) b j) a.base) ∧
          (∀ p ∈ a.base, let Z := W₀ p
            let d := ordinaryTupleDecodeInput (a.label p) Z
            IsOrdinaryTuple (a.label p) Z ∧
            IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g₀ p) ∧
            a.label p = markScalarCurvature (g₀ p) / 4 ∧
            IsMarkedEinsteinGerm (a.label p) (g₀ p) ∧
            (a.input p).1.2.2 = d.1.2.2 ∧ (a.input p).2.2.2 = d.2.2.2 ∧
            OriginalInputEquiv (a.input p) d ∧ OriginalInputEquiv d (a.input p) ∧
            generationPlus (a.input p) = germPlusRecord (a.label p) (g₀ p) ∧
            generationMinus (a.input p) = negMasslessFreeRecord (ψ₀ p) ∧
            ∀ {τ : Type} (A : OrdinaryTuple τ), IsOrdinaryTuple (a.label p) A →
              OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) →
              OrdinaryTupleComparable A Z ∧ OrdinaryTupleComparable Z A) ∧
          (∀ p ∈ a.base, ∃ (χ : GenerationParam k × MPt → MPt)
            (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
            (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
            AnalyticAt ℂ χ (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) ∧
            (∀ᶠ q in 𝓝 p,
              χ (q,0) = 0 ∧ B (q,0) = 1 ∧
              ∀ᶠ x in 𝓝 (0 : MPt),
                IsLineEmbedding (W₀ q).O (W₀ q).φ ((W₀ q).ℓ (χ (q,x))) ∧
                IsLineCentralCalibration (W₀ q).O (W₀ q).φ (W₀ q).lam (W₀ q).τ ((W₀ q).ℓ (χ (q,x))) (l q x)) ∧
          let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
            (W₀ t.1).ℓ (χ t) a (spinMobius (B t) a z)
          let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
            spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
          let C := fun a i j (t : GenerationParam k × MPt) z =>
            (K a i t z)⁻¹ ^ 6 * (W₀ t.1).β i j (atlasCoord (W₀ t.1).φ (L a t z) i)
          ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
            (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
            (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
            0 < r ∧ (∀ a i, IsOpen (V a i) ∧
              ∀ u ∈ V a i, AtlasInChart (W₀ u.1.1).O (L a u.1 u.2) i) ∧
            (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
            DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
            (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
            (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
              (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
                C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
              ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
                ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
                C false i j (q,x) z - F ((q,x),z) =
                  z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
            ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
              ψ₀ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) ∧
          ∃ e : GenerationParam (k + 1) ≃L[ℂ] (GenerationParam k × ℂ),
            let b := scaledNegativeInputV1 a e
            IsGenerationInput b ∧ IsBoundedGenerationInput b ∧
            (∀ p ∈ a.base, ∀ t ∈ ball (0 : ℂ) 2,
              e.symm (p,t) ∈ b.base ∧ b.label (e.symm (p,t)) = a.label p ∧
              generationPlus (b.input (e.symm (p,t))) = generationPlus (a.input p) ∧
              generationMinus (b.input (e.symm (p,t))) = fun r => t • generationMinus (a.input p) r) ∧
            (∃ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc) ∧
            ∀ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc →
            ∀ Tc : ℝ, 1 ≤ Tc → Tc < Wc.Tb →
              let W := a.base ×ˢ ball (0 : ℂ) Wc.Tb
              let K := a.retained ×ˢ closedBall (0 : ℂ) Tc
              let Λ := fun q : GenerationParam k × ℂ => q.2 * a.label q.1
              let g := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.metric (e.symm (q.1,t)) q.2
              let E := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.frame (e.symm (q.1,t)) q.2
              let ψ := fun q => linearizedNegWeyl (Λ q) (g q) (E q)
              (∀ q ∈ W, ∀ t ∈ ball (0 : ℂ) 2,
                IsMarkedNormalEinsteinOn (Λ q) (g q t) Wc.radius ∧
                IsRadialFrameOn (g q t) Wc.radius (E q t) ∧
                germPlusRecord (Λ q) (g q t) = (fun r => q.2 • generationPlus (a.input q.1) r) ∧
                germMinusRecord (Λ q) (g q t) = fun r => t • q.2 • generationMinus (a.input q.1) r) ∧
              (∀ B, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) Wc.radius)) ∧
              (∀ q ∈ W,
                (∀ x ∈ ball (0 : Point) Wc.radius, ∀ A B C D : SpinIndex,
                  negativeWeylSpinor (Λ q) (g q 0) (E q 0) x A B C D = 0) ∧
                IsNegMasslessOn (g q 0) (E q 0) Wc.radius (ψ q) ∧
                negMasslessFreeRecord (ψ q) = fun r => q.2 • generationMinus (a.input q.1) r) ∧
              let Defect := fun (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
                  (I : Set P) (_Λ : P → ℂ) (g : P → MetricField) (_ρ : ℝ)
                  (E : P → Point → Matrix Index Index ℂ)
                  (_R₀ _r ε : ℝ)
                  (_U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
                  (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
                  (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
                  (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
                  (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ) =>
                  let kp := fun (b : P → (Fin 3 → ℂ) → ℂ) (p : P) =>
                    e1PenroseInverse (g p) (E p) (φ p) (Γ p) (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
                  let ret := fun b p z => kp b p z - b p z
                  let split := fun b (a : Bool) (u : P) =>
                    e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (ret b u) a
                  let admissible := fun (b : P → (Fin 3 → ℂ) → ℂ) =>
                    AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in)
                  ∀ K : Set P, IsCompact K → K ⊆ I →
                    ∃ (W : Set P) (d : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < d ∧ d < ε ∧
                      (∀ a, e1QuotientBox d (11/10) ⊆ U_in a) ∧
                      (∀ b, admissible b →
                        (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => split b a w.1 w.2)
                          (W ×ˢ e1QuotientBox d (11/10))) ∧
                        ∀ u ∈ W, ∀ z ∈ O u false true, z ∈ e1QuotientBox d (11/10) →
                          φ u false true z ∈ e1QuotientBox d (11/10) →
                          ret b u z = e1QuotientLineTrans (g u) (E u) (φ u) (Γ u) z ^ 6 *
                            split b true u (φ u false true z) - split b false u z) ∧
                      ∀ p ∈ W, ∀ (N : ℕ) b c, admissible b → admissible c →
                      (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                      ∀ z : P → (Fin 3 → ℂ), AnalyticAt ℂ z p → z p ∈ e1QuotientBox d (11/10) →
                        (∀ a, h5JetEq N p (fun u => split b a u (z u)) (fun u => split c a u (z u))) ∧
                        (z p ∈ O_in → φ p false true (z p) ∈ e1QuotientBox d (11/10) →
                          h5JetEq N p (fun u => ret b u (z u)) (fun u => ret c u (z u)) ∧
                          h5JetEq N p (fun u => kp b u (z u)) (fun u => kp c u (z u)))
              let Filtered := fun {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
                  [FiniteDimensional ℂ P] (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
                  (E : P → Point → Matrix Index Index ℂ)
                  (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ) (Z : P → OrdinaryTuple Bool) =>
                  ∃ (V : Set P) (R s t r M : ℝ)
                    (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
                    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
                    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
                    IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < t ∧ 4 * t ≤ s ∧ s ≤ R ∧ R ≤ ρ ∧
                    (∀ b a p, H b a p = alphaProj a (Ψ b a (-alphaFree a p.1) p)) ∧
                    (∀ b a y z, Γ b a y z = Ψ b a y (alphaSection a z)) ∧
                    (∀ a A,
                      AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
                        (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
                      AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
                        (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
                    (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
                      (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))))) ∧
                    (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
                      (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
                    (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
                      (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
                        {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) ∧
                    0 < r ∧ 1 ≤ M ∧ 2 * r ≤ t / 2 ∧ (M + 1) * r ≤ t / 2 ∧ M * r < 1 / 16 ∧
                    let U := fun b => e2BufferedUV1 r M (Γ b)
                    let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
                    let φ := fun b => e2BufferedPhiV1 (H b)
                    (∀ b ∈ V, HasFlatCommutingAlpha (g b) (E b) R ∧
                      IsShortLeafQuotient (g b) (E b) R r (U b) (O b) (φ b) (Ψ b) (H b) (Γ b)
                        (e1QuotientSkyLine (H b))) ∧
                    (∀ b ∈ V, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ), Γ b a 0 ![0,0,ζ] = (0,ζ)) ∧
                    (∀ a, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ U q.1 a}) ∧
                    (∀ a c, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ O q.1 a c} ∧
                      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 a c q.2)
                        {q | q.1 ∈ V ∧ q.2 ∈ O q.1 a c}) ∧
                    (∀ G : Bool → Set (P × (Fin 3 → ℂ)), (∀ c, IsOpen (G c)) → ∀ a,
                      IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧
                        ∃ c, q.2 ∈ O q.1 a c ∧ (q.1, φ q.1 a c q.2) ∈ G c}) ∧
                    (∀ a c, ∀ b ∈ V, ∀ x ∈ U b a, ∀ y ∈ U b c,
                      ∀ u : ℕ → P × (Fin 3 → ℂ), (∀ n, (u n).1 ∈ V ∧ (u n).2 ∈ O (u n).1 a c) →
                      Tendsto u atTop (𝓝 (b,x)) →
                      Tendsto (fun n => φ (u n).1 a c (u n).2) atTop (𝓝 y) →
                      x ∈ O b a c ∧ φ b a c x = y) ∧
                  let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
                    {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
                  let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
                    {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
                  ∃ (I : Set P) (ε : ℝ) (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ)),
                    K ⊆ I ∧ I ⊆ V ∧ 0 < ε ∧ ε < r / 2 ∧
                    IsHoloShortLeafFamily I Λ g ρ E R (r / 2) ε U' O' U_in O_in φ H Γ ∧
                    Defect P I Λ g ρ E R (r / 2) ε U' O' U_in O_in φ H Γ ∧
                    (∀ (W₂ : Set P) (R₂ r₂ ε₂ : ℝ)
                        (U₂ : P → Bool → Set (Fin 3 → ℂ)) (O₂ : P → Bool → Bool → Set (Fin 3 → ℂ))
                        (φ₂ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
                        (H₂ : P → Bool → Point × ℂ → Fin 3 → ℂ)
                        (Γ₂ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
                        (∀ p ∈ W₂, IsE2ShortLeafData (g p) (E p) R₂ r₂ ε₂ (U₂ p) (O₂ p) (φ₂ p) (H₂ p) (Γ₂ p)) →
                        let L := I ∩ W₂
                        (∀ p ∈ L, ∀ a, ∀ ζ : ℂ, ‖ζ‖ = 1 →
                          ![0,0,ζ] ∈ U' p a ∩ U₂ p a ∧ ![0,0,ζ] ∈ O' p false true ∩ O₂ p false true) ∧
                        (∀ a, ∀ q ∈ interior {t : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) | t.1 ∈ L ∧
                          t.2.1 ∈ ball 0 (2 * (r/2)) ∩ ball 0 (2*r₂) ∧ t.2.2 ∈ U_in a ∩ U₂ t.1 a},
                          let f := fun t : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ t.1 a t.2.1 t.2.2
                          let h := fun t : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ₂ t.1 a t.2.1 t.2.2
                          f =ᶠ[𝓝 q] h ∧ ∀ n : ℕ, h5JetEq n q f h) ∧
                        (∀ a, ∀ q ∈ interior (L ×ˢ ((ball (0 : Point) (r/2) ∩ ball 0 r₂) ×ˢ ball (0 : ℂ) 2)),
                          let f := fun t : P × (Point × ℂ) => H t.1 a t.2
                          let h := fun t : P × (Point × ℂ) => H₂ t.1 a t.2
                          f =ᶠ[𝓝 q] h ∧ ∀ n : ℕ, h5JetEq n q f h) ∧
                        ∀ q ∈ interior {t : P × (Fin 3 → ℂ) | t.1 ∈ L ∧ t.2 ∈ O_in ∩ O₂ t.1 false true},
                          let f := fun t : P × (Fin 3 → ℂ) => φ t.1 false true t.2
                          let h := fun t : P × (Fin 3 → ℂ) => φ₂ t.1 false true t.2
                          f =ᶠ[𝓝 q] h ∧ ∀ n : ℕ, h5JetEq n q f h) ∧
                      (∀ u ∈ I,
                        -- (1a) `P_Z` preserves vanishing order `n`: `I_ℓ^n → m^n`
                        (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
                          DifferentiableOn ℂ b ((O' u) false true) →
                          e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
                          e1FieldVanishes n (e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) b)) ∧
                        -- (1b) `K_Z` preserves vanishing order `n`: `m^n → I_ℓ^n` (and hence finite-jet determination)
                        (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
                          R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ →
                          e1FieldVanishes n ψ →
                          e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
                            (e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ)) ∧
                        (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
                          R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ₁ → IsNegMasslessOn (g u) (E u) ρ' ψ₂ →
                          e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
                          e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
                            (fun z => e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₁ z - e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₂ z)) ∧
                        -- (1c) §(E u).4 `e1CoboundaryCochain` preserves vanishing order `n`: `I_ℓ^n → I_ℓ^n`
                        (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
                          DifferentiableOn ℂ b ((O' u) false true) →
                          e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
                          ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
                            (e1CoboundaryCochain (g u) (E u) (H u) (Γ u) b a)) ∧
                        -- (1d) Vanishing-order implications via `iteratedFDeriv` and directional ray derivatives
                        (∀ (n : ℕ) (r_a : ℝ) (f : Point → ℂ), 0 < r_a → AnalyticOnNhd ℂ f (ball (0 : Point) r_a) →
                          ((∀ k < n, iteratedFDeriv ℂ k f 0 = 0) → e1SpatialVanishes n f) ∧
                          (e1SpatialVanishes n f → ∀ v : Point, ∀ k < n,
                            iteratedDeriv k (fun t : ℂ => f (t • v)) 0 = 0)) ∧
                        (∀ (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ), IsOpen S →
                          (∀ ζ ∈ S, AnalyticAt ℂ f ![0, 0, ζ]) →
                          e1LineNormalVanishesOn n S f →
                          ∀ ζ ∈ S, ∀ w : Fin 2 → ℂ, ∀ k < n,
                            iteratedDeriv k (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 = 0)) ∧
                      (
                        -- (2a) Joint holomorphy of parallel frame `t_a^{(1)}, t_a` and `lam_Z`
                        ((∀ a : Bool,
                            AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                              e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                              (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a)) ∧
                            AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                              e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                              (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
                          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                            e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2)
                            (I ×ˢ O_in)) ∧
                        -- (2b) Joint holomorphy of `e1SplitNorm`, `u_a`, and `K_Z` for holomorphic field families
                        (∀ (ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
                          R ≤ ρ' → ρ' ≤ ρ →
                          (∀ p ∈ I, IsNegMasslessOn (g p) (E p) ρ' (ψ p)) →
                          (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
                          (∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
                              e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
                              (I ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
                          (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                              e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
                              (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
                          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                            e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
                            (I ×ˢ O_in)) ∧
                        -- (2c) Joint holomorphy of `P_Z` and uniform compact domain/bound for §E.4 kernel coboundary
                        (∀ (b : P → (Fin 3 → ℂ) → ℂ),
                          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                          ∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
                            e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
                            (I ×ˢ ball (0 : Point) ε)) ∧
                        (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
                          ∃ (W₀ : Set P) (δ' C_cob : ℝ),
                            IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧ 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
                            (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
                            ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                              (∀ p ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                                e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
                              (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                                e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
                                (W₀ ×ˢ e1QuotientBox δ' (11 / 10 : ℝ))) ∧
                              (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
                                φ p false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
                                b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                                    e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
                                  e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
                              (∀ M : ℝ, 0 ≤ M →
                                (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ',
                                  ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
                                  ‖b p (H p false (x, ζ))‖ ≤ M) →
                                ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
                                  ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M)) ∧
                        -- (2d) Uniform holomorphic-family left-inverse `K_Z[p](P_Z[p](b p)) - b p = δ_Z v_p` with uniform bounds
                        (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
                          ∃ (W₀ : Set P) (O_shrunk : Set (Fin 3 → ℂ)) (δ'' C_d C_b : ℝ),
                            IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧
                            IsOpen O_shrunk ∧ O_shrunk ⊆ O_in ∧
                            0 < δ'' ∧ δ'' < ε ∧ 0 < C_d ∧ 0 < C_b ∧
                            (∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a) ∧
                            (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                              φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk) ∧
                            ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                              let KPb : P → (Fin 3 → ℂ) → ℂ := fun p =>
                                e1PenroseInverse (g p) (E p) (φ p) (Γ p)
                                  (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
                              let d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
                              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₀ ×ˢ O_shrunk) ∧
                              (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                                e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (d q.1) a q.2)
                                (W₀ ×ˢ e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
                              (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                                φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                                KPb p z - b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                                    e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) true (φ p false true z) -
                                  e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) false z) ∧
                              (∀ M : ℝ, 0 ≤ M →
                                (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ'',
                                  ∀ ζ : ℂ, (50 / 41 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 50 / 41 →
                                  ‖d p (H p false (x, ζ))‖ ≤ M) →
                                ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
                                  ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_d * M) ∧
                              (∀ M : ℝ, 0 ≤ M →
                                (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) (ε / 2),
                                  ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
                                  ‖b p (H p false (x, ζ))‖ ≤ M) →
                                ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
                                  ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_b * M))) ∧
                      (
                        (∀ (p : P), p ∈ I → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
                          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
                          (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                          ∀ x ∈ ball (0 : Point) ε, ∀ B,
                            h5JetEq N p
                              (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B)
                              (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B)) ∧
                        (∀ (p : P), p ∈ I → ∀ (N : ℕ) (ρ' : ℝ) (ψ ξ : P → Point → (Fin 4 → SpinIndex) → ℂ),
                          R ≤ ρ' → ρ' ≤ ρ →
                          (∀ u ∈ I, IsNegMasslessOn (g u) (E u) ρ' (ψ u) ∧ IsNegMasslessOn (g u) (E u) ρ' (ξ u)) →
                          (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ') ∧
                            AnalyticOnNhd ℂ (fun q : P × Point => ξ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
                          (∀ x ∈ ball (0 : Point) ρ', ∀ B, h5JetEq N p (fun u => ψ u x B) (fun u => ξ u x B)) →
                          ∀ z ∈ O_in,
                            h5JetEq N p
                              (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ψ u) z)
                              (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ξ u) z)) ∧
                        ∀ K : Set P, IsCompact K → K ⊆ I →
                          ∃ (W : Set P) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < δ ∧ δ < ε ∧
                            (∀ a, e1QuotientBox δ (11/10) ⊆ U_in a) ∧
                            ∀ (p : P), p ∈ W → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
                              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
                              (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                                e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B = 0) →
                              (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                                e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B = 0) →
                              (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                              ∀ a : Bool, ∀ z ∈ e1QuotientBox δ (11/10),
                                h5JetEq N p
                                  (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (b u) a z)
                                  (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (c u) a z)) ∧
                      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O_in) ∧
                      AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O_in) ∧
                      (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O_in →
                        ∃ L : ℝ, ∀ p ∈ K, ∀ z ∈ C, ‖(Z p).β false true z‖ ≤ L) ∧
                      ∀ p ∈ I,
                        let A := Z p
                        A.U = U' p ∧ A.O = O' p ∧ A.φ = φ p ∧ A.ℓ = e1QuotientSkyLine (H p) ∧
                        A.lam = e1TwoChartBundleTrans (g p) (E p) (φ p) (Γ p) ∧
                        A.β = e1TwoChartCocycle (g p) (E p) (φ p) (Γ p)
                          (e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)) ∧
                        IsNormalizedQuotientOrdinary (Λ p) (g p) ρ (E p) R (r/2) ε
                          A.U A.O A.φ (H p) (Γ p) A.aK A.τ A.β A.κ ∧
                        IsOrdinaryTuple (Λ p) A ∧
                        (∀ a, ∀ z ∈ A.U a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
                          let t₁ := e1ParallelFactor1 (g p) (E p) (Γ p) a y z
                          let q := Γ p a y z
                          let dH := fderiv ℂ (H p a) q
                          (∀ w : Point × ℂ, t₁ ^ 2 * alphaThetaForm (g p) (E p) a q w = A.τ a z (dH w)) ∧
                          ∀ w₀ w₁ w₂ : Point × ℂ,
                            t₁ ^ 4 * alphaThreeForm (g p) (E p) a q w₀ w₁ w₂ =
                              A.aK a z * (Matrix.of ![dH w₀,dH w₁,dH w₂]).det) ∧
                        (∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
                          e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (A.β false true) x B = ψ p x B) ∧
                        (∀ n : ℕ, e1FieldVanishes n (ψ p) →
                          e1LineNormalVanishesOn n {ζ : ℂ | (4/3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4/3} (A.β false true)) ∧
                        IsOrdinaryDecodedRecords (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ
                          (germPlusRecord (Λ p) (g p)) (negMasslessFreeRecord (ψ p)) ∧
                        IsOriginalInput (ordinaryTupleDecodeInput (Λ p) A) ∧
                        generationPlus (ordinaryTupleDecodeInput (Λ p) A) = germPlusRecord (Λ p) (g p) ∧
                        generationMinus (ordinaryTupleDecodeInput (Λ p) A) = negMasslessFreeRecord (ψ p) ∧
                        ∀ a : OriginalInputRep, IsOriginalInput a →
                          germPlusRecord (Λ p) (g p) = generationPlus a →
                          negMasslessFreeRecord (ψ p) = generationMinus a →
                          IsOrdinaryRegisteredObj (Λ p) a A ∧
                          OriginalInputEquiv (ordinaryTupleDecodeInput (Λ p) A) a ∧
                          OriginalInputEquiv a (ordinaryTupleDecodeInput (Λ p) A) ∧
                          OrdinaryTupleComparable A (ordinaryRegister (Λ p) a) ∧
                          OrdinaryTupleComparable (ordinaryRegister (Λ p) a) A
              ∃ Z : GenerationParam k × ℂ → OrdinaryTuple Bool,
                HasEinsteinRegistrationFamilyV1 W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ Z ∧
                Filtered W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ Z ∧
                (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) ∧
                (∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
                  IsOpen J ∧ a.retained ⊆ J ∧ J ⊆ a.base ∧
                  IsOpen O ∧ (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
                  AnalyticOnNhd ℂ (fun q : GenerationParam k × (Fin 3 → ℂ) => (Z (q.1,1)).β false true q.2)
                    (J ×ˢ O) ∧
                  (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O →
                    ∃ L : ℝ, ∀ p ∈ a.retained, ∀ z ∈ C, ‖(Z (p,1)).β false true z‖ ≤ L) ∧
                  ∃ (rX : ℝ) (χ : GenerationParam k × MPt → MPt),
                  0 < rX ∧ AnalyticOnNhd ℂ χ (J ×ˢ ball (0 : MPt) rX) ∧
                  (∃ M : ℝ, ∀ p ∈ a.retained, ∀ x ∈ closedBall (0 : MPt) (rX/2), ‖χ (p,x)‖ ≤ M) ∧
                  (∃ (R₀ r₁ ε : ℝ)
                      (H : GenerationParam k → Bool → Point × ℂ → (Fin 3 → ℂ))
                      (Γ : GenerationParam k → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
                    0 < ε ∧ (∀ p ∈ J, let A := Z (p,1)
                      A.ℓ = e1QuotientSkyLine (H p) ∧
                      A.lam = e1TwoChartBundleTrans (g (p,1) 0) (E (p,1) 0) A.φ (Γ p) ∧
                      IsNormalizedQuotientOrdinary (a.label p) (g (p,1) 0) Wc.radius (E (p,1) 0)
                        R₀ r₁ ε A.U A.O A.φ (H p) (Γ p) A.aK A.τ A.β A.κ) ∧
                    (∀ p ∈ J, ∀ a, ∀ z : ℂ, ‖z‖ ≤ 1 →
                      AnalyticAt ℂ (fun u : (GenerationParam k × MPt) × ℂ =>
                        H u.1.1 a (u.1.2,u.2)) ((p,0),z)) ∧
                    let G := fun u : (GenerationParam k × MPt) × ℂ =>
                      let q := (u.1.1,(1:ℂ))
                      e1QuotientPullback (g q 0) (E q 0) (H u.1.1) (Γ u.1.1) ((Z q).β false true) (u.1.2,u.2)
                    AnalyticOnNhd ℂ G ((J ×ˢ ball (0 : MPt) ε) ×ˢ
                      {z : ℂ | (5/4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5/4}) ∧
                    (∀ p ∈ J, ∀ (r₀ : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ),
                      0 < r₀ →
                      DifferentiableOn ℂ F (ball (p,(0 : MPt)) r₀ ×ˢ
                        {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) →
                      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
                        ψ₀ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) →
                      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ δ ≤ ε ∧ ball p δ ⊆ J ∧
                        let Q := ball p δ ×ˢ ball (0 : MPt) δ
                        let D := Q ×ˢ ball (0 : ℂ) (6/5)
                        ∃ v : Bool → (GenerationParam k × MPt) × ℂ → ℂ,
                          (∀ a, AnalyticOnNhd ℂ (v a) D) ∧
                          (∀ C, IsCompact C → C ⊆ D → ∃ M : ℝ, ∀ t ∈ C, ∀ a, ‖v a t‖ ≤ M) ∧
                          (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                            G (t,z) - F (t,z) = z ^ (-6 : ℤ) * v true (t,z⁻¹) - v false (t,z)) ∧
                          (∀ a (b : (GenerationParam k × MPt) × ℂ → ℂ) (V : Set ((GenerationParam k × MPt) × ℂ)),
                            IsOpen V → DifferentiableOn ℂ b V →
                            let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
                              ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
                            let U := (ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)) ∩ hit ⁻¹' V
                            AnalyticOnNhd ℂ (fun u => v a (hit u) - b (hit u)) U ∧
                            ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u) - b (hit u)‖ ≤ M) ∧
                          (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                            ∀ c bN bS : ℂ, c - F (t,z) = z ^ (-6 : ℤ) * bS - bN →
                              G (t,z) - c = z ^ (-6 : ℤ) * (v true (t,z⁻¹) - bS) - (v false (t,z) - bN)) ∧
                          ∀ a, let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
                            ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
                          let U := ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)
                          AnalyticOnNhd ℂ (fun u => v a (hit u)) U ∧
                          ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u)‖ ≤ M) ∧
                    ∀ p ∈ a.retained,
                      let W := W₀
                      let Z := fun q : GenerationParam k => Z (q,1)
                      let U := J
                      let ψ := ψ₀
                      ∃ (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
                          (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
                          AnalyticAt ℂ χ (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) ∧
                          (∀ᶠ q in 𝓝 p,
                            χ (q,0) = 0 ∧ B (q,0) = 1 ∧
                            ∀ᶠ x in 𝓝 (0 : MPt),
                              IsLineEmbedding (W q).O (W q).φ ((W q).ℓ (χ (q,x))) ∧
                              IsLineCentralCalibration (W q).O (W q).φ (W q).lam (W q).τ ((W q).ℓ (χ (q,x))) (l q x)) ∧
                        let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
                          (W t.1).ℓ (χ t) a (spinMobius (B t) a z)
                        let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
                          spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
                        let C := fun a i j (t : GenerationParam k × MPt) z =>
                          (K a i t z)⁻¹ ^ 6 * (W t.1).β i j (atlasCoord (W t.1).φ (L a t z) i)
                        ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
                          (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
                          (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
                          0 < r ∧ (∀ a i, IsOpen (V a i) ∧
                            ∀ u ∈ V a i, AtlasInChart (W u.1.1).O (L a u.1 u.2) i) ∧
                          (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
                          DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
                          (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
                          ∃ R : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ,
                          (∀ a i, AnalyticOnNhd ℂ
                              (fun u : (GenerationParam k × MPt) × ℂ => atlasCoord (W u.1.1).φ (L a u.1 u.2) i)
                                (V a i) ∧ AnalyticOnNhd ℂ (R a i) (V a i)) ∧
                          (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ a i z, ((q,x),z) ∈ V a i →
                            R a i ((q,x),z) = (K a i (q,x) z)⁻¹ ^ 6) ∧
                          (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
                            (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
                              C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
                            ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
                              ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
                              C false i j (q,x) z - F ((q,x),z) =
                                z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
                          (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
                            ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) ∧
                          let hit := fun (a : Bool) (q : GenerationParam k) (y : Fin 3 → ℂ) =>
                            ((q,(e1AlphaSection a y).1),(e1AlphaSection a y).2)
                          let Y := fun (a : Bool) q y => L a (hit a q y).1 (hit a q y).2
                          let Yc := fun (a : Bool) i q y => atlasCoord (W q).φ (Y a q y) i
                          ∃ (δ : ℝ) (v : Bool → (GenerationParam k × MPt) × ℂ → ℂ),
                            0 < δ ∧ ball p δ ⊆ U ∧
                            (∀ a, AnalyticOnNhd ℂ (v a) ((ball p δ ×ˢ ball (0 : MPt) δ) ×ˢ ball (0 : ℂ) (6/5))) ∧
                            (∀ t ∈ ball p δ ×ˢ ball (0 : MPt) δ, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
                              G (t,z) - F (t,z) = z ^ (-6 : ℤ) * v true (t,z⁻¹) - v false (t,z)) ∧
                            let D := fun a i => (ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)) ∩
                              (fun u : GenerationParam k × (Fin 3 → ℂ) => hit a u.1 u.2) ⁻¹' V a i
                            let d := fun a i (u : GenerationParam k × (Fin 3 → ℂ)) =>
                              v a (hit a u.1 u.2) - b a i (hit a u.1 u.2)
                            (∀ a i, IsOpen (D a i) ∧
                              AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2) (D a i) ∧
                              AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => R a i (hit a u.1 u.2)) (D a i) ∧
                              AnalyticOnNhd ℂ (d a i) (D a i) ∧
                              ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ u ∈ C, ‖d a i u‖ ≤ M) ∧
                            (∀ a, ∀ u ∈ ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ), ∃ i, u ∈ D a i) ∧
                            let N := fun a i q y => (K a i (hit a q y).1 (hit a q y).2)⁻¹
                            ∃ Λ : Bool → ι → ℂ → GenerationParam k × (Fin 3 → ℂ) → ℂ,
                            (∀ a i z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i →
                              ∀ᶠ u in 𝓝 ((p,(0 : MPt)),z), ‖u.2‖ ≤ (1 : ℝ) →
                                let y := H u.1.1 a (u.1.2,u.2)
                                u ∈ V a i ∧ (u.1.1,y) ∈ D a i ∧
                                atlasCoord (W u.1.1).φ (L a u.1 u.2) i = Yc a i u.1.1 y) ∧
                            (∀ a i z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i →
                              let φ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2
                              let f := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,φ u)
                              let y := (![0,0,z] : Fin 3 → ℂ)
                              let ρ₀ := Λ a i z
                              (∀ᶠ t in 𝓝 (p,z), ‖t.2‖ ≤ (1 : ℝ) →
                                let w := (![0,0,t.2] : Fin 3 → ℂ)
                                Y a t.1 w = (W t.1).ℓ 0 a t.2 ∧
                                (Z t.1).κ a t.2 a = ρ₀ (t.1,w) * (W t.1).κ a t.2 i) ∧
                              (∀ᶠ q in 𝓝 p, ∀ᶠ w in 𝓝 y, ρ₀ (q,w) = N a i q w) ∧
                              ∃ (I : GenerationParam k × (Fin 3 → ℂ) → (Fin 3 → ℂ))
                                (P Q : Set (GenerationParam k × (Fin 3 → ℂ))),
                                let f' := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,I u)
                                IsOpen P ∧ (p,y) ∈ P ∧ IsOpen Q ∧ f (p,y) ∈ Q ∧
                                MapsTo f P Q ∧ MapsTo f' Q P ∧ LeftInvOn f' f P ∧ RightInvOn f' f Q ∧
                                AnalyticOnNhd ℂ φ P ∧ AnalyticOnNhd ℂ ρ₀ P ∧ AnalyticOnNhd ℂ (d a i) P ∧
                                AnalyticOnNhd ℂ I Q ∧ AnalyticOnNhd ℂ (fun u => (ρ₀ (f' u))⁻¹) Q ∧
                                AnalyticOnNhd ℂ (fun u => (ρ₀ (f' u))⁻¹ ^ 6 * d a i (f' u)) Q ∧
                                (∀ n : ℕ,
                                  let σ := fun u => (ρ₀ (f' u))⁻¹
                                  let d' := fun u => σ u ^ 6 * d a i (f' u)
                                  (∀ u ∈ P, h5JetEq n u (f' ∘ f) id ∧
                                    h5JetEq n u (fun t => σ (f t) * ρ₀ t) (fun _ => 1) ∧
                                    h5JetEq n u (fun t => ρ₀ t ^ 6) (fun t => R a i (hit a t.1 t.2)) ∧
                                    h5JetEq n u (d' ∘ f) (fun t => (ρ₀ t)⁻¹ ^ 6 * d a i t)) ∧
                                  (∀ u ∈ Q, h5JetEq n u (f ∘ f') id ∧
                                    h5JetEq n u (fun t => ρ₀ (f' t) * σ t) (fun _ => 1) ∧
                                    h5JetEq n u (fun t => ρ₀ (f' t) ^ 6 * d' t) (d a i ∘ f')) ∧
                                  h5JetEq n p (fun q => (Z q).κ a z a)
                                    (fun q => ρ₀ (q,y) * (W q).κ a z i) ∧
                                  h5JetEq n (p,y)
                                    (fun t => (W t.1).aK i (φ t) * (transJac (Yc a i t.1) t.2).det)
                                    (fun t => ρ₀ t ^ 4 * (Z t.1).aK a t.2) ∧
                                  ∀ j : Fin 3, h5JetEq n (p,y)
                                    (fun t => (W t.1).τ i (φ t) (fderiv ℂ (Yc a i t.1) t.2 (Pi.single j 1)))
                                    (fun t => ρ₀ t ^ 2 * (Z t.1).τ a t.2 (Pi.single j 1))) ∧
                                ∀ u ∈ P, u ∈ D a i ∧ u.2 ∈ (Z u.1).U a ∧ φ u ∈ (W u.1).U i ∧
                                  ρ₀ u ≠ 0 ∧ ρ₀ u ^ 6 = R a i (hit a u.1 u.2) ∧
                                  (W u.1).aK i (φ u) * (transJac (Yc a i u.1) u.2).det = ρ₀ u ^ 4 * (Z u.1).aK a u.2 ∧
                                  ∀ w, (W u.1).τ i (φ u) (fderiv ℂ (Yc a i u.1) u.2 w) =
                                    ρ₀ u ^ 2 * (Z u.1).τ a u.2 w) ∧
                            (∀ a i j z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i → (p,![0,0,z]) ∈ D a j →
                              ∀ᶠ u in 𝓝 ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ)),
                                let q := u.1
                                let y := u.2
                                let ρ₀ := Λ a i z u
                                let ρ₁ := Λ a j z u
                                u ∈ D a i ∧ u ∈ D a j ∧ Yc a i q y ∈ (W q).O i j ∧
                                (W q).φ i j (Yc a i q y) = Yc a j q y ∧
                                ρ₁ = (W q).lam i j (Yc a i q y) * ρ₀ ∧
                                0 - ρ₀ ^ 6 * (W q).β i j (Yc a i q y) = d a j u - d a i u ∧
                                0 - (W q).β i j (Yc a i q y) = (W q).lam i j (Yc a i q y) ^ 6 *
                                  (ρ₁⁻¹ ^ 6 * d a j u) - ρ₀⁻¹ ^ 6 * d a i u) ∧
                            (∀ z : ℂ, ‖z‖ = 1 →
                              ∀ i j, (p,![0,0,z]) ∈ D false i → (p,![0,0,z⁻¹]) ∈ D true j →
                                ∀ᶠ u in 𝓝 ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ)),
                                let q := u.1
                                let y := u.2
                                let y' := (Z q).φ false true y
                                q ∈ U ∧ y ∈ (Z q).O false true ∧
                                (q,y) ∈ D false i ∧ (q,y') ∈ D true j ∧
                                Yc false i q y ∈ (W q).O i j ∧
                                (W q).φ i j (Yc false i q y) = Yc true j q y' ∧
                                let ρ₀ := Λ false i z u
                                let ρ₁ := Λ true j z⁻¹ (q,y')
                                ρ₁ * (Z q).lam false true y = (W q).lam i j (Yc false i q y) * ρ₀ ∧
                                (Z q).β false true y - ρ₀ ^ 6 * (W q).β i j (Yc false i q y) =
                                  (Z q).lam false true y ^ 6 * d true j (q,y') - d false i u ∧
                                ρ₀⁻¹ ^ 6 * (Z q).β false true y - (W q).β i j (Yc false i q y) =
                                  (W q).lam i j (Yc false i q y) ^ 6 * (ρ₁⁻¹ ^ 6 * d true j (q,y')) -
                                    ρ₀⁻¹ ^ 6 * d false i u) ∧
                            (∀ a i j z, ‖z‖ ≤ (1 : ℝ) → (p,![0,0,z]) ∈ D a i → (p,![0,0,z]) ∈ D a j →
                              ∀ n : ℕ,
                                let t := ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ))
                                let h := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2
                                let μ := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).lam i j (h u)
                                let β := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j (h u)
                                let ρ := Λ a i z
                                let σ := Λ a j z
                                h5JetEq n t (fun u => (W u.1).φ i j (h u)) (fun u => Yc a j u.1 u.2) ∧
                                h5JetEq n t σ (fun u => μ u * ρ u) ∧
                                h5JetEq n t (fun u => 0 - ρ u ^ 6 * β u) (fun u => d a j u - d a i u) ∧
                                h5JetEq n t (fun u => 0 - β u)
                                  (fun u => μ u ^ 6 * ((σ u)⁻¹ ^ 6 * d a j u) - (ρ u)⁻¹ ^ 6 * d a i u)) ∧
                            (∀ z : ℂ, ‖z‖ = 1 →
                              ∀ i j, (p,![0,0,z]) ∈ D false i → (p,![0,0,z⁻¹]) ∈ D true j →
                              ∀ n : ℕ,
                                let t := ((p,![0,0,z]) : GenerationParam k × (Fin 3 → ℂ))
                                let h := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc false i u.1 u.2
                                let e := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,(Z u.1).φ false true u.2)
                                let μ := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).lam i j (h u)
                                let β := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j (h u)
                                let lam₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).lam false true u.2
                                let β₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).β false true u.2
                                let ρ := Λ false i z
                                let σ := Λ true j z⁻¹
                                h5JetEq n t (fun u => (W u.1).φ i j (h u)) (fun u => Yc true j u.1 (e u).2) ∧
                                h5JetEq n t (fun u => σ (e u) * lam₀ u) (fun u => μ u * ρ u) ∧
                                h5JetEq n t (fun u => β₀ u - ρ u ^ 6 * β u)
                                  (fun u => lam₀ u ^ 6 * d true j (e u) - d false i u) ∧
                                h5JetEq n t (fun u => (ρ u)⁻¹ ^ 6 * β₀ u - β u)
                                  (fun u => μ u ^ 6 * ((σ (e u))⁻¹ ^ 6 * d true j (e u)) -
                                    (ρ u)⁻¹ ^ 6 * d false i u)) ∧
                            let A := Z p
                            let Z₀ := W p
                            let X := fun x => χ (p,x)
                            let Ys := fun a => Y a p
                            let Ds := fun a i => {y | (p,y) ∈ D a i}
                            let Ns := fun a i => N a i p
                            let ds := fun a i y => d a i (p,y)
                            let ρ := fun a i z y => Λ a i z (p,y)
                            let c := fun z : ℂ => (![0,0,z] : Fin 3 → ℂ)
                            let f := fun t : Bool × (Fin 3 → ℂ) => Ys t.1 t.2
                            ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
                              (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
                              (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
                              (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ Ds a i →
                                (∀ᶠ y in 𝓝 (c z), y ∈ V a ∧ L a i y = Ns a i y ∧ v a i y = ds a i y ∧
                                  L a i y = ρ a i z y) ∧
                                let w₀ := atlasCoord Z₀.φ (Ys a (c z)) i
                                ∀ I : (Fin 3 → ℂ) → (Fin 3 → ℂ), ContinuousAt I w₀ → I w₀ = c z →
                                  (∀ᶠ w in 𝓝 w₀, atlasCoord Z₀.φ (Ys a (I w)) i = w) →
                                  ∀ᶠ w in 𝓝 w₀, w ∈ V' i ∧ AtlasSame A.O A.φ (f' (i,w)) (a,I w) ∧
                                    L a i (I w) = Ns a i (I w) ∧ v a i (I w) = ds a i (I w) ∧
                                    (L a i (I w))⁻¹ = (ρ a i z (I w))⁻¹ ∧
                                    (L a i (I w))⁻¹ ^ 6 * v a i (I w) =
                                      (ρ a i z (I w))⁻¹ ^ 6 * ds a i (I w)) ∧
                              IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
                              IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
                              IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
                              (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
                              (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
                              (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
                                AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
                              (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
                              let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
                              let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
                              (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
                                AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
                                AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
                                ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
                                  ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
                              (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
                                L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
                              (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
                                Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
                                ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
                              (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
                                atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
                                A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
                              ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
                                let z := A.φ a b y
                                A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
                                  A.lam a b y ^ 6 * v b j z - v a i y ∧
                                (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
                                  Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
                                    (L a i y)⁻¹ ^ 6 * v a i y) ∧
                  ∀ p ∈ J,
                    let A := Z (p,1)
                    O ⊆ A.O false true ∧
                    IsOrdinaryTuple (a.label p) A ∧
                    IsOrdinaryRegisteredObj (a.label p) (a.input p) A ∧
                    IsOriginalInput (ordinaryTupleDecodeInput (a.label p) A) ∧
                    generationPlus (ordinaryTupleDecodeInput (a.label p) A) = generationPlus (a.input p) ∧
                    generationMinus (ordinaryTupleDecodeInput (a.label p) A) = generationMinus (a.input p) ∧
                    OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) ∧
                    OriginalInputEquiv (a.input p) (ordinaryTupleDecodeInput (a.label p) A) ∧
                    OrdinaryTupleComparable A (ordinaryRegister (a.label p) (a.input p)) ∧
                    OrdinaryTupleComparable (ordinaryRegister (a.label p) (a.input p)) A ∧
                    OrdinaryTupleComparable A (W₀ p) ∧ OrdinaryTupleComparable (W₀ p) A ∧
                    (∀ x ∈ ball (0 : Point) (min s Wc.radius), ψ₀ p x = ψ (p,1) x) ∧
                    let X := fun x => χ (p,x)
                    let Z₀ := W₀ p
                    IsFixedMarkIsometryVia X (g (p,1) 0) (g₀ p) ∧
                    ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
                      (f : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)) (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
                      (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
                      IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
                      IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
                      IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
                      (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
                      (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
                      (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
                        AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
                      (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
                      let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
                      let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
                      (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
                        AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
                        AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
                        ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
                          ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
                      (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
                        L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
                      (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
                        Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
                        ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
                      (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
                        atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
                        A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
                      ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
                        let z := A.φ a b y
                        A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
                          A.lam a b y ^ 6 * v b j z - v a i y ∧
                        (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
                          Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
                            (L a i y)⁻¹ ^ 6 * v a i y) ∧
                ∃ (I : Set (GenerationParam k × ℂ)) (U : Bool → Set (Fin 3 → ℂ)) (O : Set (Fin 3 → ℂ)),
                  IsOpen I ∧ K ⊆ I ∧ I ⊆ W ∧ (∀ a, IsOpen (U a)) ∧ IsOpen O ∧
                  (∀ a : Bool, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ), (![0,0,ζ] : Fin 3 → ℂ) ∈ U a) ∧
                  (∀ ζ : ℂ, (5/4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5/4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
                  (∀ p ∈ I, (∀ a, U a ⊆ (Z p).U a) ∧ O ⊆ (Z p).O false true ∧
                    ∀ z ∈ O, (Z p).φ false true z ∈ U true) ∧
                  AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).φ false true q.2) (I ×ˢ O) ∧
                  AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O) ∧
                  AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O) ∧
                  ∀ a : Bool,
                    (∀ p ∈ I, ∀ z ∈ U a,
                      (∀ j : Fin 3, (Z p).τ a z (Pi.single j 1) =
                        alphaThetaForm (g p 0) (E p 0) a (alphaSection a z) (alphaSectionVec a j)) ∧
                      (Z p).aK a z = (if a then (1 : ℂ) else -1) * ((E p 0 (alphaSection a z).1)⁻¹).det *
                        (alphaFreeMinor (E p 0) a (alphaSection a z)).det) ∧
                    (∀ j : Fin 3, AnalyticOnNhd ℂ
                      (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).τ a q.2 (Pi.single j 1)) (I ×ˢ U a)) ∧
                    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).aK a q.2) (I ×ˢ U a)) ∧
    -- Joint ray return on the same normalization, including connected comparison windows.
    (∀ {k : ℕ} {ι : Type} [Fintype ι] {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
        (S : GenerationParam k → RayTuple ι), IsIndependentRayFamilyV4 Ω L S →
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        ∃ (a : GenerationInput k) (g : GenerationParam k → MetricField) (r C R : ℝ) (ha : IsGenerationInput a),
          IsBoundedGenerationInput a ∧ a.retained = K ∧ a.label = L ∧
          closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < C ∧ 0 < R ∧
          (∀ i j, AnalyticOnNhd ℂ (fun t : R4Base k => g t.1 t.2 i j)
            (a.base ×ˢ ball (0 : MPt) r)) ∧
          (∀ p ∈ a.base, ∀ x ∈ ball (0 : MPt) r,
            (g p x).det ≠ 0 ∧ ∀ i j, g p x i j = g p x j i) ∧
          (∀ p ∈ a.base, IsMarkedEinsteinGerm (L p) (g p) ∧ RayRecoversT (S p) (g p) ∧
            (∀ f, RayRecoversT (S p) f → g p =ᶠ[𝓝 (0 : MPt)] f) ∧
            generationPlus (a.input p) = germPlusRecord (L p) (g p) ∧
            generationMinus (a.input p) = germMinusRecord (L p) (g p) ∧
            ∀ n, residueEvNormPlus n (generationPlus (a.input p) n) ≤
              C * (n.factorial : ℝ) * (R ^ n)⁻¹ ∧
              residueEvNormMinus n (generationMinus (a.input p) n) ≤
              C * (n.factorial : ℝ) * (R ^ n)⁻¹) ∧
          (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n (germPlusRecord (L p) (g p) n) b j) a.base ∧
            AnalyticOnNhd ℂ (fun p => residueMinusComp n (germMinusRecord (L p) (g p) n) b j) a.base) ∧
          (∀ P : GenerationPresentation,
            (∃ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B) ∧
            ∀ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B →
            ∀ p ∈ a.base, ∃ f r : R4Base k → MPt,
              AnalyticAt ℂ f (p,0) ∧ AnalyticAt ℂ r (p,0) ∧
              (∀ᶠ t : R4Base k in 𝓝 (p,0), f (t.1,r t) = t.2 ∧ r (t.1,f t) = t.2) ∧
              ∀ᶠ q in 𝓝 p,
                q ∈ a.base ∧ IsRayObjectT (L q) (B.ray q 1) ∧
                RayRecoversT (B.ray q 1) (B.metric q 1) ∧
                germPlusRecord (L q) (B.metric q 1) = generationPlus (a.input q) ∧
                germMinusRecord (L q) (B.metric q 1) = generationMinus (a.input q) ∧
                IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (B.metric q 1) ∧
                IsFixedMarkIsometryVia (fun x => r (q,x)) (B.metric q 1) (g q) ∧
                ∃ (h : RayHom ι K5Chart) (j : RayHom K5Chart ι),
                  IsRayComparisonT (S q) (B.ray q 1) h ∧
                  IsRayComparisonT (B.ray q 1) (S q) j ∧
                  RayHom.base h =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
                  RayHom.base j =ᶠ[𝓝 (0 : MPt)] (fun x => r (q,x))) ∧
          Nonempty (SameSourceAnalyticRequest P a) ∧
          ∀ req : SameSourceAnalyticRequest P a,
            let B := (tracedRootedSourceSelection src).analytic a ha req
            let T := fun p => B.ray p 1
            K ⊆ B.nearby ∧ B.nearby ⊆ a.base ∧
            IsIndependentRayFamilyV4 B.nearby L T ∧
            (∀ p ∈ B.nearby, ∀ b c z i, r4Sees (T p) 0 b c z i →
              AnalyticAt ℂ (fun w : R4Base k × R4Z =>
                r4Alpha (T w.1.1) i (r4Chart T b c i w)) ((p,0),z)) ∧
            (∀ q ∈ B.nearby, IsGeneratedRayAtOne a req.W B q ∧
              ∃ g', RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) g' ∧
                germPlusRecord (L q) (g q) = germPlusRecord (L q) g' ∧
                germMinusRecord (L q) (g q) = germMinusRecord (L q) g') ∧
            ((∀ p ∈ B.nearby, ∀ b c z i, r4Sees (S p) 0 b c z i →
              AnalyticAt ℂ (fun w : R4Base k × R4Z =>
                r4Alpha (S w.1.1) i (r4Chart S b c i w)) ((p,0),z)) →
            let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
              let p := o.1
              let z := o.2
              ∃ (ρ : ℝ) (i : ι) (c e : Bool) (w : R4Z) (j : K5Chart)
                (g g' : GenerationParam k → MetricField) (f : R4Base k → MPt)
                (F : R4Base k × R4Z → R4Z) (K K' : GenerationParam k × R4Y → R4Y)
                (d u : GenerationParam k × R4Y → ℂ),
                let y := fun q => r4Coord (S q) 0 a b z i
                let M := fun x : GenerationParam k × R4Y => (x.1,K x)
                let N := fun x : GenerationParam k × R4Y => (x.1,K' x)
                let l := (p,y p)
                r < ρ ∧ r4Sees (S p) 0 a b z i ∧ r4Sees (T p) 0 c e w j ∧
                F ((p,0),z) = w ∧ K l = r4Coord (T p) 0 c e w j ∧
                AnalyticOnNhd ℂ f (ball (p,0) r) ∧
                (∀ m n, AnalyticOnNhd ℂ (fun t : R4Base k => g t.1 t.2 m n) (ball (p,0) r) ∧
                  AnalyticOnNhd ℂ (fun t : R4Base k => g' t.1 t.2 m n) (ball (p,0) r)) ∧
                (∀ x ∈ ball l ρ, AnalyticAt ℂ K x ∧ AnalyticAt ℂ d x ∧ AnalyticAt ℂ u x ∧
                  N (M x) = x ∧ r < ‖d x‖ ∧
                  ∀ t : ℂ, d (N (M x)) * ((d x)⁻¹ * t + u x - u (N (M x))) = t) ∧
                (∀ x ∈ ball (M l) ρ, AnalyticAt ℂ N x ∧ AnalyticAt ℂ (d ∘ N) x ∧
                  AnalyticAt ℂ (u ∘ N) x ∧ M (N x) = x ∧ d (N x) ≠ 0 ∧
                  ∀ t : ℂ, (d (N x))⁻¹ * (d (N x) * (t - u (N x))) + u (N x) = t) ∧
                (∀ x ∈ ball l ρ, ∀ t : ℂ, AnalyticAt ℂ
                  (fun y : (GenerationParam k × R4Y) × ℂ => (M y.1,(d y.1)⁻¹ * y.2 + u y.1)) (x,t)) ∧
                (∀ x ∈ ball (M l) ρ, ∀ t : ℂ, AnalyticAt ℂ
                  (fun y : (GenerationParam k × R4Y) × ℂ =>
                    (N y.1,d (N y.1) * (y.2 - u (N y.1)))) (x,t)) ∧
                (∀ z₀ : ℂ, z₀ ^ 2 = d l → ∃ s : GenerationParam k × R4Y → ℂ, s l = z₀ ∧
                  (∀ x ∈ ball l ρ, AnalyticAt ℂ s x ∧ s x ≠ 0 ∧ s x ^ 2 = d x) ∧
                  (∀ x ∈ ball (M l) ρ, AnalyticAt ℂ (fun y => (s (N y))⁻¹) x ∧
                    s (N x) ≠ 0 ∧ (s (N x))⁻¹ ^ 2 = (d (N x))⁻¹) ∧
                  ∀ r : GenerationParam k × R4Y → ℂ, ContinuousAt r l → r l = z₀ →
                    (∀ᶠ x in 𝓝 l, r x ^ 2 = d x) → r =ᶠ[𝓝 l] s) ∧
                (∀ q ∈ ball p r, q ∈ B.nearby ∧ RayRecoversT (S q) (g q) ∧ RayRecoversT (T q) (g' q) ∧
                  IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (g' q) ∧
                  ∃ h : RayHom ι K5Chart, ∃ V W R U, IsRayComparisonT (S q) (T q) h ∧
                    h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
                    IsContactDualTranslation (S q) V R ∧ IsContactDualTranslation (T q) W U ∧
                    (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) ∧
                    (∀ a b z i, r4Sees (T q) 0 a b z i → r4Coord (T q) 0 a b z i ∈ W i) ∧
                    ∃ A : P81SourceComparison,
                      A.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧ y q ∈ A.ray.source ∧
                      (∃ (i' : ι) (j' : K5Chart) (P B Q : P81SourceComparison),
                        IsCalibratedChartTransition (S q) V R i i' P ∧
                        IsProp81ChartComparison (S q) (T q) V R W U h i' j' B ∧
                        IsCalibratedChartTransition (T q) W U j j' Q ∧
                        A = (P.comp B).comp Q.inverse) ∧
                      (∀ᶠ t in 𝓝 (y q), A.ray t = K (q,t) ∧ A.unit t = d (q,t) ∧ A.shift t = u (q,t))) ∧
                (∀ v ∈ ball ((p,(0 : MPt)),z) r,
                  r4Sees (S v.1.1) v.1.2 a b v.2 i ∧
                  r4Sees (T v.1.1) (f v.1) c e (F v) j ∧ AnalyticAt ℂ F v ∧
                  (v.1.1,r4Chart S a b i v) ∈ ball l ρ ∧
                  K (v.1.1,r4Chart S a b i v) =
                    r4Coord (T v.1.1) (f v.1) c e (F v) j)
            ∀ Z : Set R4Z, IsCompact Z →
              let C := K ×ˢ Z
              ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
                (∀ x ∈ C, ∃ u ∈ s, ball x δ ⊆ ball u.val (r u)) ∧
                ∀ u ∈ s, δ < r u ∧ patch a b u.val (r u)) ∧
            (∀ q ∈ B.nearby,
              let W := req.W
              let c := RayHom.base (B.comparison q 1)
              ∃ m : MetricField,
                RayRecoversT (T q) m ∧ IsMarkedEinsteinGerm (L q) m ∧
                germPlusRecord (L q) m = germPlusRecord (L q) (g q) ∧
                germMinusRecord (L q) m = germMinusRecord (L q) (g q) ∧
                IsFixedMarkIsometryVia c m (W.metric q 1) ∧
                (∃ (h : RayHom K5Chart ι) (j : RayHom ι K5Chart),
                  IsRayComparisonT (T q) (S q) h ∧ IsRayComparisonT (S q) (T q) j ∧
                  IsFixedMarkIsometryVia (RayHom.base h) m (g q) ∧
                  IsFixedMarkIsometryVia (RayHom.base j) (g q) m) ∧
                ∀ {ν : Type} [Fintype ν] (D : RayTuple ν) (d : MetricField),
                  IsRayObjectT (L q) D → RayRecoversT D d →
                  germPlusRecord (L q) d = germPlusRecord (L q) (g q) →
                  germMinusRecord (L q) d = germMinusRecord (L q) (g q) →
                  (∃ h : RayHom K5Chart ν, IsRayComparisonT (T q) D h) ∧
                  (∃ j : RayHom ν K5Chart, IsRayComparisonT D (T q) j) ∧
                  ∀ (h : RayHom K5Chart ν) (j : RayHom ν K5Chart),
                    IsRayComparisonT (T q) D h → IsRayComparisonT D (T q) j →
                    (∀ h', IsRayComparisonT (T q) D h' → RayComparisonGermEqT (T q) D h h') ∧
                    (∀ j', IsRayComparisonT D (T q) j' → RayComparisonGermEqT D (T q) j j') ∧
                    IsFixedMarkIsometryVia (RayHom.base h) m d ∧
                    IsFixedMarkIsometryVia (RayHom.base j) d m ∧
                    (RayHom.base j ∘ RayHom.base h) =ᶠ[𝓝 (0 : MPt)] id ∧
                    (RayHom.base h ∘ RayHom.base j) =ᶠ[𝓝 (0 : MPt)] id ∧
                    (∀ f, IsFixedMarkIsometryVia f d (W.metric q 1) →
                      (c ∘ RayHom.base j) =ᶠ[𝓝 (0 : MPt)] f) ∧
                    (∀ r, IsFixedMarkIsometryVia r (W.metric q 1) d →
                      (r ∘ c) =ᶠ[𝓝 (0 : MPt)] RayHom.base h)) ∧
            ∀ {A : Type} [Fintype A] {κ : A → Type} [∀ e, Fintype (κ e)]
              (U₀ : Set (GenerationParam k)) (E : ∀ e, GenerationParam k → RayTuple (κ e)),
              IsOpen U₀ → U₀ ⊆ B.nearby →
              (∀ e, IsIndependentRayFamilyV4 U₀ L (E e)) →
              (∀ e, ∀ q ∈ U₀, ∃ d, RayRecoversT (E e q) d ∧
                germPlusRecord (L q) d = germPlusRecord (L q) (g q) ∧
                germMinusRecord (L q) d = germMinusRecord (L q) (g q)) →
              (∀ p ∈ U₀, ∀ a b z i, r4Sees (S p) 0 a b z i →
                AnalyticAt ℂ (fun w : R4Base k × R4Z =>
                  r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
              (∀ e, ∀ p ∈ U₀, ∀ a b z i, r4Sees (E e p) 0 a b z i →
                AnalyticAt ℂ (fun w : R4Base k × R4Z =>
                  r4Alpha (E e w.1.1) i (r4Chart (E e) a b i w)) ((p,0),z)) →
              let idx : Option A → Type := fun t => t.elim ι κ
              let targets : ∀ t, GenerationParam k → RayTuple (idx t) :=
                Option.rec (motive := fun t => GenerationParam k → RayTuple (idx t)) S E
              let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
                let p := o.1
                let z := o.2
                ∃ (ρ : ℝ) (i : K5Chart) (c b' : (Option A) → Bool) (j : ∀ e, idx e)
                  (f : (Option A) → R4Base k → MPt) (F : (Option A) → R4Base k × R4Z → R4Z)
                  (K K' : (Option A) → GenerationParam k × R4Y → R4Y)
                  (d u : (Option A) → GenerationParam k × R4Y → ℂ),
                let y := fun q => r4Coord (T q) 0 a b z i
                let l := (p,y p)
                let M := fun e (x : GenerationParam k × R4Y) => (x.1,K e x)
                let N := fun e (x : GenerationParam k × R4Y) => (x.1,K' e x)
                let D := ball l ρ
                let E := fun e => M e '' D
                let G := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
                  (M e v.1,((d e v.1)⁻¹ * v.2.1 + u e v.1 * v.2.2,v.2.2))
                let H := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
                  (N e v.1,(d e (N e v.1) * (v.2.1 - u e (N e v.1) * v.2.2),v.2.2))
                let C := fun e t => G t ∘ H e
                let B := fun e t => M t ∘ N e
                let m := fun e t x => d t (N e x) * (d e (N e x))⁻¹
                let s := fun e t x => u t (N e x) - (d t (N e x))⁻¹ * d e (N e x) * u e (N e x)
                r < ρ ∧ r4Sees (T p) 0 a b z i ∧
                (∀ e, IsOpen (E e) ∧ M e l ∈ E e ∧ AnalyticOnNhd ℂ (f e) (ball (p,0) r) ∧
                  (∀ x ∈ D, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧
                    AnalyticAt ℂ (u e) x ∧ r < ‖d e x‖ ∧ N e (M e x) = x ∧
                    ∀ v, AnalyticAt ℂ (G e) (x,v) ∧ H e (G e (x,v)) = (x,v)) ∧
                  ∀ x ∈ E e, AnalyticAt ℂ (N e) x ∧ N e x ∈ D ∧ M e (N e x) = x ∧
                    ∀ v, AnalyticAt ℂ (H e) (x,v) ∧ G e (H e (x,v)) = (x,v)) ∧
                (∀ e t g, ∀ x ∈ E e, B e t x ∈ E t ∧ AnalyticAt ℂ (B e t) x ∧
                  AnalyticAt ℂ (m e t) x ∧ AnalyticAt ℂ (s e t) x ∧ m e t x ≠ 0 ∧
                  B t g (B e t x) = B e g x ∧
                  m e g x = m t g (B e t x) * m e t x ∧
                  s e g x = (m t g (B e t x))⁻¹ * s e t x + s t g (B e t x) ∧
                  ∀ v, AnalyticAt ℂ (C e t) (x,v) ∧
                    C e t (x,v) = (B e t x,((m e t x)⁻¹ * v.1 + s e t x * v.2,v.2)) ∧
                    C e e (x,v) = (x,v) ∧ C t e (C e t (x,v)) = (x,v) ∧
                    C t g (C e t (x,v)) = C e g (x,v)) ∧
                (∀ v ∈ ball ((p,(0 : MPt)),z) r,
                  let x := (v.1.1,r4Chart T a b i v)
                  r4Sees (T v.1.1) v.1.2 a b v.2 i ∧ x ∈ D ∧
                  ∀ e, r4Sees (targets e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e) ∧
                    AnalyticAt ℂ (F e) v ∧
                    K e x = r4Coord (targets e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e)) ∧
                ∀ q ∈ ball p r, q ∈ U₀ ∧ (q,y q) ∈ D ∧
                  ∃ V R, ∃ (W : ∀ e, idx e → Set R4Y) (U : ∀ e, idx e → R4Y → R4V)
                    (h : ∀ e, RayHom K5Chart (idx e)) (P : (Option A) → P81SourceComparison),
                    IsContactDualTranslation (T q) V R ∧
                    (∀ e, IsRayComparisonT (T q) (targets e q) (h e) ∧
                      (h e).1 =ᶠ[𝓝 (0 : MPt)] (fun x => f e (q,x)) ∧
                      IsContactDualTranslation (targets e q) (W e) (U e) ∧
                      (P e).IsContactAffine (r4Alpha (T q) i) (r4Alpha (targets e q) (j e)) ∧
                      ∃ i' j' X Y Z, IsCalibratedChartTransition (T q) V R i i' X ∧
                        IsProp81ChartComparison (T q) (targets e q) V R (W e) (U e) (h e) i' j' Y ∧
                        IsCalibratedChartTransition (targets e q) (W e) (U e) (j e) j' Z ∧
                        P e = (X.comp Y).comp Z.inverse) ∧
                    (∀ᶠ w in 𝓝 (y q), (q,w) ∈ D ∧
                      ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
                        (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w) ∧
                        ∀ t, let A' := (P e).inverse.comp (P t)
                             let x := M e (q,w)
                             x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                             A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x) ∧
                    ∀ X : Set R4Y, IsPreconnected X → y q ∈ X → (∀ w ∈ X, (q,w) ∈ D) →
                      ∀ e t, X ⊆ (P e).ray.source → X ⊆ (P t).ray.source → ∀ w ∈ X,
                        let A' := (P e).inverse.comp (P t)
                        let x := M e (q,w)
                        (P e).ray w = K e (q,w) ∧ (P e).unit w = d e (q,w) ∧
                        (P e).shift w = u e (q,w) ∧
                        x ∈ E e ∧ x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                        A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x ∧
                        ∀ h : ℂ, A'.affine (x.2,h) =
                          ((B e t x).2, (m e t x)⁻¹ * h + s e t x)
              ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ U₀ → IsCompact Z →
                let C := P ×ˢ Z
                ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
                  (∀ x ∈ C, ∃ v ∈ s, ball x δ ⊆ ball v.val (r v)) ∧
                  ∀ v ∈ s, δ < r v ∧ patch a b v.val (r v)) ∧
    -- The scaled negative input, with the marked primed frame fixed.
    (∀ (k : ℕ) (a : GenerationInput k),
        IsGenerationInput a → IsBoundedGenerationInput a →
        ∃ e : GenerationParam (k + 1) ≃L[ℂ] (GenerationParam k × ℂ),
          let b := scaledNegativeInputV1 a e
          IsGenerationInput b ∧ IsBoundedGenerationInput b ∧
          (∀ p ∈ a.base, ∀ t ∈ ball (0 : ℂ) 2,
            e.symm (p,t) ∈ b.base ∧ b.label (e.symm (p,t)) = a.label p ∧
            generationPlus (b.input (e.symm (p,t))) = generationPlus (a.input p) ∧
            generationMinus (b.input (e.symm (p,t))) = fun r => t • generationMinus (a.input p) r) ∧
          (∃ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc) ∧
          ∀ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc →
          ∀ Tc : ℝ, 1 ≤ Tc → Tc < Wc.Tb →
            let W := a.base ×ˢ ball (0 : ℂ) Wc.Tb
            let K := a.retained ×ˢ closedBall (0 : ℂ) Tc
            let Λ := fun q : GenerationParam k × ℂ => q.2 * a.label q.1
            let g := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.metric (e.symm (q.1,t)) q.2
            let E := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.frame (e.symm (q.1,t)) q.2
            let ψ := fun q => linearizedNegWeyl (Λ q) (g q) (E q)
            (∀ q ∈ W, ∀ t ∈ ball (0 : ℂ) 2,
              IsMarkedNormalEinsteinOn (Λ q) (g q t) Wc.radius ∧
              IsRadialFrameOn (g q t) Wc.radius (E q t) ∧
              germPlusRecord (Λ q) (g q t) = (fun r => q.2 • generationPlus (a.input q.1) r) ∧
              germMinusRecord (Λ q) (g q t) = fun r => t • q.2 • generationMinus (a.input q.1) r) ∧
            (∀ B, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) Wc.radius)) ∧
            (∀ q ∈ W,
              (∀ x ∈ ball (0 : Point) Wc.radius, ∀ A B C D : SpinIndex,
                negativeWeylSpinor (Λ q) (g q 0) (E q 0) x A B C D = 0) ∧
              IsNegMasslessOn (g q 0) (E q 0) Wc.radius (ψ q) ∧
              negMasslessFreeRecord (ψ q) = fun r => q.2 • generationMinus (a.input q.1) r) ∧
            ∃ Z : GenerationParam k × ℂ → OrdinaryTuple Bool,
              HasEinsteinRegistrationFamilyV1 W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ Z ∧
              (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) ∧
              ∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
                IsOpen J ∧ a.retained ⊆ J ∧ J ⊆ a.base ∧
                IsOpen O ∧ (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
                AnalyticOnNhd ℂ (fun q : GenerationParam k × (Fin 3 → ℂ) => (Z (q.1,1)).β false true q.2)
                  (J ×ˢ O) ∧
                (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O →
                  ∃ L : ℝ, ∀ p ∈ a.retained, ∀ z ∈ C, ‖(Z (p,1)).β false true z‖ ≤ L) ∧
                ∀ p ∈ J,
                  let A := Z (p,1)
                  O ⊆ A.O false true ∧
                  IsOrdinaryTuple (a.label p) A ∧
                  IsOrdinaryRegisteredObj (a.label p) (a.input p) A ∧
                  IsOriginalInput (ordinaryTupleDecodeInput (a.label p) A) ∧
                  generationPlus (ordinaryTupleDecodeInput (a.label p) A) = generationPlus (a.input p) ∧
                  generationMinus (ordinaryTupleDecodeInput (a.label p) A) = generationMinus (a.input p) ∧
                  OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) ∧
                  OriginalInputEquiv (a.input p) (ordinaryTupleDecodeInput (a.label p) A) ∧
                  OrdinaryTupleComparable A (ordinaryRegister (a.label p) (a.input p)) ∧
                  OrdinaryTupleComparable (ordinaryRegister (a.label p) (a.input p)) A) ∧
    -- Spatial filtration and full finite parameter jets on the registered quotient.
    (∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
        [FiniteDimensional ℂ P] (W K : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
        (E : P → Point → Matrix Index Index ℂ)
        (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ) (Z : P → OrdinaryTuple Bool),
        HasEinsteinRegistrationFamilyV1 W K Λ g ρ E ψ Z →
        ∃ (V : Set P) (R s t r M : ℝ)
          (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
          (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
          (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
          IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < t ∧ 4 * t ≤ s ∧ s ≤ R ∧ R ≤ ρ ∧
          (∀ b a p, H b a p = alphaProj a (Ψ b a (-alphaFree a p.1) p)) ∧
          (∀ b a y z, Γ b a y z = Ψ b a y (alphaSection a z)) ∧
          (∀ a A,
            AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
              (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
            AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
              (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
          (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
            (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))))) ∧
          (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
            (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
          (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
            (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
              {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) ∧
          0 < r ∧ 1 ≤ M ∧ 2 * r ≤ t / 2 ∧ (M + 1) * r ≤ t / 2 ∧ M * r < 1 / 16 ∧
          let U := fun b => e2BufferedUV1 r M (Γ b)
          let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
          let φ := fun b => e2BufferedPhiV1 (H b)
          (∀ b ∈ V, HasFlatCommutingAlpha (g b) (E b) R ∧
            IsShortLeafQuotient (g b) (E b) R r (U b) (O b) (φ b) (Ψ b) (H b) (Γ b)
              (e1QuotientSkyLine (H b))) ∧
          (∀ b ∈ V, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ), Γ b a 0 ![0,0,ζ] = (0,ζ)) ∧
          (∀ a, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ U q.1 a}) ∧
          (∀ a c, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ O q.1 a c} ∧
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 a c q.2)
              {q | q.1 ∈ V ∧ q.2 ∈ O q.1 a c}) ∧
          (∀ G : Bool → Set (P × (Fin 3 → ℂ)), (∀ c, IsOpen (G c)) → ∀ a,
            IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧
              ∃ c, q.2 ∈ O q.1 a c ∧ (q.1, φ q.1 a c q.2) ∈ G c}) ∧
          (∀ a c, ∀ b ∈ V, ∀ x ∈ U b a, ∀ y ∈ U b c,
            ∀ u : ℕ → P × (Fin 3 → ℂ), (∀ n, (u n).1 ∈ V ∧ (u n).2 ∈ O (u n).1 a c) →
            Tendsto u atTop (𝓝 (b,x)) →
            Tendsto (fun n => φ (u n).1 a c (u n).2) atTop (𝓝 y) →
            x ∈ O b a c ∧ φ b a c x = y) ∧
        let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
          {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
        let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
          {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
        ∃ (I : Set P) (ε : ℝ) (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ)),
          K ⊆ I ∧ I ⊆ V ∧ 0 < ε ∧ ε < r / 2 ∧
          IsHoloShortLeafFamily I Λ g ρ E R (r / 2) ε U' O' U_in O_in φ H Γ ∧
            (∀ u ∈ I,
              -- (1a) `P_Z` preserves vanishing order `n`: `I_ℓ^n → m^n`
              (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
                DifferentiableOn ℂ b ((O' u) false true) →
                e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
                e1FieldVanishes n (e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) b)) ∧
              -- (1b) `K_Z` preserves vanishing order `n`: `m^n → I_ℓ^n` (and hence finite-jet determination)
              (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
                R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ →
                e1FieldVanishes n ψ →
                e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
                  (e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ)) ∧
              (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
                R ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g u) (E u) ρ' ψ₁ → IsNegMasslessOn (g u) (E u) ρ' ψ₂ →
                e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
                e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
                  (fun z => e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₁ z - e1PenroseInverse (g u) (E u) (φ u) (Γ u) ψ₂ z)) ∧
              -- (1c) §(E u).4 `e1CoboundaryCochain` preserves vanishing order `n`: `I_ℓ^n → I_ℓ^n`
              (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
                DifferentiableOn ℂ b ((O' u) false true) →
                e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
                ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
                  (e1CoboundaryCochain (g u) (E u) (H u) (Γ u) b a)) ∧
              -- (1d) Vanishing-order implications via `iteratedFDeriv` and directional ray derivatives
              (∀ (n : ℕ) (r_a : ℝ) (f : Point → ℂ), 0 < r_a → AnalyticOnNhd ℂ f (ball (0 : Point) r_a) →
                ((∀ k < n, iteratedFDeriv ℂ k f 0 = 0) → e1SpatialVanishes n f) ∧
                (e1SpatialVanishes n f → ∀ v : Point, ∀ k < n,
                  iteratedDeriv k (fun t : ℂ => f (t • v)) 0 = 0)) ∧
              (∀ (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ), IsOpen S →
                (∀ ζ ∈ S, AnalyticAt ℂ f ![0, 0, ζ]) →
                e1LineNormalVanishesOn n S f →
                ∀ ζ ∈ S, ∀ w : Fin 2 → ℂ, ∀ k < n,
                  iteratedDeriv k (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 = 0)) ∧
            (
              -- (2a) Joint holomorphy of parallel frame `t_a^{(1)}, t_a` and `lam_Z`
              ((∀ a : Bool,
                  AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                    e1ParallelFactor1 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                    (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a)) ∧
                  AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                    e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) a q.2.1 q.2.2)
                    (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                  e1QuotientLineTrans (g q.1) (E q.1) (φ q.1) (Γ q.1) q.2)
                  (I ×ˢ O_in)) ∧
              -- (2b) Joint holomorphy of `e1SplitNorm`, `u_a`, and `K_Z` for holomorphic field families
              (∀ (ρ' : ℝ) (ψ : P → Point → (Fin 4 → SpinIndex) → ℂ),
                R ≤ ρ' → ρ' ≤ ρ →
                (∀ p ∈ I, IsNegMasslessOn (g p) (E p) ρ' (ψ p)) →
                (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
                (∀ a A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
                    e1SplitNorm (g q.1) (E q.1) (ψ q.1) a A q.2)
                    (I ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
                (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
                    e1RadialPrimitive (g q.1) (E q.1) (Γ q.1) (ψ q.1) a q.2.1 q.2.2)
                    (I ×ˢ (ball (0 : Fin 2 → ℂ) (2 * (r / 2)) ×ˢ U_in a))) ∧
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                  e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
                  (I ×ˢ O_in)) ∧
              -- (2c) Joint holomorphy of `P_Z` and uniform compact domain/bound for §E.4 kernel coboundary
              (∀ (b : P → (Fin 3 → ℂ) → ℂ),
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                ∀ B, AnalyticOnNhd ℂ (fun q : P × Point =>
                  e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2 B)
                  (I ×ˢ ball (0 : Point) ε)) ∧
              (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
                ∃ (W₀ : Set P) (δ' C_cob : ℝ),
                  IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧ 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
                  (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
                  ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                    (∀ p ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                      e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
                    (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                      e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
                      (W₀ ×ˢ e1QuotientBox δ' (11 / 10 : ℝ))) ∧
                    (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
                      φ p false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
                      b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                          e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
                        e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
                    (∀ M : ℝ, 0 ≤ M →
                      (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ',
                        ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
                        ‖b p (H p false (x, ζ))‖ ≤ M) →
                      ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
                        ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M)) ∧
              -- (2d) Uniform holomorphic-family left-inverse `K_Z[p](P_Z[p](b p)) - b p = δ_Z v_p` with uniform bounds
              (∀ K_P : Set P, IsCompact K_P → K_P ⊆ I →
                ∃ (W₀ : Set P) (O_shrunk : Set (Fin 3 → ℂ)) (δ'' C_d C_b : ℝ),
                  IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ I ∧
                  IsOpen O_shrunk ∧ O_shrunk ⊆ O_in ∧
                  0 < δ'' ∧ δ'' < ε ∧ 0 < C_d ∧ 0 < C_b ∧
                  (∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a) ∧
                  (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                    φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk) ∧
                  ∀ (b : P → (Fin 3 → ℂ) → ℂ),
                    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                    let KPb : P → (Fin 3 → ℂ) → ℂ := fun p =>
                      e1PenroseInverse (g p) (E p) (φ p) (Γ p)
                        (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
                    let d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
                    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₀ ×ˢ O_shrunk) ∧
                    (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
                      e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (d q.1) a q.2)
                      (W₀ ×ˢ e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
                    (∀ p ∈ W₀, ∀ z ∈ O' p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                      φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
                      KPb p z - b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
                          e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) true (φ p false true z) -
                        e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) false z) ∧
                    (∀ M : ℝ, 0 ≤ M →
                      (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ'',
                        ∀ ζ : ℂ, (50 / 41 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 50 / 41 →
                        ‖d p (H p false (x, ζ))‖ ≤ M) →
                      ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
                        ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_d * M) ∧
                    (∀ M : ℝ, 0 ≤ M →
                      (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) (ε / 2),
                        ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
                        ‖b p (H p false (x, ζ))‖ ≤ M) →
                      ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
                        ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_b * M))) ∧
            (
              (∀ (p : P), p ∈ I → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
                (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                ∀ x ∈ ball (0 : Point) ε, ∀ B,
                  h5JetEq N p
                    (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B)
                    (fun u => e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B)) ∧
              (∀ (p : P), p ∈ I → ∀ (N : ℕ) (ρ' : ℝ) (ψ ξ : P → Point → (Fin 4 → SpinIndex) → ℂ),
                R ≤ ρ' → ρ' ≤ ρ →
                (∀ u ∈ I, IsNegMasslessOn (g u) (E u) ρ' (ψ u) ∧ IsNegMasslessOn (g u) (E u) ρ' (ξ u)) →
                (∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ') ∧
                  AnalyticOnNhd ℂ (fun q : P × Point => ξ q.1 q.2 B) (I ×ˢ ball (0 : Point) ρ')) →
                (∀ x ∈ ball (0 : Point) ρ', ∀ B, h5JetEq N p (fun u => ψ u x B) (fun u => ξ u x B)) →
                ∀ z ∈ O_in,
                  h5JetEq N p
                    (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ψ u) z)
                    (fun u => e1PenroseInverse (g u) (E u) (φ u) (Γ u) (ξ u) z)) ∧
              ∀ K : Set P, IsCompact K → K ⊆ I →
                ∃ (W : Set P) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < δ ∧ δ < ε ∧
                  (∀ a, e1QuotientBox δ (11/10) ⊆ U_in a) ∧
                  ∀ (p : P), p ∈ W → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
                    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
                    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
                    (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                      e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B = 0) →
                    (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
                      e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B = 0) →
                    (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
                    ∀ a : Bool, ∀ z ∈ e1QuotientBox δ (11/10),
                      h5JetEq N p
                        (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (b u) a z)
                        (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (c u) a z)) ∧
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O_in) ∧
            AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O_in) ∧
            (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O_in →
              ∃ L : ℝ, ∀ p ∈ K, ∀ z ∈ C, ‖(Z p).β false true z‖ ≤ L) ∧
            ∀ p ∈ I,
              let A := Z p
              A.U = U' p ∧ A.O = O' p ∧ A.φ = φ p ∧ A.ℓ = e1QuotientSkyLine (H p) ∧
              A.lam = e1TwoChartBundleTrans (g p) (E p) (φ p) (Γ p) ∧
              A.β = e1TwoChartCocycle (g p) (E p) (φ p) (Γ p)
                (e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)) ∧
              IsNormalizedQuotientOrdinary (Λ p) (g p) ρ (E p) R (r/2) ε
                A.U A.O A.φ (H p) (Γ p) A.aK A.τ A.β A.κ ∧
              IsOrdinaryTuple (Λ p) A ∧
              (∀ a, ∀ z ∈ A.U a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
                let t₁ := e1ParallelFactor1 (g p) (E p) (Γ p) a y z
                let q := Γ p a y z
                let dH := fderiv ℂ (H p a) q
                (∀ w : Point × ℂ, t₁ ^ 2 * alphaThetaForm (g p) (E p) a q w = A.τ a z (dH w)) ∧
                ∀ w₀ w₁ w₂ : Point × ℂ,
                  t₁ ^ 4 * alphaThreeForm (g p) (E p) a q w₀ w₁ w₂ =
                    A.aK a z * (Matrix.of ![dH w₀,dH w₁,dH w₂]).det) ∧
              (∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
                e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (A.β false true) x B = ψ p x B) ∧
              (∀ n : ℕ, e1FieldVanishes n (ψ p) →
                e1LineNormalVanishesOn n {ζ : ℂ | (4/3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4/3} (A.β false true)) ∧
              IsOrdinaryDecodedRecords (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ
                (germPlusRecord (Λ p) (g p)) (negMasslessFreeRecord (ψ p)) ∧
              IsOriginalInput (ordinaryTupleDecodeInput (Λ p) A) ∧
              generationPlus (ordinaryTupleDecodeInput (Λ p) A) = germPlusRecord (Λ p) (g p) ∧
              generationMinus (ordinaryTupleDecodeInput (Λ p) A) = negMasslessFreeRecord (ψ p) ∧
              ∀ a : OriginalInputRep, IsOriginalInput a →
                germPlusRecord (Λ p) (g p) = generationPlus a →
                negMasslessFreeRecord (ψ p) = generationMinus a →
                IsOrdinaryRegisteredObj (Λ p) a A ∧
                OriginalInputEquiv (ordinaryTupleDecodeInput (Λ p) A) a ∧
                OriginalInputEquiv a (ordinaryTupleDecodeInput (Λ p) A) ∧
                OrdinaryTupleComparable A (ordinaryRegister (Λ p) a) ∧
                OrdinaryTupleComparable (ordinaryRegister (Λ p) a) A) ∧
    -- Integrable projective distributions in marked radial frames.
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
        (W K : Set P) (g : P → MetricField),
        IsOpen W → IsCompact K → K.Nonempty → K ⊆ W →
        let Charts := fun (ρ : ℝ) (E : P → Point → Matrix Index Index ℂ) =>
          ∃ (V : Set P) (R s t r M : ℝ)
            (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
            (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
            (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
            IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < t ∧ 4 * t ≤ s ∧ s ≤ R ∧ R ≤ ρ ∧
            (∀ b a p, H b a p = alphaProj a (Ψ b a (-alphaFree a p.1) p)) ∧
            (∀ b a y z, Γ b a y z = Ψ b a y (alphaSection a z)) ∧
            (∀ a A,
              AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaFieldNorm (g q.1) (E q.1) a A q.2)
                (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4)) ∧
              AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => alphaRelConn (g q.1) (E q.1) a A q.2)
                (V ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) ∧
            (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
              (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))))) ∧
            (∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
              (V ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) ∧
            (∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
              (V ×ˢ (ball (0 : Fin 2 → ℂ) s ×ˢ
                {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2}))) ∧
            0 < r ∧ 1 ≤ M ∧ 2 * r ≤ t / 2 ∧ (M + 1) * r ≤ t / 2 ∧ M * r < 1 / 16 ∧
            let U := fun b => e2BufferedUV1 r M (Γ b)
            let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
            let φ := fun b => e2BufferedPhiV1 (H b)
            (∀ b ∈ V, (0 < R ∧
              ∀ a : Bool, ∀ z : Point × ℂ, z.1 ∈ ball (0 : Point) R → z.2 ∈ ball (0 : ℂ) 4 →
                (alphaFreeMinor (E b) a z).det ≠ 0 ∧
                (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm (g b) (E b) a A) z ∧
                  alphaFree a (alphaFieldNorm (g b) (E b) a A z).1 = Pi.single A 1) ∧
                VectorField.lieBracket ℂ (alphaFieldNorm (g b) (E b) a 0)
                  (alphaFieldNorm (g b) (E b) a 1) z = 0) ∧
              IsShortLeafQuotient (g b) (E b) R r (U b) (O b) (φ b) (Ψ b) (H b) (Γ b)
                (e1QuotientSkyLine (H b))) ∧
            (∀ b ∈ V, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ), Γ b a 0 ![0,0,ζ] = (0,ζ)) ∧
            (∀ a, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ U q.1 a}) ∧
            (∀ a c, IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ O q.1 a c} ∧
              AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 a c q.2)
                {q | q.1 ∈ V ∧ q.2 ∈ O q.1 a c}) ∧
            (∀ G : Bool → Set (P × (Fin 3 → ℂ)), (∀ c, IsOpen (G c)) → ∀ a,
              IsOpen {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧
                ∃ c, q.2 ∈ O q.1 a c ∧ (q.1, φ q.1 a c q.2) ∈ G c}) ∧
            (∀ a c, ∀ b ∈ V, ∀ x ∈ U b a, ∀ y ∈ U b c,
              ∀ u : ℕ → P × (Fin 3 → ℂ), (∀ n, (u n).1 ∈ V ∧ (u n).2 ∈ O (u n).1 a c) →
              Tendsto u atTop (𝓝 (b,x)) →
              Tendsto (fun n => φ (u n).1 a c (u n).2) atTop (𝓝 y) →
              x ∈ O b a c ∧ φ b a c x = y)
        (∀ (ρ : ℝ) (E : P → Point → Matrix Index Index ℂ),
        (∀ p ∈ W,
          (0 < ρ ∧ ∀ x ∈ ball (0 : Point) ρ, (g p x).det ≠ 0) ∧
          IsRadialFrameOn (g p) ρ (E p) ∧
          ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
            let X := alphaFieldNorm (g p) (E p) a
            ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z =
              c • X 0 z + d • X 1 z) →
        (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
        (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
        Charts ρ E) ∧
        ∀ ρ M : ℝ, 0 < ρ →
          (∀ p ∈ W, g p 0 = metric) →
          (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball 0 ρ)) →
          (∀ p ∈ W, ∀ z ∈ ball (0 : Point) ρ, (∀ a b, g p z a b = g p z b a) ∧
            (g p z).det ≠ 0 ∧ ∀ a b, ‖g p z a b‖ ≤ M ∧ ‖(g p z)⁻¹ a b‖ ≤ M) →
          (∀ p ∈ W, ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
            ∀ F, IsRadialFrameOn (g p) δ F →
            ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
              let X := alphaFieldNorm (g p) F a
              ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z = c • X 0 z + d • X 1 z) →
          ∃ (δ : ℝ) (E : P → Point → Matrix Index Index ℂ), 0 < δ ∧ δ ≤ ρ ∧
            (∀ p ∈ W, IsRadialFrameOn (g p) δ (E p)) ∧
            (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball 0 δ)) ∧
            Charts δ E) ∧
    -- Calibrated projective coordinates and root on the full pencil.
    (∀ {ι κ : Type} {l : ℂ} (S : RayTuple ι) (T : RayTuple κ)
        (h : RayHom ι κ) V W R U,
        IsRayObjectT l S → IsRayObjectT l T → IsRayComparisonT S T h →
        IsContactDualTranslation S V R → IsContactDualTranslation T W U →
        ∀ i j i' j' P B Q,
          IsCalibratedChartTransition S V R i i' P →
          IsProp81ChartComparison S T V R W U h i' j' B →
          IsCalibratedChartTransition T W U j j' Q →
          let A := (P.comp B).comp Q.inverse
          ∀ z ∈ A.ray.source,
          let w := A.ray z
          let d := A.unit z
          let u := A.shift z
          let J := (r4G T j j' w)⁻¹ * (h.2.2.2.2.2 i' j' (P.ray z) * r4G S i i' z)
          let L := fun v : ℂ × ℂ => (d⁻¹ * v.1 + u * v.2, v.2)
          let M := fun v : ℂ × ℂ => (d * (v.1 - u * v.2), v.2)
          let X := fun v : ℂ × ℂ => v.2 • r4Y S i z + v.1 • R i z
          let Y := fun v : ℂ × ℂ => v.2 • r4Y T j w + v.1 • U j w
          d ≠ 0 ∧ J.det ≠ 0 ∧ J.transpose * r4H T j w * J = r4H S i z ∧
          J.mulVec (r4I S i z) = r4I T j w ∧
          J⁻¹.mulVec (r4I T j w) = r4I S i z ∧
          bundleForm (r4H S i z) (r4I S i z) (r4I S i z) = -l / 3 ∧
          bundleForm (r4H T j w) (r4I T j w) (r4I T j w) = -l / 3 ∧
          (∀ v, M (L v) = v ∧ L (M v) = v ∧
            (∀ c : ℂ, L (c • v) = c • L v ∧ M (c • v) = c • M v) ∧
            (v ≠ 0 → L v ≠ 0 ∧ M v ≠ 0 ∧ X v ≠ 0 ∧ Y v ≠ 0) ∧
            J.mulVec (X v) = Y (L v) ∧ J⁻¹.mulVec (Y v) = X (M v) ∧
            bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
            bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2) ∧
          ∀ s t : ℂ → ℂ, s 0 ≠ 0 →
            (∀ᶠ a in 𝓝 (0 : ℂ), DifferentiableAt ℂ s a ∧ DifferentiableAt ℂ t a ∧
              s a * deriv t a - t a * deriv s a = 1) →
            let τ := fun a => t a / s a
            let τ' := fun a => (L (t a,s a)).1 / (L (t a,s a)).2
            (∀ᶠ a in 𝓝 (0 : ℂ), deriv τ a = (s a ^ 2)⁻¹ ∧
              d * deriv τ' a = (s a ^ 2)⁻¹ ∧
              bundleForm (r4H T j w) (r4I T j w) (Y (L (t a,s a))) = s a) ∧
            ∀ σ : ℂ → ℂ, ContinuousAt σ 0 → σ 0 = s 0 →
              (∀ᶠ a in 𝓝 (0 : ℂ), σ a ^ 2 = (d * deriv τ' a)⁻¹) → σ =ᶠ[𝓝 0] s) ∧
    -- Coherence on a finite collection of ray pencils.
    (∀ {ι A : Type} [Fintype ι] [Fintype A] {κ : A → Type} [∀ e, Fintype (κ e)]
        {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
        (S : GenerationParam k → RayTuple ι) (T : ∀ e, GenerationParam k → RayTuple (κ e)),
        IsIndependentRayFamilyV4 Ω L S → (∀ e, IsIndependentRayFamilyV4 Ω L (T e)) →
        (∀ p ∈ Ω, ∀ a b z i, r4Sees (S p) 0 a b z i →
          AnalyticAt ℂ (fun w : R4Base k × R4Z =>
            r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
        (∀ e, ∀ p ∈ Ω, ∀ a b z i, r4Sees (T e p) 0 a b z i →
          AnalyticAt ℂ (fun w : R4Base k × R4Z =>
            r4Alpha (T e w.1.1) i (r4Chart (T e) a b i w)) ((p,0),z)) →
        (∀ e, ∀ q ∈ Ω, (∃ h : RayHom ι (κ e), IsRayComparisonT (S q) (T e q) h) ∨
          ∃ g g', RayRecoversT (S q) g ∧ RayRecoversT (T e q) g' ∧
            germPlusRecord (L q) g = germPlusRecord (L q) g' ∧
            germMinusRecord (L q) g = germMinusRecord (L q) g') →
        let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
          let p := o.1
          let z := o.2
          ∃ (ρ : ℝ) (i : ι) (c b' : A → Bool) (j : ∀ e, κ e)
            (f : A → R4Base k → MPt) (F : A → R4Base k × R4Z → R4Z)
            (K K' : A → GenerationParam k × R4Y → R4Y)
            (d u : A → GenerationParam k × R4Y → ℂ),
          let y := fun q => r4Coord (S q) 0 a b z i
          let l := (p,y p)
          let M := fun e (x : GenerationParam k × R4Y) => (x.1,K e x)
          let N := fun e (x : GenerationParam k × R4Y) => (x.1,K' e x)
          let D := ball l ρ
          let E := fun e => M e '' D
          let G := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
            (M e v.1,((d e v.1)⁻¹ * v.2.1 + u e v.1 * v.2.2,v.2.2))
          let H := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
            (N e v.1,(d e (N e v.1) * (v.2.1 - u e (N e v.1) * v.2.2),v.2.2))
          let C := fun e t => G t ∘ H e
          let B := fun e t => M t ∘ N e
          let m := fun e t x => d t (N e x) * (d e (N e x))⁻¹
          let s := fun e t x => u t (N e x) - (d t (N e x))⁻¹ * d e (N e x) * u e (N e x)
          r < ρ ∧ r4Sees (S p) 0 a b z i ∧
          (∀ e, IsOpen (E e) ∧ M e l ∈ E e ∧ AnalyticOnNhd ℂ (f e) (ball (p,0) r) ∧
            (∀ x ∈ D, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧
              AnalyticAt ℂ (u e) x ∧ r < ‖d e x‖ ∧ N e (M e x) = x ∧
              ∀ v, AnalyticAt ℂ (G e) (x,v) ∧ H e (G e (x,v)) = (x,v)) ∧
            ∀ x ∈ E e, AnalyticAt ℂ (N e) x ∧ N e x ∈ D ∧ M e (N e x) = x ∧
              ∀ v, AnalyticAt ℂ (H e) (x,v) ∧ G e (H e (x,v)) = (x,v)) ∧
          (∀ e t g, ∀ x ∈ E e, B e t x ∈ E t ∧ AnalyticAt ℂ (B e t) x ∧
            AnalyticAt ℂ (m e t) x ∧ AnalyticAt ℂ (s e t) x ∧ m e t x ≠ 0 ∧
            B t g (B e t x) = B e g x ∧
            m e g x = m t g (B e t x) * m e t x ∧
            s e g x = (m t g (B e t x))⁻¹ * s e t x + s t g (B e t x) ∧
            ∀ v, AnalyticAt ℂ (C e t) (x,v) ∧
              C e t (x,v) = (B e t x,((m e t x)⁻¹ * v.1 + s e t x * v.2,v.2)) ∧
              C e e (x,v) = (x,v) ∧ C t e (C e t (x,v)) = (x,v) ∧
              C t g (C e t (x,v)) = C e g (x,v)) ∧
          (∀ v ∈ ball ((p,(0 : MPt)),z) r,
            let x := (v.1.1,r4Chart S a b i v)
            r4Sees (S v.1.1) v.1.2 a b v.2 i ∧ x ∈ D ∧
            ∀ e, r4Sees (T e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e) ∧
              AnalyticAt ℂ (F e) v ∧
              K e x = r4Coord (T e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e)) ∧
          ∀ q ∈ ball p r, q ∈ Ω ∧ (q,y q) ∈ D ∧
            ∃ V R, ∃ (W : ∀ e, κ e → Set R4Y) (U : ∀ e, κ e → R4Y → R4V)
              (h : ∀ e, RayHom ι (κ e)) (P : A → P81SourceComparison),
              IsContactDualTranslation (S q) V R ∧
              (∀ e, IsRayComparisonT (S q) (T e q) (h e) ∧
                (h e).1 =ᶠ[𝓝 (0 : MPt)] (fun x => f e (q,x)) ∧
                IsContactDualTranslation (T e q) (W e) (U e) ∧
                (P e).IsContactAffine (r4Alpha (S q) i) (r4Alpha (T e q) (j e)) ∧
                ∃ i' j' X Y Z, IsCalibratedChartTransition (S q) V R i i' X ∧
                  IsProp81ChartComparison (S q) (T e q) V R (W e) (U e) (h e) i' j' Y ∧
                  IsCalibratedChartTransition (T e q) (W e) (U e) (j e) j' Z ∧
                  P e = (X.comp Y).comp Z.inverse) ∧
              ∀ᶠ w in 𝓝 (y q), (q,w) ∈ D ∧
                ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
                  (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w) ∧
                  ∀ t, let A' := (P e).inverse.comp (P t)
                       let x := M e (q,w)
                       x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                       A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x
        ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ Ω → IsCompact Z →
          let C := P ×ˢ Z
          ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
            (∀ x ∈ C, ∃ v ∈ s, ball x δ ⊆ ball v.val (r v)) ∧
            ∀ v ∈ s, δ < r v ∧ patch a b v.val (r v)) ∧
    -- Taylor reduction of the actual inverse defect.
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
        (I : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
        (E : P → Point → Matrix Index Index ℂ)
        (R₀ r ε : ℝ)
        (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
        (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
        (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
        IsHoloShortLeafFamily I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
        let kp := fun (b : P → (Fin 3 → ℂ) → ℂ) (p : P) =>
          e1PenroseInverse (g p) (E p) (φ p) (Γ p) (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
        let ret := fun b p z => kp b p z - b p z
        let split := fun b (a : Bool) (u : P) =>
          e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (ret b u) a
        let admissible := fun (b : P → (Fin 3 → ℂ) → ℂ) =>
          AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in)
        ∀ K : Set P, IsCompact K → K ⊆ I →
          ∃ (W : Set P) (d : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < d ∧ d < ε ∧
            (∀ a, e1QuotientBox d (11/10) ⊆ U_in a) ∧
            (∀ b, admissible b →
              (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => split b a w.1 w.2)
                (W ×ˢ e1QuotientBox d (11/10))) ∧
              ∀ u ∈ W, ∀ z ∈ O u false true, z ∈ e1QuotientBox d (11/10) →
                φ u false true z ∈ e1QuotientBox d (11/10) →
                ret b u z = e1QuotientLineTrans (g u) (E u) (φ u) (Γ u) z ^ 6 *
                  split b true u (φ u false true z) - split b false u z) ∧
            ∀ p ∈ W, ∀ (N : ℕ) b c, admissible b → admissible c →
            (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
            ∀ z : P → (Fin 3 → ℂ), AnalyticAt ℂ z p → z p ∈ e1QuotientBox d (11/10) →
              (∀ a, h5JetEq N p (fun u => split b a u (z u)) (fun u => split c a u (z u))) ∧
              (z p ∈ O_in → φ p false true (z p) ∈ e1QuotientBox d (11/10) →
                h5JetEq N p (fun u => ret b u (z u)) (fun u => ret c u (z u)) ∧
                h5JetEq N p (fun u => kp b u (z u)) (fun u => kp c u (z u)))) ∧
    -- Agreement with the ordinary atlas and the specified local maps.
    (∀ {ι : Type} {Λ₀ : ℂ} (Z : OrdinaryTuple Bool) (W : OrdinaryTuple ι)
        (H : Bool → Point × ℂ → Fin 3 → ℂ) (X : Point → Point)
        (σ : Bool → Point × ℂ → ℂ)
        (Y : Bool → (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
        (D : Bool → ι → Set (Fin 3 → ℂ))
        (N d : Bool → ι → (Fin 3 → ℂ) → ℂ),
        IsOrdinaryTuple Λ₀ Z → IsOrdinaryTuple Λ₀ W → Z.ℓ = e1QuotientSkyLine H →
        let c := fun z : ℂ => (![0,0,z] : Fin 3 → ℂ)
        let F := fun a i y => atlasCoord W.φ (Y a y) i
        (∀ a (z : ℂ), ‖z‖ ≤ 1 → H a (0,z) = c z ∧ ContinuousAt (H a) (0,z) ∧
          Y a (c z) = W.ℓ 0 a z ∧ (∃ i, c z ∈ D a i) ∧
          ∀ᶠ u in 𝓝 ((0 : Point),z), ‖u.2‖ ≤ 1 →
            AtlasSame W.O W.φ (Y a (H a u)) (W.ℓ (X u.1) a (σ a u))) →
        (∀ a i, IsOpen (D a i) ∧ ∀ y ∈ D a i, AtlasInChart W.O (Y a y) i) →
        (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i →
          Z.κ a z a = N a i (c z) * W.κ a z i ∧
          ∃ I : (Fin 3 → ℂ) → (Fin 3 → ℂ),
            (∀ᶠ w in 𝓝 (F a i (c z)), DifferentiableAt ℂ I w ∧ F a i (I w) = w) ∧
            ∀ᶠ y in 𝓝 (c z), I (F a i y) = y ∧ y ∈ Z.U a ∧
              DifferentiableAt ℂ (F a i) y ∧ DifferentiableAt ℂ (N a i) y ∧
              DifferentiableAt ℂ (d a i) y ∧ N a i y ≠ 0 ∧
              W.aK i (F a i y) * (transJac (F a i) y).det = N a i y ^ 4 * Z.aK a y ∧
              ∀ w, W.τ i (F a i y) (fderiv ℂ (F a i) y w) = N a i y ^ 2 * Z.τ a y w) →
        (∀ a i j (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i → c z ∈ D a j →
          ∀ᶠ y in 𝓝 (c z), N a j y = W.lam i j (F a i y) * N a i y ∧
            0 - N a i y ^ 6 * W.β i j (F a i y) = d a j y - d a i y) →
        (∀ z : ℂ, ‖z‖ = 1 → ∀ i j, c z ∈ D false i → c z⁻¹ ∈ D true j →
          ∀ᶠ y in 𝓝 (c z), let w := Z.φ false true y
            F false i y ∈ W.O i j ∧ W.φ i j (F false i y) = F true j w ∧
            N true j w * Z.lam false true y = W.lam i j (F false i y) * N false i y ∧
            Z.β false true y - N false i y ^ 6 * W.β i j (F false i y) =
              Z.lam false true y ^ 6 * d true j w - d false i y) →
        let f := fun p : Bool × (Fin 3 → ℂ) => Y p.1 p.2
        ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
          (g : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
          (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
          IsAtlasNbhd Z.U Z.O Z.φ V {p | ∃ a z, p = Z.ℓ 0 a z} ∧
          IsAtlasNbhd W.U W.O W.φ V' {p | ∃ a z, p = W.ℓ 0 a z} ∧
          IsAtlasMapOn Z.O Z.φ W.O W.φ V f ∧ IsAtlasMapOn W.O W.φ Z.O Z.φ V' g ∧
          (∀ p q, AtlasMapsTo Z.O Z.φ W.O W.φ V f p q ↔ AtlasMapsTo W.O W.φ Z.O Z.φ V' g q p) ∧
          (∀ᶠ x in 𝓝 (0 : Point), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a z,
            AtlasMapsTo Z.O Z.φ W.O W.φ V f (Z.ℓ x a z) (W.ℓ (X x) (r a z).1 (r a z).2)) ∧
          (∀ a z, AtlasMapsTo Z.O Z.φ W.O W.φ V f (Z.ℓ 0 a z) (W.ℓ 0 a z)) ∧
          (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i →
            (∀ᶠ y in 𝓝 (c z), y ∈ V a ∧ L a i y = N a i y ∧ v a i y = d a i y) ∧
            ∀ I : (Fin 3 → ℂ) → (Fin 3 → ℂ), ContinuousAt I (F a i (c z)) →
              I (F a i (c z)) = c z → (∀ᶠ w in 𝓝 (F a i (c z)), F a i (I w) = w) →
              ∀ᶠ w in 𝓝 (F a i (c z)), w ∈ V' i ∧ AtlasSame Z.O Z.φ (g (i,w)) (a,I w) ∧
                L a i (I w) = N a i (I w) ∧ v a i (I w) = d a i (I w)) ∧
          let U := fun a i => {y | y ∈ V a ∧ AtlasInChart W.O (Y a y) i}
          (∀ a i, IsOpen (U a i) ∧ DifferentiableOn ℂ (F a i) (U a i) ∧
            DifferentiableOn ℂ (L a i) (U a i) ∧ DifferentiableOn ℂ (v a i) (U a i) ∧
            ∀ y ∈ U a i, L a i y ≠ 0 ∧
              W.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * Z.aK a y ∧
              ∀ w, W.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * Z.τ a y w) ∧
          (∀ a b i j y w, y ∈ U a i → w ∈ U b j → AtlasSame Z.O Z.φ (a,y) (b,w) →
            L b j w * Z.lam a b y = W.lam i j (F a i y) * L a i y ∧
            Z.β a b y - L a i y ^ 6 * W.β i j (F a i y) = Z.lam a b y ^ 6 * v b j w - v a i y) ∧
          ∀ a z b i, AtlasInChart Z.O (Z.ℓ 0 a z) b → atlasCoord Z.φ (Z.ℓ 0 a z) b ∈ U b i →
            AtlasInChart W.O (W.ℓ 0 a z) i →
            Z.κ a z b = L b i (atlasCoord Z.φ (Z.ℓ 0 a z) b) * W.κ a z i) ∧
    -- A single operator bound on compact parameter and angular parents.
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
        (W : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
        (E : P → Point → Matrix Index Index ℂ)
        (R₀ r ε : ℝ)
        (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
        (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
        (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
        IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
        ∀ K : Set P, IsCompact K → K ⊆ W →
        ∀ Z : Set (Fin 3 → ℂ), IsCompact Z → Z ⊆ O_in →
        ∃ (W₀ : Set P) (r₁ C : ℝ), IsOpen W₀ ∧ K ⊆ W₀ ∧ W₀ ⊆ W ∧
          0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
          ∀ p ∈ W₀, ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
            R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn (g p) (E p) ρ' ψ →
            let b := e1PenroseInverse (g p) (E p) (φ p) (Γ p) ψ
            AnalyticOnNhd ℂ b (O p false true) ∧
            (∀ x ∈ ball (0 : Point) ε, ∀ B, e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) b x B = ψ x B) ∧
            ∀ M₀ M₁ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ →
              (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
                ‖ψ x B‖ ≤ M₀ ∧ (‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁ ∨
                  ∀ A A', ‖e1FrameCovDeriv (g p) (E p) ψ x A A' B‖ ≤ M₁)) →
              ∀ z ∈ Z, ‖b z‖ ≤ C * (M₀ + M₁)) ∧
    -- Nested-window comparison on common standard cones.
    (∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (S : Set E) (Z : α → Set F1QuadricPt) (o : α)
        (I : α → F1ConeCoverIdx) (V : α → Set H3ModQ) (anchor : α → F1QuadricPt)
        (A B : E → α → α → F1QuadricPt → Set H3ModQ)
        (τ υ : E → α → α → F1QuadricPt → OpModSec → OpModSec)
        (R Q J : E → α → α → F1QuadricPt → ℂ) (u v : E → α → F1QuadricPt → ℂ)
        (σ : E → F1QuadricPt) (x y : E → α → ℂ),
        let U := fun i => f1SkyConeSet ∩ Z i
        let W := h1SymbolCone
        let p := fun i => h1RootOpMarkV1 (I i)
        let read := fun i z w => opModPrincipal 0 w (p i z).1 (p i z).2
        let lead := fun (F : E → α → α → F1QuadricPt → OpModSec → OpModSec) s i j z =>
          read i z (F s i j z opModGen0)
        let e := lead τ
        let f := lead υ
        let semi := fun X Y r t φ F =>
          h4IsOpModSemiOn (h3Tube X r t) (W X) (W Y) h4GermStdModAct h4GermStdModAct φ F
        let localHom := fun (D : α → OpModSec → OpModSec) =>
          ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
            ∃ r t, 0 < r ∧ 0 < t ∧ semi X X r t id (D i)
        let glue := fun (T H : E → α → α → F1QuadricPt → OpModSec → OpModSec)
            s (D : α → OpModSec → OpModSec) =>
          ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (A s i j z)) w →
            opModEqOn (W (B s i j z)) (D i (T s i j z w)) (H s i j z (D j w))
        let carries := fun s (D : α → OpModSec → OpModSec) =>
          ∀ i, σ s ∈ U i → read i (σ s) (D i (opModSmul (x s i) opModGen0)) = y s i
        let framed := fun (L : E → α → α → F1QuadricPt → ℂ) (w : E → α → ℂ) =>
          (∀ s ∈ S, ∀ i, σ s ∈ U i → w s i ≠ 0 ∧ AnalyticAt ℂ (fun a => w a i) s) ∧
          ∀ s ∈ S, ∀ i j, σ s ∈ U i ∩ U j → w s i = L s i j (σ s) * w s j
        let roots := fun (L H : E → α → α → F1QuadricPt → ℂ)
            (g : E → α → F1QuadricPt → ℂ) =>
          (∀ s ∈ S, ∀ i, ∀ z ∈ U i, g s i z ≠ 0 ∧ AnalyticAt ℂ (fun a => g a i z) s) ∧
          (∀ s ∈ S, ∀ i j, ContinuousOn (L s i j) (U i ∩ U j) ∧
            (∀ z ∈ U i ∩ U j, L s i j z ≠ 0 ∧
              L s i j z * g s j z = H s i j z * g s i z ∧
              H s i j z ^ 2 * g s i z ^ 2 = J s i j z * g s j z ^ 2) ∧
            ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, H s i j z * H s j k z = H s i k z) ∧
          ∀ i j, ∀ z ∈ U i ∩ U j, ContinuousOn (fun s => L s i j z) S
        let eqMap := fun (D F : α → OpModSec → OpModSec) =>
          ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
            ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (D i w) (F i w)
        IsOpen S →
        (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsPreconnected (U i) ∧
          IsOpen (V i) ∧ IsPreconnected (V i) ∧
          ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (I i) ∧ p i z ∈ W (V i)) →
        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
        AnalyticOnNhd ℂ σ S → MapsTo σ S f1SkyConeSet →
        framed e x → framed f y → roots e R u → roots f Q v →
        (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
          let X := A s i j z
          let Y := B s i j z
          let T := τ s i j z
          IsOpen X ∧ IsPreconnected X ∧ X ⊆ V j ∧ p j z ∈ W X ∧
          IsOpen Y ∧ IsPreconnected Y ∧ Y ⊆ V i ∧ p i z ∈ W Y ∧
          ∃ r t φ, 0 < r ∧ 0 < t ∧
            semi X Y r t φ T ∧ semi X Y r t φ (υ s i j z) ∧
            ((∃ b c ψ K, 0 < b ∧ 0 < c ∧ semi Y X b c ψ K ∧
              (∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (K (T w)) w) ∧
              (∀ d w, opModIsAnalytic d (W Y) w → opModEqOn (W Y) (T (K w)) w)) ∨
            (∃ (Y' : Set H3ModQ) (b c : ℝ), IsOpen Y' ∧ Y ⊆ Y' ∧ 0 < b ∧ 0 < c ∧
              (∀ d P, f1ZIsAnalytic d (h3Tube X r t) P → f1ZIsAnalytic d (h3Tube Y' b c) (φ P)) ∧
              semi X Y' r t φ (υ s i j z) ∧
              ∀ F : OpModSec → OpModSec, semi X Y' r t φ F →
                opModPrincipal 0 (F opModGen0) (p i z).1 1 = e s i j z →
                ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W Y) (F w) (T w)))) →
        ∃ (b : E → α → ℂ) (k : E → ℂ),
          let raw := fun s i z => b s i * u s i z / v s i z
          let scale := fun s i => k s * b s i
          let G := fun s i => opModSmul (b s i)
          let N := fun s i => opModSmul (scale s i)
          let M := fun s i => opModSmul (scale s i)⁻¹
          (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧
            AnalyticOnNhd ℂ (fun s => scale s i) S ∧
            ∀ z ∈ U i, AnalyticOnNhd ℂ (fun s => raw s i z) S) ∧
          AnalyticOnNhd ℂ k S ∧
          (∀ s ∈ S, b s o = 1 ∧ k s ≠ 0 ∧
            (∀ i, b s i ^ 2 = 1 ∧ scale s i ≠ 0 ∧
              (∀ z ∈ U i, raw s i z ^ 2 * v s i z ^ 2 = u s i z ^ 2) ∧
              (∀ z ∈ U i, ∀ j, z ∈ U j →
                raw s i z * R s i j z = Q s i j z * raw s j z) ∧
              (σ s ∈ U i → scale s i * x s i = y s i ∧
                (scale s i ^ 2 = 1 ↔ y s i ^ 2 = x s i ^ 2))) ∧
            localHom (G s) ∧ glue τ υ s (G s) ∧
            localHom (N s) ∧ localHom (M s) ∧ glue τ υ s (N s) ∧ glue υ τ s (M s) ∧
            carries s (N s) ∧ (∀ i w, M s i (N s i w) = w ∧ N s i (M s i w) = w) ∧
            (∀ D, localHom D → glue τ υ s D →
              ∃! l : ℂ, eqMap D (fun i w => opModSmul l (N s i w))) ∧
            (∀ D, localHom D → glue τ υ s D → carries s D → eqMap D (N s))) ∧
          (∀ D : E → α → OpModSec → OpModSec,
            (∀ s ∈ S, localHom (D s) ∧ glue τ υ s (D s)) →
            AnalyticOnNhd ℂ (fun s => read o (anchor o) (D s o opModGen0)) S →
            ∃ l : E → ℂ, AnalyticOnNhd ℂ l S ∧
              ∀ s ∈ S, eqMap (D s) (fun i w => opModSmul (l s) (N s i w))) ∧
          ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
            ∀ d w, h4JointModuleFamilyV1 S X d w →
            h4JointModuleFamilyV1 S X d (fun s => N s i (w s)) ∧
            h4JointModuleFamilyV1 S X d (fun s => M s i (w s)) ∧
            ∀ D F : E → α → OpModSec → OpModSec,
              (∀ s ∈ S, localHom (D s) ∧ glue τ υ s (D s) ∧ carries s (D s) ∧
                localHom (F s) ∧ ∀ d' w', opModIsAnalytic d' (W X) w' →
                  opModEqOn (W X) (F s i (D s i w')) w') →
              h4JointModuleFamilyV1 S X d (fun s => D s i (w s)) ∧
              h4JointModuleFamilyV1 S X d (fun s => F s i (w s)) ∧
              ∀ r n, ∀ z ∈ S ×ˢ h3ConeDom X,
                h5JetEq n z (fun p : E × H3ModPt => opModToH3Form d (D p.1 i (w p.1)) r p.2.1 p.2.2)
                  (fun p => opModToH3Form d (N p.1 i (w p.1)) r p.2.1 p.2.2) ∧
                h5JetEq n z (fun p : E × H3ModPt => opModToH3Form d (F p.1 i (w p.1)) r p.2.1 p.2.2)
                  (fun p => opModToH3Form d (M p.1 i (w p.1)) r p.2.1 p.2.2)) ∧
    -- Relative overlap comparisons in the same initial angular chart.
    (∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
        (O : D → IndependentOperatorTuple ι) (i : ι)
        (a b : H3JointVertexV5 (D × MPt)) (μ0 : D × MPt) (q0 : H3ModQ),
        H3VertexRealizesV5 O i a → H3VertexRealizesV5 O i b →
        μ0 ∈ a.W → μ0 ∈ b.W → q0 ∈ a.V → q0 ∈ b.V →
        let Φ := fun μ z => b.r μ (a.f μ z)
        let ΦInv := fun μ z => a.r μ (b.f μ z)
        let ψ := fun μ P => a.up μ (b.down μ P)
        let ψInv := fun μ P => b.up μ (a.down μ P)
        let lam := fun μ (q : H3ModQ) => (Φ μ (![0,q 0,q 1], ![1,0,0])).2 0
        ∃ (Ω_μ : Set (D × MPt)) (R r : ℝ),
          let V_src := ball q0 R
          let V_tgt := ball q0 r
          IsOpen Ω_μ ∧ μ0 ∈ Ω_μ ∧ 0 < R ∧ 0 < r ∧ Ω_μ ⊆ a.W ∩ b.W ∧
          h3Tube V_tgt r r ⊆ h3Tube a.V a.z a.θ ∧
          h3Tube V_src R R ⊆ h3Tube b.V b.z b.θ ∧
          (∀ μ ∈ Ω_μ, ∀ z ∈ h3Tube V_tgt r r, a.f μ z = b.f μ (Φ μ z)) ∧
          (∀ μ ∈ Ω_μ, ∀ z ∈ h3Tube V_src R R, ΦInv μ z ∈ h3Tube V_tgt r r →
            b.f μ z = a.f μ (ΦInv μ z)) ∧
          AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => Φ p.1 p.2)
            (Ω_μ ×ˢ h3Tube V_tgt r r) ∧
          AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => ΦInv p.1 p.2)
            (Ω_μ ×ˢ h3Tube V_src R R) ∧
          AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt) ∧
          (∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt, q ∈ V_src ∧ lam μ q ≠ 0) ∧
        (∀ μ ∈ Ω_μ,
          Set.MapsTo (Φ μ) (h3Tube V_tgt r r) (h3Tube V_src R R) ∧
          (∀ pt ∈ h3Tube V_tgt r r, ΦInv μ (Φ μ pt) = pt) ∧
          (∀ pt ∈ h3Tube V_tgt r r, ∀ c : ℂ, c ≠ 0 →
            Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
          (∀ pt ∈ h3Tube V_tgt r r, ∀ v : F1PhasePt,
            ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
              ∑ a : Fin 3, pt.2 a * v.1 a) ∧
          (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
            Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, q 0, q 1], ![lam μ q * t, 0, 0]))) ∧
        (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src R R) (h3Tube V_tgt r r) (ψ μ) (Φ μ)) ∧
        (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_tgt r r) (h3Tube V_src R R) (ψInv μ) (ΦInv μ)) ∧
        (∀ μ ∈ Ω_μ, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
          Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
          (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
          (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) ∧
        (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : (D × MPt) → F1ZSym),
          IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
          (∀ μ ∈ B, Set.MapsTo (Φ μ) V2 V1) →
          h2FamilyIsAnalytic m B V1 P → h2FamilyIsAnalytic m B V2 (fun μ => ψ μ (P μ))) ∧
        (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : (D × MPt) → F1ZSym),
          IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
          (∀ μ ∈ B, Set.MapsTo (ΦInv μ) V1 V2) →
          h2FamilyIsAnalytic m B V2 Q → h2FamilyIsAnalytic m B V1 (fun μ => ψInv μ (Q μ))) ∧
        ∃ (Ω' : Set (D × MPt)) (V_t' V_s' V₀ : Set H3ModQ) (rZ' rTh' sZ sTh ρ : ℝ)
          (τ τInv : (D × MPt) → OpModSec → OpModSec),
          IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
          IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
          IsOpen V_s' ∧ IsPreconnected V_s' ∧ q0 ∈ V_s' ∧ V_s' ⊆ V_src ∧
          0 < rZ' ∧ rZ' ≤ r ∧ 0 < rTh' ∧ rTh' ≤ r ∧
          0 < sZ ∧ sZ ≤ R ∧ 0 < sTh ∧ sTh ≤ R ∧
          IsOpen V₀ ∧ IsPreconnected V₀ ∧ q0 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
          0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
          (∀ μ ∈ Ω',
            Set.MapsTo id V_s' V_t' ∧
            Set.MapsTo (ΦInv μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
            (∀ p ∈ h3Tube V_s' sZ sTh, Φ μ (ΦInv μ p) = p) ∧
            Set.MapsTo id V₀ V_s' ∧
            Set.MapsTo (Φ μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
            (∀ pt ∈ h1SymbolCone V_t',
              opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = 1) ∧
            (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
              opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
            (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
              opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
              IsOpen V1 → V1 ⊆ V_src → IsOpen V2 → V2 ⊆ V_t' →
              0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
              0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
              Set.MapsTo id V2 V1 →
              Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
              let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
              let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
              h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ)) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
              IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
              0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
              0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
              Set.MapsTo id V1 V2 →
              Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
              let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
              let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
              h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                h4GermStdModAct h4GermStdModAct (ψInv μ) (τInv μ)) ∧
            (∀ (V1 V2 : Set H3ModQ),
              IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
              Set.MapsTo id V2 V1 → Set.MapsTo id V1 V2 →
              let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
              let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
              (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
              (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
            (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
              IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
              Set.MapsTo id Vk₀ Vi → Set.MapsTo id Vi₀ Vk₀ →
              ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
          (∀ B, IsOpen B → B ⊆ Ω' →
            ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
              IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
              0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
              0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
              ((∀ μ ∈ B, Set.MapsTo id V2 V1) →
                (∀ μ ∈ B, Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                  h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
              ((∀ μ ∈ B, Set.MapsTo id V1 V2) →
                (∀ μ ∈ B, Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                  h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
          (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
            h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
          (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
            h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ)))) ∧
    -- Transport of the actual optical coefficient on incident rays.
    (let root := fun {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField) (s : MPt → ℂ) =>
        ContinuousAt s 0 ∧ s 0 = C.e0 ∧
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart C.O (C.Q x a b z) i →
          ∀ v w, fderiv ℂ (fun y : MPt × R4Z => atlasCoord C.phi (C.Q y.1 a b y.2) i)
            (x,z) (v,w) = 0 →
          ∀ u, C.beta0 * s x ^ 2 * affineVerticalPairing C x a b z i v w u = metricPair (g x) v u
      let lift := fun {ι : Type} (S : RayTuple ι) (C : CalibratedAffineTuple ι) (g : MetricField) =>
        RayRecoversT S g ∧ CalibratedAffineRecovers C g ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
        C.phi = r4Phi S ∧ C.alpha = r4Alpha S ∧ C.c = r4C S ∧
        (∀ a b z, C.Q 0 a b z = r4Q S 0 a b z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasSame (r4O S) (r4Phi S) (C.Q x a b z) (r4Q S x a b z)) ∧
        root C g (fun _ => 1) ∧ ∀ s, root C g s → s =ᶠ[𝓝 0] (fun _ => 1)
      ∀ {l : ℂ} {ι : Type} [Fintype ι] (S : RayTuple ι), IsRayObjectT l S →
        ∃ (C : CalibratedAffineTuple ι) (g : MetricField), IsCalibratedAffineObject l C ∧ lift S C g ∧
        ∀ {κ : Type} [Fintype κ] (T : RayTuple κ), IsRayObjectT l T →
        ∃ (D : CalibratedAffineTuple κ) (g' : MetricField), IsCalibratedAffineObject l D ∧ lift T D g' ∧
        ∀ h : RayHom ι κ, IsRayComparisonT S T h →
          IsFixedMarkIsometryVia h.1 g g' ∧
          (∀ s t, root C g s → root D g' t → (t ∘ h.1) =ᶠ[𝓝 0] s) ∧
          ∀ V W R U, IsContactDualTranslation S V R → IsContactDualTranslation T W U →
          ∀ i j i' j' P B Q,
            IsCalibratedChartTransition S V R i i' P →
            IsProp81ChartComparison S T V R W U h i' j' B →
            IsCalibratedChartTransition T W U j j' Q →
            let A := (P.comp B).comp Q.inverse
            ∀ a₀ b₀ z₀, r4Sees S 0 a₀ b₀ z₀ i →
            let y := r4Coord S 0 a₀ b₀ z₀ i
            y ∈ A.ray.source →
            ∃ N ∈ 𝓝 (0 : MPt), ∀ᶠ z in 𝓝 y, z ∈ A.ray.source ∧
              let w := A.ray z
              let d := A.unit z
              let u := A.shift z
              let J := (r4G T j j' w)⁻¹ * (h.2.2.2.2.2 i' j' (P.ray z) * r4G S i i' z)
              let X := fun v : R4Z => v.2 • r4Y S i z + v.1 • R i z
              let Y := fun v : R4Z => v.2 • r4Y T j w + v.1 • U j w
              let L := fun v : R4Z => (d⁻¹ * v.1 + u * v.2,v.2)
              d ≠ 0 ∧ J.mulVec (r4I S i z) = r4I T j w ∧
              (∀ v, J.mulVec (X v) = Y (L v) ∧
                bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
                bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2) ∧
              ∀ a b γ ζ E F O G, IsTangentSkyGraph C.O C.phi C.alpha C.Q i z a b γ ζ E F O G →
              let τ := fun t => C.tau (γ t) a b (ζ t) i
              let τ' := fun t => d⁻¹ * τ t + u
              ∀ p ∈ O, γ p ∈ N →
                (∀ᶠ t in 𝓝 p, r4Sees S (γ t) a b (ζ t) i ∧ r4Coord S (γ t) a b (ζ t) i = z ∧
                  ∃ c b' Z, r4Sees T (h.1 (γ t)) c b' Z j ∧ r4Coord T (h.1 (γ t)) c b' Z j = w ∧
                    AtlasInChart D.O (D.Q (h.1 (γ t)) c b' Z) j ∧ D.tau (h.1 (γ t)) c b' Z j = τ' t) ∧
                AnalyticAt ℂ τ p ∧ deriv τ p ≠ 0 ∧
                (∀ f g, IsRayOpticalSolution (opticalPotential G) O f →
                  IsRayOpticalSolution (opticalPotential G) O g →
                  f p ≠ 0 → f p * deriv g p - deriv f p * g p ≠ 0 →
                  let r := fun t => g t / f t
                  IsProjectiveAffineExtension τ r p ∧ IsProjectiveAffineExtension τ' r p ∧
                  ∃ t₀ v₀ b₀ : ℂ, v₀ ≠ 0 ∧
                    (∀ᶠ t in 𝓝 p, 1 - b₀ * (r t - r p) ≠ 0 ∧
                      τ t = p57ProjectiveJet t₀ v₀ b₀ (r t - r p)) ∧
                    let M := p57ProjectiveJetMatrix t₀ v₀ b₀
                    let M' := p57ProjectiveJetMatrix (d⁻¹ * t₀ + u) (d⁻¹ * v₀) b₀
                    M.det ≠ 0 ∧ M'.det ≠ 0 ∧ M' = !![d⁻¹,u;0,1] * M) ∧
                ∀ e : ℂ, e ^ 2 * deriv τ p = 1 →
                  ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ p ∧ σ p = e ∧
                    (∀ᶠ t in 𝓝 p, σ t ≠ 0 ∧ σ t ^ 2 * deriv τ t = 1 ∧
                      σ t ^ 2 * (d * deriv τ' t) = 1 ∧
                      iteratedDeriv 2 σ t + opticalPotential G t * σ t = 0 ∧
                      iteratedDeriv 2 (fun x => σ x * τ x) t + opticalPotential G t * (σ t * τ t) = 0 ∧
                      σ t * deriv (fun x => σ x * τ x) t - deriv σ t * (σ t * τ t) = 1 ∧
                      J.mulVec (X (σ t * τ t,σ t)) = Y (σ t * τ' t,σ t) ∧
                      bundleForm (r4H T j w) (r4I T j w) (Y (σ t * τ' t,σ t)) = σ t) ∧
                    ∀ s : ℂ → ℂ, ContinuousAt s p → s p = e →
                      (∀ᶠ t in 𝓝 p, s t ^ 2 * (d * deriv τ' t) = 1) → s =ᶠ[𝓝 p] σ) ∧
    -- The uniform reverse transform for registered backgrounds.
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
        (I : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
        (E : P → Point → Matrix Index Index ℂ)
        (R₀ r ε : ℝ)
        (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
        (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
        (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
        IsHoloShortLeafFamily I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
        let kp := fun (p : P) (b : (Fin 3 → ℂ) → ℂ) =>
          e1PenroseInverse (g p) (E p) (φ p) (Γ p) (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) b)
        let ret := fun p b z => kp p b z - b z
        let v := fun p b => e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (ret p b)
        let cob := fun p b z => e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
          v p b true (φ p false true z) - v p b false z
        let admissible := fun (b : P → (Fin 3 → ℂ) → ℂ) =>
          AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in)
        ∀ K : Set P, IsCompact K → K ⊆ I →
          ∃ (W : Set P) (R : Set (Fin 3 → ℂ)) (d C : ℝ),
            IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ I ∧
            IsOpen R ∧ R ⊆ O_in ∧ 0 < d ∧ d < ε ∧ 0 < C ∧
            let Q := e1QuotientBox d (21/20)
            (∀ a, closure Q ⊆ U_in a) ∧
            (∀ p ∈ W, ∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q → z ∈ R) ∧
            (∀ p ∈ W, ∀ b, AnalyticOnNhd ℂ b O_in →
              AnalyticOnNhd ℂ (kp p b) R ∧
              (∀ a, AnalyticOnNhd ℂ (v p b a) Q) ∧
              (∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q → ret p b z = cob p b z) ∧
              (∃ B : ℝ, 0 < B ∧ ∀ a, ∀ z ∈ Q, ‖v p b a z‖ ≤ B) ∧
              ∀ M : ℝ, 0 ≤ M → (∀ z ∈ O_in, ‖b z‖ ≤ M) →
                ∀ a, ∀ z ∈ Q, ‖v p b a z‖ ≤ C * M) ∧
            (∀ b, admissible b →
              AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => kp w.1 (b w.1) w.2) (W ×ˢ R) ∧
              (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => v w.1 (b w.1) a w.2)
                (closure W ×ˢ closure Q)) ∧
              (∀ p ∈ W, ∀ z ∈ O p false true, z ∈ Q → φ p false true z ∈ Q →
                ret p (b p) z = cob p (b p) z) ∧
              ∃ B : ℝ, 0 < B ∧ ∀ p ∈ closure W, ∀ a, ∀ z ∈ closure Q, ‖v p (b p) a z‖ ≤ B) ∧
            ∀ p ∈ W, ∀ (N : ℕ) b c, admissible b → admissible c →
              (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
              ∀ z z' : P → (Fin 3 → ℂ), h5JetEq N p z z' → z p ∈ Q →
                (∀ a, h5JetEq N p (fun u => v u (b u) a (z u)) (fun u => v u (c u) a (z' u))) ∧
                (z p ∈ O p false true → φ p false true (z p) ∈ Q →
                  h5JetEq N p (fun u => kp u (b u) (z u)) (fun u => kp u (c u) (z' u)) ∧
                  h5JetEq N p (fun u => ret u (b u) (z u)) (fun u => ret u (c u) (z' u)) ∧
                  h5JetEq N p (fun u => ret u (b u) (z u)) (fun u => cob u (c u) (z' u)))) ∧
    -- Framed holomorphic comparison from the two actual symbols.
    (∀ {E D ι α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        [NormedAddCommGroup D] [NormedSpace ℂ D]
        (S : Set E) (O : D → IndependentOperatorTuple ι) (p : E → D × MPt)
        (o : α) (Z : α → Set F1QuadricPt) (q : α → F1QuadricPt → H3ModQ)
        (lab : α → ι) (N : α → H3JointVertexV5 (D × MPt)) (A : E → α → H3FibreWindowV5)
        (Q : E → α → α → F1QuadricPt → OpModSec → OpModSec) (J : E → α → α → H3ModQ → ℂ),
        let U := fun i => f1SkyConeSet ∩ Z i
        let Y := fun s => O (p s).1
        let x := fun s => (p s).2
        let rep := fun s i j => (A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back opModGen0))
        let sym := fun s i j z => opModPrincipal 0 (rep s i j) (q i z 0,q i z 1) 1
        let c := fun s i j z => h3FibreRatioV5 (Y s) (x s) (lab i) (lab j) (A s i) (A s j)
          (J s i j) (q i z)
        let solves := fun s (b : α → ℂ) =>
          ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
        IsOpen S →
        (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
        (∀ i, ContinuousOn (q i) (U i)) →
        (∀ s ∈ S, let Y := Y s
          IsHoloAtlas 5 Y.UY Y.OY Y.phiY ∧
          IsSkyChartCompatible Y.OY Y.phiY (Y.Q (x s)) ∧
          f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
            (opClassicalSymbolMap Y.phiY Y.cY) ∧
          (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
            (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) ∧
          (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
            AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) ∧
          (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
            AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
            f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) ∧
          OpIsLocallyStandardModuleAtV2 Y (x s) ∧
          (∀ i, H3FibreWindowFitsV5 O (p s) (lab i) (N i) (A s i) ∧ ∀ z ∈ U i, q i z ∈ (A s i).V) ∧
          (∀ i j, ∀ z ∈ U i ∩ U j,
            h3FibreMoveV5 Y (lab i) (lab j) (q i z) = q j z ∧
            H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) (Q s i j z) (J s i j)) ∧
          ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
            opModPrincipal 0 (Q s i j z (Q s j k z opModGen0)) (q i z 0,q i z 1) 1 = J s i k (q i z)) →
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => sym s i j z) S ∧
          AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S) →
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
        (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
        ∀ f g : E → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
          (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
          ∃ b : E → α → ℂ,
            (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
            ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
              (∀ t, solves s t → t o * f s = g s → t = b s) ∧
              (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
              ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                let u := q i z
                let w := h3FibreMoveV5 (Y s) (lab i) (lab j) u
                ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                  ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                    IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                    let Wi := h1SymbolCone X
                    let Wj := h1SymbolCone W
                    OpModOvPair (Y s) (x s) (lab i) (lab j) Wj Wi ∧
                    OpModOvPair (Y s) (x s) (lab j) (lab i) Wi Wj ∧
                    (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                    ∀ d v, opModIsAnalytic d Wj v →
                      opModEqOn Wi
                        (opModSmul (b s i) ((A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back v))))
                        (Q' (opModSmul (b s j) v))) ∧
    -- One retained tile on every nonempty pair of the finite refinement.
    (∀ {E β J : Type} [NormedAddCommGroup E] {M : ℕ}
        (index : Fin M → β) (angle : Fin M → P1P1Chart)
        (core : Fin M → Set (E × H3ModQ)) (η : ℝ)
        (left right : J → β) (L : J → Set (E × H3ModQ))
        (keep : ∀ e, Finset ↥(L e)) (window : ∀ e, ↥(L e) → Set (E × H3ModQ)) (t : ℝ),
        let meets := fun (γ : P1P1Chart) w (i : Fin M) (u : H3ModQ) =>
          P1P1Same γ.1 γ.2 w (angle i).1 (angle i).2 (u 0,u 1)
        let pair := fun (i j : Fin M) => {p : E × H3ModQ | p ∈ core i ∧
          ∃ y : H3ModQ, (p.1,y) ∈ core j ∧ meets (angle i) (p.2 0,p.2 1) j y}
        0 < η → (∀ i, IsCompact (core i)) → 0 < t →
        (∀ i j, ∀ p ∈ pair i j, ∃ e, left e = index i ∧ right e = index j ∧
          p ∈ L e ∧ ∃ v ∈ keep e, closedBall p t ⊆ window e v) →
        ∃ (n : ℕ) (ref : Fin n → Fin M) (K : Fin n → Set (E × H3ModQ)) (ρ : ℝ),
          let sub := fun (a b : Fin n) => {p : E × H3ModQ | p ∈ K a ∧
            ∃ y : H3ModQ, (p.1,y) ∈ K b ∧ meets (angle (ref a)) (p.2 0,p.2 1) (ref b) y}
          0 < ρ ∧ ρ ≤ η ∧
          (∀ a, IsCompact (K a) ∧ K a ⊆ core (ref a) ∧
            ∀ p ∈ K a, ∀ q ∈ K a, dist p q + ρ < t) ∧
          (∀ i, ∀ p ∈ core i, ∃ a, ref a = i ∧ p ∈ K a ∧
            closedBall p ρ ∩ core i ⊆ K a ∧ (closedBall p η ⊆ core i → closedBall p ρ ⊆ K a)) ∧
          (∀ a b, IsCompact (sub a b) ∧ sub a b ⊆ pair (ref a) (ref b)) ∧
          (∀ i j, ∀ p ∈ pair i j, ∃ a b, ref a = i ∧ ref b = j ∧ p ∈ sub a b) ∧
          ∃ pick : ∀ a b, (sub a b).Nonempty → Σ e, ↥(keep e),
            ∀ a b h,
              let z := pick a b h
              left z.1 = index (ref a) ∧ right z.1 = index (ref b) ∧
              (∃ p ∈ sub a b, p ∈ L z.1 ∧ closedBall p t ⊆ window z.1 z.2.val) ∧
              ∀ x ∈ K a, closedBall x ρ ⊆ window z.1 z.2.val) ∧
    -- Actual frame and simultaneous effective comparison on holomorphic presentations.
    (∀ {E D ι α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        [NormedAddCommGroup D] [NormedSpace ℂ D]
        (S : Set E) (O : D → IndependentOperatorTuple ι) (p : E → D × MPt)
        (o : α) (Z : α → Set F1QuadricPt) (q : α → F1QuadricPt → H3ModQ)
        (lab : α → ι) (N : α → H3JointVertexV5 (D × MPt)) (A : E → α → H3FibreWindowV5)
        (Q : E → α → α → F1QuadricPt → OpModSec → OpModSec) (J : E → α → α → H3ModQ → ℂ),
        let U := fun i => f1SkyConeSet ∩ Z i
        let Y := fun s => O (p s).1
        let x := fun s => (p s).2
        let rep := fun s i j => (A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back opModGen0))
        let sym := fun s i j z => opModPrincipal 0 (rep s i j) (q i z 0,q i z 1) 1
        let c := fun s i j z => h3FibreRatioV5 (Y s) (x s) (lab i) (lab j) (A s i) (A s j)
          (J s i j) (q i z)
        let solves := fun s (b : α → ℂ) =>
          ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
        IsOpen S →
        (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
        (∀ i, ContinuousOn (q i) (U i)) →
        (∀ s ∈ S, let Y := Y s
          IsHoloAtlas 5 Y.UY Y.OY Y.phiY ∧
          IsSkyChartCompatible Y.OY Y.phiY (Y.Q (x s)) ∧
          f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
            (opClassicalSymbolMap Y.phiY Y.cY) ∧
          (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
            (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) ∧
          (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
            AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) ∧
          (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
            AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
            f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) ∧
          OpIsLocallyStandardModuleAtV2 Y (x s) ∧
          (∀ i, H3FibreWindowFitsV5 O (p s) (lab i) (N i) (A s i) ∧ ∀ z ∈ U i, q i z ∈ (A s i).V) ∧
          (∀ i j, ∀ z ∈ U i ∩ U j,
            h3FibreMoveV5 Y (lab i) (lab j) (q i z) = q j z ∧
            H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) (Q s i j z) (J s i j)) ∧
          ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
            opModPrincipal 0 (Q s i j z (Q s j k z opModGen0)) (q i z 0,q i z 1) 1 = J s i k (q i z)) →
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S) →
        let Loc := fun i (B : Set E) V =>
          ∀ d v, h4JointModuleFamilyV1 B V d v →
            h4JointModuleFamilyV1 B V d (fun s => (A s i).read (v s)) ∧
            h4JointModuleFamilyV1 B V d (fun s => (A s i).back (v s))
        (∀ i j, ∀ z ∈ U i ∩ U j, ∀ s ∈ S,
          ∃ (B : Set E) (X W : Set H3ModQ), s ∈ B ∧ q i z ∈ X ∧ Loc i B X ∧
            h4JointModuleFamilyV1 B W 0 (fun t => (A t j).back opModGen0) ∧
            ∀ d v, h4JointModuleFamilyV1 B W d v →
              h4JointModuleFamilyV1 B X d (fun t => (Y t).tauMod (x t) (lab i) (lab j) (v t))) →
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => sym s i j z) S) ∧
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
        let I : F1ConeCoverIdx := ((false,false),false)
        let z₀ := f1CalibratedConePt
        let pt := h1RootOpMarkV1 I z₀
        let q₀ := h1ProjectiveAngleV1 pt
        let g₁ := fun s => (Y s).coneLocSys (x s)
        let X₁ := fun s => (Y s).coneFrame (x s)
        ∀ (V : Set H3ModQ)
          (C : H1SlitProjectiveGermLineV1 Y x (lab o) S V (fun s => (A s o).read))
          (C' : H1RelativeProjectiveFrameV1 S V)
          (g₂ : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) (X₂ : E → ℂ),
          z₀ ∈ U o → q o z₀ = q₀ → pt ∈ h1SymbolCone V → q₀ ∈ V →
          g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
          AnalyticOnNhd ℂ X₁ S → AnalyticOnNhd ℂ X₂ S →
          (∀ s ∈ S, X₁ s ≠ 0 ∧ X₂ s ≠ 0) →
          let u := fun s => C.frame.line (s,q₀) 1
          let v := fun s => C'.line (s,q₀) 1
          let f := fun s => X₁ s / u s
          let g := fun s => X₂ s / v s
          AnalyticOnNhd ℂ f S ∧ AnalyticOnNhd ℂ g S ∧
          ∃ (b : E → α → ℂ) (H : E → F1ConeCoverIdx → F1QuadricPt → ℂ),
            let R := fun s i w => opModSmul (b s i) ((A s i).read w)
            let R' := fun s i w => opModSmul (b s i)⁻¹ ((A s i).back w)
            g4IsRelConeLocalSystemIso S g₂ g₁ H ∧
            g4PreservesWholeFrame S (fun _ => I) (fun _ => z₀) X₂ X₁ H ∧
            (∀ H', g4IsRelConeLocalSystemIso S g₂ g₁ H' →
              g4PreservesWholeFrame S (fun _ => I) (fun _ => z₀) X₂ X₁ H' →
              ∀ s ∈ S, ∀ k, ∀ z ∈ f1SkyConeSlitDom k, H' s k z = H s k z) ∧
            (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
            (∀ s (hs : s ∈ S), b s o * f s = g s ∧
              b s o * v s = H s I z₀ * u s ∧
              (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
              (∀ t, solves s t → t o * f s = g s → t = b s) ∧
              (∀ hp : pt ∈ h1SymbolCone V,
                (∃! ξ, h1GermAngularReadV1 C s hs pt hp ξ = X₁ s) ∧
                ∀ ξ : H1RootGermRepV1 (Y s) (x s) (lab o) pt, ξ.W ⊆ h1SymbolCone V →
                  C'.line (s,q₀) (opModPrincipal 0 (R s o ξ.rep.val) pt.1 pt.2) =
                    H s I z₀ * h1GermAngularReadV1 C s hs pt hp (Quot.mk _ ξ) ∧
                  (h1GermAngularReadV1 C s hs pt hp (Quot.mk _ ξ) = X₁ s →
                    C'.line (s,q₀) (opModPrincipal 0 (R s o ξ.rep.val) pt.1 pt.2) = X₂ s)) ∧
              (∀ a t : α → ℂ, (∀ i, a i ≠ 0) →
                (∀ i j, ∀ z ∈ U i ∩ U j, t i * (a i * c s i j z / a j) = t j) →
                t o * (a o * f s) = g s →
                ∀ i w, opModSmul (t i) (opModSmul (a i) ((A s i).read w)) = R s i w) ∧
              ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                let u := q i z
                let w := h3FibreMoveV5 (Y s) (lab i) (lab j) u
                ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                  ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                    IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                    let Wi := h1SymbolCone X
                    let Wj := h1SymbolCone W
                    OpModOvPair (Y s) (x s) (lab i) (lab j) Wj Wi ∧
                    OpModOvPair (Y s) (x s) (lab j) (lab i) Wi Wj ∧
                    (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                    ∀ d v, opModIsAnalytic d Wj v →
                      opModEqOn Wi
                        (opModSmul (b s i) ((A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back v))))
                        (Q' (opModSmul (b s j) v))) ∧
            ∀ i (B : Set E) W, IsOpen B → B ⊆ S → IsOpen W →
              (∀ s ∈ B, W ⊆ (A s i).V) →
              (∀ s ∈ B, ∀ d w, opModIsAnalytic d (h1SymbolCone W) w →
                opModIsAnalytic d (h1SymbolCone W) (R s i w) ∧
                opModIsAnalytic d (h1SymbolCone W) (R' s i w) ∧
                opModEqOn (h1SymbolCone W) (R' s i (R s i w)) w ∧
                opModEqOn (h1SymbolCone W) (R s i (R' s i w)) w) ∧
              (Loc i B W → ∀ d w, h4JointModuleFamilyV1 B W d w →
                let coeff := fun (v : E → OpModSec) r (z : E × H3ModPt) =>
                  opModToH3Form d (v z.1) r z.2.1 z.2.2
                let X := fun s => R s i (w s)
                let Y' := fun s => R' s i (w s)
                h4JointModuleFamilyV1 B W d X ∧ h4JointModuleFamilyV1 B W d Y' ∧
                ∀ r n, ∀ z ∈ B ×ˢ h3ConeDom W,
                  h5JetEq n z (coeff (fun s => R' s i (X s)) r) (coeff w r) ∧
                  h5JetEq n z (coeff (fun s => R s i (Y' s)) r) (coeff w r))) ∧
    -- The same generated family before any finite conditioned diagram is specified.
    (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
          (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
          H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
          K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
          (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
          ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] B) (W : Set B) (r : ℝ) (g₀ : B → MetricField)
            (a : GenerationInput k),
            IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
            0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
            (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
            (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O b)) (g₀ b) ∧
              IsMarkedEinsteinGerm (L b) (g₀ b)) ∧
            IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
            (∀ b, a.label (e.symm b) = L b) ∧
            (∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g₀ b) ∧
              generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g₀ b)) ∧
            ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
              (v : SameSourceOverlapRequest u.Tc) (d : ℝ) (N : ℕ)
              (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
              0 < d ∧
              (∀ r₀ : ℝ, 1 < r₀ → ∃ Δ : ConditionedDiagramData k Empty Empty Empty Empty,
                IsConditionedFiniteDiagram a r₀ Δ) ∧
              ∀ {I J K' M : Type} [Fintype I] [Fintype J] [Fintype K'] [Fintype M]
                (r₀ : ℝ) (Δ : ConditionedDiagramData k I J K' M),
              IsConditionedFiniteDiagram a r₀ Δ →
              ∃ (W' : Set (GenerationParam k)) (Tin : ℝ) (m : ℕ) (γ : Type) (fin : Fintype γ),
              letI := fin
              let a₀ := {a with base := W'}
              let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
              1 < Tin ∧ Tin ≤ r₀ ∧ W' ⊆ a.base ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
              IsConditionedFiniteDiagram a₀ Tin Δ ∧
              (∀ i j l v, IsOpen {z : (GenerationParam k × ℂ) × F1PhasePt |
                z.1 ∈ W' ×ˢ ball (0 : ℂ) Tin ∧ z.2 ∈ (Y z.1.1 z.1.2).O4Op i j l v}) ∧
              ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
                  a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
                IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
                H.base.pointCore = sites ∧ H.param = W' ×ˢ ball (0 : ℂ) Tin ∧
                H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
                let Z := fun b => Y (e.symm b) 1
                (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
                  OpIsLocallyStandardModuleAtV2 (Z b) x ∧ h4HasOrder0SymbolLawAt (Z b) x) ∧
                ∃ (ρ : ℝ) (g₁ : B → MetricField), 0 < ρ ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
                  (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                    CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                    IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                    germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                    germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                    ∃ hp : e.symm b ∈ pick.domain a ha u v,
                      HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
                  ∃ (s : Finset K) (U : K → Set B) (ε : ℝ), 0 < ε ∧
                    (K ⊆ ⋃ t ∈ s, U t) ∧ ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                      IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                      ∃ F G : B × MPt → MPt,
                        (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                          AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                          G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                          ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                            h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                        let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                        (∃ S : Set (B × MPt),
                          IsOpen S ∧ U t ×ˢ ({0} : Set MPt) ⊆ S ∧ S ⊆ U t ×ˢ ball (0 : MPt) ε ∧
                          MapsTo ξ S H.skyParent ∧
                          (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                          AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                          ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                              (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
                            R.flat = H.base.rootAtlas.flat ∘ ξ ∧
                            ∀ c, R.index c = H.base.rootAtlas.index c ∧
                              R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
                              (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
                              (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
                              (∀ p q, (R.line c).frame.relativeSquare (p,q) =
                                (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
                              (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
                              (∀ p ∈ R.X c, ∀ q ∈ R.V c,
                                opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
                              h4JointModuleFamilyV1 (R.X c) (R.V c) 0
                                (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
                              AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                              ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                        ∀ b ∈ closure (U t),
                          let O1 := O b
                          let O2 := Z b
                          let C := opToCalibratedAffine O1
                          let D := opToCalibratedAffine O2
                          let Lam := L b
                          IsFixedMarkIsometryVia (fun x => F (b,x)) (g₀ b) (g₁ b) ∧
                          ∃ (h : CalibratedAffineHom ι (Fin N)) (g : CalibratedAffineHom (Fin N) ι)
                            (R : H4OriginalRootAtEndpointV1 (α := γ) O2 0),
                            h4EndpointKeepsRootAtlasV1 H.base.rootAtlas ((e.symm b, 1), 0) R ∧
                            IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
                            h.base =ᶠ[𝓝 (0 : MPt)] (fun x => F (b,x)) ∧
                            g.base =ᶠ[𝓝 (0 : MPt)] (fun x => G (b,x)) ∧
                            (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                            let rt := fun (_ : MPt) (i : Fin N) (q : H3ModQ) =>
                              (∃ a, (id : Fin N → Fin N) a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
                            ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N × γ)
                                (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
                              h4RootSliceStandardAtV1 Ct ∧ (∀ s, Ct.flat s = R.atlas.flat 0) ∧
                              (∀ i b, Ct.index (i,b) = i) ∧
                              Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
                              ∀ _ : H3OriginAlgebraV4 Lam O1,
                              ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
                                 (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
                                 h4RootSliceStandardAtV1 Cs →
                                 (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
                                 Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
                               ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
                                 (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
                                 (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
                                 (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
                                 (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
                                 (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
                                 (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
                                 let C' := opToCalibratedAffine R1.object
                                 let D' := opToCalibratedAffine R2.object
                                 IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
                                 h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
                                 h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
                                 h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
                                 h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
                                 hTo.base = h.base ∧ hFrom.base = g.base ∧
                                 CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
                                   (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
                                 CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
                                   (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
                                 CalibratedAffineComparisonGermEq C' C'
                                   (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
                                 CalibratedAffineComparisonGermEq D' D'
                                   (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
                                 ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
                                   (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
                                   letI := fa
                                   letI := fb
                                   let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
                                   let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
                                   ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                                     (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                                     (old1 : α' → α) (old2 : β' → (Fin N × γ)),
                                     let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                                       hTo0.symm ▸ N2
                                     let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                                       hFrom0.symm ▸ N1
                                     (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                                     (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                                     (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                                     (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                                     (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                                     h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                                     IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                                     h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                                     h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom) ∧
    -- A conditioned extension with simultaneous root bounds, coordinate coherence and marked comparison.
    (∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
          (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
          (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
          H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
          K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
          (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
          ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] B) (W : Set B) (r : ℝ) (g₀ : B → MetricField)
            (a : GenerationInput k),
            IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
            0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
            (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
            (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O b)) (g₀ b) ∧
              IsMarkedEinsteinGerm (L b) (g₀ b)) ∧
            IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
            (∀ b, a.label (e.symm b) = L b) ∧
            (∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g₀ b) ∧
              generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g₀ b)) ∧
            ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
              (v : SameSourceOverlapRequest u.Tc) (d : ℝ) (N : ℕ)
              (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
              0 < d ∧
              (∀ r₀ : ℝ, 1 < r₀ → ∃ Δ : ConditionedDiagramData k Empty Empty Empty Empty,
                IsConditionedFiniteDiagram a r₀ Δ) ∧
              ∀ {I J K' M : Type} [Fintype I] [Fintype J] [Fintype K'] [Fintype M]
                (r₀ : ℝ) (Δ : ConditionedDiagramData k I J K' M),
              IsConditionedFiniteDiagram a r₀ Δ →
              ∃ (W' : Set (GenerationParam k)) (Tin : ℝ) (m : ℕ) (γ : Type) (fin : Fintype γ),
              letI := fin
              let a₀ := {a with base := W'}
              let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
              1 < Tin ∧ Tin ≤ r₀ ∧ W' ⊆ a.base ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
              IsConditionedFiniteDiagram a₀ Tin Δ ∧
              (∀ i j l v, IsOpen {z : (GenerationParam k × ℂ) × F1PhasePt |
                z.1 ∈ W' ×ˢ ball (0 : ℂ) Tin ∧ z.2 ∈ (Y z.1.1 z.1.2).O4Op i j l v}) ∧
              ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
                  a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
                IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
                H.base.pointCore = sites ∧ H.param = W' ×ˢ ball (0 : ℂ) Tin ∧
                H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
                let Z := fun b => Y (e.symm b) 1
                (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
                  OpIsLocallyStandardModuleAtV2 (Z b) x ∧ h4HasOrder0SymbolLawAt (Z b) x) ∧
                ∃ (ρ : ℝ) (g₁ : B → MetricField), 0 < ρ ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
                  (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                    CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                    IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                    germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                    germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                    ∃ hp : e.symm b ∈ pick.domain a ha u v,
                      HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
                  ∃ (s : Finset K) (U : K → Set B) (ε η lo hi : ℝ),
                    0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧
                    (K ⊆ ⋃ t ∈ s, U t) ∧ ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                      IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                      ∃ F G : B × MPt → MPt,
                        (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                          AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                          G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                          ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                            h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                        (∀ (V : Set B) (s : ℝ) (F' G' : B × MPt → MPt),
                          IsOpen V → V ⊆ W → 0 < s →
                          (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g₀ b) (g₁ b)) →
                          (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
                            G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
                          ∀ y ∈ (U t ∩ V) ×ˢ ball (0 : MPt) (min ε s),
                            F y = F' y ∧ G y = G' y ∧
                            F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
                            (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
                            ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
                              (read : B × MPt → X),
                              AnalyticAt ℂ (fun q : B × MPt => read (q.1,F q)) y →
                              ∀ n, h5JetEq n y (fun q => read (q.1,F q)) (fun q => read (q.1,F' q))) ∧
                        (∀ b ∈ closure (U t), ∀ x ∈ ball (0 : MPt) η,
                          let A := H.base.rootAtlas
                          let s : H1PassivePointV1 k := ((e.symm b,1),0)
                          let t : H1PassivePointV1 k := ((e.symm b,1),F (b,x))
                          let Zb := Z b
                          t ∈ H.base.pointParent ∧ OpIsLocallyStandardModuleAtV2 Zb t.2 ∧
                          ∀ l m (q : ℂ × ℂ), ∃ (c : γ) (u : H3ModQ),
                            let i := A.index c
                            let Z := (A.line c).frame
                            (s,u) ∈ H.base.rootCore c ∧
                            (Zb.modPatch i = (Y s.1.1 s.1.2).modPatch i) ∧
                            P1P1Same l m q (Zb.modPatch i).1 (Zb.modPatch i).2 (u 0,u 1) ∧
                            t ∈ A.X c ∧ u ∈ A.V c ∧ ((u 0,u 1),(1 : ℂ)) ∈ Zb.modDom t.2 i ∧
                            opModPrincipal 0 (A.standard c t (H.base.localGenerator c t)) (u 0,u 1) 1 ≠ 0 ∧
                            lo ≤ ‖Z.line (t,u) 1‖ ∧ ‖Z.line (t,u) 1‖ ≤ hi ∧
                            lo ≤ ‖Z.relativeSquare (t,u)‖ ∧ ‖Z.relativeSquare (t,u)‖ ≤ hi ∧
                            lo ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi) ∧
                        let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                        (∃ S : Set (B × MPt),
                          IsOpen S ∧ S = U t ×ˢ ball (0 : MPt) η ∧
                          MapsTo ξ S H.skyParent ∧
                          (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                          AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                          ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                              (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
                            R.flat = H.base.rootAtlas.flat ∘ ξ ∧
                            ∀ c, R.index c = H.base.rootAtlas.index c ∧
                              R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
                              (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
                              (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
                              (∀ p q, (R.line c).frame.relativeSquare (p,q) =
                                (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
                              (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
                              (∀ p ∈ R.X c, ∀ q ∈ R.V c,
                                opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
                              h4JointModuleFamilyV1 (R.X c) (R.V c) 0
                                (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
                              AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                              ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
                                h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                        ∀ b ∈ closure (U t),
                          let O1 := O b
                          let O2 := Z b
                          let C := opToCalibratedAffine O1
                          let D := opToCalibratedAffine O2
                          let Lam := L b
                          IsFixedMarkIsometryVia (fun x => F (b,x)) (g₀ b) (g₁ b) ∧
                          ∃ (h : CalibratedAffineHom ι (Fin N)) (g : CalibratedAffineHom (Fin N) ι)
                            (R : H4OriginalRootAtEndpointV1 (α := γ) O2 0),
                            h4EndpointKeepsRootAtlasV1 H.base.rootAtlas ((e.symm b, 1), 0) R ∧
                            IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
                            h.base =ᶠ[𝓝 (0 : MPt)] (fun x => F (b,x)) ∧
                            g.base =ᶠ[𝓝 (0 : MPt)] (fun x => G (b,x)) ∧
                            (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                            (
                              let Y := h4ReindexPointV1 O2 (fun x => F (b,x))
                              let D' := opToCalibratedAffine Y
                              let h' := {h with base := id}
                              let g' := {g with base := id}
                              IsIndependentOperatorObjectV2 Lam Y ∧
                              IsCalibratedAffineComparison C D' h' ∧ IsCalibratedAffineComparison D' C g' ∧
                              CalibratedAffineComparisonGermEq C C (h4CompAffHom D' h' g') (idCalibratedAffineHom C) ∧
                              CalibratedAffineComparisonGermEq D' D' (h4CompAffHom C g' h') (idCalibratedAffineHom D') ∧
                              h4ReindexPointV1 Y (fun _ => 0) = h4ReindexPointV1 O2 (fun _ => 0) ∧
                              (∀ x, h4ReindexPointV1 Y (fun _ => x) = h4ReindexPointV1 O2 (fun _ => F (b,x))) ∧
                              ∀ x, Y.Q x = O2.Q (F (b,x)) ∧ Y.tau x = O2.tau (F (b,x)) ∧
                                Y.modDom x = O2.modDom (F (b,x)) ∧ Y.modAct x = O2.modAct (F (b,x)) ∧
                                Y.tauMod x = O2.tauMod (F (b,x)) ∧
                                (∀ i j, Y.rootTrans i j x = O2.rootTrans i j (F (b,x)) ∧
                                  Y.rootSquareId i j x = O2.rootSquareId i j (F (b,x)) ∧
                                  Y.baseCanonFactor i j x = O2.baseCanonFactor i j (F (b,x)) ∧
                                  Y.totalCanonCocycle i j x = O2.totalCanonCocycle i j (F (b,x))) ∧
                                Y.coneLocSys x = O2.coneLocSys (F (b,x)) ∧ Y.coneFrame x = O2.coneFrame (F (b,x)) ∧
                                Y.skyFrame x = O2.skyFrame (F (b,x)) ∧
                                (OpIsLocallyStandardModuleAtV2 Y x ↔ OpIsLocallyStandardModuleAtV2 O2 (F (b,x)))) ∧
                            let rt := fun (_ : MPt) (i : Fin N) (q : H3ModQ) =>
                              (∃ a, (id : Fin N → Fin N) a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
                            ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N × γ)
                                (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
                              h4RootSliceStandardAtV1 Ct ∧ (∀ s, Ct.flat s = R.atlas.flat 0) ∧
                              (∀ i b, Ct.index (i,b) = i) ∧
                              Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
                              ∀ _ : H3OriginAlgebraV4 Lam O1,
                              ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
                                 (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
                                 h4RootSliceStandardAtV1 Cs →
                                 (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
                                 Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
                               ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
                                 (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
                                 (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
                                 (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
                                 (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
                                 (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
                                 (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
                                 let C' := opToCalibratedAffine R1.object
                                 let D' := opToCalibratedAffine R2.object
                                 IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
                                 h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
                                 h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
                                 h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
                                 h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
                                 hTo.base = h.base ∧ hFrom.base = g.base ∧
                                 CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
                                   (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
                                 CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
                                   (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
                                 CalibratedAffineComparisonGermEq C' C'
                                   (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
                                 CalibratedAffineComparisonGermEq D' D'
                                   (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
                                 ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
                                   (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
                                   letI := fa
                                   letI := fb
                                   let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
                                   let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
                                   ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                                     (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                                     (old1 : α' → α) (old2 : β' → (Fin N × γ)),
                                     let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                                       hTo0.symm ▸ N2
                                     let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                                       hFrom0.symm ▸ N1
                                     (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                                     (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                                     (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                                     (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                                     (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                                     h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                                     IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                                     h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                                     h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom) ∧
    -- Prior correspondence, with no new choice of (P, src, Can, β).
    D_9_12_v4_at_same_choices_v5 P src Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
