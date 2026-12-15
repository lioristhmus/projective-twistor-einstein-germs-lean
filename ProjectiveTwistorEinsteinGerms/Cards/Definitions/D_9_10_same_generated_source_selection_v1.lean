module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_root_chart_selected_physical_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_optical_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_trial_selected_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped BigOperators Matrix Topology

/-- All admissible Cartan witnesses, with their radius chain. -/
structure SameSourceAnalyticRequest {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) where
  Tc : ℝ
  Tb : ℝ
  Tin : ℝ
  one_lt : 1 < Tc
  inner_lt : Tc < Tb
  outer_lt : Tb < Tin
  W : CartanGenerationWitness k
  witness : IsProp61AnalyticWitness P a Tb Tin W

/-- All radii and edge orientations admissible for the fixed analytic request. -/
structure SameSourceOverlapRequest (Tc : ℝ) where
  Rs : ℝ
  Re : ℝ
  s_lt : 1 < Rs
  e_lt : 1 < Re
  prod_lt : Rs * Re < Tc
  isFwd : K5Chart → K5Chart → Bool
  opposite : ∀ i j, i ≠ j → isFwd i j = !isFwd j i
  diagonal : ∀ i, isFwd i i = false

abbrev sameSourceKeep {n : ℕ} (O : IndependentOperatorTuple (Fin n)) :
    MPt → Fin n → H3ModQ → Prop :=
  fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i

/-- The operator and its specified generated slit atlas are selected together. -/
structure SameRootedGeneratedOperator where
  n : ℕ
  tuple : IndependentOperatorTuple (Fin n)
  root : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => tuple)
    (fun _ => (0 : MPt)) (sameSourceKeep tuple)

/-- The finite execution depends only on the original input. The analytic and
overlap data are then chosen for the supplied request. Both composites use the
operator chosen on the very same overlap and at the same parameter. -/
structure SameRootedSourceSelection (P : GenerationPresentation) where
  finite : ∀ {k} (a : GenerationInput k), IsGenerationInput a →
    Sec5ExecutionTranscript k × FiniteGenerationNormalization k
  analytic : ∀ {k} (a : GenerationInput k), IsGenerationInput a →
    SameSourceAnalyticRequest P a → AnalyticGenerationNormalization k
  domain : ∀ {k} (a : GenerationInput k), IsGenerationInput a →
    (u : SameSourceAnalyticRequest P a) → SameSourceOverlapRequest u.Tc → Set (GenerationParam k)
  operator : ∀ {k} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (p : GenerationParam k), p ∈ domain a ha u v → SameRootedGeneratedOperator

/-- Shared geometric source contracts and their readout. -/
structure SameRootedClockSkyOverlaps (k : ℕ) where
  Ω : Set (GenerationParam k)
  O_big : K5Chart → K5Chart → Set F1PhasePt
  O_src_big : K5Chart → K5Chart → Set F1PhasePt
  O_src : K5Chart → K5Chart → Set F1PhasePt
  O_mid : K5Chart → K5Chart → Set F1PhasePt
  O_tgt : K5Chart → K5Chart → Set F1PhasePt
  O_par : K5Chart → K5Chart → Set F1PhasePt
  O : K5Chart → K5Chart → Set F1PhasePt
  O3_par : K5Chart → K5Chart → K5Chart → Set F1PhasePt
  O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt
  O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt
  op : K5Chart → K5Chart → (ℂ × GenerationParam k) → F1ZSym → F1ZSym

def SameRootedClockSkyOverlapSpec {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc)
    (Bn : AnalyticGenerationNormalization k) (overlaps : SameRootedClockSkyOverlaps k) : Prop :=
  let Rs := windows.Rs
  let Re := windows.Re
  let isFwd := windows.isFwd
  let E := ℂ × GenerationParam k
  let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
    f1ContactSymplect (storedPoint (Bn.Y p t) i j) (Bn.Y p t (.multiplier i j false))
  let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  let Φ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
  let Ψ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
  let H := fun i j (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
    (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × E × F1PhasePt => Φ i j x.1 x.2.1 x.2.2)
      (s, μ, q) (1, 0, 0)).1 r
  let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
  let C₂ := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
  let C₃ := fun i j l : K5Chart => C₂ i j ∩ C₂ i l
  let C₄ := fun i j l m : K5Chart => C₂ i j ∩ (C₂ i l ∩ C₂ i m)
  let Ω := overlaps.Ω
  let O_big := overlaps.O_big
  let O_src_big := overlaps.O_src_big
  let O_src := overlaps.O_src
  let O_mid := overlaps.O_mid
  let O_tgt := overlaps.O_tgt
  let O_par := overlaps.O_par
  let O := overlaps.O
  let O3_par := overlaps.O3_par
  let O3 := overlaps.O3
  let O4 := overlaps.O4
  IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ Bn.nearby ∧
  let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
  let U := fun i => tube (Bn.D.chart i)
  let T := Metric.ball (0 : ℂ) Rs
  let φ₀ := h5K5RefOp
  let E₀ := fun i j f q => f (A₀ i j q)
  let B_fwd : K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j s μ =>
    f1OfDrop 1 (f1SkewLift (H i j s μ))
  let φ : K5Chart → K5Chart → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j s μ =>
    f4OrientedOverlapMap isFwd φ₀ (fun u v b => B_fwd u v b μ)
      (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  let B_act : K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j s μ =>
    f4OrientedGen isFwd φ₀ (fun u v b => B_fwd u v b μ)
      (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  let E_cl : K5Chart → K5Chart → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i j s μ =>
    f4OrientedClassicalAction isFwd E₀ (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  let R_tr : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j l s μ =>
    f4TripleGen (φ i j s μ 1) (φ j l s μ 1) (φ l i s μ 1)
      (B_act i j s μ) (B_act j l s μ) (B_act i l s μ)
  let C : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j l s μ =>
    f4NegUnitZ (fun b => R_tr i j l b μ) s
  (∀ i j, tube (C₂ i j) ⊆ O i j) ∧
  (∀ i j l, tube (C₃ i j l) ⊆ O3 i j l) ∧
  (∀ i j l m, tube (C₄ i j l m) ⊆ O4 i j l m) ∧
  f4IsBoundedContactOverlapFamily Rs M isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
    O3_par O3 O4 φ₀ E₀ H Φ Ψ ∧
  ((1 : ℂ) ∈ T ∧ f4IsAnalyticRelativeDescent Rs M U O_par O O3_par O3 O4 φ₀ φ B_act C E_cl) ∧
  (∀ i j, ∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ O_par i j,
    f1PhaseToContact q ∈ (Bn.ray μ.2 (s * μ.1)).2.1 i j ∧
    A i j μ.2 (s * μ.1) q ∈ U j ∧
    ∀ f : F1PhasePt → ℂ, E_cl i j s μ f q = f (A i j μ.2 (s * μ.1) q)) ∧
  (∀ i j, ∀ s ∈ T, ∀ μ ∈ M,
    let Y := Bn.Y μ.2 (s * μ.1)
    let c := Y (.multiplier i j false)
    let b := fun z => -c z * (storedAffine Y i j (z, 0)).2
    let X := storedPoint Y i j
    let Hg := f1UnitOfNeg1 (f1InvHomLift b)
    f1ZIsAnalytic 0 (O i j) Hg ∧ f1FirstUnitClass (O i j) Hg ∧
    EqOn (f1UnitLog Hg) (f1InvHomLift b) (O i j) ∧
    ∀ (τ_j : P9Pt → ℂ) (F : F1ZSym),
      f1ZIsAnalytic 0 (U j) F → f1FirstUnitClass (U j) F →
      EqOn (f1UnitLog F) (f1InvHomLift τ_j) (U j) →
      let G := f1ZProd 0 0 Hg (φ i j s μ 0 F)
      f1FirstUnitClass (O i j) G ∧
      EqOn (f1UnitLog G) (f1InvHomLift (fun z => c z * τ_j (X z) + b z)) (O i j) ∧
      ∀ q ∈ O i j, ∀ t ∈ Metric.ball (0 : ℂ) Bn.D.affineRadius,
        let z := f1PhaseToContact q
        τ_j (X z) = (storedAffine Y i j (z, t)).2 →
        f1UnitLog G q = (q.2 0)⁻¹ * t) ∧
  let op := overlaps.op
  (∀ i μ, op i i μ = id) ∧
  (∀ i j, ∀ μ ∈ M, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ.2 μ.1)) ∧
  (∀ i j, ∀ μ ∈ M, ∀ (Vs Vt : Set F1PhasePt),
    IsOpen Vs → f1IsConic Vs → Vs ⊆ U j →
    IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j →
    MapsTo (A i j μ.2 μ.1) Vt Vs →
    ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (op i j μ P) (φ i j 1 μ m P)) ∧
  ∀ p ∈ Ω,
    ∃ out : SameRootedGeneratedOperator,
    let n' := out.n
    let O_ind := out.tuple
    ∃ (C_aff : CalibratedAffineTuple K5Chart) (g : MetricField),
      IsCalibratedAffineObject (a.label p) C_aff ∧ h4IsDarbouxCalibratedAffine C_aff ∧
      CalibratedAffineRecovers C_aff g ∧ RayRecoversT (Bn.ray p 1) g ∧
      IsMarkedEinsteinGerm (a.label p) g ∧
      germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
      germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
      (∀ i, C_aff.U i ⊆ Bn.D.chart i) ∧
      (∀ i j, C_aff.O i j ⊆ (Bn.ray p 1).2.1 i j) ∧
      (∀ i j, ∀ z ∈ C_aff.O i j, C_aff.phi i j z = storedPoint (Bn.Y p 1) i j z ∧
        C_aff.c i j z = Bn.Y p 1 (.multiplier i j false) z) ∧
      (∀ i j, ∀ z ∈ C_aff.O i j, ∀ t ∈ Metric.ball (0 : ℂ) Bn.D.affineRadius,
        storedAffine (Bn.Y p 1) i j (z, t) =
          (C_aff.phi i j z, (C_aff.c i j z)⁻¹ * t + C_aff.a i j z)) ∧
      C_aff.e0 = 1 ∧ C_aff.beta0 = 1 ∧
      (∃ (V : K5Chart → Set P9Pt) (Tclock : K5Chart → P9Pt → Fin 6 → ℂ),
        IsContactDualTranslation (Bn.ray p 1) V Tclock ∧ (∀ i, C_aff.U i ⊆ V i) ∧
        (Tclock = fun i z => (an20ChartUnit (Bn.Y p 1) i z)⁻¹ • (Bn.ray p 1).2.2.2.2.2.2.2.2.2.2 i z) ∧
        (∀ i j (Phi : P81SourceComparison), IsCalibratedChartTransition (Bn.ray p 1) V Tclock i j Phi →
          ∀ z ∈ Phi.ray.source, z ∈ C_aff.O i j → C_aff.a i j z = Phi.shift z) ∧
        match Bn.ray p 1 with
        | (_, O, φ, _, _, Q, G, H, I, Ysec, Tr) =>
          ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
            (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
            (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
            (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
            ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : K5Chart),
              AtlasInChart C_aff.O (C_aff.Q x ab1 ab2 z) i →
              let y := atlasCoord φ (C_aff.Q x ab1 ab2 z) i
              (∑ l, ξ x l • E x l ab1 ab2 z i) = Ysec i y + C_aff.tau x ab1 ab2 z i • Tclock i y) ∧
      HasH5StoredSkyRestriction C_aff (Bn.ray p 1) ∧
      ∃ (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
        (modPatch : Fin n → P1P1Chart) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt)
        (h_to : CalibratedAffineHom K5Chart (Fin n)) (h_from : CalibratedAffineHom (Fin n) K5Chart),
        IsCalibratedAffineObject (a.label p) C' ∧ h4IsDarbouxCalibratedAffine C' ∧
        h4IsCalibratedAffineFiniteRefinement C_aff C' ref ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison C_aff C' h_to ∧ IsCalibratedAffineComparison C' C_aff h_from ∧
        CalibratedAffineComparisonGermEq C_aff C_aff (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C_aff) ∧
        CalibratedAffineComparisonGermEq C' C' (h4CompAffHom C_aff h_from h_to) (idCalibratedAffineHom C') ∧
        W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
        (∀ x ∈ W_sky, ∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, modPatch i = (a, b) ∧ AtlasInChart C'.O (C'.Q x a b q) i) ∧
        (∀ a : Fin n,
          let σ := modPatch a
          let D_a := {p : MPt × (ℂ × ℂ) | p.1 ∈ W_sky ∧ AtlasInChart C'.O (C'.Q p.1 σ.1 σ.2 p.2) a}
          IsOpen D_a ∧ AnalyticOnNhd ℂ (fun p => skyFrame p.1 a p.2) D_a ∧ ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
        (∀ x : MPt, ∀ a b : Fin n, ∀ q : ℂ × ℂ, x ∈ W_sky →
          let σ := modPatch a
          let τ := modPatch b
          (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
          AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) a → AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) b →
          C'.c a b (atlasCoord C'.phi (C'.Q x σ.1 σ.2 q) a) * skyFrame x a q =
            h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) ∧
        let U' := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.U a}
        let O' := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b}
        let A' := fun a b => f1ContactSymplect (C'.phi a b) (C'.c a b)
        let O3' := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b ∧
          C'.phi a b (f1PhaseToContact q) ∈ C'.O b c ∧ f1PhaseToContact q ∈ C'.O a c}
        let O4' := fun a b c d => {q ∈ O3' a b c | q ∈ O3' a c d ∧ q ∈ O3' a b d ∧ A' a b q ∈ O3' b c d}
        (∀ a b, O' a b ⊆ O (ref a) (ref b)) ∧
        (∀ a b c, O3' a b c ⊆ O3 (ref a) (ref b) (ref c)) ∧
        (∀ a b c d, O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d)) ∧
        let op' := fun a b => op (ref a) (ref b) ((1 : ℂ), p)
        let COp' := fun a b c => C (ref a) (ref b) (ref c) 1 ((1 : ℂ), p)
        f1IsStructuredQuantization U' O' O3' O4' op' COp' (fun a b f q => f (A' a b q)) ∧
        (∀ a b, f1IsSheafLocalOpMap (U' b) (O' a b) (op' a b) (A' a b)) ∧
        (∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ U' c →
          IsOpen Y → f1IsConic Y → Y ⊆ O3' a b c → MapsTo (A' a c) Y X →
          ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b c P))
            (f1ZProd m 0 (f1ZProd 0 m (COp' a b c) (op' a c P)) (f1ZAdjoint 0 (COp' a b c)))) ∧
        (∀ a b X Y, IsOpen X → f1IsConic X → X ⊆ U' a →
          IsOpen Y → f1IsConic Y → Y ⊆ O' a b → Y ⊆ X →
          ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b a P)) P) ∧
        let O := O_ind
        ∃ (ref_move : Fin n' → Fin n)
          (h_to_moving : CalibratedAffineHom (Fin n) (Fin n'))
          (h_from_moving : CalibratedAffineHom (Fin n') (Fin n)),
          IsCalibratedAffineObject (a.label p) (opToCalibratedAffine O) ∧
          h4IsDarbouxCalibratedAffine (opToCalibratedAffine O) ∧
          h4IsCalibratedAffineFiniteRefinement C' (opToCalibratedAffine O) ref_move ∧
          h_to_moving.base = id ∧ h_from_moving.base = id ∧
          IsCalibratedAffineComparison C' (opToCalibratedAffine O) h_to_moving ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O) C' h_from_moving ∧
          CalibratedAffineComparisonGermEq C' C'
            (h4CompAffHom (opToCalibratedAffine O) h_to_moving h_from_moving) (idCalibratedAffineHom C') ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
            (h4CompAffHom C' h_from_moving h_to_moving) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
          (∀ a b, O.phiOp a b = op' (ref_move a) (ref_move b)) ∧
          (∀ a b c, O.COp a b c = COp' (ref_move a) (ref_move b) (ref_move c)) ∧
          (∀ a, O.modPatch a = modPatch (ref_move a)) ∧
          (∀ x a q, O.skyFrame x a q = skyFrame x (ref_move a) q) ∧
          (∀ a b x ab1 ab2 q, O.rootTrans a b x ab1 ab2 q =
            h4P1RootTrans (modPatch (ref_move a)) (modPatch (ref_move b))
              (p1p1Coord (ab1,ab2) (modPatch (ref_move a)) q)) ∧
          (∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b}) ∧
          (∀ a b, O.u1Torsor a b = f1UnitOfNeg1 (fun q =>
            O.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift a b (f1PhaseToContact q))) ∧
          IsIndependentOperatorObjectV2 (a.label p) O ∧ h4HasOrder0SymbolLaw O ∧
          (let keep := sameSourceKeep O
           let R := out.root
           (∀ i, R.index i = i ∧ R.X i = univ ∧ R.V i = {q | keep 0 i q}) ∧
           (∀ i s, R.standard i s = id) ∧
           (∀ i s q, (R.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
           ∀ s, R.flat s ((false,false),false) f1CalibratedConePt = O.coneFrame 0) ∧
          (∀ a b, ∀ q ∈ O.OOp a b,
            let i := ref (ref_move a)
            let j := ref (ref_move b)
            let Y := Bn.Y p 1
            let b_clock := fun z => -Y (.multiplier i j false) z * (storedAffine Y i j (z,0)).2
            f1UnitLog (O.u1Torsor a b) q = -f1InvHomLift b_clock q) ∧
          let there := h4CompAffHom C' h_to h_to_moving
          let back := h4CompAffHom C' h_from_moving h_from
          there.base = id ∧ back.base = id ∧
          IsCalibratedAffineComparison C_aff (opToCalibratedAffine O) there ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O) C_aff back ∧
          CalibratedAffineComparisonGermEq C_aff C_aff
            (h4CompAffHom (opToCalibratedAffine O) there back) (idCalibratedAffineHom C_aff) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
            (h4CompAffHom C_aff back there) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
          CalibratedAffineRecovers (opToCalibratedAffine O) g


def SameRootedClockSkyAnalyticSpec {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    (F : FiniteGenerationNormalization k) (req : SameSourceAnalyticRequest P a)
    (Bn : AnalyticGenerationNormalization k) : Prop :=
  let W := req.W
  ∃ (J : CartanMetricJets k) (ℓ ℓMax K Cc : ℝ),
    IsCartanGenerationWitness P a W ∧ IsCartanMetricJets a W J ∧ Bn.Tc = req.Tc ∧
    IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc ∧
    FNCUniformFreshOpticsShrinkable P W Bn ℓMax K ∧ StoredTupleAgreementStrictV2 a F Bn ∧
    ∀ windows : SameSourceOverlapRequest req.Tc, ∃ overlaps, SameRootedClockSkyOverlapSpec req windows Bn overlaps

abbrev SameRootedClockSkyFiniteSpec {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (run : Sec5ExecutionTranscript k × FiniteGenerationNormalization k) : Prop :=
  let E := run.1
  let F := run.2
  HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
  HasFixedRuleSec5Transcript P a E ∧ HasNonCircularSec5TrialStages P a E ∧
  HasFiniteSixComponentSectionProlongation P a E F ∧ IsFullFiniteSourceNormalizationV2 P a E F ∧
  (∀ p ∈ F.nearby, ∀ N : ℕ,
    HasH5ExecutedClockPreservationAt P a E N p ∧ HasH5ActualOneWeightResponseAt P E N p) ∧
  ∀ req : SameSourceAnalyticRequest P a, ∃ Bn, SameRootedClockSkyAnalyticSpec F req Bn

abbrev SameRootedClockSkySource (P : GenerationPresentation) : Prop :=
  ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a → ∃ run, SameRootedClockSkyFiniteSpec P a run

def sameRootedSourceRun {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :=
  (src a ha).choose

theorem sameRootedSourceRunSpec {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
    SameRootedClockSkyFiniteSpec P a (sameRootedSourceRun src a ha) :=
  (src a ha).choose_spec

def sameRootedSourceNormalization {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) :=
  ((sameRootedSourceRunSpec src a ha).2.2.2.2.2.2 req).choose

theorem sameRootedSourceNormalizationSpec {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) :
    SameRootedClockSkyAnalyticSpec (sameRootedSourceRun src a ha).2 req (sameRootedSourceNormalization src a ha req) :=
  ((sameRootedSourceRunSpec src a ha).2.2.2.2.2.2 req).choose_spec

theorem sameRootedSourceOverlapExists {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :
    ∃ overlaps, SameRootedClockSkyOverlapSpec req windows (sameRootedSourceNormalization src a ha req) overlaps := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := sameRootedSourceNormalizationSpec src a ha req
  exact h windows

def sameRootedSourceOverlaps {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :=
  (sameRootedSourceOverlapExists src a ha req windows).choose

theorem sameRootedSourceOverlapSpec {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :
    SameRootedClockSkyOverlapSpec req windows (sameRootedSourceNormalization src a ha req) (sameRootedSourceOverlaps src a ha req windows) :=
  (sameRootedSourceOverlapExists src a ha req windows).choose_spec

def sameRootedSourceOperator {P : GenerationPresentation} (src : SameRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc)
    (p : GenerationParam k) (hp : p ∈ (sameRootedSourceOverlaps src a ha req windows).Ω) :
    SameRootedGeneratedOperator :=
  let h := sameRootedSourceOverlapSpec src a ha req windows
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp).choose

def sameRootedSourceSelection {P : GenerationPresentation} (src : SameRootedClockSkySource P) :
    SameRootedSourceSelection P where
  finite a ha := sameRootedSourceRun src a ha
  analytic a ha req := sameRootedSourceNormalization src a ha req
  domain a ha req windows := (sameRootedSourceOverlaps src a ha req windows).Ω
  operator a ha req windows p hp := sameRootedSourceOperator src a ha req windows p hp

/-- The original-side unit for the specified generated representative. -/
def HasSameRootedOriginalUnit {k : ℕ}
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (a : GenerationInput k) (ha : IsGenerationInput a) : Prop :=
  let E := (pick.finite a ha).1
  let F := (pick.finite a ha).2
  HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
  HasFixedRuleSec5Transcript P a E ∧ HasNonCircularSec5TrialStages P a E ∧
  HasFiniteSixComponentSectionProlongation P a E F ∧
  IsFullFiniteSourceNormalizationV2 P a E F ∧
  (∀ p ∈ F.nearby, ∀ N, HasH5ExecutedClockPreservationAt P a E N p ∧
    HasH5ActualOneWeightResponseAt P E N p) ∧
  (∀ Tc Tb Tin : ℝ, 1 < Tc → Tc < Tb → Tb < Tin →
    ∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W) ∧
    ∀ u : SameSourceAnalyticRequest P a,
      let Tc := u.Tc
      let W := u.W
      let Bn := pick.analytic a ha u
      ∃ (ℓ ℓMax K Cc : ℝ),
        Bn.Tc = Tc ∧ IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc ∧
        FNCUniformFreshOpticsShrinkable P W Bn ℓMax K ∧
        StoredTupleAgreementStrictV2 a F Bn ∧
        ∀ v : SameSourceOverlapRequest Tc,
            let Re := v.Re
            let isFwd := v.isFwd
            let Eμ := ℂ × GenerationParam k
            let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
              f1ContactSymplect (storedPoint (Bn.Y p t) i j) (Bn.Y p t (.multiplier i j false))
            let Φ := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
            let Ψ := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
            let H := fun i j (s : ℂ) (μ : Eμ) (q : F1PhasePt) => ∑ r : Fin 3,
              (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × Eμ × F1PhasePt =>
                Φ i j x.1 x.2.1 x.2.2) (s, μ, q) (1, 0, 0)).1 r
            let b := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
            let φ := fun i j s μ => f4OrientedOverlapMap isFwd h5K5RefOp
              (fun u v t => b u v t μ) (fun u v t => Φ u v t μ) (fun u v t => Ψ u v t μ) i j s
            let G := fun i j s μ => f4OrientedGen isFwd h5K5RefOp
              (fun u v t => b u v t μ) (fun u v t => Φ u v t μ) (fun u v t => Ψ u v t μ) i j s
            let C_an := fun i j l s μ => f4NegUnitZ (fun t =>
              f4TripleGen (φ i j t μ 1) (φ j l t μ 1) (φ l i t μ 1)
                (G i j t μ) (G j l t μ) (G i l t μ)) s
            let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ Bn.D.chart i}
            let Ω := pick.domain a ha u v
            ∃ (O_par : K5Chart → K5Chart → Set F1PhasePt)
              (op : K5Chart → K5Chart → Eμ → F1ZSym → F1ZSym),
              IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ Bn.nearby ∧
              let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
              (∀ i μ, op i i μ = id) ∧
              (∀ i j, ∀ μ ∈ M, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ.2 μ.1)) ∧
              (∀ i j, ∀ μ ∈ M, ∀ (Vs Vt : Set F1PhasePt),
                IsOpen Vs → f1IsConic Vs → Vs ⊆ U j →
                IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j →
                MapsTo (A i j μ.2 μ.1) Vt Vs →
                ∀ m Q, f1ZIsAnalytic m Vs Q → f1ZEqOn Vt (op i j μ Q) (φ i j 1 μ m Q)) ∧
              ∀ p, ∀ hp : p ∈ Ω,
                let out := pick.operator a ha u v p hp
                let n' := out.n
                let O := out.tuple
                ∃ (C₀ : CalibratedAffineTuple K5Chart) (g : MetricField)
                  (n : ℕ) (C₁ : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart) (ref' : Fin n' → Fin n),
                  let CO := opToCalibratedAffine O
                  let r := ref ∘ ref'
                  IsCalibratedAffineObject (a.label p) C₀ ∧ IsCalibratedAffineObject (a.label p) C₁ ∧
                  IsCalibratedAffineObject (a.label p) CO ∧
                  IsIndependentOperatorObjectV2 (a.label p) O ∧ h4HasOrder0SymbolLaw O ∧
                  CalibratedAffineRecovers C₀ g ∧ RayRecoversT (Bn.ray p 1) g ∧
                  CalibratedAffineRecovers CO g ∧
                  (∀ i j, ∀ z ∈ C₀.O i j, C₀.phi i j z = storedPoint (Bn.Y p 1) i j z ∧
                    C₀.c i j z = Bn.Y p 1 (.multiplier i j false) z) ∧
                  (∀ i j, ∀ z ∈ C₀.O i j, ∀ t ∈ Metric.ball (0 : ℂ) Bn.D.affineRadius,
                    storedAffine (Bn.Y p 1) i j (z, t) =
                      (C₀.phi i j z, (C₀.c i j z)⁻¹ * t + C₀.a i j z)) ∧
                  h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref ∧
                  h4IsCalibratedAffineFiniteRefinement C₁ CO ref' ∧
                  (∀ i j, O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j}) ∧
                  (∀ i j, O.OOp i j ⊆ O_par (r i) (r j)) ∧
                  (∀ i j, O.phiOp i j = op (r i) (r j) ((1 : ℂ), p)) ∧
                  (∀ i j l, O.COp i j l = C_an (r i) (r j) (r l) 1 ((1 : ℂ), p)) ∧
                  (∀ i j, ∀ q ∈ O.OOp i j,
                    let Y := Bn.Y p 1
                    let b_clock := fun z => -Y (.multiplier (r i) (r j) false) z *
                      (storedAffine Y (r i) (r j) (z, 0)).2
                    f1UnitLog (O.u1Torsor i j) q = -f1InvHomLift b_clock q) ∧
                  (let R := out.root
                   let keep := sameSourceKeep O
                   (∀ i, R.index i = i ∧ R.X i = univ ∧ R.V i = {q | keep 0 i q}) ∧
                   (∀ i s, R.standard i s = id) ∧
                   (∀ i s q, (R.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
                   ∀ s, R.flat s ((false,false),false) f1CalibratedConePt = O.coneFrame 0) ∧
                  (∃ (there : CalibratedAffineHom K5Chart (Fin n'))
                     (back : CalibratedAffineHom (Fin n') K5Chart),
                    there.base = id ∧ back.base = id ∧
                    IsCalibratedAffineComparison C₀ CO there ∧
                    IsCalibratedAffineComparison CO C₀ back ∧
                    CalibratedAffineComparisonGermEq C₀ C₀
                      (h4CompAffHom CO there back) (idCalibratedAffineHom C₀) ∧
                    CalibratedAffineComparisonGermEq CO CO
                      (h4CompAffHom C₀ back there) (idCalibratedAffineHom CO)) ∧
                  ∀ g' : MetricField, CalibratedAffineRecovers CO g' →
                    germPlusRecord (a.label p) g' = generationPlus (a.input p) ∧
                    germMinusRecord (a.label p) g' = generationMinus (a.input p) ∧
                    ∀ δ' ρ' : ℝ, IsOriginalInput (germInput (a.label p) g' δ' ρ') →
                      OriginalInputEquiv (germInput (a.label p) g' δ' ρ') (a.input p)

end ProjectiveTwistorEinsteinGerms.Cards

end
