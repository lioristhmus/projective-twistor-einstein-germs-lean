module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_traced_generation_and_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_analytic_sheaf_source_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_traced_affine_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_quantized_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_adjacent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_finite_rehit_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_d9_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_root_framed_germ_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_fixed_slit_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1a_cal_restrict_and_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_same_P_has_roundtrip_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature

/-!
# Solution Card: Unified Single-`P` Rooted Generation and Round-Trip (`S_9_10_traced_generation_and_roundtrip_v1_v1`)

Extracts a single canonical repair presentation `P` from `T_5_9_fixed_rule_canonical_transcript_adjacent_v1`,
constructs `TracedRootedClockSkySource P` via the exact adjacent re-hit / clock / rooted-operator
pipeline, and simultaneously derives `HasSinglePRoundTrip P` on the exact same `P` via
`T_9_10_same_P_has_roundtrip_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

section

private def s1aClockSourceWithSky : Prop :=
  ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
    ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
    ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
      B.Tc = Tc ∧ IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
      FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
      HasTracedSourceClock P W B ∧
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < Tc →
    ∀ isFwd : K5Chart → K5Chart → Bool,
    (∀ i j, i ≠ j → isFwd i j = !isFwd j i) → (∀ i, isFwd i i = false) →
    let E := ℂ × GenerationParam k
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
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
    ∃ (Ω : Set (GenerationParam k))
      (O_big O_src_big O_src O_mid O_tgt O_par O : K5Chart → K5Chart → Set F1PhasePt)
      (O3_par O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt)
      (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
      let U := fun i => tube (B.D.chart i)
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
        f1PhaseToContact q ∈ (B.ray μ.2 (s * μ.1)).2.1 i j ∧
        A i j μ.2 (s * μ.1) q ∈ U j ∧
        ∀ f : F1PhasePt → ℂ, E_cl i j s μ f q = f (A i j μ.2 (s * μ.1) q)) ∧
      (∀ i j, ∀ s ∈ T, ∀ μ ∈ M,
        let Y := B.Y μ.2 (s * μ.1)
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
          ∀ q ∈ O i j, ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
            let z := f1PhaseToContact q
            τ_j (X z) = (storedAffine Y i j (z, t)).2 →
            f1UnitLog G q = (q.2 0)⁻¹ * t) ∧
      ∃ op : K5Chart → K5Chart → E → F1ZSym → F1ZSym,
        (∀ i μ, op i i μ = id) ∧
        (∀ i j, ∀ μ ∈ M, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ.2 μ.1)) ∧
        (∀ i j, ∀ μ ∈ M, ∀ (Vs Vt : Set F1PhasePt),
          IsOpen Vs → f1IsConic Vs → Vs ⊆ U j →
          IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j →
          MapsTo (A i j μ.2 μ.1) Vt Vs →
          ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (op i j μ P) (φ i j 1 μ m P)) ∧
        ∀ p ∈ Ω,
          ∃ (C_aff : CalibratedAffineTuple K5Chart) (g : MetricField),
            IsCalibratedAffineObject (a.label p) C_aff ∧ h4IsDarbouxCalibratedAffine C_aff ∧
            CalibratedAffineRecovers C_aff g ∧ RayRecoversT (B.ray p 1) g ∧
            IsMarkedEinsteinGerm (a.label p) g ∧
            germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
            germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
            (∀ i, C_aff.U i ⊆ B.D.chart i) ∧
            (∀ i j, C_aff.O i j ⊆ (B.ray p 1).2.1 i j) ∧
            (∀ i j, ∀ z ∈ C_aff.O i j, C_aff.phi i j z = storedPoint (B.Y p 1) i j z ∧
              C_aff.c i j z = B.Y p 1 (.multiplier i j false) z) ∧
            (∀ i j, ∀ z ∈ C_aff.O i j, ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
              storedAffine (B.Y p 1) i j (z, t) =
                (C_aff.phi i j z, (C_aff.c i j z)⁻¹ * t + C_aff.a i j z)) ∧
            C_aff.e0 = 1 ∧ C_aff.beta0 = 1 ∧
            (∃ (V : K5Chart → Set P9Pt) (Tclock : K5Chart → P9Pt → Fin 6 → ℂ),
              IsContactDualTranslation (B.ray p 1) V Tclock ∧ (∀ i, C_aff.U i ⊆ V i) ∧
              (Tclock = fun i z => (an20ChartUnit (B.Y p 1) i z)⁻¹ • (B.ray p 1).2.2.2.2.2.2.2.2.2.2 i z) ∧
              (∀ i j (Phi : P81SourceComparison), IsCalibratedChartTransition (B.ray p 1) V Tclock i j Phi →
                ∀ z ∈ Phi.ray.source, z ∈ C_aff.O i j → C_aff.a i j z = Phi.shift z) ∧
              match B.ray p 1 with
              | (_, O, φ, _, _, Q, G, H, I, Ysec, Tr) =>
                ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
                  (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
                  (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
                  (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
                  ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : K5Chart),
                    AtlasInChart C_aff.O (C_aff.Q x ab1 ab2 z) i →
                    let y := atlasCoord φ (C_aff.Q x ab1 ab2 z) i
                    (∑ l, ξ x l • E x l ab1 ab2 z i) = Ysec i y + C_aff.tau x ab1 ab2 z i • Tclock i y) ∧
            HasH5StoredSkyRestriction C_aff (B.ray p 1) ∧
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
              let C' := fun a b c => C (ref a) (ref b) (ref c) 1 ((1 : ℂ), p)
              f1IsStructuredQuantization U' O' O3' O4' op' C' (fun a b f q => f (A' a b q)) ∧
              (∀ a b, f1IsSheafLocalOpMap (U' b) (O' a b) (op' a b) (A' a b)) ∧
              (∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ U' c →
                IsOpen Y → f1IsConic Y → Y ⊆ O3' a b c → MapsTo (A' a c) Y X →
                ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b c P))
                  (f1ZProd m 0 (f1ZProd 0 m (C' a b c) (op' a c P)) (f1ZAdjoint 0 (C' a b c)))) ∧
              (∀ a b X Y, IsOpen X → f1IsConic X → X ⊆ U' a →
                IsOpen Y → f1IsConic Y → Y ⊆ O' a b → Y ⊆ X →
                ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b a P)) P)

private theorem s1aRetainClockSourceSky
    (hSource : T_9_7_stored_analytic_sheaf_source_v2)
    (hClockSource : T_h_5_traced_affine_source_v1)
    (hRefine : T_9_7_prescribed_quantized_refinement_v1) :
    s1aClockSourceWithSky := by
  intro Tc Tb Tin hTc hTb hTin P hP k a ha W h61
  obtain ⟨B, ℓ, ℓMax, K, Cc, hTcB, hNorm, hShrink, hTrace, hClock⟩ :=
    hClockSource Tc Tb Tin hTc hTb hTin P hP k a ha W h61
  refine ⟨B, ℓ, ℓMax, K, Cc, hTcB, hNorm, hShrink, hTrace, ?_⟩
  intro Rs Re hRs hRe hR isFwd hOrient hDiag
  have hW := h61.2.2.2.2.1
  have hR' : Rs * Re < B.Tc := by rwa [hTcB]
  intro E A A0 Φ Ψ H tube C₂ C₃ C₄
  obtain ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hFam, hDescent, hActual, hAffine,
    op, hDiagOp, hLoc, hEq, hStructured⟩ :=
    hSource P a W B ℓ ℓMax K Cc ha hP hW hNorm Rs Re hRs hRe hR' isFwd hOrient hDiag
  refine ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hFam, hDescent, hActual, hAffine,
    op, hDiagOp, hLoc, hEq, ?_⟩
  intro p hp
  let μ : E := (1, p)
  let U (i : K5Chart) := tube (B.D.chart i)
  have hμ : μ ∈ Metric.ball (0 : ℂ) Re ×ˢ Ω :=
    ⟨by rwa [Metric.mem_ball, dist_zero_right, norm_one], hp⟩
  have hpB := hΩB hp
  let Tclock := fun i z => (an20ChartUnit (B.Y p 1) i z)⁻¹ • (B.ray p 1).2.2.2.2.2.2.2.2.2.2 i z
  obtain ⟨V, C, g, hCal, hC, hRecC, hRec, hEin, hPlus, hMinus, hMatch, hExact⟩ := hClock p hpB
  have hOne : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one, hTcB]
    exact hTc.le
  obtain ⟨_, _, hChart, _, hGeom, _, hCentral, _⟩ :=
    hNorm.1.2.2.2.2.2.2.2.2 p hpB 1 hOne
  have hShape :
      h4IsDarbouxCalibratedAffine C ∧
      (∀ i, C.U i ⊆ B.D.chart i) ∧
      (∀ i j, C.O i j ⊆ (B.ray p 1).2.1 i j) ∧
      (∀ i j, ∀ z ∈ C.O i j, C.phi i j z = storedPoint (B.Y p 1) i j z ∧
        C.c i j z = B.Y p 1 (.multiplier i j false) z) ∧
      (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
        AtlasInChart C.O (C.Q 0 i.2 i.1 q) i ∧
        atlasCoord C.phi (C.Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2]) ∧
      (∀ i, C.U i ⊆ V i) ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
      (∀ i j (Phi : P81SourceComparison), IsCalibratedChartTransition (B.ray p 1) V Tclock i j Phi →
        ∀ z ∈ Phi.ray.source, z ∈ C.O i j → C.a i j z = Phi.shift z) ∧
      match B.ray p 1 with
      | (_, O, φ, _, _, Q, G, H, I, Ysec, Tr) =>
        ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : K5Chart),
            AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            let y := atlasCoord φ (C.Q x ab1 ab2 z) i
            (∑ l, ξ x l • E x l ab1 ab2 z i) = Ysec i y + C.tau x ab1 ab2 z i • Tclock i y := by
    rcases hRay : B.ray p 1 with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
    rw [hRay] at hGeom hCentral hMatch hCal
    have hForm : ∀ i, ∀ z ∈ U i, alpha i z = k5AlphaCLM z := by
      rcases hW : W.ray p 1 with ⟨U₀, O₀, phi₀, alpha₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
      rw [hW, hRay] at hChart
      exact hChart.1
    obtain ⟨hV, hMark, hO, hPhi, hAlpha, hCmul, hRoot, hSquare, hQ, _, _, hShift, hTau⟩ := hMatch
    obtain ⟨hU, _, _, _, _, _, _, hAtlas, _, hStored⟩ := hGeom
    have hIn : ∀ i, C.U i ⊆ U i := fun i => (hV i).trans (hCal.1.1 i).2
    have hOIn (i j) : C.O i j ⊆ O i j := by
      intro z hz
      rw [hO] at hz
      exact hz.1.1
    have hDarb : h4IsDarbouxCalibratedAffine C := by
      intro i z hz v
      rw [hAlpha, hForm i z (hIn i hz)]
      simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]
    refine ⟨hDarb, ?_, hOIn, ?_, ?_, hV, hRoot, hSquare, ?_, ?_⟩
    · simpa only [hU] using hIn
    · intro i j z hz
      rw [hPhi, hCmul]
      have he := hStored i j z (hOIn i j hz)
      exact ⟨he.1, he.2.1⟩
    · intro i q hq₁ hq₂
      let dir : K5Dir := ![q.1, q.2]
      have hr := hNorm.1.2.1.2.1
      have hDir : ‖dir‖ < B.D.directionRadius := by
        refine (pi_norm_lt_iff (by linarith)).mpr fun r => ?_
        fin_cases r
        · exact hq₁.trans_lt hr
        · exact hq₂.trans_lt hr
      obtain ⟨hi, he⟩ := hCentral.2.2.2.2.1 i dir hDir
      change AtlasInChart O (Q 0 i.2 i.1 q) i at hi
      change atlasCoord phi (Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2] at he
      have hSourceU := (hAtlas.2.1 _ i).2 hi
      have hSelf : AtlasInChart O (Q 0 i.2 i.1 q) (Q 0 i.2 i.1 q).1 := by
        change (Q 0 i.2 i.1 q).2 ∈ O (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).1
        rw [(hAtlas.2.2.1 _).1]
        exact hSourceU
      have hSource := hMark i.2 i.1 q _ hSelf
      change phi (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).2 ∈ _ at hSource
      rw [(hAtlas.2.2.1 _).2 _ hSourceU] at hSource
      refine ⟨?_, by rw [hQ, hPhi]; exact he⟩
      rw [hQ]
      change (Q 0 i.2 i.1 q).2 ∈ C.O (Q 0 i.2 i.1 q).1 i
      rw [hO]
      exact ⟨⟨hi, hSource⟩, hMark i.2 i.1 q i hi⟩
    · simpa only [Tclock, hRay] using hShift
    · simpa only [Tclock, hRay] using hTau
  have hSkyRestriction : HasH5StoredSkyRestriction C (B.ray p 1) := by
    rcases hRay : B.ray p 1 with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
    rw [hRay] at hMatch
    obtain ⟨_, _, _, hPhi, hAlpha, _, _, _, _, hQ, _, _, _⟩ := hMatch
    exact ⟨hPhi, hAlpha, hQ⟩
  obtain ⟨hDarb, hU, hCO, hPhi, hModel, hV, hRoot, hSquare, hShift, hTau⟩ := hShape
  refine ⟨C, g, hC, hDarb, hRecC, hRec, hEin, hPlus, hMinus, hU, hCO, hPhi, hExact, hRoot, hSquare,
    ⟨V, Tclock, hCal, hV, rfl, hShift, hTau⟩, hSkyRestriction, ?_⟩
  have hPar (i j : K5Chart) : O i j ⊆ O_par i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hFam.2.2.2.2.2.2.1 i j
    exact hSub
  have hClassical (i j : K5Chart) (q : F1PhasePt) (_hq : q ∈ f1ConicSector)
      (hz : f1PhaseToContact q ∈ C.O i j) :
      f1ContactSymplect (C.phi i j) (C.c i j) q = A i j p 1 q := by
    dsimp only [A, f1ContactSymplect]
    rw [(hPhi i j _ hz).1, (hPhi i j _ hz).2]
  have hS := hStructured μ hμ
  exact hRefine (a.label p) C U O_par O O3 O4 (fun i j => op i j μ) _ (fun i j => A i j p 1)
    hC hDarb hModel (fun i q hq hz => ⟨hq, hU i hz⟩) hClassical
    (fun i j q hq h => hO i j ⟨hq, h⟩)
    (fun i j l q hq h h' => h3 i j l ⟨hq, h, h'⟩)
    (fun i j l m q hq h h' h'' => h4 i j l m ⟨hq, h, h', h''⟩)
    hS.1 hPar (fun i j => hLoc i j μ hμ) hS.2.1 hS.2.2

private lemma s1a_cal_pullback_id_eq (g : MetricField) :
    ActualNonlinearMetricPullback.pullback id g = g := by
  funext x; ext a b
  unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
    rw [fderiv_id]; ext p q; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl

theorem S_9_10_traced_generation_and_roundtrip_v1_v1
    (hSource : T_9_7_stored_analytic_sheaf_source_v2)
    (hClockSource : T_h_5_traced_affine_source_v1)
    (hRefine : T_9_7_prescribed_quantized_refinement_v1)
    (hCanonical : T_5_9_fixed_rule_canonical_transcript_adjacent_v1)
    (hRehit : T_9_7_actual_adjacent_finite_rehit_source_v1)
    (hPreserve : T_h_5_executed_clock_preservation_v1)
    (hVariation : T_h_5_trial_one_weight_d9_v1)
    (hModule : T_9_7_stored_root_framed_germ_coordinates_v1)
    (hSlit : T_h_1_generated_fixed_slit_root_atlas_v1)
    (hCartan : T_6_3_direct_cartan_taylor_construction)
    (hForget : T_5_9_to_launch_forgetful_v1)
    (hComp : T_6_3_universal_comparison_any_presentation_v1)
    (hCalComp : T_h_4c1a_cal_restrict_and_comp_v1)
    (hRecog : T_5_7_affine_recognition_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRoundTrip : T_9_10_same_P_has_roundtrip_v1) :
    T_9_10_traced_generation_and_roundtrip_v1 := by
  obtain ⟨P, hPRep, hCan⟩ := hCanonical.1
  have hSrc : TracedRootedClockSkySource P := by
    intro k a ha
    obtain ⟨E₀, U, hOpen, hRet, hCl, hCompact, hV2, hSupp, hV3, hFixed, hNC, hRestriction, hStage⟩ :=
      hCan a ha
    have hRead : HasCanonicalReadoutTranscriptOn P a U E₀ :=
      ⟨hOpen, hRet, hCl, hCompact, hV2, hSupp, hStage⟩
    obtain ⟨E, F, hOn, _, hFixed', hNC', hFull, _, hWits, _, _, _, hShrink, hNear⟩ :=
      hRehit P hPRep a ha E₀ U hRead hV3 hFixed hNC hRestriction
    have hSix : HasFiniteSixComponentSectionProlongation P a E F := by
      intro n p hp
      obtain ⟨L, A, S, Y, hWit, hPush, _⟩ := hWits n p hp
      exact ⟨L, A, S, Y, hWit, hPush⟩
    have hVarAt (p : GenerationParam k) (hp : p ∈ F.nearby) (N : ℕ) :
        HasH5ActualOneWeightResponseAt P E N p := by
      have hBase := hFull.1.2.2 hp
      obtain ⟨_, _, _, _, _, _, _, hPrev, _⟩ := hStage N
      rw [hShrink]
      intro m v hv
      exact hVariation hPRep hFixed hPrev (hNear hp) (hNC p hBase N) m v hv
    have hH5 (p : GenerationParam k) (hp : p ∈ F.nearby) (N : ℕ) :
        HasH5ExecutedClockPreservationAt P a E N p ∧ HasH5ActualOneWeightResponseAt P E N p := by
      have hBase := hFull.1.2.2 hp
      exact ⟨hPreserve.1 P a E N p hBase hFixed' (hNC' p hBase N), hVarAt p hp N⟩
    have hUniform : HasFamilyUniformSec5TranscriptV3 P a F.nearby E :=
      ⟨hOn.2.1, hOn.2.2.1, hOn.2.2.2.1, hOn.2.2.2.2.1, hOn.1, hOn.2.2.2.2.2⟩
    refine ⟨(E, F), hUniform, hFixed', hNC', hSix, hFull, hH5, ?_⟩
    rintro ⟨Tc, Tb, Tin, hTc, hTcTb, hTbTin, W, hW61⟩
    have hW := hW61.2.2.2.2.1
    obtain ⟨J, hJ⟩ := hCartan P k a W hW
    obtain ⟨Bn, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB, hTraceB, hAnalytic⟩ :=
      s1aRetainClockSourceSky hSource hClockSource hRefine Tc Tb Tin hTc hTcTb hTbTin P hPRep.1 k a ha W hW61
    have hLaunchE := hForget.1 P k a E hFixed'
    have hLaunchF := hForget.2 P k a E F hFull
    have hSame := hComp P hPRep.1 k a E W F Bn ha hLaunchE hW hLaunchF hUnifB.1
    refine ⟨Bn, hTraceB, J, ℓ, ℓMax, K, Cc, hW, hJ, hBTc, hUnifB, hShrinkB, hSame, ?_⟩
    rintro ⟨Rs, Re, hRs, hRe, hR, isFwd, hOrient, hDiag⟩
    obtain ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
      hΩ, hRetB, hΩB, hO, h3, h4, hFam, hDescent, hActual, hAffine,
      op, hOpDiag, hLoc, hOpEq, hAt⟩ :=
      hAnalytic Rs Re hRs hRe hR isFwd hOrient hDiag
    refine ⟨⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4, op⟩,
      hΩ, hRetB, hΩB, hO, h3, h4, hFam, hDescent, hActual, hAffine,
      hOpDiag, hLoc, hOpEq, ?_⟩
    intro p hp
    obtain ⟨C, g, hC, hDarb, hRecC, hRec, hEin, hPlus, hMinus, hU, hCO, hPhi,
      hExact, hRoot, hSquare, hTclock, hSkyRestriction, hFine⟩ := hAt p hp
    obtain ⟨n, C', ref, modPatch, skyFrame, W_sky, h_to, h_from,
      hC', hDarb', hRef, hIdTo, hIdFrom, hTo, hFrom, hRound, hRound',
      hNearSky, hOpenSky, hCover, hFrame, hFrameTr, hO', hO3', hO4',
      hQuant, hLocal, hTripleLocal, hInverse⟩ := hFine
    obtain ⟨n', O_ind, ref_move, to_move, from_move, hI, hIDarb, hRefI,
      hToMId, hFromMId, hToM, hFromM, hRoundM, hRoundM', hOpI, hCI, hPatchI, hFrameI,
      hRootI, hOverlapI, hTorI, hAdmitted, hSymbolI, hGermI⟩ :=
      hModule (a.label p) n C' modPatch W_sky skyFrame
        (fun a b => op (ref a) (ref b) (1, p)) _ hC' hDarb' hNearSky hOpenSky hCover
        (fun a x q hx hq =>
          ⟨(hFrame a).2.1 (x, q) ⟨hx, hq⟩, (hFrame a).2.2 (x, q) ⟨hx, hq⟩⟩)
        hFrameTr hQuant hLocal
        (fun i P => congrFun (hOpDiag (ref i) (1, p)) P) hTripleLocal (fun a b => hInverse b a)
    have hRoot0 (i j : Fin n') (q : ℂ × ℂ) :
        O_ind.rootTrans i j 0 (O_ind.modPatch i).1 (O_ind.modPatch i).2 q =
          h4P1RootTrans (O_ind.modPatch i) (O_ind.modPatch j) q := by
      rw [hRootI, hPatchI i, hPatchI j]
      simp [p1p1Coord, p1FactorCoord]
    obtain ⟨root, hRootIndex, hRootStd, hRootLine, hRootFlat⟩ :=
      hSlit (a.label p) O_ind hAdmitted hSymbolI.self_of_nhds hRoot0 hGermI
    refine ⟨⟨n', O_ind, root⟩, C, g, hC, hDarb, hRecC, hRec, hEin, hPlus, hMinus, hU, hCO, hPhi,
      hExact, hRoot, hSquare, hTclock, hSkyRestriction, ?_⟩
    refine ⟨n, C', ref, modPatch, skyFrame, W_sky, h_to, h_from,
      hC', hDarb', hRef, hIdTo, hIdFrom, hTo, hFrom, hRound, hRound',
      hNearSky, hOpenSky, hCover, hFrame, hFrameTr, hO', hO3', hO4',
      hQuant, hLocal, hTripleLocal, hInverse, ?_⟩
    refine ⟨ref_move, to_move, from_move, hI, hIDarb, hRefI,
      hToMId, hFromMId, hToM, hFromM, hRoundM, hRoundM', hOpI, hCI, hPatchI,
      hFrameI, hRootI, hOverlapI, hTorI, hAdmitted, hSymbolI,
      ⟨hRootIndex, hRootStd, hRootLine, hRootFlat⟩, ?_, ?_⟩
    · intro a b q hq
      rw [hOverlapI a b] at hq
      let z := f1PhaseToContact q
      have hz₁ := hRefI.2.1 a b hq.2
      have hz₂ := hRef.2.1 (ref_move a) (ref_move b) hz₁
      obtain ⟨_, hc₁, ha₁⟩ := hRefI.2.2.1 a b z hq.2
      obtain ⟨_, hc₂, ha₂⟩ := hRef.2.2.1 _ _ z hz₁
      have hm := (hPhi _ _ z hz₂).2
      have ha : (storedAffine (Bn.Y p 1) (ref (ref_move a)) (ref (ref_move b)) (z, 0)).2 =
          C.a (ref (ref_move a)) (ref (ref_move b)) z := by
        simpa only [mul_zero, zero_add] using
          congrArg Prod.snd (hExact (ref (ref_move a)) (ref (ref_move b)) z hz₂ 0
            (Metric.mem_ball_self hUnifB.1.2.1.2.2.1))
      change O_ind.cY a b z = _ at hc₁
      change O_ind.u1Shift a b z = _ at ha₁
      rw [hTorI a b]
      simp only [f1UnitLog, f1Principal, f1UnitOfNeg1, show (-1 : ℤ) ≠ 0 by decide,
        ite_false, ite_true, f1InvHomLift]
      change O_ind.cY a b z * (q.2 0)⁻¹ * O_ind.u1Shift a b z = _
      rw [hc₁, ha₁, hc₂, ha₂, hm, ha]
      ring
    · obtain ⟨hThereId, hBackId, hThere, hBack, hThereBack, hBackThere⟩ :=
        hCalComp.2.2 (a.label p) K5Chart (Fin n) (Fin n') C C' (opToCalibratedAffine O_ind)
          h_to h_from to_move from_move hC hC' hI hIdTo hIdFrom hToMId hFromMId
          hTo hFrom hToM hFromM hRound hRound' hRoundM hRoundM'
      refine ⟨hThereId, hBackId, hThere, hBack, hThereBack, hBackThere, ?_⟩
      obtain ⟨gO, hRecO, _⟩ :=
        (hProj.2.2.1.2.2 (a.label p) (Fin n') (opToCalibratedAffine O_ind) hI).1
      have hIso := (hRecog.2.2.1 (a.label p) K5Chart (Fin n') C (opToCalibratedAffine O_ind)
        hC hI g gO hRecC hRecO).1 _ hThere
      have hEq : gO =ᶠ[𝓝 (0 : MPt)] g := by
        have hpull := hIso.2.2.2
        rwa [hThereId, s1a_cal_pullback_id_eq] at hpull
      refine ⟨hRecC.1, ?_⟩
      filter_upwards [hRecO.2, hEq] with x hx he
      simpa only [he] using hx
  have hRT : HasSinglePRoundTrip P := by
    refine hRoundTrip P hPRep fun {k} a ha => ?_
    obtain ⟨E₀, U, hOpen, hRet, hCl, hCompact, hV2, hSupp, hV3, hFixed, hNC, _, hStage⟩ :=
      hCan a ha
    exact ⟨E₀, U, ⟨hOpen, hRet, hCl, hCompact, hV2, hSupp, hStage⟩, hV3, hFixed, hNC⟩
  exact ⟨P, hSrc, hPRep, hRT⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
