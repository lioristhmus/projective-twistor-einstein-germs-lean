module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- On common mapped windows the same actual vertex quantizations,
fixed-rule raw logarithms and fixed reference yield adjacent old edge
logarithms with the same truncation, in both directions. -/
def T_9_7_actual_adjacent_prescribed_logs_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N))
    (N : ℕ) (p : GenerationParam k) (L L' : FiniteSourceMetricLift)
    (A A' : FinitePhysicalRayFlow) (S S' : ℂ → RayTuple K5Chart) (Y Y' : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let C' := E.stage (N+1) p
    let D' := F.domain (N+1) p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let Z' := fun i ε w => storedMoser (Y' ε) i true (L'.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    let c' := fun i ε w => generationHilbertFrameSign i /
      (L'.affineSlope ε i w * Y' ε (.moserMultiplier i false) (Z' i ε w))
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    IsStoredJetExtension F B X →
    p ∈ storedJetComparisonBase F B →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    IsFiniteSixComponentProlongationWitness P a E F (N+1) p L' A' S' Y' →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧
      x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    (∀ i, ∀ z ∈ C'.chart i,
      let x := ft2RayBase i z
      z ∈ D'.chart i ∧
      x ∈ ball (0 : MPt) D'.pointRadius ∧
      L'.physicalHitTime 0 i z = 0 ∧
      L'.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L'.toNormal v.1 v.2) (0, x) ∧
      L'.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L'.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A'.frame v.1 v.2 b c) (0, x)) ∧
      L'.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y' 0) i false) →
    (∀ i z, CompactModelSky z → ∀ᶠ y in 𝓝 z,
      jetTruncVec N (fun ε => L.chartToPhysical ε i y) =
        jetTruncVec N (fun ε => L'.chartToPhysical ε i y)) →
    ∀ i j : K5Chart, P.independent i j →
      let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
      let R' := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
      let r := h5K5RefOp i j
      let s := h5K5RefOp j i
      let T := fun i (u : ℂ × F1PhasePt) => f1ContactSymplect (Z i u.1) (c i u.1) u.2
      let T' := fun i (u : ℂ × F1PhasePt) => f1ContactSymplect (Z' i u.1) (c' i u.1) u.2
      let Vtx := fun n (F I : ℂ × F1PhasePt → F1PhasePt) =>
        f4FiniteFundUnit n (fun k => f1OfDrop 1 (f1SkewLift (fun w =>
          ampTaylorCoeff (fun a => -∑ m : Fin 3, (F (a,I (a,w))).2 m *
            (fderiv ℂ F (a,I (a,w)) (1,0)).1 m) k)))
      let VtxWindow := fun n (O : Set F1PhasePt) (F I : ℂ × F1PhasePt → F1PhasePt) (t : ℝ) =>
        0 < t ∧ AnalyticOnNhd ℂ F (ball (0 : ℂ) t ×ˢ O) ∧ AnalyticOnNhd ℂ I (ball (0 : ℂ) t ×ˢ O) ∧
        (∀ a ∈ ball (0 : ℂ) t, ∀ w ∈ O, I (a,F (a,w)) = w) ∧
        (∀ w ∈ O, F (0,w) = w ∧ I (0,w) = w) ∧
        ∃ K : F1JetSym n, (∀ k ≤ n, f1ZIsAnalytic 1 O (f1JetCoeff n k K)) ∧
          f1JetInIdeal n O K ∧ f1JetEqOn n O (f1JetExp n K) (Vtx n F I)
      ∀ (q : F1PhasePt) (U₀ M₀ : Set F1PhasePt),
        IsOpen U₀ → f1IsConic U₀ → IsOpen M₀ → f1IsConic M₀ →
        U₀ ⊆ f1ConicSector → M₀ ⊆ h5PhaseOver (C'.overlap j i) →
        q ∈ U₀ → R q ∈ M₀ → CompactModelSky (f1PhaseToContact q) →
        CompactModelSky (f1PhaseToContact (R q)) →
        (∀ v ∈ U₀, R v ∈ M₀ → R' (R v) = v) →
        (∀ v ∈ M₀, R' v ∈ U₀ → R (R' v) = v) →
        ∀ (I I' K K' : ℂ × F1PhasePt → F1PhasePt) (t t' u u' : ℝ),
          VtxWindow N U₀ (T i) I t → VtxWindow (N+1) U₀ (T' i) I' t' →
          VtxWindow N M₀ (T j) K u → VtxWindow (N+1) M₀ (T' j) K' u' →
          let Raw := f1JetNeg N (f1JetSkewOfLog N (C.logCoeff i j))
          let Raw' := f1JetNeg (N+1) (f1JetSkewOfLog (N+1) (C'.logCoeff i j))
          let P₀ := Vtx N (T i) I
          let P₁ := Vtx (N+1) (T' i) I'
          let Q₀ := f1JetAdjoint N N (Vtx N (T j) K)
          let Q₁ := f1JetAdjoint (N+1) (N+1 : ℕ) (Vtx (N+1) (T' j) K')
          ∀ (X₀ : F1JetSym N) (X₁ : F1JetSym (N+1)),
            (∀ k ≤ N, f1ZIsAnalytic 1 U₀ (f1JetCoeff N k X₀)) → f1JetInIdeal N U₀ X₀ →
            (∀ k ≤ N+1, f1ZIsAnalytic 1 U₀ (f1JetCoeff (N+1) k X₁)) → f1JetInIdeal (N+1) U₀ X₁ →
            f1JetEqOn N U₀ (f1JetExp N X₀)
              (f1JetProd N N N P₀ (f1JetExtend N r (f1JetProd N N N (f1JetExp N Raw) Q₀))) →
            f1JetEqOn (N+1) U₀ (f1JetExp (N+1) X₁)
              (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) P₁
                (f1JetExtend (N+1) r (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) (f1JetExp (N+1) Raw') Q₁))) →
            ∃ U M : Set F1PhasePt,
              IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧
              IsOpen M ∧ f1IsConic M ∧ R q ∈ M ∧ M ⊆ M₀ ∧
              MapsTo R U M ∧ MapsTo R' M U ∧
              f1IsLocalOpMap M U r (fun f v => f (R v)) ∧
              f1IsLocalOpMap U M s (fun f v => f (R' v)) ∧
              f1JetEqOn N U (f1JetTrunc N X₁) X₀ ∧
              f1JetEqOn N M (f1JetTrunc N (f1JetNeg (N+1) (f1JetExtend (N+1) s X₁)))
                (f1JetNeg N (f1JetExtend N s X₀))

end ProjectiveTwistorEinsteinGerms.Cards

end
