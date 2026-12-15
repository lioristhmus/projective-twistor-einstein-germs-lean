module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

/-- The actual opposite finite edge is the transported inverse of the
same original independent edge in the prescribed frames and the same vertex inverse windows. The full maps
are inverse on their common parent domains, and their moving principal
actions use the two analytic phases of the same normalization. -/
def T_9_7_actual_opposite_with_inverse_windows_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (Bn : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    IsGenerationInput a → IsGenerationPresentation P →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ a.retained →
    IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc → StoredTupleAgreementStrictV2 a F Bn →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧ x ∈ ball (0 : MPt) D.pointRadius ∧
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
    ∃ I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt,
      let Φ := fun i ε => f1ContactSymplect (Z i ε) (c i ε)
      let Ψ := fun i z ε =>
        f1ContactSymplect (fun w => I i z (ε,w)) (fun w => (c i ε (I i z (ε,w)))⁻¹)
      let H := fun i z (x : ℂ × F1PhasePt) =>
        let w := Ψ i z x.1 x.2
        ∑ r : Fin 3, (Φ i x.1 w).2 r *
          (fderiv ℂ (fun y : ℂ × F1PhasePt => Φ i y.1 y.2) (x.1,w) (1,0)).1 r
      let V := fun i z => f4FiniteFundUnit N
        (fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H i z (a,w)) r)))
      ∀ i j z, P.independent i j → CompactModelSkyOverlap i j z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let R₀ := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
      let z' := k5Transition i j z
      let r := h5K5RefOp i j
      let s := h5K5RefOp j i
      let A := fun ε => f1ContactSymplect (storedPoint (Bn.Y p ε) i j)
        (Bn.Y p ε (.multiplier i j false))
      let Ainv := fun ε => f1ContactSymplect (storedPoint (Bn.Y p ε) j i)
        (Bn.Y p ε (.multiplier j i false))
      let B := f1JetSkewOfLog N (C.logCoeff i j)
      ∀ U₀ W₀ : Set F1PhasePt,
      IsOpen U₀ → f1IsConic U₀ → U₀ ⊆ f1ConicSector →
      IsOpen W₀ → f1IsConic W₀ → W₀ ⊆ f1ConicSector →
      q ∈ U₀ → R₀ q ∈ W₀ →
      ∃ (U W Utest Wtest : Set F1PhasePt) (X : F1JetSym N),
        let Xrev := f1JetNeg N (f1JetExtend N s X)
        let φ := f1FiniteOverlapMap N r X
        let ψ := f1FiniteOverlapMap N s Xrev
        IsOpen U ∧ f1IsConic U ∧ U ⊆ U₀ ∧
        IsOpen W ∧ f1IsConic W ∧ W ⊆ W₀ ∧
        IsOpen Utest ∧ f1IsConic Utest ∧ q ∈ Utest ∧ Utest ⊆ U ∧
        IsOpen Wtest ∧ f1IsConic Wtest ∧ R₀ q ∈ Wtest ∧ Wtest ⊆ W ∧
        MapsTo R₀ U W ∧
        MapsTo (f1ContactSymplect (k5Transition j i) (k5Multiplier j i)) W U ∧
        f1IsLocalOpMap W U r (fun f v => f (h5TrialRefPhase i j v)) ∧
        f1IsLocalOpMap U W s (fun f v => f (h5TrialRefPhase j i v)) ∧
        (∀ v ∈ Utest, AnalyticAt ℂ (fun q : ℂ × F1PhasePt => A q.1 q.2) (0,v)) ∧
        (∀ v ∈ Wtest, AnalyticAt ℂ (fun q : ℂ × F1PhasePt => Ainv q.1 q.2) (0,v)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X)) ∧ f1JetInIdeal N U X ∧
        f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X) ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N n Xrev)) ∧ f1JetInIdeal N W Xrev ∧
        f1JetEqOn N W (f1JetAdjoint N 1 Xrev) (f1JetNeg N Xrev) ∧
        f1JetEqOn N U (f1JetExp N X) (f1JetProd N N N (V i z)
          (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B))
            (f1JetAdjoint N N (V j z'))))) ∧
        f1JetEqOn N W (f1JetExp N Xrev) (f1JetExtend N s (f1JetExp N (f1JetNeg N X))) ∧
        (let Admits := fun i z (D : Set F1PhasePt) (s : ℝ) =>
          IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
          (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
            Ψ i z a (Φ i a v) = v ∧ Φ i a (Ψ i z a v) = v) ∧
          (∀ v ∈ D, Φ i 0 v = v ∧ Ψ i z 0 v = v) ∧
          AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
          AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
          f1JetIsUnitary N N D (V i z) ∧
          ∃ K : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n K)) ∧
            f1JetInIdeal N D K ∧ f1JetEqOn N D (f1JetExp N K) (V i z)
        ∃ (U' G' : Set F1PhasePt) (s s' : ℝ),
          U ⊆ U' ∧ W ⊆ G' ∧ Admits i z U' s ∧ Admits j z' G' s') ∧
        (∀ m Q, (∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n Q)) →
          f1JetEqOn N U (φ m (ψ m Q)) Q) ∧
        (∀ m Q, (∀ n ≤ N, f1ZIsAnalytic m W (f1JetCoeff N n Q)) →
          f1JetEqOn N W (ψ m (φ m Q)) Q) ∧
        (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N n Q)) →
          ∀ v ∈ Utest, f1JetPrincipal N 0 (φ 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A ε v))) ∧
        (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n Q)) →
          ∀ v ∈ Wtest, f1JetPrincipal N 0 (ψ 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (Ainv ε v)))

end ProjectiveTwistorEinsteinGerms.Cards

end
