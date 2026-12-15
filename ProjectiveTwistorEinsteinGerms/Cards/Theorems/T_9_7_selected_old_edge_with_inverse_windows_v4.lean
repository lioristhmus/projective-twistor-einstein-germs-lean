module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

/-- The actual independent finite source edge, after the two prescribed
physical chart changes, has a skew old generator for the same fixed K5
reference. Its full quantum action is the one obtained by transporting
the original corrected edge, and its principal action on an open germ
is the normalized phase of the same finite readout. -/
def T_9_7_selected_old_edge_with_inverse_windows_v4 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    IsGenerationPresentation P →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ F.nearby →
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
      let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
      let r := h5K5RefOp i j
      let z' := k5Transition i j z
      let B := f1JetSkewOfLog N (C.logCoeff i j)
      let normalized := fun ε => f1ContactSymplect (storedPoint (Y ε) i j)
        (Y ε (.multiplier i j false))
      ∀ U₀ W₀ : Set F1PhasePt, IsOpen U₀ → IsOpen W₀ →
      f1IsConic U₀ → f1IsConic W₀ → U₀ ⊆ f1ConicSector → W₀ ⊆ f1ConicSector →
      q ∈ U₀ → R q ∈ W₀ →
      ∃ (U : Set F1PhasePt) (G : Set P9Pt) (Bold : F1JetSym N),
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧ U ⊆ h5PhaseOver (C.overlap i j) ∧
        IsOpen G ∧ G ⊆ C.overlap j i ∧ h5PhaseOver G ⊆ W₀ ∧ R q ∈ h5PhaseOver G ∧
        MapsTo R U (h5PhaseOver G) ∧
        f4IsAnalyticLocalOpMap (h5PhaseOver G) U r (fun f q => f (R q)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n Bold)) ∧
        f1JetInIdeal N U Bold ∧ f1JetEqOn N U (f1JetAdjoint N 1 Bold) (f1JetNeg N Bold) ∧
        (f1JetEqOn N U (f1JetExp N Bold) (f1JetProd N N N (V i z)
          (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B))
            (f1JetAdjoint N N (V j z')))))) ∧
        (∀ (m : ℤ) (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic m (h5PhaseOver G) (f1JetCoeff N n Q)) →
          let Qj := f1JetAd N N m (f1JetAdjoint N N (V j z')) (V j z') Q
          let Qi := f1JetExtend N r
            (f1JetAd N N m (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Qj)
          f1JetEqOn N U (f1FiniteOverlapMap N r Bold m Q)
            (f1JetAd N N m (V i z) (f1JetAdjoint N N (V i z)) Qi)) ∧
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
          q ∈ U' ∧ U' ⊆ U ∧ h5PhaseOver G ⊆ G' ∧
          Admits i z U' s ∧ Admits j z' G' s') ∧
        (∀ᶠ v in 𝓝 q, v ∈ U ∧
          ∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 W₀ (f1JetCoeff N n Q)) →
            f1JetPrincipal N 0 (f1FiniteOverlapMap N r Bold 0 Q) v =
              jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
                ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (normalized ε v)))

end ProjectiveTwistorEinsteinGerms.Cards

end
