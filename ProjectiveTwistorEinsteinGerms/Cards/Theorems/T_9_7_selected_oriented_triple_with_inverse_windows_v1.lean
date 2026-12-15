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

/-- The three original edges with pairwise distinct chart indices in the prescribed physical frames
have their actual normalized triple unit on a common open conic window.
The choices of the finite vertex inverse and unit precede the choices of
the three edges and the nested quantum domains. -/
def T_9_7_selected_oriented_triple_with_inverse_windows_v1 : Prop :=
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
      ∀ i j l z, i ≠ j → j ≠ l → i ≠ l →
      CompactModelSkyOverlap i j z → CompactModelSkyOverlap i l z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let A₀ := fun i j => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
      let r := h5K5RefOp
      let R := h5TrialRefPhase
      let A := fun i j ε => f1ContactSymplect (storedPoint (Bn.Y p ε) i j)
        (Bn.Y p ε (.multiplier i j false))
      let Old := fun i j => f1JetSkewOfLog N (C.logCoeff i j)
      let Unit := fun i j z => f1JetProd N N N (V i z)
        (f1JetExtend N (r i j) (f1JetProd N N N (f1JetExp N (f1JetNeg N (Old i j)))
          (f1JetAdjoint N N (V j (k5Transition i j z)))))
      let Admits := fun i z (D : Set F1PhasePt) (s : ℝ) =>
        IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
        (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
          Ψ i z a (Φ i a v) = v ∧ Φ i a (Ψ i z a v) = v) ∧
        (∀ v ∈ D, Φ i 0 v = v ∧ Ψ i z 0 v = v) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
      let Windows := fun i j z (U : Set F1PhasePt) =>
        ∃ (D₁ D₂ : Set F1PhasePt) (s₁ s₂ : ℝ),
          U ⊆ D₁ ∧ MapsTo (A₀ i j) U D₂ ∧
          Admits i z D₁ s₁ ∧ Admits j (k5Transition i j z) D₂ s₂
      let ComesFrom := fun (i j : K5Chart) (z : P9Pt) (q : F1PhasePt)
          (U : Set F1PhasePt) (B : F1JetSym N) =>
        (P.independent i j ∧ f1JetEqOn N U (f1JetExp N B) (Unit i j z) ∧ Windows i j z U) ∨
        (P.independent j i ∧ ∃ (V' : Set F1PhasePt) (B' : F1JetSym N),
          IsOpen V' ∧ f1IsConic V' ∧ A₀ i j q ∈ V' ∧
          B = f1JetNeg N (f1JetExtend N (r i j) B') ∧
          f1JetEqOn N V' (f1JetExp N B') (Unit j i (k5Transition i j z)) ∧
          (∀ n ≤ N, f1ZIsAnalytic 1 V' (f1JetCoeff N n B')) ∧ f1JetInIdeal N V' B' ∧
          Windows j i (k5Transition i j z) V')
      ∀ (U₁ U₂ U₃ : Set F1PhasePt),
        IsOpen U₁ → f1IsConic U₁ → q ∈ U₁ →
        IsOpen U₂ → f1IsConic U₂ → A₀ i j q ∈ U₂ →
        IsOpen U₃ → f1IsConic U₃ → A₀ i l q ∈ U₃ →
      ∃ (U M T : Set F1PhasePt) (Bij Bjl Bil : F1JetSym N),
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧
        IsOpen M ∧ f1IsConic M ∧ R i j q ∈ M ∧
        IsOpen T ∧ f1IsConic T ∧ R i l q ∈ T ∧
        U ⊆ U₁ ∧ M ⊆ U₂ ∧ T ⊆ U₃ ∧
        U ⊆ f1ConicSector ∧ M ⊆ f1ConicSector ∧ T ⊆ f1ConicSector ∧
        f1IsLocalOpMap M U (r i j) (fun f w => f (R i j w)) ∧
        f1IsLocalOpMap T M (r j l) (fun f w => f (R j l w)) ∧
        f1IsLocalOpMap T U (r i l) (fun f w => f (R i l w)) ∧
        (∀ v ∈ U, A i j 0 v ∈ M ∧
          AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A i j x.1 x.2) (0,v) ∧
          AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A j l x.1 x.2) (0,A i j 0 v) ∧
          A i l 0 v ∈ T ∧
          ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 Bn.Tc ∧
            f1PhaseToContact v ∈ (Bn.ray p ε).2.1 i j ∧ A i j ε v ∈ f1ConicSector ∧
            f1PhaseToContact (A i j ε v) ∈ (Bn.ray p ε).2.1 j l) ∧
        ComesFrom i j z q U Bij ∧
        ComesFrom j l (k5Transition i j z) (A₀ i j q) M Bjl ∧
        ComesFrom i l z q U Bil ∧
        (∀ m ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N m Bij)) ∧
        (∀ m ≤ N, f1ZIsAnalytic 1 M (f1JetCoeff N m Bjl)) ∧
        (∀ m ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N m Bil)) ∧
        f1JetInIdeal N U Bij ∧ f1JetInIdeal N M Bjl ∧ f1JetInIdeal N U Bil ∧
        f1JetEqOn N U (f1JetAdjoint N 1 Bij) (f1JetNeg N Bij) ∧
        f1JetEqOn N M (f1JetAdjoint N 1 Bjl) (f1JetNeg N Bjl) ∧
        f1JetEqOn N U (f1JetAdjoint N 1 Bil) (f1JetNeg N Bil) ∧
        (∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N n Q)) →
          ∀ v ∈ U, f1JetPrincipal N 0 (f1FiniteOverlapMap N (r i j) Bij 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A i j ε v))) ∧
        (∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 T (f1JetCoeff N n Q)) →
          ∀ v ∈ M, f1JetPrincipal N 0 (f1FiniteOverlapMap N (r j l) Bjl 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A j l ε v))) ∧
        (∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 T (f1JetCoeff N n Q)) →
          ∀ v ∈ U, f1JetPrincipal N 0 (f1FiniteOverlapMap N (r i l) Bil 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A i l ε v))) ∧
        let C_old := f1FiniteTripleUnit N (r i j) Bij Bjl Bil
        (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n C_old)) ∧
        f1JetIsNormalizedUnit N U C_old ∧ f1JetIsUnitary N 0 U C_old

end ProjectiveTwistorEinsteinGerms.Cards

end
