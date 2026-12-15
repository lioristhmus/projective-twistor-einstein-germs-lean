module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Both directions of the same selected re-hit vertex are realized by one
finite unit and its adjoint. The moving principal actions use the actual
inverse phase and the actual forward phase on one smaller cone. -/
def T_9_7_selected_finite_vertex_two_actions_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ F.nearby →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧
      x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    ∀ i, ∀ z ∈ C.chart i,
      ∃ I : ℂ × P9Pt → P9Pt,
        let Φ := fun ε => f1ContactSymplect (Z i ε) (c i ε)
        let Ψ := fun ε => f1ContactSymplect (fun w => I (ε,w)) (fun w => (c i ε (I (ε,w)))⁻¹)
        let Φjoint := fun x : ℂ × F1PhasePt => Φ x.1 x.2
        let H := fun x : ℂ × F1PhasePt =>
          let w := Ψ x.1 x.2
          ∑ r : Fin 3, (Φ x.1 w).2 r * (fderiv ℂ Φjoint (x.1,w) (1,0)).1 r
        let b := fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H (a,w)) r))
        let V := f4FiniteFundUnit N b
        ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
          (∀ᶠ x in 𝓝 ((0 : ℂ),q), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x in 𝓝 ((0 : ℂ),q), Φ x.1 (Ψ x.1 x.2) = x.2) ∧
          ∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ f1ConicSector → q ∈ W →
            ∃ r > 0, ∃ O O' : Set F1PhasePt,
              IsOpen O ∧ f1IsConic O ∧ q ∈ O ∧ O ⊆ W ∧
              IsOpen O' ∧ f1IsConic O' ∧ q ∈ O' ∧ O' ⊆ O ∧
              (∀ a ∈ ball (0 : ℂ) r, MapsTo (Ψ a) O' O) ∧
              AnalyticOnNhd ℂ Φjoint (ball (0 : ℂ) r ×ˢ O') ∧
              AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ x.1 x.2) (ball (0 : ℂ) r ×ˢ O') ∧
              (∀ a ∈ ball (0 : ℂ) r, ∀ w ∈ O', Ψ a (Φ a w) = w ∧ Φ a (Ψ a w) = w) ∧
              (∀ w ∈ O', Φ 0 w = w ∧ Ψ 0 w = w) ∧
              (∀ k ≤ N, f1ZIsAnalytic N O (f1JetCoeff N k V)) ∧
              f1JetIsUnitary N N O V ∧
              (∃ K : F1JetSym N,
                (∀ k ≤ N, f1ZIsAnalytic 1 O (f1JetCoeff N k K)) ∧
                f1JetInIdeal N O K ∧
                f1JetEqOn N O (f1JetAdjoint N 1 K) (f1JetNeg N K) ∧
                f1JetEqOn N O (f1JetExp N K) V) ∧
              (∀ P : F1ZSym, f1ZIsAnalytic 0 W P →
                ∀ k ≤ N, f1ZIsAnalytic 0 O (f1JetCoeff N k
                  (f1JetAd N N 0 (f1JetAdjoint N N V) V
                    (f1JetOfCoeffs N fun l => if l = 0 then P else f1ZZero)))) ∧
              (∀ P : ℕ → F1ZSym, (∀ k ≤ N, f1ZIsAnalytic 0 W (P k)) → ∀ w ∈ O',
                f1JetPrincipal N 0 (f1JetAd N N 0 V (f1JetAdjoint N N V) (f1JetOfCoeffs N P)) w =
                  ∑ k ∈ Finset.range (N+1), parameter N ^ k *
                    jetTrunc N (fun ε => f1Principal 0 (P k) (Ψ ε w))) ∧
              (∀ P : ℕ → F1ZSym, (∀ k ≤ N, f1ZIsAnalytic 0 W (P k)) → ∀ w ∈ O',
                f1JetPrincipal N 0 (f1JetAd N N 0 (f1JetAdjoint N N V) V (f1JetOfCoeffs N P)) w =
                  ∑ k ∈ Finset.range (N+1), parameter N ^ k *
                    jetTrunc N (fun ε => f1Principal 0 (P k) (Φ ε w)))

end ProjectiveTwistorEinsteinGerms.Cards

end
