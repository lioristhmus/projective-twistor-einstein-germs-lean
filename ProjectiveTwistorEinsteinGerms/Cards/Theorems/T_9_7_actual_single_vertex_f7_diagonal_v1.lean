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

/-- The actual normalized single vertex supplies the self-edge and
the all-diagonal F.7 comparison, including chart centers with no other
compact chart overlap. The same vertex unit supplies the old diagonal. -/
def T_9_7_actual_single_vertex_f7_diagonal_v1 : Prop :=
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
    IsUniformAnalyticNormalization P a W Bn ℓ ℓMax K Cc →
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
    ∀ (Rs Re : ℝ), 1 < Rs → 1 < Re → Rs * Re < Bn.Tc →
    ∀ isFwd : K5Chart → K5Chart → Bool,
    (∀ i j, i ≠ j → isFwd i j = !isFwd j i) → (∀ i, isFwd i i = false) →
    let Eμ := ℂ × GenerationParam k
    let r := h5K5RefOp
    let A := fun (i j : K5Chart) (p : GenerationParam k) (a : ℂ) =>
      f1ContactSymplect (storedPoint (Bn.Y p a) i j) (Bn.Y p a (.multiplier i j false))
    let Φ_rel := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ_rel := fun i j (s : ℂ) (μ : Eμ) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let H_rel := fun i j (s : ℂ) (μ : Eμ) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ_rel i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × Eμ × F1PhasePt => Φ_rel i j x.1 x.2.1 x.2.2)
        (s, μ, q) (1, 0, 0)).1 r
    let B_fwd := fun i j s μ => f1OfDrop 1 (f1SkewLift (H_rel i j s μ))
    let φ_an := fun i j s μ => f4OrientedOverlapMap isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
    let B_an := fun i j s μ => f4OrientedGen isFwd h5K5RefOp
      (fun u v b => B_fwd u v b μ) (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j s
    let μ : Eμ := (1,p)
    ∀ (i : K5Chart) (z : P9Pt), CompactModelSky z →
    ∀ (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q = z →
      ∃ (I : ℂ × P9Pt → P9Pt) (U : Set F1PhasePt) (t : ℝ),
        let Φ := fun ε => f1ContactSymplect (Z i ε) (c i ε)
        let Ψ := fun ε => f1ContactSymplect (fun w => I (ε,w)) (fun w => (c i ε (I (ε,w)))⁻¹)
        let H := fun x : ℂ × F1PhasePt =>
          let w := Ψ x.1 x.2
          ∑ r : Fin 3, (Φ x.1 w).2 r *
            (fderiv ℂ (fun y : ℂ × F1PhasePt => Φ y.1 y.2) (x.1,w) (1,0)).1 r
        let V := f4FiniteFundUnit N
          (fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H (a,w)) r)))
        let X : F1JetSym N := fun _ _ _ => 0
        let old := f1FiniteOverlapMap N (r i i) X
        let b := fun n d y p => ((n.factorial : ℂ))⁻¹ *
          iteratedDeriv n (fun a => B_an i i a μ d y p) 0
        let W := f4FiniteEquivUnit N (f4FiniteFundUnit N b) X
        let C_old := f1FiniteTripleUnit N (r i i) X X X
        let C_an := fun a => f4NegUnitZ (fun τ =>
          f4TripleGen (φ_an i i τ μ 1) (φ_an i i τ μ 1) (φ_an i i τ μ 1)
            (B_an i i τ μ) (B_an i i τ μ) (B_an i i τ μ)) a
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ 0 < t ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (ball (0 : ℂ) t ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ x.1 x.2) (ball (0 : ℂ) t ×ˢ U) ∧
        (∀ a ∈ ball (0 : ℂ) t, ∀ v ∈ U, Ψ a (Φ a v) = v ∧ Φ a (Ψ a v) = v) ∧
        (∀ v ∈ U, Φ 0 v = v ∧ Ψ 0 v = v) ∧
        f1JetIsUnitary N N U V ∧
        f1JetEqOn N U (f1JetExp N X)
          (f1JetProd N N N V (f1JetExtend N (r i i) (f1JetAdjoint N N V))) ∧
        (∀ m Q, (∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n Q)) → f1JetEqOn N U (old m Q) Q) ∧
        f1JetEqOn N U W (f1JetOne N) ∧ f1JetEqOn N U C_old (f1JetOne N) ∧
        f1JetEqOn N U (f4ParamJet N 0 C_an) (f1JetOne N) ∧
        f1JetEqOn N U (f4ParamJet N 0 C_an) (f4FiniteTripleChange N (old 0) W W W C_old)

end ProjectiveTwistorEinsteinGerms.Cards

end
