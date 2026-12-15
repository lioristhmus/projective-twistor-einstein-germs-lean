module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- From any relative bounded independent operator family `R`, derive:
1. An open neighborhood `P ⊇ R.base.pointCore` inside `R.skyParent` on which the
   canonical homogeneous sky `h1CanonicalHomogeneousSkyV1 O` satisfies
   `H1RelativeContactSkyCoordinatesV1 R.param P (fun s => opToCalibratedAffine (O s.1 s.2))`;
2. Over an open parameter neighborhood `Ω` of the retained compact set
   `a.retained ×ˢ Metric.closedBall 0 Rrad` and a common physical ball `Metric.ball 0 r`,
   a jointly holomorphic symmetric nondegenerate Einstein metric `G` recovering every
   original calibrated affine fibre uniquely as a germ at `0` with `G (s, 0) = η`,
   together with both complete holomorphic curvature records, uniform factorial bounds,
   and convergent Čech residue encoders. -/
def T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    (a : GenerationInput k) (Tin Rrad : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (sites : Set (H1PassivePointV1 k))
    (R : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
  let B := R.param
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
  let Λ := fun s : H1PassiveParameterV1 k => L s.1 s.2
  let Qh := h1CanonicalHomogeneousSkyV1 O
  ∃ P : Set (H1PassivePointV1 k),
    IsOpen P ∧ R.base.pointCore ⊆ P ∧ P ⊆ R.skyParent ∧
    H1RelativeContactSkyCoordinatesV1 B P Cf Qh ∧
    ∃ (Ω : Set (H1PassiveParameterV1 k)) (r : ℝ)
      (G : H1PassiveParameterV1 k × MPt → Matrix Index Index ℂ) (Cbd R₀ : ℝ),
      let Up := fun t : H1PassiveParameterV1 k => germPlusRecord (Λ t) (fun x => G (t, x))
      let Um := fun t : H1PassiveParameterV1 k => germMinusRecord (Λ t) (fun x => G (t, x))
      IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball (0 : MPt) r ⊆ P ∧
      (∀ j l, AnalyticOnNhd ℂ (fun p => G p j l) (Ω ×ˢ Metric.ball (0 : MPt) r)) ∧
      (∀ p ∈ Ω ×ˢ Metric.ball (0 : MPt) r, (G p).det ≠ 0 ∧ ∀ j l, G p j l = G p l j) ∧
      AnalyticOnNhd ℂ Λ Ω ∧
      (∀ s ∈ Ω,
        G (s, 0) = FixedTangent.metric ∧
        CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧
        IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧
        ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g →
          (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g) ∧
      0 < Cbd ∧ 0 < R₀ ∧
      (∀ t ∈ Ω, ∀ n : ℕ,
        residueEvNormPlus n (Up t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
        residueEvNormMinus n (Um t n) ≤ Cbd * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
      (∀ n a' j : ℕ,
        AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a' j) Ω ∧
        AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a' j) Ω) ∧
      (∀ (g' : H1PassiveParameterV1 k → MetricField),
        (∀ t ∈ Ω, CalibratedAffineRecovers (Cf t) (g' t)) →
        ∀ t ∈ Ω, (Up =ᶠ[𝓝 t] fun q => germPlusRecord (Λ q) (g' q)) ∧
          (Um =ᶠ[𝓝 t] fun q => germMinusRecord (Λ q) (g' q))) ∧
      ∀ (m : ℕ) (e : (Fin m → ℂ) ≃L[ℂ] H1PassiveParameterV1 k),
        let T := e ⁻¹' Ω
        IsResidueHoloPlusFamily m T (fun t => Up (e t)) ∧
        IsResidueHoloMinusFamily m T (fun t => Um (e t)) ∧
        ∃ δ ρ : ℝ,
          IsCechBoundedFamily m T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧
          IsCechBoundedFamily m T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
          ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
            HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p)
              (residueEncoderPlus (Up (e t)) p) ∧
            HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p)
              (residueEncoderMinus (Um (e t)) p)

end ProjectiveTwistorEinsteinGerms.Cards

end
