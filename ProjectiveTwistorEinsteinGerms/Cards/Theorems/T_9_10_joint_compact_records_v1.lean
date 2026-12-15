module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- On a smaller open parameter neighborhood of a retained compact set, the two
actual free records of the same marked-coordinate metric are holomorphic, with
one common factorial bound. In every complex linear parameter chart, their actual
encoders are bounded holomorphic families with convergent normal series on the
same standard overlap. Changing representatives by equality of physical germs at
every parameter on the open neighborhood preserves the parameter germs of both
records. The parameter space can include the construction amplitude. -/
def T_9_10_joint_compact_records_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V K : Set E) (r : ℝ) (L : E → ℂ) (G : E × Point → Matrix Index Index ℂ),
    IsOpen V → IsCompact K → K ⊆ V → 0 < r → AnalyticOnNhd ℂ L V →
    (∀ j k, AnalyticOnNhd ℂ (fun p => G p j k) (V ×ˢ Metric.ball 0 r)) →
    (∀ p ∈ V ×ˢ Metric.ball 0 r, (G p).det ≠ 0) →
    ∃ (Ω : Set E) (C R₀ : ℝ),
      let Up := fun t : E => germPlusRecord (L t) (fun x => G (t, x))
      let Um := fun t : E => germMinusRecord (L t) (fun x => G (t, x))
      IsOpen Ω ∧ K ⊆ Ω ∧ closure Ω ⊆ V ∧ IsCompact (closure Ω) ∧ 0 < C ∧ 0 < R₀ ∧
      (∀ t ∈ Ω, ∀ n : ℕ,
        residueEvNormPlus n (Up t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
        residueEvNormMinus n (Um t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
      (∀ n a j : ℕ,
        AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a j) Ω ∧
        AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a j) Ω) ∧
      (∀ (g' : E → MetricField), (∀ t ∈ Ω, (fun x => G (t, x)) =ᶠ[𝓝 (0 : Point)] g' t) →
        ∀ t ∈ Ω, (Up =ᶠ[𝓝 t] fun q => germPlusRecord (L q) (g' q)) ∧
          (Um =ᶠ[𝓝 t] fun q => germMinusRecord (L q) (g' q))) ∧
      ∀ (k : ℕ) (e : (Fin k → ℂ) ≃L[ℂ] E),
        let T := e ⁻¹' Ω
        IsResidueHoloPlusFamily k T (fun t => Up (e t)) ∧
        IsResidueHoloMinusFamily k T (fun t => Um (e t)) ∧
        ∃ δ ρ : ℝ,
          IsCechBoundedFamily k T δ ρ (fun t => residueEncoderPlus (Up (e t))) ∧
          IsCechBoundedFamily k T δ ρ (fun t => residueEncoderMinus (Um (e t))) ∧
          ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
            HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up (e t))) n p)
              (residueEncoderPlus (Up (e t)) p) ∧
            HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um (e t))) n p)
              (residueEncoderMinus (Um (e t)) p)

end ProjectiveTwistorEinsteinGerms.Cards

end
