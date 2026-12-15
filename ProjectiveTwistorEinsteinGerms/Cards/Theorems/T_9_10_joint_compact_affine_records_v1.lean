module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- The same joint metric recovering the actual affine objects over a neighborhood of
the retained compact set gives both complete records and both original encoders.
Independent Einstein recognition identifies the supplied numerical label with an
analytic component of the Ricci tensor of this metric in the marked coordinates. -/
def T_9_10_joint_compact_affine_records_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B K : Set E) (P : Set (E × MPt)) (L : E → ℂ) (A : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)),
    H1RelativeContactSkyCoordinatesV1 B P A Qh → IsCompact K →
    (∀ s ∈ K, (s, (0 : MPt)) ∈ P) → (∀ s ∈ B, IsCalibratedAffineObject (L s) (A s)) →
    ∃ (Ω : Set E) (r : ℝ) (G : E × MPt → Matrix Index Index ℂ) (C R₀ : ℝ),
      let Up := fun t : E => germPlusRecord (L t) (fun x => G (t, x))
      let Um := fun t : E => germMinusRecord (L t) (fun x => G (t, x))
      IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ 0 < r ∧ Ω ×ˢ Metric.ball 0 r ⊆ P ∧
      (∀ j k, AnalyticOnNhd ℂ (fun p => G p j k) (Ω ×ˢ Metric.ball 0 r)) ∧
      (∀ p ∈ Ω ×ˢ Metric.ball 0 r, (G p).det ≠ 0 ∧ ∀ j k, G p j k = G p k j) ∧
      AnalyticOnNhd ℂ L Ω ∧
      (∀ s ∈ Ω, CalibratedAffineRecovers (A s) (fun x => G (s, x)) ∧
        IsMarkedEinsteinGerm (L s) (fun x => G (s, x))) ∧
      0 < C ∧ 0 < R₀ ∧
      (∀ t ∈ Ω, ∀ n : ℕ,
        residueEvNormPlus n (Up t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
        residueEvNormMinus n (Um t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
      (∀ n a j : ℕ,
        AnalyticOnNhd ℂ (fun t => residuePlusComp n (Up t n) a j) Ω ∧
        AnalyticOnNhd ℂ (fun t => residueMinusComp n (Um t n) a j) Ω) ∧
      (∀ (g' : E → MetricField), (∀ t ∈ Ω, CalibratedAffineRecovers (A t) (g' t)) →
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
