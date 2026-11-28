module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_overlap_description
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_flat_incidence_overlap_v1.norm_le (x : ResidueFlatPoint) (A A' : Fin 2) :
    ‖x A A'‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x A) A').trans (norm_le_pi_norm x A)

theorem S_3_1_residue_flat_incidence_overlap_v1.coord (A A' : Fin 2) :
    Differentiable ℂ (fun q : ResidueFlatPoint × ℂ => q.1 A A') := by
  have h : Differentiable ℂ ((fun f : Fin 2 → ℂ => f A') ∘ (fun x : ResidueFlatPoint => x A) ∘
      (fun q : ResidueFlatPoint × ℂ => q.1)) :=
    (differentiable_apply A').comp ((differentiable_apply A).comp differentiable_fst)
  exact h

theorem S_3_1_residue_flat_incidence_overlap_v1 (h₁ : T_3_1_cech_overlap_description)
    (h₂ : T_3_1_cech_domain_geometry) : T_3_1_residue_flat_incidence_overlap := by
  unfold T_3_1_residue_flat_incidence_overlap
  unfold T_3_1_cech_overlap_description at h₁
  unfold T_3_1_cech_domain_geometry at h₂
  have hdiff : Differentiable ℂ
      (fun q : ResidueFlatPoint × ℂ => (residueFlatIncidence q.1 q.2, q.2)) := by
    have hinc : Differentiable ℂ
        (fun q : ResidueFlatPoint × ℂ => residueFlatIncidence q.1 q.2) := by
      refine differentiable_pi.2 (fun A => ?_)
      show Differentiable ℂ (fun q : ResidueFlatPoint × ℂ => q.1 A 0 + q.1 A 1 * q.2)
      exact (S_3_1_residue_flat_incidence_overlap_v1.coord A 0).add
        ((S_3_1_residue_flat_incidence_overlap_v1.coord A 1).mul differentiable_snd)
    exact hinc.prodMk differentiable_snd
  refine ⟨?_, hdiff, fun δ ρ => (h₂ δ ρ).2.1.preimage hdiff.continuous⟩
  intro δ ρ hδ hρ x hx z hz
  have hx' : ‖x‖ < δ / 2 := mem_ball_zero_iff.mp hx
  have hw : ‖residueFlatIncidence x z‖ < δ := by
    rw [pi_norm_lt_iff hδ]
    intro A
    show ‖x A 0 + x A 1 * z‖ < δ
    have h0 := S_3_1_residue_flat_incidence_overlap_v1.norm_le x A 0
    have h1 := S_3_1_residue_flat_incidence_overlap_v1.norm_le x A 1
    calc ‖x A 0 + x A 1 * z‖ ≤ ‖x A 0‖ + ‖x A 1 * z‖ := norm_add_le _ _
      _ = ‖x A 0‖ + ‖x A 1‖ := by rw [norm_mul, hz, mul_one]
      _ < δ := by linarith
  rw [h₁ δ ρ]
  refine ⟨?_, ?_, ?_, hw, ?_⟩
  · show z ≠ 0
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  · show ‖z‖ < ρ
    rw [hz]
    exact hρ
  · show ‖z‖⁻¹ < ρ
    rw [hz, inv_one]
    exact hρ
  · show ‖residueFlatIncidence x z‖ < δ * ‖z‖
    rw [hz, mul_one]
    exact hw

end ProjectiveTwistorEinsteinGerms.Cards
