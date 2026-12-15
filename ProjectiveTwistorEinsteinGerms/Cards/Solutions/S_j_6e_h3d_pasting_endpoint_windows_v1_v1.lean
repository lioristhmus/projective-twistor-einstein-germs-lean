module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_pasting_endpoint_windows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h3d_radius_in_point_nbhd
    {φ ψ : Point → Point} {W : Set MPt} {ρ : ℝ}
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = 0)
    (hW : W ∈ 𝓝 (0 : MPt)) (hρ : 0 < ρ) :
    ∃ δ > 0, δ ≤ ρ ∧
      ∀ x : MPt, ψ x ∈ Metric.ball (0 : Point) δ → φ (ψ x) = x → x ∈ W := by
  have hpre : φ ⁻¹' W ∈ 𝓝 (0 : Point) :=
    hφ.preimage_mem_nhds (by rw [hφ0]; exact hW)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min ρ r, lt_min hρ hr, min_le_left _ _, ?_⟩
  intro x hb hx
  have h : φ (ψ x) ∈ W := hsub (Metric.ball_subset_ball (min_le_right _ _) hb)
  exact hx ▸ h

theorem S_j_6e_h3d_pasting_endpoint_windows_v1_v1 :
    T_j_6e_h3d_pasting_endpoint_windows_v1 := by
  intro Can β hCan hβ Λ ι₃ α₃ _ _ O₃ root₃ hO₃ B₃ M₃
  have hB₃ := hβ Λ O₃ root₃ hO₃
  have hTail₃ := hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNb₃ := hTail₃.1.mem_nhds hTail₃.2.1
  have hAdm₃ := hTail₃.2.2.2.2.2.2.2.1
  have hβ₃base : B₃.data.h_beta.base = id :=
    hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRad₃ := h3d_radius_in_point_nbhd (ψ := M₃.ψ_can)
    hAdm₃.1.2.2.1.continuousAt hAdm₃.1.2.2.2.1 hNb₃ hTail₃.2.2.2.2.2.1
  rcases hRad₃ with ⟨δ₃, hδ₃, hδ₃_le, hUse₃⟩
  refine ⟨δ₃, hδ₃, hδ₃_le, ?_⟩
  intro ι₂ α₂ γ₂ γ₃ α₃' _ _ _ _ _ O₂ root₂ hO₂ g _ r2g r3g C2_g C3_g B₂ M₂ y₃
    hyBall _ _ hg
  have hy₃ : y₃ ∈ B₃.data.W_beta := hUse₃ y₃ hyBall hg.1.2.2.1
  have hy₃can : y₃ ∈ M₃.W_can := hTail₃.2.2.1 hy₃
  refine ⟨hy₃, hy₃can, ?_, ?_⟩
  · simpa only [hβ₃base, id_eq] using hy₃can
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hTail₂ := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNb₂ := hTail₂.1.mem_nhds hTail₂.2.1
  have hAdm₂ := hTail₂.2.2.2.2.2.2.2.1
  have hβ₂base : B₂.data.h_beta.base = id :=
    hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNb_g : g.affHom.base ⁻¹' B₃.data.W_beta ∈ 𝓝 (0 : MPt) :=
    hg.1.1.continuousAt.preimage_mem_nhds (hTail₃.1.mem_nhds hy₃)
  have hRad₂ := h3d_radius_in_point_nbhd (ψ := M₂.ψ_can)
    hAdm₂.1.2.2.1.continuousAt hAdm₂.1.2.2.2.1 (Filter.inter_mem hNb₂ hNb_g)
    hTail₂.2.2.2.2.2.1
  rcases hRad₂ with ⟨δ₂, hδ₂, hδ₂_le, hUse₂⟩
  refine ⟨δ₂, hδ₂, hδ₂_le, ?_⟩
  intro ι₁ α₁ σ₁ σ₂ α₂' α₃'' _ _ _ _ _ _ O₁ root₁ hO₁ f _ _ r1f r2f C1_f C2_f
    B₁ M₁ x₂ x₃ hxBall _ _ hf
  have hx := hUse₂ x₂ hxBall hf.1.2.2.1
  have hx₂can : x₂ ∈ M₂.W_can := hTail₂.2.2.1 hx.1
  have hx₃ : x₃ ∈ B₃.data.W_beta := hx.2
  refine ⟨(hCan Λ B₁.gE B₁.hgE).2.2.2.2.2.2.2.1,
    hTail₂.2.2.1 hTail₂.2.1, hx.1, hx₂can, ?_, hx₃, hTail₃.2.2.1 hx₃⟩
  simpa only [hβ₂base, id_eq] using hx₂can

end ProjectiveTwistorEinsteinGerms.Cards

end
