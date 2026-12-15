module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_swapped
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_positive_record_zero_positive_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_swap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Proof of `T_7_2_alpha_quotient_ordinary_swapped` (Lemma 7.2 with spin factors interchanged,
Block PB-3b): transports the vanishing positive Weyl spinor via `spinSwap` into a vanishing
negative Weyl spinor and invokes `T_7_2_alpha_quotient_ordinary_core`. -/
theorem S_7_2_alpha_quotient_ordinary_swapped_v1
    (hPosWeyl : T_7_2_positive_record_zero_positive_weyl_vanishes)
    (hSwap : T_7_2_swap_transport)
    (hCore : T_7_2_alpha_quotient_ordinary_core) :
    T_7_2_alpha_quotient_ordinary_swapped := by
  intro Λ g hg hRec
  obtain ⟨h, ρ, E, hh, hNorm, hRad, hgh, hhg, hWeylPos⟩ := hPosWeyl Λ g hg hRec
  have hNormSw : IsMarkedNormalEinsteinOn Λ (spinSwapMetric h) ρ := hSwap.2.1 Λ h ρ hNorm
  have hRadSw : IsRadialFrameOn (spinSwapMetric h) ρ (spinSwapFrame E) := hSwap.2.2.1 h ρ E hRad
  have hWeylNegSw : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ (spinSwapMetric h) (spinSwapFrame E) x A B C D = 0 := by
    intro x hx A B C D
    rw [hSwap.2.2.2.2.1 Λ h E x A B C D]
    have hx' : spinSwapPoint x ∈ ball (0 : Point) ρ := by
      rw [mem_ball_zero_iff] at hx ⊢
      have hle : ‖spinSwapPoint x‖ ≤ ‖x‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; exact norm_le_pi_norm x (spinSwapIdx i)
      exact hle.trans_lt hx
    exact hWeylPos (spinSwapPoint x) hx' A B C D
  obtain ⟨R₀, r, U, O, φ, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ,
    hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hPhys⟩ :=
    hCore Λ (spinSwapMetric h) ρ (spinSwapFrame E) hNormSw hRadSw hWeylNegSw
  exact ⟨h, ρ, R₀, r, E, U, O, φ, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ,
    hh, hNorm, hRad, hgh, hhg, hWeylPos, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hPhys⟩

end ProjectiveTwistorEinsteinGerms.Cards
