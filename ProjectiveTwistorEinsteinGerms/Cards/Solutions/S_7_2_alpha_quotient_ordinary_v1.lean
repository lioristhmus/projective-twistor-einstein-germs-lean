module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_negative_record_zero_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Proof of `T_7_2_alpha_quotient_ordinary` (Lemma 7.2, Block PB-2): for any marked Einstein germ
with vanishing negative free records, constructs the marked normal representative `(h, E)` and its
separated short alpha-leaf quotient carrying a full Definition 2.3 ordinary object structure with
`β = 0` and physical scale `h`. -/
theorem S_7_2_alpha_quotient_ordinary_v1
    (hWeylThm : T_7_2_negative_record_zero_negative_weyl_vanishes)
    (hCore : T_7_2_alpha_quotient_ordinary_core) :
    T_7_2_alpha_quotient_ordinary := by
  intro Λ g hg hRec
  obtain ⟨h, ρ, E, hh, hNorm, hRad, hgh, hhg, hWeyl⟩ := hWeylThm Λ g hg hRec
  obtain ⟨R₀, r, U, O, φ, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ,
    hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hPhys⟩ :=
    hCore Λ h ρ E hNorm hRad hWeyl
  exact ⟨h, ρ, R₀, r, E, U, O, φ, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ,
    hh, hNorm, hRad, hgh, hhg, hWeyl, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hPhys⟩

end ProjectiveTwistorEinsteinGerms.Cards
