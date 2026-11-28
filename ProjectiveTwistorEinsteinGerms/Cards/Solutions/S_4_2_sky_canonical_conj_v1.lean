module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_canonical_conj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The normalized coordinate has norm `≤ 1`. -/
theorem S_4_2_sky_canonical_conj_v1.normal_le (a : Bool) (ζ : ℂ) :
    ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem S_4_2_sky_canonical_conj_v1 (hBr : T_4_2_sky_branch) : T_4_2_sky_canonical_conj := by
  unfold T_4_2_sky_canonical_conj
  intro g F γ ρ₀ R K T r Tm ι e hD hr hrR h3r hTm x hx a b z
  have h1 : ‖(skyCoord a b z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_canonical_conj_v1.normal_le a z.1) (by norm_num)
  have h2 : ‖(skyCoord a b z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_canonical_conj_v1.normal_le b z.2) (by norm_num)
  obtain ⟨hw, hs, hτ⟩ :=
    ((hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm).1 x (skyChart a b z) (skyCoord a b z)
      hx h1 h2).1
  refine ⟨?_, (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1,
    (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2, hs, ?_⟩
  · show (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 ∈
      canonChart r (e (e.symm (skyChart a b z)))
    rw [Equiv.apply_symm_apply]
    exact hw
  · show canonHitAt F γ Tm x ((F x).mulVec (nullDir (skyChart a b z) (skyCoord a b z)))
      (e (e.symm (skyChart a b z))) (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2
    rw [Equiv.apply_symm_apply]
    exact hτ

end ProjectiveTwistorEinsteinGerms.Cards
