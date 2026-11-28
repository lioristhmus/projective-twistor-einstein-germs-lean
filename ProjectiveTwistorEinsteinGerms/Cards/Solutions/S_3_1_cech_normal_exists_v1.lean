module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_taylor_expansion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_series_split

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Points of the small overlap lie in the open region of the Laurent-Taylor expansion. -/
theorem S_3_1_cech_normal_exists_v1.mem_region {r s : ℝ} (hs : 1 < s) {p : CechPt}
    (hp : p ∈ cechOverlapDomain (r / 2) ((1 + s) / 2)) :
    ‖p.1‖ < r ∧ s⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < s := by
  have hp' : (‖p.1‖ < r / 2 ∧ ‖p.2‖ < (1 + s) / 2) ∧ p.2 ≠ 0 ∧
      (‖(cechSouthCoord p).1‖ < r / 2 ∧ ‖(cechSouthCoord p).2‖ < (1 + s) / 2) := hp
  obtain ⟨⟨h1, h2⟩, h0, -, h4⟩ := hp'
  have h4' : ‖p.2‖⁻¹ < (1 + s) / 2 := by
    have e : ‖(cechSouthCoord p).2‖ = ‖p.2‖⁻¹ := norm_inv p.2
    rw [← e]
    exact h4
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have hw0 : 0 ≤ ‖p.1‖ := norm_nonneg _
  refine ⟨by linarith, inv_lt_of_inv_lt₀ hpos (by linarith), by linarith⟩

/-- The radii: `s = (1 + ρ)/2`, `r = δ/(2s)`, so that `r s = δ/2 < δ`. -/
theorem S_3_1_cech_normal_exists_v1.radii {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 1 < ρ) :
    1 < (1 + ρ) / 2 ∧ (1 + ρ) / 2 < ρ ∧ 0 < δ / (2 * ((1 + ρ) / 2)) ∧
      δ / (2 * ((1 + ρ) / 2)) * ((1 + ρ) / 2) < δ := by
  have hs1 : 1 < (1 + ρ) / 2 := by linarith
  have hs0 : (1 + ρ) / 2 ≠ 0 := by linarith
  refine ⟨hs1, by linarith, div_pos hδ (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, mul_div_mul_right δ 2 hs0]
  linarith

theorem S_3_1_cech_normal_exists_v1 (h₁ : T_3_1_cech_laurent_taylor_expansion)
    (h₂ : T_3_1_cech_laurent_coeff_bound) (h₃ : T_3_1_cech_series_split) :
    T_3_1_cech_normal_exists := by
  unfold T_3_1_cech_normal_exists
  intro m δ ρ hδ hρ
  obtain ⟨hs1, hsρ, hr0, hrs⟩ := S_3_1_cech_normal_exists_v1.radii hδ hρ
  set s : ℝ := (1 + ρ) / 2
  set r : ℝ := δ / (2 * s)
  have hrδ : r < δ := lt_trans (lt_mul_of_one_lt_right hr0 hs1) hrs
  refine ⟨r / 2, (1 + s) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro F hF
  obtain ⟨M, hM0, hM⟩ := h₂ F δ ρ r s hs1 hsρ hr0 hrs hF
  obtain ⟨c, hc, aN, aS, hN, hS, hid⟩ := h₃ m
    (fun k0 k1 h => if 0 ≤ h then cechCoeff r s (k0 + k1) k1 h F
      else cechCoeff r s⁻¹ (k0 + k1) k1 h F) M r s hM0 hr0 hs1 hM
  refine ⟨c, hc, aN, aS, hN, hS, fun p hp => ?_⟩
  obtain ⟨hp1, hp2, hp3⟩ := S_3_1_cech_normal_exists_v1.mem_region hs1 hp
  exact hid p hp (F p) (h₁ F δ ρ r s hs1 hsρ hr0 hrs hF p hp1 hp2 hp3)

end ProjectiveTwistorEinsteinGerms.Cards
