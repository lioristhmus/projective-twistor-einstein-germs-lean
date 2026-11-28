module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_family_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_taylor_expansion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_coeff_bound_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_family_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_series_split_family
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Points of the small overlap lie in the open region of the Laurent-Taylor expansion. -/
theorem S_3_1_cech_family_exists_v1.mem_region {r s : ℝ} (hs : 1 < s) {p : CechPt}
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
theorem S_3_1_cech_family_exists_v1.radii {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 1 < ρ) :
    1 < (1 + ρ) / 2 ∧ (1 + ρ) / 2 < ρ ∧ 0 < δ / (2 * ((1 + ρ) / 2)) ∧
      δ / (2 * ((1 + ρ) / 2)) * ((1 + ρ) / 2) < δ := by
  have hs1 : 1 < (1 + ρ) / 2 := by linarith
  have hs0 : (1 + ρ) / 2 ≠ 0 := by linarith
  refine ⟨hs1, by linarith, div_pos hδ (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, mul_div_mul_right δ 2 hs0]
  linarith

/-- Each member of a jointly holomorphic family is holomorphic. -/
theorem S_3_1_cech_family_exists_v1.slice {k : ℕ} {T : Set (Fin k → ℂ)} {D : Set CechPt}
    {F : (Fin k → ℂ) → CechPt → ℂ}
    (hF : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => F q.1 q.2) (T ×ˢ D))
    {t : Fin k → ℂ} (ht : t ∈ T) : DifferentiableOn ℂ (F t) D :=
  hF.comp ((differentiableOn_const t).prodMk differentiableOn_id) (fun _ hp => ⟨ht, hp⟩)

theorem S_3_1_cech_family_exists_v1 (h₁ : T_3_1_cech_laurent_taylor_expansion)
    (h₂ : T_3_1_cech_laurent_coeff_bound_uniform) (h₃ : T_3_1_cech_coeff_family_holomorphic)
    (h₄ : T_3_1_cech_series_split_family) : T_3_1_cech_family_exists := by
  unfold T_3_1_cech_family_exists
  unfold T_3_1_cech_laurent_taylor_expansion at h₁
  unfold T_3_1_cech_laurent_coeff_bound_uniform at h₂
  unfold T_3_1_cech_coeff_family_holomorphic at h₃
  unfold T_3_1_cech_series_split_family at h₄
  intro m k T δ ρ F hF
  obtain ⟨hT, hδ, hρ, hFd, M0, hM0⟩ := hF
  obtain ⟨hs1, hsρ, hr0, hrs⟩ := S_3_1_cech_family_exists_v1.radii hδ hρ
  set s : ℝ := (1 + ρ) / 2
  set r : ℝ := δ / (2 * s)
  have hs0 : 0 < s := by linarith
  have hsi0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hsi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hsiρ : s⁻¹ < ρ := by linarith
  have hrδ : r < δ := lt_trans (lt_mul_of_one_lt_right hr0 hs1) hrs
  have hδs : r < δ * s := lt_trans hrδ (lt_mul_of_one_lt_right hδ hs1)
  have hrδs' : r < δ * s⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hs0]
    exact hrs
  have hsρ' : s⁻¹⁻¹ < ρ := by
    rw [inv_inv]
    exact hsρ
  let b : (Fin k → ℂ) → ℕ → ℕ → ℤ → ℂ := fun t k0 k1 h =>
    if 0 ≤ h then cechCoeff r s (k0 + k1) k1 h (F t)
    else cechCoeff r s⁻¹ (k0 + k1) k1 h (F t)
  have hbd : ∀ (k0 k1 : ℕ) (h : ℤ), DifferentiableOn ℂ (fun t => b t k0 k1 h) T := by
    intro k0 k1 h
    by_cases hh : 0 ≤ h
    · exact (h₃ k T F δ ρ r s hT hr0 hs0 hrδ hδs hsρ hsiρ hFd (k0 + k1) k1 h).congr
        (fun _ _ => ite_eq_left hh)
    · exact (h₃ k T F δ ρ r s⁻¹ hT hr0 hsi0 hrδ hrδs' hsiρ hsρ' hFd (k0 + k1) k1 h).congr
        (fun _ _ => ite_eq_right hh)
  have hbb : ∀ t ∈ T, ∀ (k0 k1 : ℕ) (h : ℤ),
      ‖b t k0 k1 h‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ max M0 0 :=
    fun t ht k0 k1 h => h₂ (F t) δ ρ r s (max M0 0) hs1 hsρ hr0 hrs
      (fun p hp => le_trans (hM0 t ht p hp) (le_max_left _ _)) k0 k1 h
  obtain ⟨c, aN, aS, hc, hN, hS, hK, hsum⟩ :=
    h₄ m k T b (max M0 0) r s hT (le_max_right _ _) hr0 hs1 hbd hbb
  refine ⟨r / 2, (1 + s) / 2, by linarith, by linarith, by linarith, by linarith,
    c, aN, aS, hc, hN, hS, hK, ?_⟩
  intro t ht p hp
  obtain ⟨hp1, hp2, hp3⟩ := S_3_1_cech_family_exists_v1.mem_region hs1 hp
  exact hsum t ht p hp (F t p) (h₁ (F t) δ ρ r s hs1 hsρ hr0 hrs
    (S_3_1_cech_family_exists_v1.slice hFd ht) p hp1 hp2 hp3)

end ProjectiveTwistorEinsteinGerms.Cards
