module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_entire_negative_growth_zero_v1 (hP : T_holo_entire_polynomial_growth) :
    T_holo_entire_negative_growth_zero := by
  unfold T_holo_entire_polynomial_growth at hP
  unfold T_holo_entire_negative_growth_zero
  intro n f g hn hf hg hfg
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  have hcont : Continuous (fun w : ℂ => w ^ (k + 1) * g w) := (continuous_pow (k + 1)).mul hg
  have hrel : ∀ z : ℂ, z ≠ 0 → f z = z ^ 0 * (fun w : ℂ => w ^ (k + 1) * g w) z⁻¹ := by
    intro z hz
    show f z = z ^ 0 * (z⁻¹ ^ (k + 1) * g z⁻¹)
    rw [hfg z hz, zpow_negSucc, pow_zero, one_mul, inv_pow]
  have hconst : ∀ z : ℂ, f z = f 0 := by
    intro z
    have h := hP 0 f (fun w : ℂ => w ^ (k + 1) * g w) hf hcont hrel z
    simpa using h
  have hlim : Filter.Tendsto (fun w : ℂ => w ^ (k + 1) * g w) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have hev : (fun w : ℂ => w ^ (k + 1) * g w) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => f 0 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h := hrel w⁻¹ (inv_ne_zero hw)
    rw [hconst, inv_inv, pow_zero, one_mul] at h
    exact h.symm
  have hf0 : f 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
  intro z
  rw [hconst z, hf0]

end ProjectiveTwistorEinsteinGerms.Cards
