module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exchanging north and south in the first factor preserves the section conditions. -/
theorem S_p1p1_section_negative_v1.swap1 (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ)
    (hd : ∀ i j : Bool, Differentiable ℂ (s i j))
    (h1 : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ a * s true j (p.1⁻¹, p.2))
    (h2 : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ b * s i true (p.1, p.2⁻¹)) :
    (∀ i j : Bool, Differentiable ℂ (s (!i) j)) ∧
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s (!false) j p = p.1 ^ a * s (!true) j (p.1⁻¹, p.2)) ∧
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s (!i) false p = p.2 ^ b * s (!i) true (p.1, p.2⁻¹)) := by
  refine ⟨fun i j => hd (!i) j, fun j p hp => ?_, fun i p hp => h2 (!i) p hp⟩
  have h := h1 j (p.1⁻¹, p.2) (inv_ne_zero hp)
  simp only [inv_inv, Prod.mk.eta] at h
  show s true j p = p.1 ^ a * s false j (p.1⁻¹, p.2)
  rw [h, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero a hp), one_mul]

/-- Exchanging north and south in the second factor preserves the section conditions. -/
theorem S_p1p1_section_negative_v1.swap2 (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ)
    (hd : ∀ i j : Bool, Differentiable ℂ (s i j))
    (h1 : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ a * s true j (p.1⁻¹, p.2))
    (h2 : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ b * s i true (p.1, p.2⁻¹)) :
    (∀ i j : Bool, Differentiable ℂ (s i (!j))) ∧
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false (!j) p = p.1 ^ a * s true (!j) (p.1⁻¹, p.2)) ∧
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i (!false) p = p.2 ^ b * s i (!true) (p.1, p.2⁻¹)) := by
  refine ⟨fun i j => hd i (!j), fun j p hp => h1 (!j) p hp, fun i p hp => ?_⟩
  have h := h2 i (p.1, p.2⁻¹) (inv_ne_zero hp)
  simp only [inv_inv, Prod.mk.eta] at h
  show s i true p = p.2 ^ b * s i false (p.1, p.2⁻¹)
  rw [h, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero b hp), one_mul]

/-- The chart `(north, north)` vanishes: restrict to a coordinate line of negative degree. -/
theorem S_p1p1_section_negative_v1.chart00 (hN : T_holo_entire_negative_growth_zero)
    (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ) (hab : a < 0 ∨ b < 0)
    (hd : ∀ i j : Bool, Differentiable ℂ (s i j))
    (h1 : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ a * s true j (p.1⁻¹, p.2))
    (h2 : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ b * s i true (p.1, p.2⁻¹)) :
    ∀ p : ℂ × ℂ, s false false p = 0 := by
  unfold T_holo_entire_negative_growth_zero at hN
  intro p
  rcases hab with ha | hb
  · exact hN a (fun z => s false false (z, p.2)) (fun z => s true false (z, p.2)) ha
      ((hd false false).comp (differentiable_id.prodMk (differentiable_const p.2)))
      ((hd true false).continuous.comp (continuous_id.prodMk continuous_const))
      (fun z hz => h1 false (z, p.2) hz) p.1
  · exact hN b (fun w => s false false (p.1, w)) (fun w => s false true (p.1, w)) hb
      ((hd false false).comp ((differentiable_const p.1).prodMk differentiable_id))
      ((hd false true).continuous.comp (continuous_const.prodMk continuous_id))
      (fun w hw => h2 false (p.1, w) hw) p.2

theorem S_p1p1_section_negative_v1 (hN : T_holo_entire_negative_growth_zero) :
    T_p1p1_section_negative := by
  unfold T_p1p1_section_negative
  intro a b s hab hd h1 h2 i j
  obtain ⟨hd1, h11, h21⟩ := S_p1p1_section_negative_v1.swap1 a b s hd h1 h2
  obtain ⟨hd2, h12, h22⟩ := S_p1p1_section_negative_v1.swap2 a b s hd h1 h2
  obtain ⟨hd3, h13, h23⟩ :=
    S_p1p1_section_negative_v1.swap2 a b (fun i j => s (!i) j) hd1 h11 h21
  cases i <;> cases j
  · exact S_p1p1_section_negative_v1.chart00 hN a b s hab hd h1 h2
  · exact S_p1p1_section_negative_v1.chart00 hN a b (fun i j => s i (!j)) hab hd2 h12 h22
  · exact S_p1p1_section_negative_v1.chart00 hN a b (fun i j => s (!i) j) hab hd1 h11 h21
  · exact S_p1p1_section_negative_v1.chart00 hN a b (fun i j => s (!i) (!j)) hab hd3 h13 h23

end ProjectiveTwistorEinsteinGerms.Cards
