module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_polynomial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_poly_separately_polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exchanging north and south in the first factor preserves the section conditions. -/
theorem S_p1p1_section_polynomial_v1.swap1 (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ)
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
theorem S_p1p1_section_polynomial_v1.swap2 (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ)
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

/-- The chart `(north, north)`: separately polynomial in each variable, hence polynomial. -/
theorem S_p1p1_section_polynomial_v1.chart00 (hP : T_holo_entire_polynomial_growth)
    (hS : T_poly_separately_polynomial) (a b : ℕ) (s : Bool → Bool → ℂ × ℂ → ℂ)
    (hd : ∀ i j : Bool, Differentiable ℂ (s i j))
    (h1 : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false j p = p.1 ^ (a : ℤ) * s true j (p.1⁻¹, p.2))
    (h2 : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i false p = p.2 ^ (b : ℤ) * s i true (p.1, p.2⁻¹)) :
    ∃ C : ℕ → ℕ → ℂ, ∀ p : ℂ × ℂ,
      s false false p = ∑ m ∈ Finset.range (a + 1), ∑ n ∈ Finset.range (b + 1),
        C m n * p.1 ^ m * p.2 ^ n := by
  unfold T_holo_entire_polynomial_growth at hP
  unfold T_poly_separately_polynomial at hS
  apply hS a b (s false false)
  · intro w
    refine ⟨fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun z => s false false (z, w)) 0, ?_⟩
    exact hP a (fun z => s false false (z, w)) (fun z => s true false (z, w))
      ((hd false false).comp (differentiable_id.prodMk (differentiable_const w)))
      ((hd true false).continuous.comp (continuous_id.prodMk continuous_const))
      (fun z hz => by simpa only [zpow_natCast] using h1 false (z, w) hz)
  · intro z
    refine ⟨fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w => s false false (z, w)) 0, ?_⟩
    exact hP b (fun w => s false false (z, w)) (fun w => s false true (z, w))
      ((hd false false).comp ((differentiable_const z).prodMk differentiable_id))
      ((hd false true).continuous.comp (continuous_const.prodMk continuous_id))
      (fun w hw => by simpa only [zpow_natCast] using h2 false (z, w) hw)

theorem S_p1p1_section_polynomial_v1 (hP : T_holo_entire_polynomial_growth)
    (hS : T_poly_separately_polynomial) : T_p1p1_section_polynomial := by
  unfold T_p1p1_section_polynomial
  intro a b s hd h1 h2 i j
  obtain ⟨hd1, h11, h21⟩ := S_p1p1_section_polynomial_v1.swap1 a b s hd h1 h2
  obtain ⟨hd2, h12, h22⟩ := S_p1p1_section_polynomial_v1.swap2 a b s hd h1 h2
  obtain ⟨hd3, h13, h23⟩ :=
    S_p1p1_section_polynomial_v1.swap2 a b (fun i j => s (!i) j) hd1 h11 h21
  cases i <;> cases j
  · exact S_p1p1_section_polynomial_v1.chart00 hP hS a b s hd h1 h2
  · exact S_p1p1_section_polynomial_v1.chart00 hP hS a b (fun i j => s i (!j)) hd2 h12 h22
  · exact S_p1p1_section_polynomial_v1.chart00 hP hS a b (fun i j => s (!i) j) hd1 h11 h21
  · exact S_p1p1_section_polynomial_v1.chart00 hP hS a b (fun i j => s (!i) (!j)) hd3 h13 h23

end ProjectiveTwistorEinsteinGerms.Cards
