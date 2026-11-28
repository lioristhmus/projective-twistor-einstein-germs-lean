module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_coeff_bound_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_estimate

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A point with the overlap inequalities lies in the overlap. -/
theorem S_3_1_cech_laurent_coeff_bound_uniform_v1.mem_overlap {δ ρ : ℝ} {p : CechPt} (h0 : p.2 ≠ 0)
    (h1 : ‖p.1‖ < δ) (h2 : ‖p.2‖ < ρ) (h3 : ‖p.1‖ < δ * ‖p.2‖) (h4 : ‖p.2‖⁻¹ < ρ) :
    p ∈ cechOverlapDomain δ ρ := by
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have e1 : (cechSouthCoord p).1 = p.2⁻¹ • p.1 := by
    funext i
    show p.1 i / p.2 = p.2⁻¹ * p.1 i
    rw [div_eq_inv_mul]
  have e2 : ‖(cechSouthCoord p).1‖ < δ := by
    rw [e1, norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀' hpos).2 h3
  have e3 : ‖(cechSouthCoord p).2‖ < ρ := by
    show ‖p.2⁻¹‖ < ρ
    rw [norm_inv]
    exact h4
  exact ⟨⟨h1, h2⟩, h0, e2, e3⟩

/-- The torus of radii `(r, r, t)` lies in the overlap when `r < δ`, `r < δ t`,
`t < ρ`, `1/t < ρ`. -/
theorem S_3_1_cech_laurent_coeff_bound_uniform_v1.torus_mem {δ ρ r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (h1 : r < δ) (h2 : t < ρ) (h3 : r < δ * t) (h4 : t⁻¹ < ρ) :
    ∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = t →
      ((![w0, w1], z) : CechPt) ∈ cechOverlapDomain δ ρ := by
  intro w0 w1 z hw0 hw1 hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have hw : ‖(![w0, w1] : CechFiber)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 ?_
    intro i
    fin_cases i <;> simp [hw0, hw1]
  refine S_3_1_cech_laurent_coeff_bound_uniform_v1.mem_overlap hz0 (lt_of_le_of_lt hw h1) ?_ ?_ ?_
  · show ‖z‖ < ρ
    rw [hz]
    exact h2
  · show ‖(![w0, w1] : CechFiber)‖ < δ * ‖z‖
    rw [hz]
    exact lt_of_le_of_lt hw h3
  · show ‖z‖⁻¹ < ρ
    rw [hz]
    exact h4

/-- `t^(-k) t^|k| = 1` for `k ≥ 0`. -/
theorem S_3_1_cech_laurent_coeff_bound_uniform_v1.zpow_cancel {t : ℝ} (ht : 0 < t) {k : ℤ}
    (hk : 0 ≤ k) : t ^ (-k) * t ^ k.natAbs = 1 := by
  rw [← zpow_natCast, Int.natAbs_of_nonneg hk, ← zpow_add₀ ht.ne', neg_add_cancel, zpow_zero]

/-- `r^(-n) r^n = 1`. -/
theorem S_3_1_cech_laurent_coeff_bound_uniform_v1.zpow_cancel_nat {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (-(n : ℤ)) * t ^ n = 1 := by
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]

/-- From `‖c‖ ≤ M r^(-n) s^(-k)` with `k ≥ 0` to `‖c‖ r^n s^|k| ≤ M`. -/
theorem S_3_1_cech_laurent_coeff_bound_uniform_v1.rescale {c M r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (hc : c ≤ M * r ^ (-(n : ℤ)) * s ^ (-k)) :
    c * r ^ n * s ^ k.natAbs ≤ M := by
  have e1 := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le n)
  have e2 := mul_le_mul_of_nonneg_right e1 (pow_nonneg hs.le k.natAbs)
  have e3 : M * r ^ (-(n : ℤ)) * s ^ (-k) * r ^ n * s ^ k.natAbs =
      M * (r ^ (-(n : ℤ)) * r ^ n) * (s ^ (-k) * s ^ k.natAbs) := by
    ac_rfl
  rw [e3, S_3_1_cech_laurent_coeff_bound_uniform_v1.zpow_cancel_nat hr,
    S_3_1_cech_laurent_coeff_bound_uniform_v1.zpow_cancel hs hk, mul_one, mul_one] at e2
  exact e2

theorem S_3_1_cech_laurent_coeff_bound_uniform_v1 (h₁ : T_3_1_cech_coeff_estimate) :
    T_3_1_cech_laurent_coeff_bound_uniform := by
  unfold T_3_1_cech_laurent_coeff_bound_uniform
  intro F δ ρ r s M hs1 hsρ hr hrs hM k0 k1 h
  have hE := h₁
  unfold T_3_1_cech_coeff_estimate at hE
  have hs0 : 0 < s := by linarith
  have hsi0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hrs' : r < r * s := lt_mul_of_one_lt_right hr hs1
  have hsi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hsiρ : s⁻¹ < ρ := by linarith
  have hδ : r < δ := lt_trans hrs' hrs
  have hrδs' : r < δ * s⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hs0]
    exact hrs
  have hδs : r < δ * s := lt_trans hδ (lt_mul_of_one_lt_right (by linarith) hs1)
  have hT1 := S_3_1_cech_laurent_coeff_bound_uniform_v1.torus_mem hr hs0 hδ hsρ hδs (by linarith)
  have hT2 := S_3_1_cech_laurent_coeff_bound_uniform_v1.torus_mem hr hsi0 hδ hsiρ hrδs' (by rw [inv_inv]; exact hsρ)
  have ha : k1 ≤ k0 + k1 := Nat.le_add_left k1 k0
  by_cases hh : 0 ≤ h
  · rw [ite_eq_left hh]
    have est := hE F r s M hr hs0
      (fun w0 w1 z hw0 hw1 hz => hM _ (hT1 w0 w1 z hw0 hw1 hz)) (k0 + k1) k1 h ha
    exact S_3_1_cech_laurent_coeff_bound_uniform_v1.rescale hr hs0 (k0 + k1) hh est
  · rw [ite_eq_right hh]
    have est := hE F r s⁻¹ M hr hsi0
      (fun w0 w1 z hw0 hw1 hz => hM _ (hT2 w0 w1 z hw0 hw1 hz)) (k0 + k1) k1 h ha
    have hneg : 0 ≤ -h := by omega
    rw [inv_zpow'] at est
    have := S_3_1_cech_laurent_coeff_bound_uniform_v1.rescale hr hs0 (k0 + k1) hneg est
    rw [Int.natAbs_neg] at this
    exact this

end ProjectiveTwistorEinsteinGerms.Cards
