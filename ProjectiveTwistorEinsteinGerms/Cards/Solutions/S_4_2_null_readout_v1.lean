module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- `η(v, v) = 2 (v⁰⁰ v¹¹ - v⁰¹ v¹⁰)`. -/
theorem S_4_2_null_readout_v1.pair_eq (v : Point) :
    metricPair metric v v = 2 * (v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)) := by
  simp [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    metric, epsilonLower]
  ring

/-- Every spin index is the marked one of the chart or the other one. -/
theorem S_4_2_null_readout_v1.hat_or_other (a : Bool) (s : SpinIndex) :
    s = p1Hat a ∨ s = p1Other a := by
  cases a <;> fin_cases s <;> simp [p1Hat, p1Other]

theorem S_4_2_null_readout_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

/-- The determinant identity in the chart `(a, b)`. -/
theorem S_4_2_null_readout_v1.det_chart (a b : Bool) (v : Point)
    (hv : v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) = 0) :
    v (p1Hat a, p1Hat b) * v (p1Other a, p1Other b) =
      v (p1Other a, p1Hat b) * v (p1Hat a, p1Other b) := by
  cases a <;> cases b <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte]
  · linear_combination hv
  · linear_combination -hv
  · linear_combination -hv
  · linear_combination hv

theorem S_4_2_null_readout_v1.spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

theorem S_4_2_null_readout_v1.spin_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  simp [p1Spinor, S_4_2_null_readout_v1.other_ne_hat a]

theorem S_4_2_null_readout_v1 : T_4_2_null_readout := by
  unfold T_4_2_null_readout
  refine ⟨fun c z => ?_, fun c v hv hs => ?_⟩
  · rw [S_4_2_null_readout_v1.pair_eq]
    simp only [nullDir]
    ring
  · rw [S_4_2_null_readout_v1.pair_eq] at hv
    have hv' : v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) = 0 :=
      (mul_eq_zero.mp hv).resolve_left two_ne_zero
    obtain ⟨a, b⟩ := c
    have hdet := S_4_2_null_readout_v1.det_chart a b v hv'
    have hss : v (p1Hat a, p1Hat b) * (v (p1Hat a, p1Hat b))⁻¹ = 1 := mul_inv_cancel₀ hs
    funext p
    obtain ⟨p₁, p₂⟩ := p
    simp only [Pi.smul_apply, smul_eq_mul, nullDir]
    rcases S_4_2_null_readout_v1.hat_or_other a p₁ with h1 | h1 <;>
      rcases S_4_2_null_readout_v1.hat_or_other b p₂ with h2 | h2 <;>
      subst h1 h2
    · rw [S_4_2_null_readout_v1.spin_hat, S_4_2_null_readout_v1.spin_hat]
      ring
    · rw [S_4_2_null_readout_v1.spin_hat, S_4_2_null_readout_v1.spin_other]
      linear_combination (-v (p1Hat a, p1Other b)) * hss
    · rw [S_4_2_null_readout_v1.spin_other, S_4_2_null_readout_v1.spin_hat]
      linear_combination (-v (p1Other a, p1Hat b)) * hss
    · rw [S_4_2_null_readout_v1.spin_other, S_4_2_null_readout_v1.spin_other]
      linear_combination (v (p1Hat a, p1Hat b))⁻¹ * hdet + (-v (p1Other a, p1Other b) -
        v (p1Other a, p1Hat b) * v (p1Hat a, p1Other b) * (v (p1Hat a, p1Hat b))⁻¹) * hss

end ProjectiveTwistorEinsteinGerms.Cards
