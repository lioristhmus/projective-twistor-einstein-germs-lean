module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedLinearBudget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedTransferProduct

open OrderedLinearBudget
open scoped BigOperators Topology

/-- The paper's exact finite product; the rank-zero product is empty. -/
def P : ℕ → ℝ
  | 0 => 1
  | r + 1 => P r * c (r + 1)

theorem P_zero : P 0 = 1 := rfl

theorem P_succ (r : ℕ) : P (r + 1) = P r * c (r + 1) := rfl

theorem P_eq_prod (r : ℕ) : P r = ∏ s ∈ Finset.range r, c (s + 1) := by
  induction r with
  | zero => simp [P]
  | succ r ih => rw [P_succ, Finset.prod_range_succ, ih]

theorem P_pos (r : ℕ) : 0 < P r := by
  induction r with
  | zero => exact zero_lt_one
  | succ r ih => rw [P_succ]; exact mul_pos ih (c_pos (r + 1) (by omega))

theorem P_le_succ (r : ℕ) : P r ≤ P (r + 1) := by
  rw [P_succ]
  exact le_mul_of_one_le_right (P_pos r).le (c_one_le (r + 1) (by omega))

theorem P_monotone : Monotone P := monotone_nat_of_le_succ P_le_succ

theorem P_one_le (r : ℕ) : 1 ≤ P r := by
  simpa only [P_zero] using P_monotone (Nat.zero_le r)

def harmonicTerm (r : ℕ) : ℝ := 1 / ((r : ℝ) * ((r : ℝ) + 3))

def harmonicPartial (r : ℕ) : ℝ := ∑ s ∈ Finset.range r, harmonicTerm (s + 1)

theorem harmonicPartial_succ (r : ℕ) :
    harmonicPartial (r + 1) = harmonicPartial r + harmonicTerm (r + 1) := by
  exact Finset.sum_range_succ _ _

theorem harmonicTerm_partial_fraction (r : ℕ) (hr : 1 ≤ r) :
    harmonicTerm r = (1 / 3 : ℝ) * (1 / (r : ℝ) - 1 / ((r : ℝ) + 3)) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  unfold harmonicTerm
  field_simp
  ring

theorem harmonicPartial_exact (r : ℕ) :
    harmonicPartial r = (11 / 18 : ℝ) - (1 / 3 : ℝ) *
      (1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 2) + 1 / ((r : ℝ) + 3)) := by
  induction r with
  | zero => norm_num [harmonicPartial]
  | succ r ih =>
      rw [harmonicPartial_succ, ih, harmonicTerm_partial_fraction (r + 1) (by omega)]
      push_cast
      field_simp
      ring

theorem harmonicPartial_le (r : ℕ) : harmonicPartial r ≤ (11 / 18 : ℝ) := by
  rw [harmonicPartial_exact]
  have ht : 0 ≤ (1 / 3 : ℝ) *
      (1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 2) + 1 / ((r : ℝ) + 3)) := by positivity
  linarith

theorem log_c_le_harmonic (r : ℕ) (hr : 1 ≤ r) : Real.log (c r) ≤ harmonicTerm r := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  calc
    _ ≤ c r - 1 := Real.log_le_sub_one_of_pos (c_pos r hr)
    _ = 1 / ((r : ℝ) * ((r : ℝ) + 4) - 1) := by rw [c_one_add r hr]; ring
    _ ≤ harmonicTerm r := by
      apply one_div_le_one_div_of_le (show 0 < (r : ℝ) * ((r : ℝ) + 3) by positivity)
      nlinarith

theorem log_P_le_harmonicPartial (r : ℕ) : Real.log (P r) ≤ harmonicPartial r := by
  induction r with
  | zero => simp [P, harmonicPartial]
  | succ r ih =>
      rw [P_succ, Real.log_mul (P_pos r).ne' (c_pos (r + 1) (by omega)).ne', harmonicPartial_succ]
      exact add_le_add ih (log_c_le_harmonic (r + 1) (by omega))

theorem P_le_exp (r : ℕ) : P r ≤ Real.exp (11 / 18 : ℝ) :=
  (Real.log_le_iff_le_exp (P_pos r)).mp ((log_P_le_harmonicPartial r).trans (harmonicPartial_le r))

theorem P_bddAbove : BddAbove (Set.range P) := by
  refine ⟨Real.exp (11 / 18 : ℝ), ?_⟩
  rintro x ⟨r, rfl⟩
  exact P_le_exp r

/-- The limit of the same original finite products, rather than a replacement weight. -/
def PInfinity : ℝ := ⨆ r, P r

theorem P_le_PInfinity (r : ℕ) : P r ≤ PInfinity := le_ciSup P_bddAbove r

theorem PInfinity_one_le : 1 ≤ PInfinity := (P_one_le 0).trans (P_le_PInfinity 0)

theorem PInfinity_pos : 0 < PInfinity := lt_of_lt_of_le zero_lt_one PInfinity_one_le

theorem PInfinity_le_exp : PInfinity ≤ Real.exp (11 / 18 : ℝ) := ciSup_le P_le_exp

theorem P_tendsto : Filter.Tendsto P Filter.atTop (𝓝 PInfinity) :=
  tendsto_atTop_ciSup P_monotone P_bddAbove

/-- Scalar rescaling in the paper: gamma_r=4(P_infinity/P_r)m_r. -/
def rescale (r : ℕ) (m : ℝ) : ℝ := 4 * (PInfinity / P r) * m

theorem rescale_nonneg (r : ℕ) (m : ℝ) (hm : 0 ≤ m) : 0 ≤ rescale r m := by
  unfold rescale
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg PInfinity_pos.le (P_pos r).le)) hm

theorem rescale_mono (r : ℕ) {a b : ℝ} (h : a ≤ b) : rescale r a ≤ rescale r b := by
  unfold rescale
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) (div_nonneg PInfinity_pos.le (P_pos r).le))

theorem rescale_mul (r : ℕ) (k m : ℝ) : rescale r (k * m) = k * rescale r m := by
  unfold rescale
  ring

theorem rescale_dominates (r : ℕ) (m : ℝ) (hm : 0 ≤ m) : 4 * m ≤ rescale r m := by
  have hratio : (1 : ℝ) ≤ PInfinity / P r := (le_div_iff₀ (P_pos r)).mpr (by simpa using P_le_PInfinity r)
  unfold rescale
  nlinarith only [mul_nonneg hm (sub_nonneg.mpr hratio)]

theorem linear_coefficient_identity (r : ℕ) :
    4 * (PInfinity / P (r + 1)) * c (r + 1) = 4 * (PInfinity / P r) := by
  rw [P_succ]
  have hp : P r ≠ 0 := (P_pos r).ne'
  have hc : c (r + 1) ≠ 0 := (c_pos (r + 1) (by omega)).ne'
  field_simp

theorem linear_renormalization_bound (r : ℕ) (oldMass newMass : ℝ)
    (h : newMass ≤ c (r + 1) * oldMass) : rescale (r + 1) newMass ≤ rescale r oldMass := by
  unfold rescale
  calc
    _ ≤ 4 * (PInfinity / P (r + 1)) * (c (r + 1) * oldMass) :=
      mul_le_mul_of_nonneg_left h
        (mul_nonneg (by norm_num) (div_nonneg PInfinity_pos.le (P_pos (r + 1)).le))
    _ = _ := by rw [← mul_assoc, linear_coefficient_identity]

def nonlinearGain (r t : ℕ) : ℝ := P r * P t / (4 * PInfinity * P (r + 1))

theorem nonlinearGain_nonneg (r t : ℕ) : 0 ≤ nonlinearGain r t := by
  unfold nonlinearGain
  exact div_nonneg (mul_nonneg (P_pos r).le (P_pos t).le)
    (mul_nonneg (mul_nonneg (by norm_num) PInfinity_pos.le) (P_pos (r + 1)).le)

theorem nonlinearGain_le_quarter (r t : ℕ) : nonlinearGain r t ≤ (1 / 4 : ℝ) := by
  have hp : P r * P t ≤ PInfinity * P (r + 1) := by
    calc
      _ ≤ P (r + 1) * PInfinity :=
        mul_le_mul (P_le_succ r) (P_le_PInfinity t) (P_pos t).le (P_pos (r + 1)).le
      _ = _ := by ring
  unfold nonlinearGain
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) PInfinity_pos) (P_pos (r + 1)))).mpr
  nlinarith only [hp]

theorem rescale_product (r t : ℕ) (a b : ℝ) :
    rescale (r + 1) (a * b) = nonlinearGain r t * rescale r a * rescale t b := by
  have hr : P r ≠ 0 := (P_pos r).ne'
  have ht : P t ≠ 0 := (P_pos t).ne'
  have hn : P (r + 1) ≠ 0 := (P_pos (r + 1)).ne'
  have hI : PInfinity ≠ 0 := PInfinity_pos.ne'
  unfold rescale nonlinearGain
  field_simp

/-- Scalar implication only. Its raw-mass premise must still be proved for
the original ordered diagram insertion, with both original chiralities. -/
theorem nonlinear_renormalization_bound (r t : ℕ) (K a b out : ℝ)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : out ≤ K / ((t + 1 : ℕ) : ℝ) * a * b) :
    rescale (r + 1) out ≤ K / (4 * ((t + 1 : ℕ) : ℝ)) * rescale r a * rescale t b := by
  have hg : nonlinearGain r t * rescale r a * rescale t b ≤
      (1 / 4 : ℝ) * rescale r a * rescale t b :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nonlinearGain_le_quarter r t) (rescale_nonneg r a ha))
      (rescale_nonneg t b hb)
  calc
    _ ≤ rescale (r + 1) (K / ((t + 1 : ℕ) : ℝ) * a * b) := rescale_mono _ h
    _ = K / ((t + 1 : ℕ) : ℝ) * (nonlinearGain r t * rescale r a * rescale t b) := by
      rw [mul_assoc, rescale_mul, rescale_product]
    _ ≤ K / ((t + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * rescale r a * rescale t b) :=
      mul_le_mul_of_nonneg_left hg (div_nonneg hK (by positivity))
    _ = _ := by ring

theorem two_chirality_constant (K : ℝ) (hK : 0 ≤ K) : 2 * (K / 4) ≤ K := by
  linarith

end ProjectiveTwistorEinsteinGerms.OrderedTransferProduct
end
