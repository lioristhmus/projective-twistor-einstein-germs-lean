module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A constructed analytic square-root branch near one

This is the actual local inverse of the square map at one. Its open domain
is invariant under conjugation, and the branch is positive on its real part
there. No global principal-root or unconstructed inverse is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticSquareRoot

open ComplexConjugate
open scoped Topology

def square (z : ℂ) : ℂ := z * z

theorem analyticAt_square (z : ℂ) : AnalyticAt ℂ square z :=
  analyticAt_id.fun_mul analyticAt_id

theorem deriv_square_one : deriv square 1 = 2 := by
  have h : HasDerivAt square (1 * 1 + 1 * 1 : ℂ) 1 :=
    (hasDerivAt_id (1 : ℂ)).fun_mul (hasDerivAt_id (1 : ℂ))
  convert h.deriv using 1
  norm_num

theorem deriv_square_one_ne_zero : deriv square 1 ≠ 0 := by
  rw [deriv_square_one]
  norm_num

def branch : ℂ → ℂ :=
  (analyticAt_square 1).hasStrictDerivAt.localInverse square (deriv square 1) 1
    deriv_square_one_ne_zero

theorem eventually_branch_square : ∀ᶠ z : ℂ in 𝓝 1, branch (square z) = z :=
  (analyticAt_square 1).hasStrictDerivAt.eventually_left_inverse deriv_square_one_ne_zero

theorem branch_one : branch 1 = 1 := by
  have h : branch (square (1 : ℂ)) = 1 :=
    Filter.Eventually.self_of_nhds (p := fun z : ℂ => branch (square z) = z) eventually_branch_square
  simpa only [square, mul_one] using h

theorem analyticAt_branch_one : AnalyticAt ℂ branch 1 := by
  have h : AnalyticAt ℂ branch (square 1) :=
    (analyticAt_square 1).analyticAt_localInverse deriv_square_one_ne_zero
  simpa only [square, mul_one] using h

theorem eventually_branch_mul : ∀ᶠ z : ℂ in 𝓝 1, branch z * branch z = z := by
  have h : ∀ᶠ z : ℂ in 𝓝 (square 1), square (branch z) = z :=
    (analyticAt_square 1).hasStrictDerivAt.eventually_right_inverse deriv_square_one_ne_zero
  simpa only [square, mul_one] using h

theorem eventually_branch_ne_zero : ∀ᶠ z : ℂ in 𝓝 1, branch z ≠ 0 :=
  analyticAt_branch_one.continuousAt.eventually_ne (by rw [branch_one]; exact one_ne_zero)

theorem eventually_branch_conj : ∀ᶠ z : ℂ in 𝓝 1, branch (conj z) = conj (branch z) := by
  have hc : Filter.Tendsto (fun z : ℂ => conj (branch z)) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_apply, branch_one, map_one] using!
      (Complex.continuous_conj.continuousAt.comp analyticAt_branch_one.continuousAt).tendsto
  filter_upwards [eventually_branch_mul, hc.eventually eventually_branch_square] with z hz hi
  have hs : square (conj (branch z)) = conj z := by
    simpa only [square, map_mul] using congrArg conj hz
  rw [hs] at hi
  exact hi

theorem eventually_branch_re_pos : ∀ᶠ z : ℂ in 𝓝 1, 0 < (branch z).re := by
  have hc : Filter.Tendsto (fun z : ℂ => (branch z).re) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_apply, branch_one, Complex.one_re] using!
      (Complex.continuous_re.continuousAt.comp analyticAt_branch_one.continuousAt).tendsto
  exact hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))

def good : Set ℂ := {z | AnalyticAt ℂ branch z ∧ branch z * branch z = z ∧
  branch z ≠ 0 ∧ branch (conj z) = conj (branch z) ∧ 0 < (branch z).re}

def domain : Set ℂ := interior good ∩ conj ⁻¹' interior good

theorem one_mem_domain : (1 : ℂ) ∈ domain := by
  have hg : good ∈ 𝓝 (1 : ℂ) := by
    filter_upwards [analyticAt_branch_one.eventually_analyticAt, eventually_branch_mul,
      eventually_branch_ne_zero, eventually_branch_conj, eventually_branch_re_pos] with z ha hm hn hc hp
    exact ⟨ha, hm, hn, hc, hp⟩
  have hi : (1 : ℂ) ∈ interior good := mem_interior_iff_mem_nhds.mpr hg
  exact ⟨hi, by simpa only [Set.mem_preimage, map_one] using hi⟩

theorem isOpen_domain : IsOpen domain :=
  isOpen_interior.inter (isOpen_interior.preimage Complex.continuous_conj)

theorem conj_mem_domain {z : ℂ} (hz : z ∈ domain) : conj z ∈ domain := by
  obtain ⟨ha, hb⟩ := hz
  exact ⟨hb, by simpa only [Set.mem_preimage, starRingEnd_self_apply] using ha⟩

theorem analyticAt_branch {z : ℂ} (hz : z ∈ domain) : AnalyticAt ℂ branch z :=
  (interior_subset hz.1).1

theorem branch_mul_branch {z : ℂ} (hz : z ∈ domain) : branch z * branch z = z :=
  (interior_subset hz.1).2.1

theorem branch_ne_zero {z : ℂ} (hz : z ∈ domain) : branch z ≠ 0 :=
  (interior_subset hz.1).2.2.1

theorem branch_conj {z : ℂ} (hz : z ∈ domain) : branch (conj z) = conj (branch z) :=
  (interior_subset hz.1).2.2.2.1

theorem branch_re_pos {z : ℂ} (hz : z ∈ domain) : 0 < (branch z).re :=
  (interior_subset hz.1).2.2.2.2

theorem branch_fixed {z : ℂ} (hz : z ∈ domain) (hc : conj z = z) :
    conj (branch z) = branch z := by
  rw [← branch_conj hz, hc]

theorem analyticAt_inv_branch {z : ℂ} (hz : z ∈ domain) :
    AnalyticAt ℂ (fun w => (branch w)⁻¹) z :=
  (analyticAt_branch hz).inv (branch_ne_zero hz)

theorem inv_branch_normalization {z : ℂ} (hz : z ∈ domain) :
    (branch z)⁻¹ * (branch z)⁻¹ * z = 1 := by
  calc
    (branch z)⁻¹ * (branch z)⁻¹ * z =
        (branch z)⁻¹ * (branch z)⁻¹ * (branch z * branch z) := by rw [branch_mul_branch hz]
    _ = 1 := by field_simp [branch_ne_zero hz]

end ProjectiveTwistorEinsteinGerms.AnalyticSquareRoot
