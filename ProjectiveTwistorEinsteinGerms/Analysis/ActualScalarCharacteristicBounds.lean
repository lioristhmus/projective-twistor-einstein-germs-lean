module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarComplexification
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarCharacteristicBounds

def denominator (b : ℝ) (z w : ℂ) : ℂ := 1-(b : ℂ)*z^2*w

/-- The original rational function,with the original spatial and scalar variables. -/
def V (a b : ℝ) (z w : ℂ) : ℂ := (a : ℂ)*z*w^2/denominator b z w

def partialW (a b : ℝ) (z w : ℂ) : ℂ :=
  (a : ℂ)*z*w*(2-(b : ℂ)*z^2*w)/(denominator b z w)^2

def partialZ (a b : ℝ) (z w : ℂ) : ℂ :=
  (a : ℂ)*w^2*(1+(b : ℂ)*z^2*w)/(denominator b z w)^2

theorem hasDerivAt_V_w (a b : ℝ) (z w : ℂ) (hd : denominator b z w ≠ 0) :
    HasDerivAt (fun y => V a b z y) (partialW a b z w) w := by
  have hn := ((hasDerivAt_id' w).pow 2).const_mul ((a : ℂ)*z)
  have hden := ((hasDerivAt_id' w).const_mul ((b : ℂ)*z^2)).const_sub 1
  apply (hn.fun_div hden hd).congr_deriv
  dsimp [partialW,denominator]
  congr 1
  ring

theorem hasDerivAt_V_z (a b : ℝ) (z w : ℂ) (hd : denominator b z w ≠ 0) :
    HasDerivAt (fun x => V a b x w) (partialZ a b z w) z := by
  have hn := ((hasDerivAt_id' z).const_mul (a : ℂ)).mul_const (w^2)
  have hden := ((((hasDerivAt_id' z).pow 2).const_mul (b : ℂ)).mul_const w).const_sub 1
  apply (hn.fun_div hden hd).congr_deriv
  dsimp [partialZ,denominator]
  congr 1
  ring

theorem deriv_V_w (a b : ℝ) (z w : ℂ) (hd : denominator b z w ≠ 0) :
    deriv (fun y => V a b z y) w = partialW a b z w := (hasDerivAt_V_w a b z w hd).deriv

theorem deriv_V_z (a b : ℝ) (z w : ℂ) (hd : denominator b z w ≠ 0) :
    deriv (fun x => V a b x w) z = partialZ a b z w := (hasDerivAt_V_z a b z w hd).deriv

theorem weighted_partialW (a b : ℝ) (z w : ℂ) :
    z*partialW a b z w = (a : ℂ)*z^2*w*(2-(b : ℂ)*z^2*w)/(denominator b z w)^2 := by
  unfold partialW
  ring

theorem weighted_partialZ (a b : ℝ) (z w : ℂ) :
    z*partialZ a b z w = (a : ℂ)*z*w^2*(1+(b : ℂ)*z^2*w)/(denominator b z w)^2 := by
  unfold partialZ
  ring

theorem kernel_norm_le (b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho) (hW : 0 ≤ W)
    (hreserve : 16*b*rho^2*W ≤ 1) (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    ‖(b : ℂ)*z^2*w‖ ≤ 1/4 := by
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  have hs : ‖z‖^2 ≤ (2*rho)^2 := (sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr hz
  calc
    b*‖z‖^2*‖w‖ ≤ b*‖z‖^2*W :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg hb (sq_nonneg _))
    _ ≤ b*(2*rho)^2*W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hb) hW
    _ ≤ 1/4 := by nlinarith

theorem denominator_norm_lower (b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho) (hW : 0 ≤ W)
    (hreserve : 16*b*rho^2*W ≤ 1) (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    3/4 ≤ ‖denominator b z w‖ := by
  have hu := kernel_norm_le b rho W hb hrho hW hreserve z w hz hw
  have ht := norm_sub_norm_le (1 : ℂ) ((b : ℂ)*z^2*w)
  simp only [norm_one] at ht
  unfold denominator
  linarith

theorem denominator_ne_zero (b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho) (hW : 0 ≤ W)
    (hreserve : 16*b*rho^2*W ≤ 1) (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    denominator b z w ≠ 0 := by
  have hd := denominator_norm_lower b rho W hb hrho hW hreserve z w hz hw
  intro he
  rw [he,norm_zero] at hd
  norm_num at hd

theorem norm_two_sub_kernel (b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho) (hW : 0 ≤ W)
    (hreserve : 16*b*rho^2*W ≤ 1) (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    ‖2-(b : ℂ)*z^2*w‖ ≤ 9/4 := by
  have hu := kernel_norm_le b rho W hb hrho hW hreserve z w hz hw
  have ht := norm_sub_le (2 : ℂ) ((b : ℂ)*z^2*w)
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at ht
  linarith

theorem norm_one_add_kernel (b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho) (hW : 0 ≤ W)
    (hreserve : 16*b*rho^2*W ≤ 1) (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    ‖1+(b : ℂ)*z^2*w‖ ≤ 5/4 := by
  have hu := kernel_norm_le b rho W hb hrho hW hreserve z w hz hw
  have ht := norm_add_le (1 : ℂ) ((b : ℂ)*z^2*w)
  simp only [norm_one] at ht
  linarith

theorem weighted_partialW_norm (a b rho W : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrho : 0 ≤ rho) (hW : 0 ≤ W) (hreserve : 16*b*rho^2*W ≤ 1)
    (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    ‖z*partialW a b z w‖ ≤ 16*a*rho^2*W := by
  have hd := denominator_norm_lower b rho W hb hrho hW hreserve z w hz hw
  have ht := norm_two_sub_kernel b rho W hb hrho hW hreserve z w hz hw
  have hdpos : 0 < ‖denominator b z w‖ := by linarith
  have hd2 : (3/4 : ℝ)^2 ≤ ‖denominator b z w‖^2 :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hd
  rw [weighted_partialW]
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  apply (div_le_iff₀ (pow_pos hdpos 2)).mpr
  calc
    a*‖z‖^2*‖w‖*‖2-(b : ℂ)*z^2*w‖ ≤ a*(2*rho)^2*W*(9/4) := by gcongr
    _ = (16*a*rho^2*W)*(3/4)^2 := by ring
    _ ≤ (16*a*rho^2*W)*‖denominator b z w‖^2 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)

theorem weighted_partialZ_norm (a b rho W : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrho : 0 ≤ rho) (hW : 0 ≤ W) (hreserve : 16*b*rho^2*W ≤ 1)
    (z w : ℂ) (hz : ‖z‖ ≤ 2*rho) (hw : ‖w‖ ≤ W) :
    ‖z*partialZ a b z w‖ ≤ 5*a*rho*W^2 := by
  have hd := denominator_norm_lower b rho W hb hrho hW hreserve z w hz hw
  have ht := norm_one_add_kernel b rho W hb hrho hW hreserve z w hz hw
  have hdpos : 0 < ‖denominator b z w‖ := by linarith
  have hd2 : (3/4 : ℝ)^2 ≤ ‖denominator b z w‖^2 :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hd
  rw [weighted_partialZ]
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  apply (div_le_iff₀ (pow_pos hdpos 2)).mpr
  calc
    a*‖z‖*‖w‖^2*‖1+(b : ℂ)*z^2*w‖ ≤ a*(2*rho)*W^2*(5/4) := by gcongr
    _ ≤ (5*a*rho*W^2)*(3/4)^2 := by
      have hp : 0 ≤ a*rho*W^2 := mul_nonneg (mul_nonneg ha hrho) (sq_nonneg W)
      nlinarith
    _ ≤ (5*a*rho*W^2)*‖denominator b z w‖^2 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)

def outputRadius (b R W : ℝ) : ℝ := min (R/8) (1/(16*b*W+1))

theorem outputRadius_positive (b R W : ℝ) (hb : 0 ≤ b) (hR : 0 < R) (hW : 0 ≤ W) :
    0 < outputRadius b R W := by
  unfold outputRadius
  exact lt_min (by positivity) (by positivity)

theorem outputRadius_le (b R W : ℝ) : outputRadius b R W ≤ R/8 := min_le_left _ _

theorem outputRadius_reserve (b R W : ℝ) (hb : 0 ≤ b) (hR : 0 < R) (hW : 0 ≤ W) :
    16*b*(outputRadius b R W)^2*W ≤ 1 := by
  have hp := (outputRadius_positive b R W hb hR hW).le
  have hx : 0 ≤ 16*b*W := by positivity
  have hd : 0 < 16*b*W+1 := by positivity
  have hupper : outputRadius b R W ≤ 1/(16*b*W+1) := min_le_right _ _
  have hmul : outputRadius b R W*(16*b*W+1) ≤ 1 := (le_div_iff₀ hd).mp hupper
  have hone : outputRadius b R W ≤ 1 := by nlinarith [mul_nonneg hp hx]
  have hlinear : (16*b*W)*outputRadius b R W ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hone (mul_nonneg hx hp)
  nlinarith

def scalarCeiling (M : ℝ) : ℝ := 4*M+1

theorem scalarCeiling_positive (M : ℝ) (hM : 0 ≤ M) : 0 < scalarCeiling M := by
  unfold scalarCeiling
  linarith

def initialValue (M R : ℝ) (zeta : ℂ) : ℂ := (M : ℂ)/(1-zeta/(R : ℂ))

theorem initial_denominator_norm (R rho : ℝ) (hR : 0 < R) (hrho : rho ≤ R/8)
    (zeta : ℂ) (hzeta : ‖zeta‖ ≤ rho) : 7/8 ≤ ‖1-zeta/(R : ℂ)‖ := by
  have hq : ‖zeta/(R : ℂ)‖ ≤ 1/8 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ hR).mpr
    linarith
  have ht := norm_sub_norm_le (1 : ℂ) (zeta/(R : ℂ))
  simp only [norm_one] at ht
  linarith

theorem initialValue_norm (M R rho : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (hrho : rho ≤ R/8)
    (zeta : ℂ) (hzeta : ‖zeta‖ ≤ rho) : ‖initialValue M R zeta‖ ≤ 8*M/7 := by
  have hd := initial_denominator_norm R rho hR hrho zeta hzeta
  have hdpos : 0 < ‖1-zeta/(R : ℂ)‖ := by linarith
  unfold initialValue
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  apply (div_le_iff₀ hdpos).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd hM]

theorem initialValue_scaled_norm (M R rho : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (hrho : rho ≤ R/8) (zeta : ℂ) (hzeta : ‖zeta‖ ≤ rho) :
    ‖initialValue M R zeta‖/scalarCeiling M < 2/7 := by
  have hn := initialValue_norm M R rho hM hR hrho zeta hzeta
  apply (div_lt_iff₀ (scalarCeiling_positive M hM)).mpr
  unfold scalarCeiling
  linarith

open NormalizedQGroupedCoefficientBounds

def originalRadius (M R : ℝ) : ℝ := outputRadius groupedB R (scalarCeiling M)

/-- The reserve is constructed from the original inputs,not assumed as input smallness. -/
theorem original_radius_reserve (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    0 < originalRadius M R ∧ originalRadius M R ≤ R/8 ∧
      16*groupedB*(originalRadius M R)^2*scalarCeiling M ≤ 1 := by
  have hW := (scalarCeiling_positive M hM).le
  exact ⟨outputRadius_positive groupedB R _ groupedB_pos.le hR hW,
    outputRadius_le groupedB R _,outputRadius_reserve groupedB R _ groupedB_pos.le hR hW⟩

/-- Original constants and actual partial derivatives on the constructed output domain. -/
theorem original_characteristic_derivative_bounds (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (z w : ℂ) (hz : ‖z‖ ≤ 2*originalRadius M R) (hw : ‖w‖ ≤ scalarCeiling M) :
    3/4 ≤ ‖denominator groupedB z w‖ ∧
      ‖z*deriv (fun y => V groupedA groupedB z y) w‖ ≤
        16*groupedA*(originalRadius M R)^2*scalarCeiling M ∧
      ‖z*deriv (fun x => V groupedA groupedB x w) z‖ ≤
        5*groupedA*originalRadius M R*(scalarCeiling M)^2 := by
  rcases original_radius_reserve M R hM hR with ⟨hp,_,hs⟩
  have hW := (scalarCeiling_positive M hM).le
  have hd := denominator_ne_zero groupedB _ _ groupedB_pos.le hp.le hW hs z w hz hw
  rw [deriv_V_w _ _ _ _ hd,deriv_V_z _ _ _ _ hd]
  exact ⟨denominator_norm_lower groupedB _ _ groupedB_pos.le hp.le hW hs z w hz hw,
    weighted_partialW_norm groupedA groupedB _ _ groupedA_pos.le groupedB_pos.le hp.le hW hs z w hz hw,
    weighted_partialZ_norm groupedA groupedB _ _ groupedA_pos.le groupedB_pos.le hp.le hW hs z w hz hw⟩

theorem original_initial_scaled_bound (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (zeta : ℂ) (hzeta : ‖zeta‖ ≤ originalRadius M R) :
    ‖initialValue M R zeta‖/scalarCeiling M < 2/7 :=
  initialValue_scaled_norm M R _ hM hR (outputRadius_le groupedB R _) zeta hzeta

end ProjectiveTwistorEinsteinGerms.ActualScalarCharacteristicBounds
