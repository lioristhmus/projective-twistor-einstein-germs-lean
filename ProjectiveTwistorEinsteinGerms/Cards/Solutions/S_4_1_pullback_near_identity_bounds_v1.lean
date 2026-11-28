module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_pullback_near_identity_bounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves
open scoped BigOperators

theorem S_4_1_pullback_near_identity_bounds_v1.single_le_one (i : Index) :
    ‖(Pi.single i (1 : ℂ) : Point)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem S_4_1_pullback_near_identity_bounds_v1.entry_le (T : Point →L[ℂ] Point)
    (a b : Index) : ‖LinearMap.toMatrix' T.toLinearMap a b‖ ≤ ‖T‖ := by
  rw [LinearMap.toMatrix'_apply]
  calc ‖T (Pi.single b (1 : ℂ)) a‖ ≤ ‖T (Pi.single b (1 : ℂ))‖ :=
        norm_le_pi_norm (T (Pi.single b (1 : ℂ))) a
    _ ≤ ‖T‖ * ‖(Pi.single b (1 : ℂ) : Point)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
        (S_4_1_pullback_near_identity_bounds_v1.single_le_one b) (norm_nonneg _)
    _ = ‖T‖ := mul_one _

theorem S_4_1_pullback_near_identity_bounds_v1.card_index : Fintype.card Index = 4 := by
  simp

theorem S_4_1_pullback_near_identity_bounds_v1.triple (X G Y : Matrix Index Index ℂ)
    (x k y : ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hX : ∀ a b, ‖X a b‖ ≤ x) (hG : ∀ a b, ‖G a b‖ ≤ k) (hY : ∀ a b, ‖Y a b‖ ≤ y)
    (a b : Index) : ‖(X * G * Y) a b‖ ≤ 16 * (x * k * y) := by
  have hc := S_4_1_pullback_near_identity_bounds_v1.card_index
  have hinner : ∀ d, ‖(X * G) a d‖ ≤ 4 * (x * k) := by
    intro d
    rw [Matrix.mul_apply]
    calc ‖∑ c, X a c * G c d‖ ≤ ∑ c : Index, ‖X a c * G c d‖ := norm_sum_le _ _
      _ ≤ ∑ _c : Index, x * k := Finset.sum_le_sum fun c _ => by
          rw [norm_mul]
          exact mul_le_mul (hX a c) (hG c d) (norm_nonneg _) hx
      _ = 4 * (x * k) := by
          rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
          norm_num
  rw [Matrix.mul_apply]
  calc ‖∑ d, (X * G) a d * Y d b‖ ≤ ∑ d : Index, ‖(X * G) a d * Y d b‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Index, 4 * (x * k) * y := Finset.sum_le_sum fun d _ => by
        rw [norm_mul]
        exact mul_le_mul (hinner d) (hY d b) (norm_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg hx hk))
    _ = 16 * (x * k * y) := by
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        push_cast
        ring

theorem S_4_1_pullback_near_identity_bounds_v1 : T_4_1_pullback_near_identity_bounds := by
  unfold T_4_1_pullback_near_identity_bounds
  intro K L G hL hdet hG
  set A : Point →L[ℂ] Point := 1 - L with hAdef
  have hA : ‖A‖ ≤ 1 / 2 := by
    rw [hAdef, norm_sub_rev, ContinuousLinearMap.one_def]
    exact hL
  have hA1 : ‖A‖ < 1 := lt_of_le_of_lt hA (by norm_num)
  have hLA : 1 - A = L := sub_sub_cancel 1 L
  set N : Point →L[ℂ] Point := ∑' i : ℕ, A ^ i with hNdef
  have hNL : N * L = 1 := by
    have h := geom_series_mul_neg A hA1
    rwa [hLA] at h
  have hLN : L * N = 1 := by
    have h := mul_neg_geom_series A hA1
    rwa [hLA] at h
  have hone : ‖(1 : Point →L[ℂ] Point)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hN : ‖N‖ ≤ 2 := by
    have h := tsum_geometric_le_of_norm_lt_one A hA1
    have hinv : (1 - ‖A‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [← hNdef] at h
    linarith
  have hLn : ‖L‖ ≤ 3 / 2 := by
    have h := norm_sub_le (1 : Point →L[ℂ] Point) A
    rw [hLA] at h
    linarith
  set J : Matrix Index Index ℂ := LinearMap.toMatrix' L.toLinearMap with hJdef
  set M : Matrix Index Index ℂ := LinearMap.toMatrix' N.toLinearMap with hMdef
  have hMJ : M * J = 1 := by
    rw [hMdef, hJdef, ← LinearMap.toMatrix'_comp]
    have hc : N.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => congrArg (fun T : Point →L[ℂ] Point => T v) hNL
    rw [hc, LinearMap.toMatrix'_id]
  have hJM : J * M = 1 := by
    rw [hMdef, hJdef, ← LinearMap.toMatrix'_comp]
    have hc : L.toLinearMap.comp N.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => congrArg (fun T : Point →L[ℂ] Point => T v) hLN
    rw [hc, LinearMap.toMatrix'_id]
  have hJdet : J.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hJM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
  have hPinv : (J.transpose * G * J)⁻¹ = M * G⁻¹ * M.transpose := by
    apply Matrix.inv_eq_left_inv
    have hT : M.transpose * J.transpose = 1 := by
      rw [← Matrix.transpose_mul, hJM, Matrix.transpose_one]
    calc M * G⁻¹ * M.transpose * (J.transpose * G * J)
        = M * G⁻¹ * (M.transpose * J.transpose) * G * J := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hT, Matrix.mul_one, Matrix.mul_assoc M G⁻¹ G, hGinv, Matrix.mul_one, hMJ]
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hG (0, 0) (0, 0)).1
  refine ⟨?_, fun a b => ⟨?_, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJdet hdet) hJdet
  · have h := S_4_1_pullback_near_identity_bounds_v1.triple J.transpose G J (3 / 2) K (3 / 2)
      (by norm_num) hK
      (fun c d => by
        rw [Matrix.transpose_apply]
        exact (S_4_1_pullback_near_identity_bounds_v1.entry_le L d c).trans hLn)
      (fun c d => (hG c d).1)
      (fun c d => (S_4_1_pullback_near_identity_bounds_v1.entry_le L c d).trans hLn) a b
    linarith
  · rw [hPinv]
    have h := S_4_1_pullback_near_identity_bounds_v1.triple M G⁻¹ M.transpose 2 K 2
      (by norm_num) hK
      (fun c d => (S_4_1_pullback_near_identity_bounds_v1.entry_le N c d).trans hN)
      (fun c d => (hG c d).2)
      (fun c d => by
        rw [Matrix.transpose_apply]
        exact (S_4_1_pullback_near_identity_bounds_v1.entry_le N d c).trans hN) a b
    linarith

end ProjectiveTwistorEinsteinGerms.Cards
