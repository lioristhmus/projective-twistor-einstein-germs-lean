module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_spin_curvature_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_framed_curvature_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Solution for `T_7_1_spin_curvature_algebra`

Proves the three parts of `T_7_1_spin_curvature_algebra`:
1. **Cubic vanishing + `SO(4, ℂ)` invariance**: extracts the 4 cubic coefficients in `ζ`, proves
   that `W := weylPart λ C` (with `λ := -3 * C (0,0) (1,0) (0,1) (1,1)`) satisfies `hodgeStar1 W = W`
   and `ricci W = 0`, hence `λ = Scal(C) / 4`; then uses the determinant identity for `vol4` and
   `P * metricInverse * Pᵀ = metricInverse` to transport `hodgeStar1 W = W` under `P ∈ SO(4, ℂ)`
   and conclude `readMinus (weylPart (Scal / 4) CP) = 0` from `readMinus (hodgeStar1 T) = -readMinus T`.
2. **Schur's lemma on a ball**: contracts `ActualMetricSecondBianchi.actual_differential_bianchi`
   twice with `ordinaryMetricInverse g x`, simplifies with `actual_inverse_metric_compatible`,
   `actual_metric_compatible`, and `actual_curvature_isAlgebraic` to get
   `coordPartial a (scalarCurvature g (ordinaryMetricInverse g)) x = 0` on `Metric.ball 0 r`, then
   applies convexity of the ball (`Convex.is_const_of_fderiv_within_eq_zero`).
3. **Negative Weyl vanishing implies `germMinusRecord = 0`**: applies `T_7_2_framed_curvature_taylor`
   on rays `t • v`, extracts coefficient vanishing for all `n ≥ 1` (and `n = 0` directly), polarizes
   using finite-set inclusion-exclusion over `S : Finset (Fin r)` to obtain
   `∑ τ : Perm (Fin r), T (w₀ ∘ τ) = 0`, and reindexes `FiniteCurvature.projectionCoordinate true k`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open Spinor HighestCurvature OrderedCurvature
open ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators Matrix

/-! ### Part 1: Cubic vanishing, Hodge star, and `SO(4, ℂ)` invariance -/

private lemma fin2_cases {P : SpinIndex → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : SpinIndex, P i := by
  intro i; fin_cases i; exact h0; exact h1

private lemma index_cases {P : Index → Prop}
    (h00 : P (0, 0)) (h01 : P (0, 1)) (h10 : P (1, 0)) (h11 : P (1, 1)) : ∀ a : Index, P a := by
  rintro ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private def idxEquiv : Index ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def basisMat (a b c d : Index) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = idxEquiv (![a, b, c, d] j) then (1 : ℂ) else 0

private def vol4 (a b c d : Index) : ℂ := (basisMat a b c d).det

private def hodgeStar1 (W : OrderZeroCurvature.Tensor) : OrderZeroCurvature.Tensor :=
  fun a b c d =>
    (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index, ∑ r : Index, ∑ s : Index,
      vol4 a b p q * metricInverse p r * metricInverse q s * W r s c d

private def transform4 (P : Matrix Index Index ℂ) (C : OrderZeroCurvature.Tensor) :
    OrderZeroCurvature.Tensor := fun a b c d =>
  ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
    C a' b' c' d' * P a' a * P b' b * P c' c * P d' d

private lemma vec4_0 (a b c d : Index) : (![a, b, c, d] : Fin 4 → Index) 0 = a := rfl
private lemma vec4_1 (a b c d : Index) : (![a, b, c, d] : Fin 4 → Index) 1 = b := rfl
private lemma vec4_2 (a b c d : Index) : (![a, b, c, d] : Fin 4 → Index) 2 = c := rfl
private lemma vec4_3 (a b c d : Index) : (![a, b, c, d] : Fin 4 → Index) 3 = d := rfl

private lemma vol4_eq_sum_perm (a b c d : Index) :
    vol4 a b c d =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (if σ 0 = idxEquiv a then 1 else 0) *
        (if σ 1 = idxEquiv b then 1 else 0) *
        (if σ 2 = idxEquiv c then 1 else 0) *
        (if σ 3 = idxEquiv d then 1 else 0) := by
  unfold vol4 basisMat
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul]
  simp only [Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, mul_assoc]
  exact congrArg _ (congrArg₂ (· * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
    (congrArg₂ (· * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
      (congrArg₂ (· * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
        (ite_congr rfl (fun _ => rfl) (fun _ => rfl)))))

private lemma vol4_pullback (P : Matrix Index Index ℂ) (a b c d : Index) :
    (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      vol4 a' b' c' d' * P a' a * P b' b * P c' c * P d' d) =
      P.det * vol4 a b c d := by
  let P4 : Matrix (Fin 4) (Fin 4) ℂ := P.reindex idxEquiv idxEquiv
  have hPdet : P4.det = P.det := Matrix.det_reindex_self idxEquiv P
  have hmul : P4 * basisMat a b c d =
      Matrix.of fun i j => P (idxEquiv.symm i) (![a, b, c, d] j) := by
    ext i j
    simp only [P4, basisMat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (idxEquiv (![a, b, c, d] j))]
    · simp only [ite_true, mul_one, Equiv.symm_apply_apply]
    · intro k _ hk
      simp only [hk, ite_false, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hRHS : P.det * vol4 a b c d =
      (Matrix.of fun i j => P (idxEquiv.symm i) (![a, b, c, d] j)).det := by
    rw [← hPdet, vol4, ← Matrix.det_mul, hmul]
  rw [hRHS, Matrix.det_apply]
  simp_rw [vol4_eq_sum_perm]
  let f : Index → Index → Index → Index → Equiv.Perm (Fin 4) → ℂ := fun a' b' c' d' σ =>
    (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (if σ 0 = idxEquiv a' then 1 else 0) * (if σ 1 = idxEquiv b' then 1 else 0) *
      (if σ 2 = idxEquiv c' then 1 else 0) * (if σ 3 = idxEquiv d' then 1 else 0)) *
      P a' a * P b' b * P c' c * P d' d
  have hswap : (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      ∑ σ : Equiv.Perm (Fin 4), f a' b' c' d' σ) =
      ∑ σ : Equiv.Perm (Fin 4), ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        f a' b' c' d' σ := by
    trans (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ σ : Equiv.Perm (Fin 4),
      ∑ d' : Index, f a' b' c' d' σ)
    · apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      exact Finset.sum_comm
    trans (∑ a' : Index, ∑ b' : Index, ∑ σ : Equiv.Perm (Fin 4),
      ∑ c' : Index, ∑ d' : Index, f a' b' c' d' σ)
    · apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      exact Finset.sum_comm
    trans (∑ a' : Index, ∑ σ : Equiv.Perm (Fin 4),
      ∑ b' : Index, ∑ c' : Index, ∑ d' : Index, f a' b' c' d' σ)
    · apply Finset.sum_congr rfl; intro a' _
      exact Finset.sum_comm
    exact Finset.sum_comm
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index, f a' b' c' d' σ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          P (idxEquiv.symm (σ 0)) a * P (idxEquiv.symm (σ 1)) b *
          P (idxEquiv.symm (σ 2)) c * P (idxEquiv.symm (σ 3)) d := by
    intro σ
    rw [Finset.sum_eq_single (idxEquiv.symm (σ 0))]
    · rw [Finset.sum_eq_single (idxEquiv.symm (σ 1))]
      · rw [Finset.sum_eq_single (idxEquiv.symm (σ 2))]
        · rw [Finset.sum_eq_single (idxEquiv.symm (σ 3))]
          · simp only [f, Equiv.apply_symm_apply, ite_true, mul_one]
          · intro d' _ hd'
            have hne : σ 3 ≠ idxEquiv d' := fun h => hd' (by rw [h, Equiv.symm_apply_apply])
            simp [f, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c' _ hc'
          apply Finset.sum_eq_zero; intro d' _
          have hne : σ 2 ≠ idxEquiv c' := fun h => hc' (by rw [h, Equiv.symm_apply_apply])
          simp [f, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
        have hne : σ 1 ≠ idxEquiv b' := fun h => hb' (by rw [h, Equiv.symm_apply_apply])
        simp [f, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
      apply Finset.sum_eq_zero; intro d' _
      have hne : σ 0 ≠ idxEquiv a' := fun h => ha' (by rw [h, Equiv.symm_apply_apply])
      simp [f, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (if σ 0 = idxEquiv a' then 1 else 0) * (if σ 1 = idxEquiv b' then 1 else 0) *
        (if σ 2 = idxEquiv c' then 1 else 0) * (if σ 3 = idxEquiv d' then 1 else 0)) *
        P a' a * P b' b * P c' c * P d' d)
      = ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          ∑ σ : Equiv.Perm (Fin 4), f a' b' c' d' σ := by
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _
          apply Finset.sum_congr rfl; intro d' _
          simp only [Finset.sum_mul, f]
    _ = ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            P (idxEquiv.symm (σ 0)) a * P (idxEquiv.symm (σ 1)) b *
            P (idxEquiv.symm (σ 2)) c * P (idxEquiv.symm (σ 3)) d := by
          rw [hswap]
          exact Finset.sum_congr rfl (fun σ _ => hterm σ)
    _ = ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ) • ∏ i : Fin 4,
            (Matrix.of fun i j => P (idxEquiv.symm i) (![a, b, c, d] j)) (σ i) i := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul]
          simp only [Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, mul_assoc]

private lemma ortho_inv_metric {P : Matrix Index Index ℂ}
    (hP : Pᵀ * metric * P = metric) :
    P * metricInverse * Pᵀ = metricInverse := by
  let Q : Matrix Index Index ℂ := metric * Pᵀ * metric
  have hQP : Q * P = 1 := by
    calc
      Q * P = metric * (Pᵀ * metric * P) := by simp only [Q, Matrix.mul_assoc]
      _ = metric * metric := by rw [hP]
      _ = 1 := metric_mul_self
  have hdet : IsUnit P.det := Matrix.isUnit_det_of_left_inverse hQP
  have hQeq : Q = P⁻¹ := left_inv_eq_right_inv hQP (Matrix.mul_nonsing_inv P hdet)
  have hPQ : P * Q = 1 := by rw [hQeq]; exact Matrix.mul_nonsing_inv P hdet
  have hPmP : P * metric * Pᵀ = metric := by
    calc
      P * metric * Pᵀ = (P * Q) * metric := by
        simp only [Q, Matrix.mul_assoc, metric_mul_self, Matrix.mul_one]
      _ = 1 * metric := by rw [hPQ]
      _ = metric := Matrix.one_mul _
  simpa only [metricInverse_eq_metric] using hPmP

private lemma sum2_mul_sum2 (f g : Index → Index → ℂ) :
    (∑ a : Index, ∑ b : Index, f a b) * (∑ c : Index, ∑ d : Index, g c d) =
    ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index, f a b * g c d := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.mul_sum]

private lemma sum4_mul_sum4 (f g : Index → Index → Index → Index → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) * (∑ e, ∑ i, ∑ j, ∑ k, g e i j k) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ i, ∑ j, ∑ k, f a b c d * g e i j k := by
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]

private lemma mul_sum4 (k : ℂ) (f : Index → Index → Index → Index → ℂ) :
    k * (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, k * f a b c d := by
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
  rw [Finset.mul_sum]

private lemma sum4_mul (f : Index → Index → Index → Index → ℂ) (k : ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) * k = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * k := by
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]

private lemma hodgeStar1_transform4 {P : Matrix Index Index ℂ}
    (hP : Pᵀ * metric * P = metric) (hdet : P.det = 1)
    (W : OrderZeroCurvature.Tensor) (a b c d : Index) :
    hodgeStar1 (transform4 P W) a b c d = transform4 P (hodgeStar1 W) a b c d := by
  have hInv : P * metricInverse * Pᵀ = metricInverse := ortho_inv_metric hP
  have hpair : ∀ p' r' : Index,
      (∑ p : Index, ∑ r : Index, P p' p * metricInverse p r * P r' r) = metricInverse p' r' := by
    intro p' r'
    have h := congrFun (congrFun hInv p') r'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    rw [Finset.sum_comm]
    exact h
  have hvol : ∀ p q : Index,
      vol4 a b p q = ∑ a' : Index, ∑ b' : Index, ∑ p' : Index, ∑ q' : Index,
        vol4 a' b' p' q' * P a' a * P b' b * P p' p * P q' q := by
    intro p q
    have hv := vol4_pullback P a b p q
    rw [hdet, one_mul] at hv
    exact hv.symm
  let A : Index → Index → Index → Index → ℂ := fun p' q' r' s' =>
    ∑ p : Index, ∑ q : Index, ∑ r : Index, ∑ s : Index,
      (P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s)
  have hA : ∀ p' q' r' s' : Index, A p' q' r' s' = metricInverse p' r' * metricInverse q' s' := by
    intro p' q' r' s'
    dsimp only [A]
    rw [← hpair p' r', ← hpair q' s', sum2_mul_sum2]
    apply Finset.sum_congr rfl; intro p _
    exact Finset.sum_comm
  let M : Index → Index → Index → Index → ℂ := fun p q r s =>
    vol4 a b p q * metricInverse p r * metricInverse q s * transform4 P W r s c d
  have hM_eq : ∀ p q r s : Index,
      M p q r s =
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          ∑ p' : Index, ∑ q' : Index, ∑ r' : Index, ∑ s' : Index,
            (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) *
            ((P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s)) := by
    intro p q r s
    dsimp only [M, transform4]
    have hfactor :
        vol4 a b p q * metricInverse p r * metricInverse q s *
          (∑ r', ∑ s', ∑ c', ∑ d', W r' s' c' d' * P r' r * P s' s * P c' c * P d' d) =
        (∑ a', ∑ b', ∑ p', ∑ q', vol4 a' b' p' q' * P a' a * P b' b * P p' p * P q' q) *
        (∑ r', ∑ s', ∑ c', ∑ d',
          metricInverse p r * metricInverse q s *
            (W r' s' c' d' * P r' r * P s' s * P c' c * P d' d)) := by
      rw [hvol p q, ← mul_sum4]
      ring
    rw [hfactor, sum4_mul_sum4]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    have hmove : ∀ (G : Index → Index → Index → Index → Index → Index → ℂ),
        (∑ p', ∑ q', ∑ r', ∑ s', ∑ c', ∑ d', G p' q' r' s' c' d') =
        ∑ c', ∑ d', ∑ p', ∑ q', ∑ r', ∑ s', G p' q' r' s' c' d' := by
      intro G
      have hc : ∀ (H : Index → Index → Index → Index → Index → ℂ),
          (∑ p', ∑ q', ∑ r', ∑ s', ∑ x, H p' q' r' s' x) =
          ∑ x, ∑ p', ∑ q', ∑ r', ∑ s', H p' q' r' s' x := by
        intro H
        trans (∑ p', ∑ q', ∑ r', ∑ x, ∑ s', H p' q' r' s' x)
        · exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ =>
            Finset.sum_congr rfl fun r' _ => Finset.sum_comm
        trans (∑ p', ∑ q', ∑ x, ∑ r', ∑ s', H p' q' r' s' x)
        · exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => Finset.sum_comm
        trans (∑ p', ∑ x, ∑ q', ∑ r', ∑ s', H p' q' r' s' x)
        · exact Finset.sum_congr rfl fun p' _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [hc (fun p' q' r' s' c' => ∑ d', G p' q' r' s' c' d')]
      apply Finset.sum_congr rfl; intro c' _
      exact hc (fun p' q' r' s' d' => G p' q' r' s' c' d')
    rw [hmove]
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro p' _
    apply Finset.sum_congr rfl; intro q' _
    apply Finset.sum_congr rfl; intro r' _
    apply Finset.sum_congr rfl; intro s' _
    ring
  have hpull4 : ∀ (F : Index → Index → Index → Index → Index → Index → Index → Index → ℂ),
      (∑ p, ∑ q, ∑ r, ∑ s, ∑ x1, ∑ x2, ∑ x3, ∑ x4, F p q r s x1 x2 x3 x4) =
      ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ p, ∑ q, ∑ r, ∑ s, F p q r s x1 x2 x3 x4 := by
    intro F
    have h1 : ∀ (H : Index → Index → Index → Index → Index → ℂ),
        (∑ p, ∑ q, ∑ r, ∑ s, ∑ x, H p q r s x) =
        ∑ x, ∑ p, ∑ q, ∑ r, ∑ s, H p q r s x := by
      intro H
      trans (∑ p, ∑ q, ∑ r, ∑ x, ∑ s, H p q r s x)
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      trans (∑ p, ∑ q, ∑ x, ∑ r, ∑ s, H p q r s x)
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
      trans (∑ p, ∑ x, ∑ q, ∑ r, ∑ s, H p q r s x)
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [h1 (fun p q r s x1 => ∑ x2, ∑ x3, ∑ x4, F p q r s x1 x2 x3 x4)]
    apply Finset.sum_congr rfl; intro x1 _
    rw [h1 (fun p q r s x2 => ∑ x3, ∑ x4, F p q r s x1 x2 x3 x4)]
    apply Finset.sum_congr rfl; intro x2 _
    rw [h1 (fun p q r s x3 => ∑ x4, F p q r s x1 x2 x3 x4)]
    apply Finset.sum_congr rfl; intro x3 _
    exact h1 (fun p q r s x4 => F p q r s x1 x2 x3 x4)
  have hinner_eq : ∀ a' b' c' d' : Index,
      (∑ p, ∑ q, ∑ r, ∑ s, ∑ p', ∑ q', ∑ r', ∑ s',
        (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) *
        ((P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s))) =
      (∑ p', ∑ q', ∑ r', ∑ s',
        vol4 a' b' p' q' * metricInverse p' r' * metricInverse q' s' * W r' s' c' d') *
        P a' a * P b' b * P c' c * P d' d := by
    intro a' b' c' d'
    rw [hpull4]
    have hstep : ∀ p' q' r' s' : Index,
        (∑ p, ∑ q, ∑ r, ∑ s,
          (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) *
          ((P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s))) =
        (vol4 a' b' p' q' * metricInverse p' r' * metricInverse q' s' * W r' s' c' d') *
          P a' a * P b' b * P c' c * P d' d := by
      intro p' q' r' s'
      rw [← mul_sum4]
      change (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) * A p' q' r' s' = _
      rw [hA p' q' r' s']; ring
    rw [sum4_mul, sum4_mul, sum4_mul, sum4_mul]
    exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ =>
      Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => hstep p' q' r' s'
  have hM_sum : (∑ p, ∑ q, ∑ r, ∑ s, M p q r s) =
      ∑ a', ∑ b', ∑ c', ∑ d',
        (∑ p', ∑ q', ∑ r', ∑ s',
          vol4 a' b' p' q' * metricInverse p' r' * metricInverse q' s' * W r' s' c' d') *
          P a' a * P b' b * P c' c * P d' d := by
    calc
      (∑ p, ∑ q, ∑ r, ∑ s, M p q r s)
        = ∑ p, ∑ q, ∑ r, ∑ s, ∑ a', ∑ b', ∑ c', ∑ d', ∑ p', ∑ q', ∑ r', ∑ s',
            (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) *
            ((P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hM_eq p q r s
      _ = ∑ a', ∑ b', ∑ c', ∑ d', ∑ p, ∑ q, ∑ r, ∑ s, ∑ p', ∑ q', ∑ r', ∑ s',
            (vol4 a' b' p' q' * W r' s' c' d' * P a' a * P b' b * P c' c * P d' d) *
            ((P p' p * metricInverse p r * P r' r) * (P q' q * metricInverse q s * P s' s)) :=
          hpull4 _
      _ = _ :=
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
            Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => hinner_eq a' b' c' d'
  unfold hodgeStar1
  change (1 / 2 : ℂ) * (∑ p, ∑ q, ∑ r, ∑ s, M p q r s) = _
  rw [hM_sum]
  unfold transform4
  rw [mul_sum4]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro c' _
  apply Finset.sum_congr rfl; intro d' _
  ring

private lemma transform4_scalarPart {P : Matrix Index Index ℂ}
    (hP : Pᵀ * metric * P = metric) (Λ : ℂ) (a b c d : Index) :
    transform4 P (OrderZeroCurvature.scalarPart Λ) a b c d =
      OrderZeroCurvature.scalarPart Λ a b c d := by
  have hpair : ∀ u v : Index,
      (∑ i : Index, ∑ j : Index, metric i j * P i u * P j v) = metric u v := by
    intro u v
    have h := congrFun (congrFun hP u) v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    calc
      (∑ i : Index, ∑ j : Index, metric i j * P i u * P j v)
        = ∑ j : Index, ∑ i : Index, P i u * metric i j * P j v := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          ring
      _ = metric u v := h
  unfold transform4 OrderZeroCurvature.scalarPart
  have h1 :
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (Λ / 3) * (metric a' d' * metric b' c') * P a' a * P b' b * P c' c * P d' d) =
      (Λ / 3) * (metric a d * metric b c) := by
    calc
      (∑ a', ∑ b', ∑ c', ∑ d',
        (Λ / 3) * (metric a' d' * metric b' c') * P a' a * P b' b * P c' c * P d' d)
        = ∑ a', ∑ b', ∑ d', ∑ c',
            (Λ / 3) * ((metric a' d' * P a' a * P d' d) * (metric b' c' * P b' b * P c' c)) := by
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d' _
          apply Finset.sum_congr rfl; intro c' _; ring
      _ = ∑ a', ∑ d', ∑ b', ∑ c',
            (Λ / 3) * ((metric a' d' * P a' a * P d' d) * (metric b' c' * P b' b * P c' c)) := by
          apply Finset.sum_congr rfl; intro a' _
          exact Finset.sum_comm
      _ = (Λ / 3) * ∑ a', ∑ d', ∑ b', ∑ c',
            (metric a' d' * P a' a * P d' d) * (metric b' c' * P b' b * P c' c) := (mul_sum4 _ _).symm
      _ = (Λ / 3) * (metric a d * metric b c) := by
          rw [← sum2_mul_sum2, hpair a d, hpair b c]
  have h2 :
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (Λ / 3) * (metric b' d' * metric a' c') * P a' a * P b' b * P c' c * P d' d) =
      (Λ / 3) * (metric b d * metric a c) := by
    calc
      (∑ a', ∑ b', ∑ c', ∑ d',
        (Λ / 3) * (metric b' d' * metric a' c') * P a' a * P b' b * P c' c * P d' d)
        = ∑ b', ∑ a', ∑ d', ∑ c',
            (Λ / 3) * ((metric b' d' * P b' b * P d' d) * (metric a' c' * P a' a * P c' c)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro a' _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d' _
          apply Finset.sum_congr rfl; intro c' _; ring
      _ = ∑ b', ∑ d', ∑ a', ∑ c',
            (Λ / 3) * ((metric b' d' * P b' b * P d' d) * (metric a' c' * P a' a * P c' c)) := by
          apply Finset.sum_congr rfl; intro b' _
          exact Finset.sum_comm
      _ = (Λ / 3) * ∑ b', ∑ d', ∑ a', ∑ c',
            (metric b' d' * P b' b * P d' d) * (metric a' c' * P a' a * P c' c) := (mul_sum4 _ _).symm
      _ = (Λ / 3) * (metric b d * metric a c) := by
          rw [← sum2_mul_sum2, hpair b d, hpair a c]
  have hsplit :
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (Λ / 3) * (metric a' d' * metric b' c' - metric b' d' * metric a' c') *
          P a' a * P b' b * P c' c * P d' d) =
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (Λ / 3) * (metric a' d' * metric b' c') * P a' a * P b' b * P c' c * P d' d) -
      (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (Λ / 3) * (metric b' d' * metric a' c') * P a' a * P b' b * P c' c * P d' d) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    ring
  rw [hsplit, h1, h2]
  ring

private lemma vol4_id : vol4 (0, 0) (0, 1) (1, 0) (1, 1) = 1 := by
  unfold vol4
  have h1 : basisMat (0, 0) (0, 1) (1, 0) (1, 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h1, Matrix.det_one]

private lemma vol4_swap01 (a b c d : Index) : vol4 b a c d = -vol4 a b c d := by
  unfold vol4
  have hcol : basisMat b a c d = (basisMat a b c d).submatrix id (Equiv.swap (0 : Fin 4) 1) := by
    ext i j
    fin_cases j <;> rfl
  rw [hcol, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  simp

private lemma vol4_swap12 (a b c d : Index) : vol4 a c b d = -vol4 a b c d := by
  unfold vol4
  have hcol : basisMat a c b d = (basisMat a b c d).submatrix id (Equiv.swap (1 : Fin 4) 2) := by
    ext i j
    fin_cases j <;> rfl
  rw [hcol, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  simp

private lemma vol4_swap23 (a b c d : Index) : vol4 a b d c = -vol4 a b c d := by
  unfold vol4
  have hcol : basisMat a b d c = (basisMat a b c d).submatrix id (Equiv.swap (2 : Fin 4) 3) := by
    ext i j
    fin_cases j <;> rfl
  rw [hcol, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  simp

private lemma vol4_eval_val :
    vol4 (0, 0) (0, 1) (1, 0) (1, 1) = 1 ∧
    vol4 (0, 0) (0, 1) (1, 1) (1, 0) = -1 ∧
    vol4 (0, 0) (1, 0) (0, 1) (1, 1) = -1 ∧
    vol4 (0, 0) (1, 0) (1, 1) (0, 1) = 1 ∧
    vol4 (0, 0) (1, 1) (0, 1) (1, 0) = 1 ∧
    vol4 (0, 0) (1, 1) (1, 0) (0, 1) = -1 ∧
    vol4 (0, 1) (1, 0) (0, 0) (1, 1) = 1 ∧
    vol4 (0, 1) (1, 0) (1, 1) (0, 0) = -1 ∧
    vol4 (0, 1) (1, 1) (0, 0) (1, 0) = -1 ∧
    vol4 (0, 1) (1, 1) (1, 0) (0, 0) = 1 ∧
    vol4 (1, 0) (1, 1) (0, 0) (0, 1) = 1 ∧
    vol4 (1, 0) (1, 1) (0, 1) (0, 0) = -1 := by
  have h0 : vol4 (0, 0) (0, 1) (1, 0) (1, 1) = 1 := vol4_id
  have h1 : vol4 (0, 0) (0, 1) (1, 1) (1, 0) = -1 := by rw [vol4_swap23, h0]
  have h2 : vol4 (0, 0) (1, 0) (0, 1) (1, 1) = -1 := by rw [vol4_swap12, h0]
  have h3 : vol4 (0, 0) (1, 0) (1, 1) (0, 1) = 1 := by rw [vol4_swap23, h2]; ring
  have h4 : vol4 (0, 0) (1, 1) (0, 1) (1, 0) = 1 := by rw [vol4_swap12, h1]; ring
  have h5 : vol4 (0, 0) (1, 1) (1, 0) (0, 1) = -1 := by rw [vol4_swap23, h4]
  have h6 : vol4 (0, 1) (1, 0) (0, 0) (1, 1) = 1 := by rw [vol4_swap12, vol4_swap01, h0]; ring
  have h7 : vol4 (0, 1) (1, 0) (1, 1) (0, 0) = -1 := by rw [vol4_swap23, h6]
  have h8 : vol4 (0, 1) (1, 1) (0, 0) (1, 0) = -1 := by rw [vol4_swap12, vol4_swap01, h1]; ring
  have h9 : vol4 (0, 1) (1, 1) (1, 0) (0, 0) = 1 := by rw [vol4_swap23, h8]; ring
  have h10 : vol4 (1, 0) (1, 1) (0, 0) (0, 1) = 1 := by rw [vol4_swap12, vol4_swap01, h3]; ring
  have h11 : vol4 (1, 0) (1, 1) (0, 1) (0, 0) = -1 := by rw [vol4_swap23, h10]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private lemma vol4_zero_of_eq (a b c d : Index)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) : vol4 a b c d = 0 := by
  unfold vol4
  have hex : ∃ i j : Fin 4, i ≠ j ∧
      (fun r => basisMat a b c d r i) = (fun r => basisMat a b c d r j) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by decide, funext fun _ => rfl⟩
    · exact ⟨0, 2, by decide, funext fun _ => rfl⟩
    · exact ⟨0, 3, by decide, funext fun _ => rfl⟩
    · exact ⟨1, 2, by decide, funext fun _ => rfl⟩
    · exact ⟨1, 3, by decide, funext fun _ => rfl⟩
    · exact ⟨2, 3, by decide, funext fun _ => rfl⟩
  rcases hex with ⟨i, j, hij, heq⟩
  exact Matrix.det_zero_of_column_eq hij (fun r => congrFun heq r)

private lemma hodgeStar1_swap (W : OrderZeroCurvature.Tensor) (a b c d : Index) :
    hodgeStar1 W b a c d = -hodgeStar1 W a b c d := by
  unfold hodgeStar1
  have hsum :
      (∑ p : Index, ∑ q : Index, ∑ r : Index, ∑ s : Index,
        vol4 b a p q * metricInverse p r * metricInverse q s * W r s c d) =
      -(∑ p : Index, ∑ q : Index, ∑ r : Index, ∑ s : Index,
        vol4 a b p q * metricInverse p r * metricInverse q s * W r s c d) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    rw [vol4_swap01]; ring
  rw [hsum]; ring

private lemma hodgeStar1_diag (W : OrderZeroCurvature.Tensor) (a c d : Index) :
    hodgeStar1 W a a c d = 0 := by
  unfold hodgeStar1
  have hz : ∀ p q : Index, vol4 a a p q = 0 := fun p q => vol4_zero_of_eq a a p q (Or.inl rfl)
  simp [hz]

private lemma hodgeStar1_pair_reduce (W : OrderZeroCurvature.Tensor) (a b p₁ q₁ p₂ q₂ c d : Index)
    (hsupp : ∀ p q : Index, (p, q) ≠ (p₁, q₁) → (p, q) ≠ (p₂, q₂) → vol4 a b p q = 0)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    hodgeStar1 W a b c d =
      (1 / 2 : ℂ) *
        (vol4 a b p₁ q₁ * (∑ r : Index, ∑ s : Index, metricInverse p₁ r * metricInverse q₁ s * W r s c d) +
         vol4 a b p₂ q₂ * (∑ r : Index, ∑ s : Index, metricInverse p₂ r * metricInverse q₂ s * W r s c d)) := by
  unfold hodgeStar1
  congr 1
  let F : Index × Index → ℂ := fun pq =>
    vol4 a b pq.1 pq.2 * (∑ r : Index, ∑ s : Index, metricInverse pq.1 r * metricInverse pq.2 s * W r s c d)
  have hEq :
      (∑ p : Index, ∑ q : Index, ∑ r : Index, ∑ s : Index,
        vol4 a b p q * metricInverse p r * metricInverse q s * W r s c d) =
      ∑ pq : Index × Index, F pq := by
    rw [Fintype.sum_prod_type (f := F)]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    dsimp only [F]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    ring
  rw [hEq]
  have hpair_sum : (∑ pq : Index × Index, F pq) = F (p₁, q₁) + F (p₂, q₂) := by
    rw [← Finset.sum_subset (s₁ := {(p₁, q₁), (p₂, q₂)}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro pq _ hpq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpq
      dsimp only [F]
      rw [hsupp pq.1 pq.2 hpq.1 hpq.2, zero_mul]
  exact hpair_sum

private lemma metricInverse_contr_eval (W : OrderZeroCurvature.Tensor) (c d : Index) :
    (∑ r : Index, ∑ s : Index, metricInverse (1, 0) r * metricInverse (1, 1) s * W r s c d) = -W (0, 1) (0, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (1, 1) r * metricInverse (1, 0) s * W r s c d) = -W (0, 0) (0, 1) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 1) r * metricInverse (1, 1) s * W r s c d) = -W (1, 0) (0, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (1, 1) r * metricInverse (0, 1) s * W r s c d) = -W (0, 0) (1, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 1) r * metricInverse (1, 0) s * W r s c d) = W (1, 0) (0, 1) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (1, 0) r * metricInverse (0, 1) s * W r s c d) = W (0, 1) (1, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 0) r * metricInverse (1, 1) s * W r s c d) = W (1, 1) (0, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (1, 1) r * metricInverse (0, 0) s * W r s c d) = W (0, 0) (1, 1) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 0) r * metricInverse (1, 0) s * W r s c d) = -W (1, 1) (0, 1) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (1, 0) r * metricInverse (0, 0) s * W r s c d) = -W (0, 1) (1, 1) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 0) r * metricInverse (0, 1) s * W r s c d) = -W (1, 1) (1, 0) c d ∧
    (∑ r : Index, ∑ s : Index, metricInverse (0, 1) r * metricInverse (0, 0) s * W r s c d) = -W (1, 0) (1, 1) c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower]

private lemma hodgeStar1_explicit (W : OrderZeroCurvature.Tensor) (c d : Index) :
    hodgeStar1 W (0, 0) (0, 1) c d = (1 / 2 : ℂ) * (W (0, 0) (0, 1) c d - W (0, 1) (0, 0) c d) ∧
    hodgeStar1 W (0, 0) (1, 0) c d = (1 / 2 : ℂ) * (W (1, 0) (0, 0) c d - W (0, 0) (1, 0) c d) ∧
    hodgeStar1 W (0, 0) (1, 1) c d = (1 / 2 : ℂ) * (W (1, 0) (0, 1) c d - W (0, 1) (1, 0) c d) ∧
    hodgeStar1 W (0, 1) (1, 0) c d = (1 / 2 : ℂ) * (W (1, 1) (0, 0) c d - W (0, 0) (1, 1) c d) ∧
    hodgeStar1 W (0, 1) (1, 1) c d = (1 / 2 : ℂ) * (W (1, 1) (0, 1) c d - W (0, 1) (1, 1) c d) ∧
    hodgeStar1 W (1, 0) (1, 1) c d = (1 / 2 : ℂ) * (W (1, 0) (1, 1) c d - W (1, 1) (1, 0) c d) := by
  have hv := vol4_eval_val
  have hm := metricInverse_contr_eval W c d
  have hs1 : ∀ p q : Index, (p, q) ≠ ((1, 0), (1, 1)) → (p, q) ≠ ((1, 1), (1, 0)) →
      ((0, 0) : Index) = (0, 1) ∨ (0, 0) = p ∨ (0, 0) = q ∨ (0, 1) = p ∨ (0, 1) = q ∨ p = q := by decide
  have hs2 : ∀ p q : Index, (p, q) ≠ ((0, 1), (1, 1)) → (p, q) ≠ ((1, 1), (0, 1)) →
      ((0, 0) : Index) = (1, 0) ∨ (0, 0) = p ∨ (0, 0) = q ∨ (1, 0) = p ∨ (1, 0) = q ∨ p = q := by decide
  have hs3 : ∀ p q : Index, (p, q) ≠ ((0, 1), (1, 0)) → (p, q) ≠ ((1, 0), (0, 1)) →
      ((0, 0) : Index) = (1, 1) ∨ (0, 0) = p ∨ (0, 0) = q ∨ (1, 1) = p ∨ (1, 1) = q ∨ p = q := by decide
  have hs4 : ∀ p q : Index, (p, q) ≠ ((0, 0), (1, 1)) → (p, q) ≠ ((1, 1), (0, 0)) →
      ((0, 1) : Index) = (1, 0) ∨ (0, 1) = p ∨ (0, 1) = q ∨ (1, 0) = p ∨ (1, 0) = q ∨ p = q := by decide
  have hs5 : ∀ p q : Index, (p, q) ≠ ((0, 0), (1, 0)) → (p, q) ≠ ((1, 0), (0, 0)) →
      ((0, 1) : Index) = (1, 1) ∨ (0, 1) = p ∨ (0, 1) = q ∨ (1, 1) = p ∨ (1, 1) = q ∨ p = q := by decide
  have hs6 : ∀ p q : Index, (p, q) ≠ ((0, 0), (0, 1)) → (p, q) ≠ ((0, 1), (0, 0)) →
      ((1, 0) : Index) = (1, 1) ∨ (1, 0) = p ∨ (1, 0) = q ∨ (1, 1) = p ∨ (1, 1) = q ∨ p = q := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hodgeStar1_pair_reduce W (0, 0) (0, 1) (1, 0) (1, 1) (1, 1) (1, 0) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs1 p q h1 h2)) (by decide),
      hv.1, hv.2.1, hm.1, hm.2.1]; ring
  · rw [hodgeStar1_pair_reduce W (0, 0) (1, 0) (0, 1) (1, 1) (1, 1) (0, 1) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs2 p q h1 h2)) (by decide),
      hv.2.2.1, hv.2.2.2.1, hm.2.2.1, hm.2.2.2.1]; ring
  · rw [hodgeStar1_pair_reduce W (0, 0) (1, 1) (0, 1) (1, 0) (1, 0) (0, 1) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs3 p q h1 h2)) (by decide),
      hv.2.2.2.2.1, hv.2.2.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1]; ring
  · rw [hodgeStar1_pair_reduce W (0, 1) (1, 0) (0, 0) (1, 1) (1, 1) (0, 0) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs4 p q h1 h2)) (by decide),
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]; ring
  · rw [hodgeStar1_pair_reduce W (0, 1) (1, 1) (0, 0) (1, 0) (1, 0) (0, 0) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs5 p q h1 h2)) (by decide),
      hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1]; ring
  · rw [hodgeStar1_pair_reduce W (1, 0) (1, 1) (0, 0) (0, 1) (0, 1) (0, 0) c d
      (fun p q h1 h2 => vol4_zero_of_eq _ _ _ _ (hs6 p q h1 h2)) (by decide),
      hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2,
      hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2]; ring

private lemma readMinus_hodgeStar1 (W : OrderZeroCurvature.Tensor)
    (hskew : ∀ a b c d, W b a c d = -W a b c d) (A B C D : SpinIndex) :
    OrderZeroCurvature.readMinus (hodgeStar1 W) A B C D =
      -OrderZeroCurvature.readMinus W A B C D := by
  have hinner : ∀ c d : Index, ∀ A' B' : SpinIndex,
      (∑ a' : SpinIndex, ∑ b' : SpinIndex, epsilonUpper a' b' * hodgeStar1 W (a', A') (b', B') c d) =
      -(∑ a' : SpinIndex, ∑ b' : SpinIndex, epsilonUpper a' b' * W (a', A') (b', B') c d) := by
    intro c d
    have he := hodgeStar1_explicit W c d
    have hsw := hodgeStar1_swap W
    apply fin2_cases <;> apply fin2_cases
    · norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
      rw [hsw (0, 0) (1, 0) c d, he.2.1]; ring
    · norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
      rw [hsw (0, 1) (1, 0) c d, he.2.2.1, he.2.2.2.1,
        hskew (0, 0) (1, 1) c d, hskew (1, 0) (0, 1) c d]; ring
    · norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
      rw [hsw (0, 0) (1, 1) c d, he.2.2.1, he.2.2.2.1,
        hskew (0, 0) (1, 1) c d, hskew (1, 0) (0, 1) c d]; ring
    · norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]
      rw [hsw (0, 1) (1, 1) c d, he.2.2.2.2.1]; ring
  have hswap22 : ∀ (F : SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ),
      (∑ a', ∑ b', ∑ c', ∑ d', F a' b' c' d') = ∑ c', ∑ d', ∑ a', ∑ b', F a' b' c' d' := by
    intro F
    trans (∑ a', ∑ c', ∑ b', ∑ d', F a' b' c' d')
    · exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    trans (∑ c', ∑ a', ∑ b', ∑ d', F a' b' c' d')
    · exact Finset.sum_comm
    apply Finset.sum_congr rfl; intro c' _
    trans (∑ a', ∑ d', ∑ b', F a' b' c' d')
    · exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    exact Finset.sum_comm
  unfold OrderZeroCurvature.readMinus
  rw [hswap22, hswap22 (fun a' b' c' d' =>
    epsilonUpper a' b' * epsilonUpper c' d' * W (a', A) (b', B) (c', C) (d', D))]
  have hsum :
      (∑ c', ∑ d', ∑ a', ∑ b',
        epsilonUpper a' b' * epsilonUpper c' d' * hodgeStar1 W (a', A) (b', B) (c', C) (d', D)) =
      -(∑ c', ∑ d', ∑ a', ∑ b',
        epsilonUpper a' b' * epsilonUpper c' d' * W (a', A) (b', B) (c', C) (d', D)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro c' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d' _
    have hL :
        (∑ a', ∑ b', epsilonUpper a' b' * epsilonUpper c' d' *
          hodgeStar1 W (a', A) (b', B) (c', C) (d', D)) =
        epsilonUpper c' d' *
          ∑ a', ∑ b', epsilonUpper a' b' * hodgeStar1 W (a', A) (b', B) (c', C) (d', D) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _; ring
    have hR :
        (∑ a', ∑ b', epsilonUpper a' b' * epsilonUpper c' d' *
          W (a', A) (b', B) (c', C) (d', D)) =
        epsilonUpper c' d' *
          ∑ a', ∑ b', epsilonUpper a' b' * W (a', A) (b', B) (c', C) (d', D) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _; ring
    rw [hL, hR, hinner (c', C) (d', D) A B]; ring
  rw [hsum]; ring

private lemma hodgeStar1_self_of_asd_zero {W : OrderZeroCurvature.Tensor}
    (hskew : ∀ a b c d, W b a c d = -W a b c d)
    (h1 : ∀ c d, W (0, 1) (1, 1) c d = 0)
    (h2 : ∀ c d, W (0, 0) (1, 0) c d = 0)
    (h3 : ∀ c d, W (0, 0) (1, 1) c d = W (1, 0) (0, 1) c d) :
    ∀ a b c d, hodgeStar1 W a b c d = W a b c d := by
  intro a b c d
  have hdiag : ∀ x, W x x c d = 0 := fun x => by
    have h := hskew x x c d
    linear_combination (1 / 2 : ℂ) * h
  have he := hodgeStar1_explicit W c d
  have hsw := hodgeStar1_swap W
  have hd := hodgeStar1_diag W
  revert a b
  apply index_cases <;> apply index_cases
  · rw [hd, hdiag]
  · rw [he.1, hskew (0, 0) (0, 1)]; ring
  · rw [he.2.1, hskew (0, 0) (1, 0), h2 c d]; ring
  · rw [he.2.2.1, hskew (1, 0) (0, 1), h3 c d]; ring
  · rw [hsw (0, 0) (0, 1), he.1, hskew (0, 0) (0, 1)]; ring
  · rw [hd, hdiag]
  · rw [he.2.2.2.1, hskew (0, 0) (1, 1), h3 c d, hskew (1, 0) (0, 1)]; ring
  · rw [he.2.2.2.2.1, hskew (0, 1) (1, 1), h1 c d]; ring
  · rw [hsw (0, 0) (1, 0), he.2.1, hskew (0, 0) (1, 0), h2 c d]; ring
  · rw [hsw (0, 1) (1, 0), he.2.2.2.1, hskew (0, 0) (1, 1), h3 c d]; ring
  · rw [hd, hdiag]
  · rw [he.2.2.2.2.2, hskew (1, 0) (1, 1)]; ring
  · rw [hsw (0, 0) (1, 1), he.2.2.1, hskew (0, 0) (1, 1), hskew (1, 0) (0, 1), h3 c d]; ring
  · rw [hsw (0, 1) (1, 1), he.2.2.2.2.1, hskew (0, 1) (1, 1), h1 c d]; ring
  · rw [hsw (1, 0) (1, 1), he.2.2.2.2.2, hskew (1, 0) (1, 1)]; ring
  · rw [hd, hdiag]

private lemma ricci_zero_of_alg_asd_zero {W : OrderZeroCurvature.Tensor}
    (hAlg : OrderZeroCurvature.IsAlgebraic W)
    (h1 : ∀ c d, W (0, 1) (1, 1) c d = 0)
    (h2 : ∀ c d, W (0, 0) (1, 0) c d = 0)
    (h3 : ∀ c d, W (0, 0) (1, 1) c d = W (1, 0) (0, 1) c d) :
    ∀ b c : Index, OrderZeroCurvature.ricci W b c = 0 := by
  have h1' : ∀ c d, W c d (0, 1) (1, 1) = 0 := fun c d =>
    (hAlg.pair_swap (0, 1) (1, 1) c d).trans (h1 c d)
  have h2' : ∀ c d, W c d (0, 0) (1, 0) = 0 := fun c d =>
    (hAlg.pair_swap (0, 0) (1, 0) c d).trans (h2 c d)
  have h3' : ∀ c d, W c d (0, 0) (1, 1) = W c d (1, 0) (0, 1) := fun c d =>
    (hAlg.pair_swap (0, 0) (1, 1) c d).trans ((h3 c d).trans (hAlg.pair_swap (1, 0) (0, 1) c d).symm)
  have h1s : ∀ c d, W (1, 1) (0, 1) c d = 0 := fun c d => by rw [hAlg.first_swap, h1]; ring
  have h2s : ∀ c d, W (1, 0) (0, 0) c d = 0 := fun c d => by rw [hAlg.first_swap, h2]; ring
  have h1's : ∀ c d, W c d (1, 1) (0, 1) = 0 := fun c d => by rw [hAlg.last_swap, h1']; ring
  have h2's : ∀ c d, W c d (1, 0) (0, 0) = 0 := fun c d => by rw [hAlg.last_swap, h2']; ring
  have hdiag1 : ∀ x c d, W x x c d = 0 := fun x c d => by
    have h := hAlg.first_swap x x c d; linear_combination (1 / 2 : ℂ) * h
  have hdiag2 : ∀ a b x, W a b x x = 0 := fun a b x => by
    have h := hAlg.last_swap a b x x; linear_combination (1 / 2 : ℂ) * h
  have heq_main : W (0, 0) (0, 1) (1, 0) (1, 1) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
    have hb0 := hAlg.bianchi (0, 0) (0, 1) (1, 0) (1, 1)
    rw [h2s, hAlg.first_swap (1, 0) (0, 1) (0, 0) (1, 1), ← h3 (0, 0) (1, 1)] at hb0
    linear_combination hb0
  apply index_cases <;> apply index_cases <;>
    (unfold OrderZeroCurvature.ricci;
     norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower];
     simp only [hdiag1, hdiag2, h1, h1s, h1', h1's, h2, h2s, h2', h2's])
  · ring
  · have hA : W (1, 1) (0, 0) (0, 1) (0, 0) = W (0, 0) (0, 1) (0, 0) (1, 1) := by
      rw [hAlg.pair_swap (0, 1) (0, 0) (1, 1) (0, 0), hAlg.first_swap (0, 0) (0, 1),
        hAlg.last_swap (0, 0) (0, 1) (0, 0) (1, 1)]; ring
    have hB : W (0, 1) (0, 0) (0, 1) (1, 0) = W (0, 0) (0, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (0, 0) (0, 1), hAlg.last_swap (0, 0) (0, 1) (1, 0) (0, 1),
        ← h3' (0, 0) (0, 1)]; ring
    rw [hA, hB]; ring
  · ring
  · have hA : W (1, 1) (0, 0) (1, 1) (0, 0) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (0, 0) (1, 1), hAlg.last_swap (0, 0) (1, 1) (0, 0) (1, 1)]; ring
    have hB : W (0, 1) (0, 0) (1, 1) (1, 0) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (0, 0) (0, 1), hAlg.last_swap (0, 0) (0, 1) (1, 0) (1, 1), heq_main]; ring
    rw [hA, hB]; ring
  · have hA : W (1, 0) (0, 1) (0, 0) (0, 1) = W (0, 0) (0, 1) (0, 0) (1, 1) := by
      rw [← h3 (0, 0) (0, 1), hAlg.pair_swap (0, 0) (0, 1) (0, 0) (1, 1)]
    rw [hA]; ring
  · ring
  · have hB : W (1, 0) (0, 1) (1, 0) (0, 1) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [← h3 (1, 0) (0, 1), ← h3' (0, 0) (1, 1)]
    rw [heq_main, hB]; ring
  · ring
  · ring
  · have hA : W (1, 1) (1, 0) (0, 1) (0, 0) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.pair_swap (0, 1) (0, 0) (1, 1) (1, 0), hAlg.first_swap (0, 0) (0, 1),
        hAlg.last_swap (0, 0) (0, 1) (1, 0) (1, 1), heq_main]; ring
    have hB : W (0, 1) (1, 0) (0, 1) (1, 0) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (1, 0) (0, 1), hAlg.last_swap (1, 0) (0, 1) (1, 0) (0, 1),
        ← h3 (1, 0) (0, 1), ← h3' (0, 0) (1, 1)]; ring
    rw [hA, hB]; ring
  · ring
  · have hA : W (1, 1) (1, 0) (1, 1) (0, 0) = W (1, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (1, 0) (1, 1), hAlg.last_swap (1, 0) (1, 1) (0, 0) (1, 1)]; ring
    have hB : W (0, 1) (1, 0) (1, 1) (1, 0) = W (1, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.first_swap (1, 0) (0, 1), hAlg.last_swap (1, 0) (0, 1) (1, 0) (1, 1),
        hAlg.pair_swap (1, 0) (1, 1) (1, 0) (0, 1), ← h3' (1, 0) (1, 1)]; ring
    rw [hA, hB]; ring
  · have hA : W (1, 0) (1, 1) (0, 0) (0, 1) = W (0, 0) (1, 1) (0, 0) (1, 1) := by
      rw [hAlg.pair_swap (0, 0) (0, 1) (1, 0) (1, 1), heq_main]
    rw [hA]; ring
  · ring
  · have hA : W (0, 0) (1, 1) (1, 0) (1, 1) = W (1, 0) (1, 1) (0, 0) (1, 1) :=
      hAlg.pair_swap (1, 0) (1, 1) (0, 0) (1, 1)
    have hB : W (1, 0) (1, 1) (1, 0) (0, 1) = W (1, 0) (1, 1) (0, 0) (1, 1) := (h3' (1, 0) (1, 1)).symm
    rw [hA, hB]; ring
  · ring

private lemma part1_cubic_and_so4 (C : OrderZeroCurvature.Tensor)
    (hAlg : OrderZeroCurvature.IsAlgebraic C)
    (hCubic :
      let Fminus : Index → Index → SpinConnectionAlgebra.SpinMatrix :=
        fun a b => SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * C a b c d)
      ∀ (A : SpinIndex) (b : Index) (ζ : ℂ),
        (ζ * Fminus (A, 0) b 0 1 - Fminus (A, 1) b 0 1) -
          2 * ζ * (ζ * Fminus (A, 0) b 0 0 - Fminus (A, 1) b 0 0) -
          ζ ^ 2 * (ζ * Fminus (A, 0) b 1 0 - Fminus (A, 1) b 1 0) = 0) :
    let Scal : ℂ := ∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci C b c
    (∀ b c : Index, OrderZeroCurvature.ricci C b c = (Scal / 4) * metric b c) ∧
    (∀ (P : Matrix Index Index ℂ), Pᵀ * metric * P = metric → P.det = 1 →
      ∀ A B C' D : SpinIndex,
        OrderZeroCurvature.readMinus
          (OrderZeroCurvature.weylPart (Scal / 4) (transform4 P C)) A B C' D = 0) := by
  let Fminus : Index → Index → SpinConnectionAlgebra.SpinMatrix :=
    fun a b => SpinConnectionAlgebra.beta
      (fun e c => ∑ d : Index, metricInverse e d * C a b c d)
  have hF01 : ∀ a b : Index, Fminus a b 0 1 = C a b (0, 1) (1, 1) := by
    intro a b
    norm_num [Fminus, SpinConnectionAlgebra.beta, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, epsilonUpper, epsilonLower]
    rw [hAlg.last_swap a b (0, 1) (1, 1)]; ring
  have hF10 : ∀ a b : Index, Fminus a b 1 0 = -C a b (0, 0) (1, 0) := by
    intro a b
    norm_num [Fminus, SpinConnectionAlgebra.beta, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, epsilonUpper, epsilonLower]
    rw [hAlg.last_swap a b (0, 0) (1, 0)]; ring
  have hF00 : ∀ a b : Index, Fminus a b 0 0 =
      (1 / 2 : ℂ) * (C a b (0, 0) (1, 1) - C a b (1, 0) (0, 1)) := by
    intro a b
    norm_num [Fminus, SpinConnectionAlgebra.beta, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, epsilonUpper, epsilonLower]
    ring
  have hE1 : ∀ (A : SpinIndex) (b : Index), C (A, 1) b (0, 1) (1, 1) = 0 := by
    intro A b
    have hcoeff : Fminus (A, 1) b 0 1 = 0 := by
      have h0 := hCubic A b 0
      linear_combination -h0
    rw [hF01] at hcoeff
    exact hcoeff
  have hE2 : ∀ (A : SpinIndex) (b : Index), C (A, 0) b (0, 0) (1, 0) = 0 := by
    intro A b
    have h0 := hCubic A b 0
    have h1 := hCubic A b 1
    have hm1 := hCubic A b (-1)
    have h2 := hCubic A b 2
    have hcoeff : Fminus (A, 0) b 1 0 = 0 := by
      linear_combination -(1 / 6 : ℂ) * h2 + (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h0 +
        (1 / 6 : ℂ) * hm1
    rw [hF10] at hcoeff
    linear_combination -hcoeff
  have hE3 : ∀ (A : SpinIndex) (b : Index),
      C (A, 0) b (0, 1) (1, 1) + C (A, 1) b (0, 0) (1, 1) - C (A, 1) b (1, 0) (0, 1) = 0 := by
    intro A b
    have h0 := hCubic A b 0
    have h1 := hCubic A b 1
    have hm1 := hCubic A b (-1)
    have h2 := hCubic A b 2
    have hcoeff : Fminus (A, 0) b 0 1 + 2 * Fminus (A, 1) b 0 0 = 0 := by
      linear_combination -(1 / 6 : ℂ) * h2 + h1 - (1 / 2 : ℂ) * h0 - (1 / 3 : ℂ) * hm1
    rw [hF01, hF00] at hcoeff
    linear_combination hcoeff
  have hE4 : ∀ (A : SpinIndex) (b : Index),
      -C (A, 1) b (0, 0) (1, 0) - C (A, 0) b (0, 0) (1, 1) + C (A, 0) b (1, 0) (0, 1) = 0 := by
    intro A b
    have h0 := hCubic A b 0
    have h1 := hCubic A b 1
    have hm1 := hCubic A b (-1)
    have hcoeff : Fminus (A, 1) b 1 0 - 2 * Fminus (A, 0) b 0 0 = 0 := by
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hm1 - h0
    rw [hF10, hF00] at hcoeff
    linear_combination hcoeff
  let lam : ℂ := -3 * C (0, 0) (1, 0) (0, 1) (1, 1)
  let W : OrderZeroCurvature.Tensor := OrderZeroCurvature.weylPart lam C
  have hWAlg : OrderZeroCurvature.IsAlgebraic W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c d
      simp only [W, OrderZeroCurvature.weylPart]
      rw [hAlg.first_swap, OrderZeroCurvature.scalarPart_antisymmetric_first]; ring
    · intro a b c d
      simp only [W, OrderZeroCurvature.weylPart]
      rw [hAlg.last_swap, OrderZeroCurvature.scalarPart_antisymmetric_last]; ring
    · intro a b c d
      simp only [W, OrderZeroCurvature.weylPart]
      rw [hAlg.pair_swap, OrderZeroCurvature.scalarPart_pair_symmetric]
    · intro a b c d
      simp only [W, OrderZeroCurvature.weylPart]
      have h1 := hAlg.bianchi a b c d
      have h2 := OrderZeroCurvature.scalarPart_bianchi lam a b c d
      linear_combination h1 - h2
  have hdiag : ∀ x c d, C x x c d = 0 := fun x c d => by
    have h := hAlg.first_swap x x c d; linear_combination (1 / 2 : ℂ) * h
  have hW1 : ∀ a b : Index, W a b (0, 1) (1, 1) = 0 := by
    apply index_cases <;> apply index_cases <;>
      norm_num [W, OrderZeroCurvature.weylPart, OrderZeroCurvature.scalarPart, lam,
        metric, epsilonLower]
    · rw [hdiag]
    · rw [hAlg.first_swap (0, 1) (0, 0), hE1 0 (0, 0)]; ring
    · ring
    · rw [hAlg.first_swap (1, 1) (0, 0), hE1 1 (0, 0)]; ring
    · exact hE1 0 (0, 0)
    · rw [hdiag]
    · exact hE1 0 (1, 0)
    · exact hE1 0 (1, 1)
    · rw [hAlg.first_swap (0, 0) (1, 0)]; ring
    · rw [hAlg.first_swap (0, 1) (1, 0), hE1 0 (1, 0)]; ring
    · rw [hdiag]
    · rw [hAlg.first_swap (1, 1) (1, 0), hE1 1 (1, 0)]; ring
    · exact hE1 1 (0, 0)
    · exact hE1 1 (0, 1)
    · exact hE1 1 (1, 0)
    · rw [hdiag]
  have hW2 : ∀ a b : Index, W a b (0, 0) (1, 0) = 0 := by
    apply index_cases <;> apply index_cases <;>
      norm_num [W, OrderZeroCurvature.weylPart, OrderZeroCurvature.scalarPart, lam,
        metric, epsilonLower]
    · rw [hdiag]
    · exact hE2 0 (0, 1)
    · exact hE2 0 (1, 0)
    · exact hE2 0 (1, 1)
    · rw [hAlg.first_swap (0, 0) (0, 1), hE2 0 (0, 1)]; ring
    · rw [hdiag]
    · rw [hAlg.first_swap (1, 0) (0, 1), hE2 1 (0, 1)]; ring
    · rw [hAlg.pair_swap (0, 0) (1, 0) (0, 1) (1, 1)]; ring
    · exact hE2 1 (0, 0)
    · exact hE2 1 (0, 1)
    · rw [hdiag]
    · exact hE2 1 (1, 1)
    · rw [hAlg.first_swap (0, 0) (1, 1), hE2 0 (1, 1)]; ring
    · rw [hAlg.first_swap (0, 1) (1, 1), hAlg.pair_swap (0, 0) (1, 0) (0, 1) (1, 1)]; ring
    · rw [hAlg.first_swap (1, 0) (1, 1), hE2 1 (1, 1)]; ring
    · rw [hdiag]
  have hS3 : ∀ (A : SpinIndex) (b : Index),
      OrderZeroCurvature.scalarPart lam (A, 0) b (0, 1) (1, 1) +
        OrderZeroCurvature.scalarPart lam (A, 1) b (0, 0) (1, 1) -
        OrderZeroCurvature.scalarPart lam (A, 1) b (1, 0) (0, 1) = 0 := by
    apply fin2_cases <;> apply index_cases <;>
      norm_num [OrderZeroCurvature.scalarPart, metric, epsilonLower]
  have hS4 : ∀ (A : SpinIndex) (b : Index),
      -OrderZeroCurvature.scalarPart lam (A, 1) b (0, 0) (1, 0) -
        OrderZeroCurvature.scalarPart lam (A, 0) b (0, 0) (1, 1) +
        OrderZeroCurvature.scalarPart lam (A, 0) b (1, 0) (0, 1) = 0 := by
    apply fin2_cases <;> apply index_cases <;>
      norm_num [OrderZeroCurvature.scalarPart, metric, epsilonLower]
  have hW3 : ∀ a b : Index, W a b (0, 0) (1, 1) = W a b (1, 0) (0, 1) := by
    rintro ⟨A, a'⟩ b
    revert a'
    apply fin2_cases
    · have hc := hE4 A b
      have hs := hS4 A b
      have hw := hW2 (A, 1) b
      simp only [W, OrderZeroCurvature.weylPart] at hw ⊢
      linear_combination -hc + hs - hw
    · have hc := hE3 A b
      have hs := hS3 A b
      have hw := hW1 (A, 0) b
      simp only [W, OrderZeroCurvature.weylPart] at hw ⊢
      linear_combination hc - hs - hw
  have hW1_l : ∀ c d, W (0, 1) (1, 1) c d = 0 := fun c d =>
    (hWAlg.pair_swap c d (0, 1) (1, 1)).trans (hW1 c d)
  have hW2_l : ∀ c d, W (0, 0) (1, 0) c d = 0 := fun c d =>
    (hWAlg.pair_swap c d (0, 0) (1, 0)).trans (hW2 c d)
  have hW3_l : ∀ c d, W (0, 0) (1, 1) c d = W (1, 0) (0, 1) c d := fun c d =>
    (hWAlg.pair_swap c d (0, 0) (1, 1)).trans ((hW3 c d).trans (hWAlg.pair_swap c d (1, 0) (0, 1)).symm)
  have hRicW : ∀ b c, OrderZeroCurvature.ricci W b c = 0 :=
    ricci_zero_of_alg_asd_zero hWAlg hW1_l hW2_l hW3_l
  have hRicC : ∀ b c, OrderZeroCurvature.ricci C b c = lam * metric b c := by
    intro b c
    have hsplit : OrderZeroCurvature.ricci C b c =
        OrderZeroCurvature.ricci W b c +
          OrderZeroCurvature.ricci (OrderZeroCurvature.scalarPart lam) b c := by
      unfold OrderZeroCurvature.ricci
      simp only [W, OrderZeroCurvature.weylPart, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro d _
      ring
    rw [hsplit, hRicW b c, OrderZeroCurvature.ricci_scalarPart, zero_add]
  have hScal : (∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci C b c) =
      4 * lam := by
    simp_rw [hRicC]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, metric,
      epsilonUpper, epsilonLower]
    ring
  have hlam : lam =
      (∑ b : Index, ∑ c : Index, metricInverse b c * OrderZeroCurvature.ricci C b c) / 4 := by
    rw [hScal]; ring
  dsimp only
  rw [← hlam]
  refine ⟨hRicC, ?_⟩
  have hStarW : ∀ a b c d, hodgeStar1 W a b c d = W a b c d :=
    hodgeStar1_self_of_asd_zero hWAlg.first_swap hW1_l hW2_l hW3_l
  intro P hP hdet A B C' D
  have hWP : OrderZeroCurvature.weylPart lam (transform4 P C) = transform4 P W := by
    funext a b c d
    simp only [OrderZeroCurvature.weylPart]
    rw [← transform4_scalarPart hP lam a b c d]
    unfold transform4
    simp only [W, OrderZeroCurvature.weylPart, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    ring
  have hStarWP : hodgeStar1 (transform4 P W) = transform4 P W := by
    funext a b c d
    rw [hodgeStar1_transform4 hP hdet W a b c d]
    unfold transform4
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [hStarW a' b' c' d']
  have hTPW_skew : ∀ a b c d, transform4 P W b a c d = -transform4 P W a b c d := by
    intro a b c d
    unfold transform4
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    rw [hWAlg.first_swap]; ring
  rw [hWP]
  have hneg := readMinus_hodgeStar1 (transform4 P W) hTPW_skew A B C' D
  rw [hStarWP] at hneg
  linear_combination (1 / 2 : ℂ) * hneg

/-! ### Part 2: Schur's lemma on `Metric.ball 0 r` -/

private lemma line_hasDerivAt_of_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private lemma coordPartial_congr_nhds {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private lemma coordPartial_mul_analytic {f h : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hh : AnalyticAt ℂ h x) (a : Index) :
    coordPartial a (fun y => f y * h y) x =
      coordPartial a f x * h x + f x * coordPartial a h x := by
  have hd := (line_hasDerivAt_of_analytic hf a).fun_mul (line_hasDerivAt_of_analytic hh a)
  simpa only [coordPartial, CoordinateFields.shift_zero] using hd.deriv

private lemma coordPartial_sum_analytic {ι : Type*} [Fintype ι]
    {F : ι → Point → ℂ} {x : Point} (hF : ∀ i, AnalyticAt ℂ (F i) x) (a : Index) :
    coordPartial a (fun y => ∑ i : ι, F i y) x = ∑ i : ι, coordPartial a (F i) x := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => line_hasDerivAt_of_analytic (hF i) a)
  simpa only [coordPartial] using hd.deriv

private lemma part2_schur_ball (g : MetricField) (r : ℝ) (hr : 0 < r)
    (hg : ∀ i j : Index, AnalyticOnNhd ℂ (fun x => g x i j) (Metric.ball (0 : Point) r))
    (hdet : ∀ x ∈ Metric.ball (0 : Point) r, (g x).det ≠ 0)
    (hsym : ∀ x ∈ Metric.ball (0 : Point) r, ∀ i j : Index, g x i j = g x j i)
    (hEin : ∀ x ∈ Metric.ball (0 : Point) r, ∀ b c : Index,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
        (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 4) * g x b c) :
    ∀ x ∈ Metric.ball (0 : Point) r,
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = markScalarCurvature g := by
  let B : Set Point := Metric.ball (0 : Point) r
  let I : MetricField := ordinaryMetricInverse g
  let Γ := connection g I
  let R := curvature g I
  let Ric := WaveMetricGeometry.ricci g I
  let S := WaveMetricGeometry.scalarCurvature g I
  have hI_an : ∀ x ∈ B, ∀ i j : Index, AnalyticAt ℂ (fun y => I y i j) x := fun x hx i j =>
    AnalyticMatrixInverse.analyticAt_inverse_component g (fun a b => hg a b x hx) (hdet x hx) i j
  have hR_an : ∀ x ∈ B, ∀ a b c d : Index, AnalyticAt ℂ (fun y => R y a b c d) x := by
    intro x hx a b c d
    simpa only [R, I, ActualFullRiemannJets.riemannJet, ActualFullRiemannJets.riemannField,
      Sum.elim_inr, vec4_0, vec4_1, vec4_2, vec4_3] using
      ActualFullRiemannJets.analyticAt_riemannJet g x (fun i j => hg i j x hx) (hdet x hx) 0
        (Sum.elim Fin.elim0 ![a, b, c, d])
  have hRic_an : ∀ x ∈ B, ∀ b c : Index, AnalyticAt ℂ (fun y => Ric y b c) x := fun x hx b c =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hI_an x hx a d).fun_mul (hR_an x hx a b c d)
  have hS_an : ∀ x ∈ B, AnalyticAt ℂ S x := fun x hx =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (hI_an x hx b c).fun_mul (hRic_an x hx b c)
  have hpartial_zero : ∀ x ∈ B, ∀ a : Index, coordPartial a S x = 0 := by
    intro x hx a
    have hgx : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x := fun i j => hg i j x hx
    have hdetx : (g x).det ≠ 0 := hdet x hx
    have hBnhds : B ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hsymx : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
      Filter.eventually_of_mem hBnhds (fun y hy => hsym y hy)
    have hAlg_near : ∀ᶠ y in 𝓝 x, OrderZeroCurvature.IsAlgebraic (R y) :=
      Filter.eventually_of_mem hBnhds fun y hy =>
        ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g y
          (fun i j => hg i j y hy) (hdet y hy)
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) (fun z hz => hsym z hz))
    have hIMC : ∀ t b c, coordPartial t (fun y => I y b c) x =
        -(∑ m : Index, Γ x t m b * I x m c) - ∑ m : Index, Γ x t m c * I x b m :=
      ActualMetricCompatibility.actual_inverse_metric_compatible g x hgx hdetx hsymx
    have hMC : ∀ t b c, coordPartial t (fun y => g y b c) x =
        (∑ m : Index, Γ x t b m * g x m c) + ∑ m : Index, g x b m * Γ x t c m :=
      ActualMetricCompatibility.actual_metric_compatible g x hdetx hsymx
    have hBian := ActualMetricSecondBianchi.actual_differential_bianchi g x hgx hdetx hsymx
    let covRic : Index → Index → Index → ℂ := fun t b c =>
      coordPartial t (fun y => Ric y b c) x -
        (∑ m : Index, Γ x t b m * Ric x m c) -
        (∑ m : Index, Γ x t c m * Ric x b m)
    have htrace_cov : ∀ t c d : Index,
        (∑ b : Index, ∑ e : Index, I x b e *
          ActualMetricSecondBianchi.covariantCurvatureDerivative g x t b c d e) =
          covRic t c d := by
      intro t c d
      have hderiv : coordPartial t (fun y => Ric y c d) x =
          ∑ b : Index, ∑ e : Index,
            (coordPartial t (fun y => I y b e) x * R x b c d e +
              I x b e * coordPartial t (fun y => R y b c d e) x) := by
        change coordPartial t (fun y => ∑ b : Index, ∑ e : Index, I y b e * R y b c d e) x = _
        rw [coordPartial_sum_analytic (fun b => Finset.analyticAt_fun_sum Finset.univ
          (fun e _ => (hI_an x hx b e).fun_mul (hR_an x hx b c d e))) t]
        apply Finset.sum_congr rfl; intro b _
        rw [coordPartial_sum_analytic (fun e => (hI_an x hx b e).fun_mul (hR_an x hx b c d e)) t]
        apply Finset.sum_congr rfl; intro e _
        exact coordPartial_mul_analytic (hI_an x hx b e) (hR_an x hx b c d e) t
      have hB_cancel :
          (∑ b : Index, ∑ e : Index,
            (∑ m : Index, Γ x t m b * I x m e) * R x b c d e) =
          ∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x t b m * R x m c d e) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        have h1 : ∀ b e, (∑ m, Γ x t m b * I x m e * R x b c d e) =
            ∑ m, I x m e * (Γ x t m b * R x b c d e) := by
          intro b e; apply Finset.sum_congr rfl; intro m _; ring
        simp_rw [h1]
        calc
          (∑ b, ∑ e, ∑ m, I x m e * (Γ x t m b * R x b c d e))
            = ∑ b, ∑ m, ∑ e, I x m e * (Γ x t m b * R x b c d e) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
          _ = ∑ m, ∑ b, ∑ e, I x m e * (Γ x t m b * R x b c d e) := Finset.sum_comm
          _ = ∑ m, ∑ e, ∑ b, I x m e * (Γ x t m b * R x b c d e) :=
              Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
      have hE_cancel :
          (∑ b : Index, ∑ e : Index,
            (∑ m : Index, Γ x t m e * I x b m) * R x b c d e) =
          ∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x t e m * R x b c d m) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro e _
        ring
      have hC_term :
          (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x t c m * R x b m d e)) =
          ∑ m : Index, Γ x t c m * Ric x m d := by
        simp only [Ric, WaveMetricGeometry.ricci, Finset.mul_sum]
        calc
          (∑ b, ∑ e, ∑ m, I x b e * (Γ x t c m * R x b m d e))
            = ∑ b, ∑ m, ∑ e, I x b e * (Γ x t c m * R x b m d e) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
          _ = ∑ m, ∑ b, ∑ e, I x b e * (Γ x t c m * R x b m d e) := Finset.sum_comm
          _ = ∑ m, ∑ b, ∑ e, Γ x t c m * (I x b e * R x b m d e) := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro e _; ring
      have hD_term :
          (∑ b : Index, ∑ e : Index, I x b e * (∑ m : Index, Γ x t d m * R x b c m e)) =
          ∑ m : Index, Γ x t d m * Ric x c m := by
        simp only [Ric, WaveMetricGeometry.ricci, Finset.mul_sum]
        calc
          (∑ b, ∑ e, ∑ m, I x b e * (Γ x t d m * R x b c m e))
            = ∑ b, ∑ m, ∑ e, I x b e * (Γ x t d m * R x b c m e) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
          _ = ∑ m, ∑ b, ∑ e, I x b e * (Γ x t d m * R x b c m e) := Finset.sum_comm
          _ = ∑ m, ∑ b, ∑ e, Γ x t d m * (I x b e * R x b c m e) := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro e _; ring
      simp_rw [hIMC, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib] at hderiv
      dsimp only [covRic]
      rw [hderiv, hB_cancel, hE_cancel, ← hC_term, ← hD_term]
      simp only [ActualMetricSecondBianchi.covariantCurvatureDerivative, mul_sub,
        Finset.sum_sub_distrib]
      ring
    have htrace_S : ∀ t : Index,
        (∑ c : Index, ∑ d : Index, I x c d * covRic t c d) = coordPartial t S x := by
      intro t
      have hderiv : coordPartial t S x =
          ∑ c : Index, ∑ d : Index,
            (coordPartial t (fun y => I y c d) x * Ric x c d +
              I x c d * coordPartial t (fun y => Ric y c d) x) := by
        change coordPartial t (fun y => ∑ c : Index, ∑ d : Index, I y c d * Ric y c d) x = _
        rw [coordPartial_sum_analytic (fun c => Finset.analyticAt_fun_sum Finset.univ
          (fun d _ => (hI_an x hx c d).fun_mul (hRic_an x hx c d))) t]
        apply Finset.sum_congr rfl; intro c _
        rw [coordPartial_sum_analytic (fun d => (hI_an x hx c d).fun_mul (hRic_an x hx c d)) t]
        apply Finset.sum_congr rfl; intro d _
        exact coordPartial_mul_analytic (hI_an x hx c d) (hRic_an x hx c d) t
      have hC_cancel :
          (∑ c : Index, ∑ d : Index, (∑ m : Index, Γ x t m c * I x m d) * Ric x c d) =
          ∑ c : Index, ∑ d : Index, I x c d * (∑ m : Index, Γ x t c m * Ric x m d) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        calc
          (∑ c, ∑ d, ∑ m, Γ x t m c * I x m d * Ric x c d)
            = ∑ c, ∑ m, ∑ d, I x m d * (Γ x t m c * Ric x c d) := by
              apply Finset.sum_congr rfl; intro c _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro d _; ring
          _ = ∑ m, ∑ c, ∑ d, I x m d * (Γ x t m c * Ric x c d) := Finset.sum_comm
          _ = ∑ m, ∑ d, ∑ c, I x m d * (Γ x t m c * Ric x c d) :=
              Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
      have hD_cancel :
          (∑ c : Index, ∑ d : Index, (∑ m : Index, Γ x t m d * I x c m) * Ric x c d) =
          ∑ c : Index, ∑ d : Index, I x c d * (∑ m : Index, Γ x t d m * Ric x c m) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro d _; ring
      simp_rw [hIMC, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib] at hderiv
      rw [hderiv, hC_cancel, hD_cancel]
      simp only [covRic, mul_sub, Finset.sum_sub_distrib]
      ring
    have hcovRic_ein : ∀ t b c : Index, covRic t b c = (coordPartial t S x / 4) * g x b c := by
      intro t b c
      have hEq : (fun y => Ric y b c) =ᶠ[𝓝 x] (fun y => (S y / 4) * g y b c) :=
        Filter.eventually_of_mem hBnhds (fun y hy => hEin y hy b c)
      have hder : coordPartial t (fun y => Ric y b c) x =
          (coordPartial t S x / 4) * g x b c + (S x / 4) * coordPartial t (fun y => g y b c) x := by
        rw [coordPartial_congr_nhds hEq t]
        have hS4 : AnalyticAt ℂ (fun y => S y / 4) x := (hS_an x hx).div analyticAt_const (by norm_num)
        rw [coordPartial_mul_analytic hS4 (hgx b c) t]
        have hd4 : coordPartial t (fun y => S y / 4) x = coordPartial t S x / 4 := by
          have hd := (line_hasDerivAt_of_analytic (hS_an x hx) t).div_const (4 : ℂ)
          simpa only [coordPartial] using hd.deriv
        rw [hd4]
      have hRicx : ∀ b' c', Ric x b' c' = (S x / 4) * g x b' c' := hEin x hx
      have hsum1 : (∑ m : Index, Γ x t b m * Ric x m c) =
          ∑ m : Index, Γ x t b m * ((S x / 4) * g x m c) :=
        Finset.sum_congr rfl fun m _ => by rw [hRicx m c]
      have hsum2 : (∑ m : Index, Γ x t c m * Ric x b m) =
          ∑ m : Index, Γ x t c m * ((S x / 4) * g x b m) :=
        Finset.sum_congr rfl fun m _ => by rw [hRicx b m]
      dsimp only [covRic]
      rw [hder, hMC t b c, hsum1, hsum2, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hz :
          (∑ m : Index, ((S x / 4) * (Γ x t b m * g x m c) + (S x / 4) * (g x b m * Γ x t c m) -
            Γ x t b m * ((S x / 4) * g x m c) - Γ x t c m * ((S x / 4) * g x b m))) = 0 :=
        Finset.sum_eq_zero fun m _ => by ring
      have hre :
          (coordPartial t S x / 4) * g x b c +
            ((∑ m : Index, (S x / 4) * (Γ x t b m * g x m c)) +
              ∑ m : Index, (S x / 4) * (g x b m * Γ x t c m)) -
            (∑ m : Index, Γ x t b m * ((S x / 4) * g x m c)) -
            (∑ m : Index, Γ x t c m * ((S x / 4) * g x b m)) =
          (coordPartial t S x / 4) * g x b c +
            ∑ m : Index, ((S x / 4) * (Γ x t b m * g x m c) + (S x / 4) * (g x b m * Γ x t c m) -
              Γ x t b m * ((S x / 4) * g x m c) - Γ x t c m * ((S x / 4) * g x b m)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      rw [hre, hz, add_zero]
    have hdiv_Ric : (∑ b : Index, ∑ e : Index, I x b e * covRic b a e) =
        (1 / 4 : ℂ) * coordPartial a S x := by
      simp_rw [hcovRic_ein]
      have hIg : I x * g x = 1 :=
        Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdetx)
      have hrow : ∀ b : Index, (∑ e : Index, I x b e * g x a e) = if b = a then 1 else 0 := by
        intro b
        have h := congrFun (congrFun hIg b) a
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        rw [← h]
        apply Finset.sum_congr rfl; intro e _
        rw [hsym x hx a e]
      calc
        (∑ b : Index, ∑ e : Index, I x b e * ((coordPartial b S x / 4) * g x a e))
          = ∑ b : Index, (coordPartial b S x / 4) * (∑ e : Index, I x b e * g x a e) := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _; ring
        _ = ∑ b : Index, (coordPartial b S x / 4) * (if b = a then 1 else 0) := by
            simp_rw [hrow]
        _ = coordPartial a S x / 4 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (1 / 4 : ℂ) * coordPartial a S x := by ring
    have hcov_first : ∀ t b c d e : Index,
        ActualMetricSecondBianchi.covariantCurvatureDerivative g x t b c d e =
          -ActualMetricSecondBianchi.covariantCurvatureDerivative g x t c b d e := by
      intro t b c d e
      have hEq : (fun y => R y b c d e) =ᶠ[𝓝 x] (fun y => -R y c b d e) :=
        hAlg_near.mono fun y hy => hy.first_swap c b d e
      have hd : coordPartial t (fun y => R y b c d e) x =
          -coordPartial t (fun y => R y c b d e) x := by
        rw [coordPartial_congr_nhds hEq t]
        have h := (line_hasDerivAt_of_analytic (hR_an x hx c b d e) t).fun_neg
        simpa only [coordPartial] using h.deriv
      have hAx := hAlg_near.self_of_nhds
      unfold ActualMetricSecondBianchi.covariantCurvatureDerivative
      change coordPartial t (fun y => R y b c d e) x -
        (∑ n, Γ x t b n * R x n c d e) - (∑ n, Γ x t c n * R x b n d e) -
        (∑ n, Γ x t d n * R x b c n e) - (∑ n, Γ x t e n * R x b c d n) = _
      rw [hd]
      have h1 : ∀ n, R x n c d e = -R x c n d e := fun n => hAx.first_swap c n d e
      have h2 : ∀ n, R x b n d e = -R x n b d e := fun n => hAx.first_swap n b d e
      have h3 : ∀ n, R x b c n e = -R x c b n e := fun n => hAx.first_swap c b n e
      have h4 : ∀ n, R x b c d n = -R x c b d n := fun n => hAx.first_swap c b d n
      simp_rw [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
      ring
    have hcov_last : ∀ t b c d e : Index,
        ActualMetricSecondBianchi.covariantCurvatureDerivative g x t b c d e =
          -ActualMetricSecondBianchi.covariantCurvatureDerivative g x t b c e d := by
      intro t b c d e
      have hEq : (fun y => R y b c d e) =ᶠ[𝓝 x] (fun y => -R y b c e d) :=
        hAlg_near.mono fun y hy => hy.last_swap b c e d
      have hd : coordPartial t (fun y => R y b c d e) x =
          -coordPartial t (fun y => R y b c e d) x := by
        rw [coordPartial_congr_nhds hEq t]
        have h := (line_hasDerivAt_of_analytic (hR_an x hx b c e d) t).fun_neg
        simpa only [coordPartial] using h.deriv
      have hAx := hAlg_near.self_of_nhds
      unfold ActualMetricSecondBianchi.covariantCurvatureDerivative
      change coordPartial t (fun y => R y b c d e) x -
        (∑ n, Γ x t b n * R x n c d e) - (∑ n, Γ x t c n * R x b n d e) -
        (∑ n, Γ x t d n * R x b c n e) - (∑ n, Γ x t e n * R x b c d n) = _
      rw [hd]
      have h1 : ∀ n, R x n c d e = -R x n c e d := fun n => hAx.last_swap n c e d
      have h2 : ∀ n, R x b n d e = -R x b n e d := fun n => hAx.last_swap b n e d
      have h3 : ∀ n, R x b c n e = -R x b c e n := fun n => hAx.last_swap b c e n
      have h4 : ∀ n, R x b c d n = -R x b c n d := fun n => hAx.last_swap b c n d
      simp_rw [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
      ring
    have hsum0 :
        (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
          I x b e * I x c d *
            (ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e +
             ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a d e +
             ActualMetricSecondBianchi.covariantCurvatureDerivative g x c a b d e)) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro d _
      apply Finset.sum_eq_zero; intro e _
      rw [hBian a b c d e, mul_zero]
    have hT1 :
        (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
          I x b e * I x c d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e) =
          coordPartial a S x := by
      rw [← htrace_S a]
      simp_rw [← htrace_cov a, Finset.mul_sum]
      calc
        (∑ b, ∑ c, ∑ d, ∑ e, I x b e * I x c d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e)
          = ∑ c, ∑ b, ∑ d, ∑ e, I x b e * I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e := Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ b, ∑ e, I x b e * I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e :=
              Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
        _ = ∑ c, ∑ d, ∑ b, ∑ e, I x c d * (I x b e *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x a b c d e) := by
              apply Finset.sum_congr rfl; intro c _
              apply Finset.sum_congr rfl; intro d _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro e _; ring
    have hT2 :
        (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
          I x b e * I x c d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a d e) =
          -(1 / 4 : ℂ) * coordPartial a S x := by
      rw [neg_mul, ← hdiv_Ric]
      have hstep :
          (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
            I x b e * I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a d e) =
          -(∑ b : Index, ∑ e : Index, I x b e *
            (∑ c : Index, ∑ d : Index, I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a e d)) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro b _
        trans (∑ e, ∑ c, ∑ d, -(I x b e * (I x c d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a e d)))
        · trans (∑ c, ∑ e, ∑ d, I x b e * I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x b c a d e)
          · apply Finset.sum_congr rfl; intro c _
            exact Finset.sum_comm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _
          rw [hcov_last b c a d e]; ring
        · rfl
      rw [hstep]
      simp_rw [htrace_cov]
    have hT3 :
        (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
          I x b e * I x c d *
            ActualMetricSecondBianchi.covariantCurvatureDerivative g x c a b d e) =
          -(1 / 4 : ℂ) * coordPartial a S x := by
      rw [neg_mul, ← hdiv_Ric]
      have hstep :
          (∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ e : Index,
            I x b e * I x c d *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x c a b d e) =
          -(∑ c : Index, ∑ d : Index, I x c d *
            (∑ b : Index, ∑ e : Index, I x b e *
              ActualMetricSecondBianchi.covariantCurvatureDerivative g x c b a d e)) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro e _
        rw [hcov_first c a b d e]; ring
      rw [hstep]
      simp_rw [htrace_cov]
    simp only [mul_add, Finset.sum_add_distrib] at hsum0
    rw [hT1, hT2, hT3] at hsum0
    linear_combination 2 * hsum0
  have hfderiv_zero : ∀ x ∈ B, fderivWithin ℂ S B x = 0 := by
    intro x hx
    have hdiff : DifferentiableAt ℂ S x := (hS_an x hx).differentiableAt
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    ext v
    have hv : v = ∑ a : Index, v a • (Pi.single a (1 : ℂ) : Point) := by
      funext j; simp [Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, zero_apply]
    apply Finset.sum_eq_zero; intro a _
    rw [← ActualSpinTaylor.coordPartial_eq_fderiv S x hdiff a, hpartial_zero x hx a, mul_zero]
  intro x hx
  have h0 : (0 : Point) ∈ B := Metric.mem_ball_self hr
  have hdiffOn : DifferentiableOn ℂ S B := fun y hy => (hS_an y hy).differentiableAt.differentiableWithinAt
  exact (convex_ball (0 : Point) r).is_const_of_fderivWithin_eq_zero hdiffOn hfderiv_zero hx h0

/-! ### Part 3: Vanishing negative Weyl spinor implies `germMinusRecord = 0` -/

private lemma power_series_const_coeff_zero (c : ℕ → ℂ) (C : ℂ) (R : ℝ) (hR : 0 < R)
    (hsum : ∀ t : ℂ, ‖t‖ < R → HasSum (fun n : ℕ => t ^ n * c n) C) :
    c 0 = C ∧ ∀ n : ℕ, 1 ≤ n → c n = 0 := by
  have hc0 : c 0 = C := by
    have h0 := hsum 0 (by simpa using hR)
    have hsingle : HasSum (fun n : ℕ => (0 : ℂ) ^ n * c n) (c 0) := by
      convert hasSum_ite_eq (0 : ℕ) (c 0) using 1
      funext n
      cases n with
      | zero => simp
      | succ k => simp
    exact hsingle.unique h0
  refine ⟨hc0, ?_⟩
  obtain ⟨r₀, hr₀_eq⟩ : ∃ r₀ : ℝ, r₀ = R / 2 := ⟨R / 2, rfl⟩
  have hr₀ : 0 < r₀ := by linarith
  have hr₀R : ‖(r₀ : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀.le]; linarith
  have hsumm : Summable (fun n : ℕ => (r₀ : ℂ) ^ n * c n) := (hsum r₀ hr₀R).summable
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖(r₀ : ℂ) ^ n * c n‖ ≤ M := by
    have hb : Filter.Tendsto (fun n : ℕ => ‖(r₀ : ℂ) ^ n * c n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hsumm.tendsto_atTop_zero).norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) 1 one_pos
    let fN : ℕ → ℝ := fun n => ‖(r₀ : ℂ) ^ n * c n‖
    let S := (Finset.range (N + 1)).image fN
    have hSne : S.Nonempty := (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)).image _
    refine ⟨max 1 (S.sup' hSne id), le_max_of_le_left zero_le_one, fun n => ?_⟩
    by_cases hn : n < N + 1
    · exact le_max_of_le_right
        (Finset.le_sup' (f := id) (Finset.mem_image_of_mem fN (Finset.mem_range.mpr hn)))
    · have hge : N ≤ n := by omega
      have hlt := hN n hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      exact le_max_of_le_left hlt.le
  have hstrong : ∀ m : ℕ, 1 ≤ m → c m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1
      by_contra hcm
      have hpos : 0 < ‖c m‖ := norm_pos_iff.mpr hcm
      let K : ℝ := (M + 1) / r₀ ^ m * (2 / r₀)
      have hKpos : 0 < K := by positivity
      let t : ℝ := min (r₀ / 2) (‖c m‖ / (2 * K))
      have htpos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_half : t ≤ r₀ / 2 := min_le_left _ _
      have ht_K : t ≤ ‖c m‖ / (2 * K) := min_le_right _ _
      have htR : ‖(t : ℂ)‖ < R := by
        rw [Complex.norm_real, Real.norm_of_nonneg htpos.le]
        linarith
      have hst := hsum (t : ℂ) htR
      have hprefix : (∑ k ∈ Finset.range m, (t : ℂ) ^ k * c k) = C := by
        rw [Finset.sum_eq_single 0]
        · simp [hc0]
        · intro k hk hk0
          have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          rw [ih k (Finset.mem_range.mp hk) hk1, mul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (by omega)) h0
      have htail : HasSum (fun j : ℕ => (t : ℂ) ^ (j + m) * c (j + m)) 0 := by
        have h := (hasSum_nat_add_iff' m).mpr hst
        rw [hprefix, sub_self] at h
        exact h
      have htail1 : HasSum (fun j : ℕ => (t : ℂ) ^ (j + (m + 1)) * c (j + (m + 1)))
          (-((t : ℂ) ^ m * c m)) := by
        have h := (hasSum_nat_add_iff' 1).mpr htail
        simp only [Finset.sum_range_one, zero_add, zero_sub] at h
        convert h using 1
        funext j
        have heq : j + 1 + m = j + (m + 1) := by omega
        rw [heq]
      let q : ℝ := t / r₀
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 / 2 := by
        change t / r₀ ≤ 1 / 2
        rw [div_le_iff₀ hr₀]
        linarith
      have hqlt : q < 1 := by linarith
      have hbound_term : ∀ j : ℕ,
          ‖(t : ℂ) ^ (j + (m + 1)) * c (j + (m + 1))‖ ≤
            (M + 1) * (t / r₀) ^ (m + 1) * q ^ j := by
        intro j
        have hterm := hM (j + (m + 1))
        have hnorm_r0 : ‖(r₀ : ℂ) ^ (j + (m + 1))‖ = r₀ ^ (j + (m + 1)) := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
        have hnorm_t : ‖(t : ℂ) ^ (j + (m + 1))‖ = t ^ (j + (m + 1)) := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg htpos.le]
        rw [norm_mul, hnorm_t]
        rw [norm_mul, hnorm_r0] at hterm
        have hrpow : 0 < r₀ ^ (j + (m + 1)) := pow_pos hr₀ _
        have hcn : ‖c (j + (m + 1))‖ ≤ (M + 1) / r₀ ^ (j + (m + 1)) := by
          rw [le_div_iff₀ hrpow]
          linarith
        calc
          t ^ (j + (m + 1)) * ‖c (j + (m + 1))‖
            ≤ t ^ (j + (m + 1)) * ((M + 1) / r₀ ^ (j + (m + 1))) :=
              mul_le_mul_of_nonneg_left hcn (pow_nonneg htpos.le _)
          _ = (M + 1) * (t / r₀) ^ (j + (m + 1)) := by rw [div_pow]; ring
          _ = (M + 1) * (t / r₀) ^ (m + 1) * q ^ j := by
              rw [pow_add]; dsimp only [q]; ring
      have hgeom : HasSum (fun j : ℕ => (M + 1) * (t / r₀) ^ (m + 1) * q ^ j)
          ((M + 1) * (t / r₀) ^ (m + 1) * (1 - q)⁻¹) :=
        (hasSum_geometric_of_lt_one hq0 hqlt).mul_left _
      have hle : ‖-((t : ℂ) ^ m * c m)‖ ≤ (M + 1) * (t / r₀) ^ (m + 1) * (1 - q)⁻¹ := by
        have h1 : ‖-((t : ℂ) ^ m * c m)‖ ≤ ∑' j : ℕ, ‖(t : ℂ) ^ (j + (m + 1)) * c (j + (m + 1))‖ := by
          rw [← htail1.tsum_eq]
          exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            hbound_term hgeom.summable)
        have h2 : (∑' j : ℕ, ‖(t : ℂ) ^ (j + (m + 1)) * c (j + (m + 1))‖) ≤
            (M + 1) * (t / r₀) ^ (m + 1) * (1 - q)⁻¹ := by
          rw [← hgeom.tsum_eq]
          exact Summable.tsum_le_tsum hbound_term
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_term hgeom.summable)
            hgeom.summable
        exact h1.trans h2
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg htpos.le] at hle
      have hinv : (1 - q)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have htm : 0 < t ^ m := pow_pos htpos m
      have hcm_le : t ^ m * ‖c m‖ ≤ t ^ m * (K * t) := by
        calc
          t ^ m * ‖c m‖ ≤ (M + 1) * (t / r₀) ^ (m + 1) * (1 - q)⁻¹ := hle
          _ ≤ (M + 1) * (t / r₀) ^ (m + 1) * 2 :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = t ^ m * (K * t) := by
              dsimp only [K]; rw [pow_succ, div_pow]; field_simp [hr₀.ne']
      have hcm_le2 : ‖c m‖ ≤ K * t := le_of_mul_le_mul_left hcm_le htm
      have hKt : K * t ≤ ‖c m‖ / 2 := by
        calc
          K * t ≤ K * (‖c m‖ / (2 * K)) := mul_le_mul_of_nonneg_left ht_K hKpos.le
          _ = ‖c m‖ / 2 := by field_simp [hKpos.ne']
      linarith
  exact hstrong

private lemma polarize_perm_sum {r : ℕ} (T : (Fin r → Index) → ℂ)
    (hvan : ∀ v : Point, (∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) * T w) = 0)
    (w₀ : Fin r → Index) :
    (∑ τ : Equiv.Perm (Fin r), T (w₀ ∘ τ)) = 0 := by
  let vS : Finset (Fin r) → Point := fun S a =>
    ∑ j : Fin r, if w₀ j = a ∧ j ∈ S then (1 : ℂ) else 0
  have hzero :
      (∑ S : Finset (Fin r), (-1 : ℂ) ^ (r - S.card) *
        ∑ w : Fin r → Index, (∏ i : Fin r, vS S (w i)) * T w) = 0 := by
    apply Finset.sum_eq_zero; intro S _
    rw [hvan (vS S), mul_zero]
  have hexpand : ∀ (S : Finset (Fin r)) (w : Fin r → Index),
      (∏ i : Fin r, vS S (w i)) =
        ∑ g : Fin r → Fin r,
          (if w = w₀ ∘ g then (1 : ℂ) else 0) * (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0) := by
    intro S w
    change (∏ i : Fin r, ∑ j : Fin r, if w₀ j = w i ∧ j ∈ S then (1 : ℂ) else 0) = _
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro g _
    by_cases hwg : w = w₀ ∘ g
    · by_cases hgS : ∀ i : Fin r, g i ∈ S
      · rw [show (if w = w₀ ∘ g then (1 : ℂ) else 0) = 1 from by simp [hwg],
          show (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0) = 1 from by simp [hgS], mul_one]
        exact Finset.prod_eq_one fun i _ => by simp [hwg, hgS i]
      · simp only [hwg, hgS, ite_true, ite_false, mul_zero]
        push Not at hgS
        rcases hgS with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · simp only [hwg, ite_false, zero_mul]
      have hex : ∃ i₀ : Fin r, w₀ (g i₀) ≠ w i₀ := by
        by_contra hall
        push Not at hall
        exact hwg (funext fun i => (hall i).symm)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hinner : ∀ g : Fin r → Fin r,
      (∑ S : Finset (Fin r), (-1 : ℂ) ^ (r - S.card) *
        (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) =
        if Function.Bijective g then (1 : ℂ) else 0 := by
    intro g
    by_cases hbij : Function.Bijective g
    · simp only [hbij, ite_true]
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin r))]
      · simp [Finset.card_univ]
      · intro S _ hSu
        have hnot : ¬ ∀ i : Fin r, g i ∈ S := by
          intro hall
          apply hSu
          ext j
          simp only [Finset.mem_univ, iff_true]
          rcases hbij.2 j with ⟨i, rfl⟩
          exact hall i
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hbij, ite_false]
      have hnsurj : ¬ Function.Surjective g :=
        fun hs => hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      unfold Function.Surjective at hnsurj
      push Not at hnsurj
      rcases hnsurj with ⟨j₀, hj₀⟩
      let A : Finset (Finset (Fin r)) := Finset.univ.filter (fun S => j₀ ∉ S)
      let B : Finset (Finset (Fin r)) := Finset.univ.filter (fun S => j₀ ∈ S)
      have hsplit :
          (∑ S : Finset (Fin r), (-1 : ℂ) ^ (r - S.card) *
            (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) =
          (∑ S ∈ A, (-1 : ℂ) ^ (r - S.card) *
            (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) +
          (∑ S ∈ B, (-1 : ℂ) ^ (r - S.card) *
            (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => j₀ ∈ S) _).symm
      rw [hsplit]
      have hB_eq :
          (∑ S ∈ B, (-1 : ℂ) ^ (r - S.card) *
            (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) =
          ∑ S ∈ A, (-1 : ℂ) ^ (r - (insert j₀ S).card) *
            (if ∀ i : Fin r, g i ∈ insert j₀ S then (1 : ℂ) else 0) := by
        symm
        refine Finset.sum_bij (fun S _ => insert j₀ S) ?_ ?_ ?_ ?_
        · intro S _
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or]
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 : j₀ ∉ S₁ := (Finset.mem_filter.mp hS₁).2
          have h2 : j₀ ∉ S₂ := (Finset.mem_filter.mp hS₂).2
          have := congrArg (fun X => X.erase j₀) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro T hT
          have hjT : j₀ ∈ T := (Finset.mem_filter.mp hT).2
          refine ⟨T.erase j₀, ?_, Finset.insert_erase hjT⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, not_true_eq_false, false_and, not_false_eq_true]
        · intro S _; rfl
      rw [hB_eq, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro S hS
      have hjS : j₀ ∉ S := (Finset.mem_filter.mp hS).2
      have hcard : (insert j₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hjS
      have hlt : S.card < r := by
        have hle : (insert j₀ S).card ≤ r := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert j₀ S)
        omega
      have hmem : (∀ i : Fin r, g i ∈ insert j₀ S) ↔ (∀ i : Fin r, g i ∈ S) := by
        constructor
        · intro h i
          rcases Finset.mem_insert.mp (h i) with heq | hin
          · exact absurd heq (hj₀ i)
          · exact hin
        · intro h i
          exact Finset.mem_insert_of_mem (h i)
      rw [hcard, if_congr hmem rfl rfl]
      have hexp : r - S.card = (r - (S.card + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  have hcomb :
      (∑ S : Finset (Fin r), (-1 : ℂ) ^ (r - S.card) *
        ∑ w : Fin r → Index, (∏ i : Fin r, vS S (w i)) * T w) =
      ∑ g : Fin r → Fin r, if Function.Bijective g then T (w₀ ∘ g) else 0 := by
    simp_rw [hexpand, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ S : Finset (Fin r), ∑ w : Fin r → Index, ∑ g : Fin r → Fin r,
          (-1 : ℂ) ^ (r - S.card) *
            ((if w = w₀ ∘ g then (1 : ℂ) else 0) * (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0) *
              T w))
        = ∑ w : Fin r → Index, ∑ S : Finset (Fin r), ∑ g : Fin r → Fin r,
            (-1 : ℂ) ^ (r - S.card) *
              ((if w = w₀ ∘ g then (1 : ℂ) else 0) * (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0) *
                T w) := Finset.sum_comm
      _ = ∑ w : Fin r → Index, ∑ g : Fin r → Fin r, ∑ S : Finset (Fin r),
            (-1 : ℂ) ^ (r - S.card) *
              ((if w = w₀ ∘ g then (1 : ℂ) else 0) * (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0) *
                T w) := Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
      _ = ∑ g : Fin r → Fin r, ∑ w : Fin r → Index,
            (if w = w₀ ∘ g then (1 : ℂ) else 0) * T w *
              (∑ S : Finset (Fin r), (-1 : ℂ) ^ (r - S.card) *
                (if ∀ i : Fin r, g i ∈ S then (1 : ℂ) else 0)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro S _; ring
      _ = ∑ g : Fin r → Fin r, ∑ w : Fin r → Index,
            (if w = w₀ ∘ g then (1 : ℂ) else 0) * T w *
              (if Function.Bijective g then (1 : ℂ) else 0) := by
            simp_rw [hinner]
      _ = ∑ g : Fin r → Fin r, if Function.Bijective g then T (w₀ ∘ g) else 0 := by
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (w₀ ∘ g)]
            · simp only [ite_true, one_mul]; split_ifs <;> ring
            · intro w _ hw; simp [hw]
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomb] at hzero
  have hperm :
      (∑ τ : Equiv.Perm (Fin r), T (w₀ ∘ τ)) =
      ∑ g : Fin r → Fin r, if Function.Bijective g then T (w₀ ∘ g) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun τ _ => (τ : Fin r → Fin r)) ?_ ?_ ?_ ?_
    · intro τ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩
    · intro τ₁ _ τ₂ _ h
      exact Equiv.ext (congrFun h)
    · intro g hg
      have hbij : Function.Bijective g := (Finset.mem_filter.mp hg).2
      refine ⟨Equiv.ofBijective g hbij, Finset.mem_univ _, rfl⟩
    · intro τ _; rfl
  rw [hperm]
  exact hzero

private lemma atOrderJet_framedFamily_refl (h : MetricField) (r : ℕ)
    (w : Fin r → Index) (a b c d : Index) :
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet h) 0) w a b c d =
      ActualFullRiemannJets.riemannJet h r 0 (Sum.elim w ![a, b, c, d]) := by
  simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
    TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
    LinearEquiv.refl_apply, FrameContraction.transform_identity]

private lemma part3_negative_record_zero (hTaylor : T_7_2_framed_curvature_taylor)
    (Λ : ℂ) (h : MetricField) (ρ s : ℝ) (E : Point → Matrix Index Index ℂ)
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) (hs : 0 < s) (hsρ : s ≤ ρ)
    (hRad : IsRadialFrameOn h s E)
    (hNeg : ∀ x ∈ Metric.ball (0 : Point) s, ∀ A B C' D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C' D = 0) :
    ∀ r : ℕ, germMinusRecord Λ h r = 0 := by
  have hNorm_s : IsMarkedNormalEinsteinOn Λ h s :=
    ⟨hs, hNorm.2.1, fun x hx => hNorm.2.2 x (Metric.ball_subset_ball hsρ hx)⟩
  have hcoeff : ∀ (v : Point) (A B C' D : SpinIndex),
      OrderZeroCurvature.readMinus
        (fun a b c d => ActualFullRiemannJets.riemannJet h 0 0 (Sum.elim Fin.elim0 ![a, b, c, d]))
        A B C' D = OrderZeroCurvature.readMinus (OrderZeroCurvature.scalarPart Λ) A B C' D ∧
      ∀ n : ℕ, 1 ≤ n →
        (∑ w : Fin n → Index, (∏ i : Fin n, v (w i)) *
          OrderZeroCurvature.readMinus
            (fun a b c d => ActualFullRiemannJets.riemannJet h n 0 (Sum.elim w ![a, b, c, d]))
            A B C' D) = 0 := by
    intro v A B C' D
    let R : ℝ := s / (‖v‖ + 1)
    have hR : 0 < R := by positivity
    let c : ℕ → ℂ := fun n =>
      ((n.factorial : ℂ))⁻¹ *
        ∑ w : Fin n → Index, (∏ i : Fin n, v (w i)) *
          OrderZeroCurvature.readMinus
            (fun a b c d => ActualFullRiemannJets.riemannJet h n 0 (Sum.elim w ![a, b, c, d]))
            A B C' D
    have hsum : ∀ t : ℂ, ‖t‖ < R →
        HasSum (fun n : ℕ => t ^ n * c n)
          (OrderZeroCurvature.readMinus (OrderZeroCurvature.scalarPart Λ) A B C' D) := by
      intro t ht
      have htv_clean : t • v ∈ Metric.ball (0 : Point) s := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul]
        have h1 : ‖t‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
        have h2 : R * ‖v‖ < s := by
          dsimp only [R]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [hs]
        exact lt_of_le_of_lt h1 h2
      have hT := hTaylor Λ h s E hNorm_s hRad (t • v) htv_clean
      have hRM : HasSum
          (fun n : ℕ => -(1 / 4 : ℂ) *
            ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
              epsilonUpper a' b' * epsilonUpper c' d' *
                (((n.factorial : ℂ))⁻¹ *
                  ∑ w : Fin n → Index, (∏ i : Fin n, (t • v) (w i)) *
                    ActualFullRiemannJets.riemannJet h n 0
                      (Sum.elim w ![(a', A), (b', B), (c', C'), (d', D)])))
          (OrderZeroCurvature.readMinus (framedCurvature h E (t • v)) A B C' D) := by
        unfold OrderZeroCurvature.readMinus
        apply HasSum.mul_left
        apply hasSum_sum; intro a' _
        apply hasSum_sum; intro b' _
        apply hasSum_sum; intro c' _
        apply hasSum_sum; intro d' _
        exact (hT (a', A) (b', B) (c', C') (d', D)).mul_left _
      have hval : OrderZeroCurvature.readMinus (framedCurvature h E (t • v)) A B C' D =
          OrderZeroCurvature.readMinus (OrderZeroCurvature.scalarPart Λ) A B C' D := by
        have h0 := hNeg (t • v) htv_clean A B C' D
        unfold negativeWeylSpinor OrderZeroCurvature.readMinus OrderZeroCurvature.weylPart at h0
        simp only [mul_sub, Finset.sum_sub_distrib] at h0
        change -(1 / 4 : ℂ) * _ = -(1 / 4 : ℂ) * _
        linear_combination h0
      rw [hval] at hRM
      convert hRM using 1
      funext n
      dsimp only [c]
      have hprod : ∀ w : Fin n → Index,
          (∏ i : Fin n, (t • v) (w i)) = t ^ n * ∏ i : Fin n, v (w i) := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      simp_rw [hprod]
      unfold OrderZeroCurvature.readMinus
      simp only [Finset.mul_sum]
      have hswap : ∀ (G : (Fin n → Index) → SpinIndex → SpinIndex → SpinIndex → SpinIndex → ℂ),
          (∑ w, ∑ a', ∑ b', ∑ c', ∑ d', G w a' b' c' d') =
          ∑ a', ∑ b', ∑ c', ∑ d', ∑ w, G w a' b' c' d' := by
        intro G
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b' _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c' _
        exact Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      apply Finset.sum_congr rfl; intro w _
      ring
    obtain ⟨hc0, hcn⟩ := power_series_const_coeff_zero c _ R hR hsum
    refine ⟨?_, ?_⟩
    · dsimp only [c] at hc0
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Index)] at hc0
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fin.prod_univ_zero] at hc0
        exact hc0
      · intro w _ hw
        exact absurd (funext fun i => Fin.elim0 i) hw
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    · intro n hn
      have h0 := hcn n hn
      dsimp only [c] at h0
      have hfac : ((n.factorial : ℂ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      exact (mul_eq_zero.mp h0).resolve_left hfac
  intro r
  apply Spinor.mixedComponent_ext ℂ
  intro a_idx j_idx
  rw [map_zero]
  let F := ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
    (ActualFullRiemannJets.riemannJet h) 0
  let J : HighestCurvature.Jet r := FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ
  change Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (HighestCurvature.minusInput J) = 0
  rw [← FiniteCurvature.coefficientMap_projection_minus J (j_idx, a_idx)]
  change FiniteCurvature.projectionCoordinate true (j_idx, a_idx) J = 0
  unfold FiniteCurvature.projectionCoordinate
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  suffices hdouble :
      (∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        FiniteCurvature.chiralCoordinate true
          (HighestSpinor.canonical j_idx ∘ σ) (canonicalSlots a_idx ∘ τ) J) = 0 by
    rw [hdouble, mul_zero]
  have hchiral : ∀ (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex),
      FiniteCurvature.chiralCoordinate true u p J =
        OrderZeroCurvature.readMinus (J (fun i => (p i, u (Sum.inl i))))
          (u (Sum.inr 0)) (u (Sum.inr 1)) (u (Sum.inr 2)) (u (Sum.inr 3)) := by
    intro u p
    simp only [FiniteCurvature.chiralCoordinate, ite_true, LinearMap.smul_apply,
      LinearMap.sum_apply, FiniteCurvature.coordinate, LinearMap.coe_mk, AddHom.coe_mk,
      OrderZeroCurvature.readMinus, smul_eq_mul, mul_assoc]
  simp_rw [hchiral]
  cases r with
  | zero =>
    apply Finset.sum_eq_zero; intro σ _
    apply Finset.sum_eq_zero; intro τ _
    have h0 := (hcoeff 0 (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
      (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
      (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
      (HighestSpinor.canonical j_idx (σ (Sum.inr 3)))).1
    have hJ0 : ∀ w : Fin 0 → Index, J w =
        OrderZeroCurvature.weylPart Λ
          (fun a b c d => ActualFullRiemannJets.riemannJet h 0 0
            (Sum.elim Fin.elim0 ![a, b, c, d])) := by
      intro w
      funext a b c d
      change FiniteCurvature.atOrderJet 0 F w a b c d - FiniteCurvature.scalarJet 0 Λ w a b c d = _
      rw [atOrderJet_framedFamily_refl]
      have hw0 : w = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hw0]; rfl
    rw [hJ0]
    unfold OrderZeroCurvature.readMinus at h0 ⊢
    unfold OrderZeroCurvature.weylPart
    dsimp only at h0 ⊢
    simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h0
  | succ m =>
    have hJsucc : ∀ w : Fin (m + 1) → Index,
        J w = fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0 (Sum.elim w ![a, b, c, d]) := by
      intro w; funext a b c d
      change FiniteCurvature.atOrderJet (m + 1) F w a b c d -
        FiniteCurvature.scalarJet (m + 1) Λ w a b c d = _
      rw [atOrderJet_framedFamily_refl]
      simp [FiniteCurvature.scalarJet]
    simp_rw [hJsucc]
    let Fsum : ℂ :=
      ∑ σ : Equiv.Perm (HighestSpinor.Slots (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
        OrderZeroCurvature.readMinus
          (fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0
            (Sum.elim (fun i => (canonicalSlots a_idx (τ i),
              HighestSpinor.canonical j_idx (σ (Sum.inl i)))) ![a, b, c, d]))
          (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
          (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
          (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
          (HighestSpinor.canonical j_idx (σ (Sum.inr 3)))
    have hinv : ∀ ρ : Equiv.Perm (Fin (m + 1)),
        Fsum =
        ∑ σ : Equiv.Perm (HighestSpinor.Slots (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
          OrderZeroCurvature.readMinus
            (fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0
              (Sum.elim ((fun i => (canonicalSlots a_idx (τ i),
                HighestSpinor.canonical j_idx (σ (Sum.inl i)))) ∘ ρ) ![a, b, c, d]))
            (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
            (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
            (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
            (HighestSpinor.canonical j_idx (σ (Sum.inr 3))) := by
      intro ρ
      let ρ_ext : Equiv.Perm (HighestSpinor.Slots (m + 1)) :=
        Equiv.sumCongr ρ (Equiv.refl (Fin 4))
      dsimp only [Fsum]
      rw [← Equiv.sum_comp (Equiv.mulRight ρ_ext)]
      apply Finset.sum_congr rfl; intro σ _
      rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
      apply Finset.sum_congr rfl; intro τ _
      rfl
    have havg : ((m + 1).factorial : ℂ) * Fsum = 0 := by
      calc
        ((m + 1).factorial : ℂ) * Fsum
          = ∑ _ρ : Equiv.Perm (Fin (m + 1)), Fsum := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
        _ = ∑ ρ : Equiv.Perm (Fin (m + 1)),
            ∑ σ : Equiv.Perm (HighestSpinor.Slots (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
              OrderZeroCurvature.readMinus
                (fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0
                  (Sum.elim ((fun i => (canonicalSlots a_idx (τ i),
                    HighestSpinor.canonical j_idx (σ (Sum.inl i)))) ∘ ρ) ![a, b, c, d]))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 3))) :=
            Finset.sum_congr rfl (fun ρ _ => hinv ρ)
        _ = ∑ σ : Equiv.Perm (HighestSpinor.Slots (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
            ∑ ρ : Equiv.Perm (Fin (m + 1)),
              OrderZeroCurvature.readMinus
                (fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0
                  (Sum.elim ((fun i => (canonicalSlots a_idx (τ i),
                    HighestSpinor.canonical j_idx (σ (Sum.inl i)))) ∘ ρ) ![a, b, c, d]))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 3))) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro σ _
            exact Finset.sum_comm
        _ = 0 := by
            apply Finset.sum_eq_zero; intro σ _
            apply Finset.sum_eq_zero; intro τ _
            exact polarize_perm_sum
              (fun w => OrderZeroCurvature.readMinus
                (fun a b c d => ActualFullRiemannJets.riemannJet h (m + 1) 0
                  (Sum.elim w ![a, b, c, d]))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 0)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 1)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 2)))
                (HighestSpinor.canonical j_idx (σ (Sum.inr 3))))
              (fun v => (hcoeff v _ _ _ _).2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
              (fun i => (canonicalSlots a_idx (τ i),
                HighestSpinor.canonical j_idx (σ (Sum.inl i))))
    have hfac : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    exact (mul_eq_zero.mp havg).resolve_left hfac

/-- Proof of `T_7_1_spin_curvature_algebra`. -/
theorem S_7_1_spin_curvature_algebra_v1
    (hTaylor : T_7_2_framed_curvature_taylor) :
    T_7_1_spin_curvature_algebra := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hAlg hCubic
    exact part1_cubic_and_so4 C hAlg hCubic
  · intro g r hr hg hdet hsym hEin
    exact part2_schur_ball g r hr hg hdet hsym hEin
  · intro Λ h ρ s E hNorm hs hsρ hRad hNeg
    exact part3_negative_record_zero hTaylor Λ h ρ s E hNorm hs hsρ hRad hNeg

end ProjectiveTwistorEinsteinGerms.Cards
