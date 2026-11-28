module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformCoframeInverse

open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanInverse
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

/-!
# Finite matrix transport bounds and uniform coframe inverse

This module models the literal `Fin.snoc` finite column transport recursion,
derives quantitative product norm and telescoping deviation bounds (covering the
empty prefix and up to ten steps, including the newly appended standard column),
and deduces a uniform positive invertible coframe domain for families of accepted
`Chart` objects whose columns satisfy the explicit representation bridge.

Construction of the actual native `Chart` family and full family geometry remain
separate; all previous-stage/transport hypotheses are explicit.
-/

theorem coframe_norm_sub_one_le
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hcol : ∀ i : Fin 10, ‖C.columns x i - Pi.single i (1 : ℂ)‖ ≤ ε) :
    ‖coframe C x - 1‖ ≤ 10 * ε := by
  have hid : (1 : End) =
      ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
        (Pi.single i (1 : ℂ)) := by
    ext v k
    simp [Pi.single_apply]
  have hsmul (c : Column →L[ℂ] ℂ) (a b : Column) :
      c.smulRight a - c.smulRight b = c.smulRight (a - b) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply]
    rw [smul_sub]
  have hsub : coframe C x - 1 =
      ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
        (C.columns x i - Pi.single i (1 : ℂ)) := by
    calc
      coframe C x - 1
        = (∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
            (C.columns x i)) -
          (∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
            (Pi.single i (1 : ℂ))) := by
            rw [hid]
            rfl
      _ = ∑ i : Fin 10,
            ((ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight (C.columns x i) -
              (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
                (Pi.single i (1 : ℂ))) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
            (C.columns x i - Pi.single i (1 : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact hsmul _ _ _
  have hproj (i : Fin 10) : ‖(ContinuousLinearMap.proj i : Column →L[ℂ] ℂ)‖ ≤ 1 := by
    refine (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).opNorm_le_bound zero_le_one ?_
    intro v
    simpa using norm_le_pi_norm v i
  calc
    ‖coframe C x - 1‖
      = ‖∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
          (C.columns x i - Pi.single i (1 : ℂ))‖ := by rw [hsub]
    _ ≤ ∑ i : Fin 10, ‖(ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight
          (C.columns x i - Pi.single i (1 : ℂ))‖ := norm_sum_le Finset.univ _
    _ = ∑ i : Fin 10, ‖(ContinuousLinearMap.proj i : Column →L[ℂ] ℂ)‖ *
          ‖C.columns x i - Pi.single i (1 : ℂ)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ContinuousLinearMap.norm_smulRight_apply _ _
    _ ≤ ∑ _i : Fin 10, (1 : ℝ) * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          ‖(ContinuousLinearMap.proj i : Column →L[ℂ] ℂ)‖ *
              ‖C.columns x i - Pi.single i (1 : ℂ)‖
            ≤ ‖(ContinuousLinearMap.proj i : Column →L[ℂ] ℂ)‖ * ε :=
              mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _)
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hproj i) hε
    _ = 10 * ε := by simp

theorem coframe_norm_sub_one_le_pi_norm
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) :
    ‖coframe C x - 1‖ ≤ 10 * ‖fun i : Fin 10 => C.columns x i - Pi.single i (1 : ℂ)‖ :=
  coframe_norm_sub_one_le C x _ (norm_nonneg _)
    (fun i => norm_le_pi_norm (fun j : Fin 10 => C.columns x j - Pi.single j (1 : ℂ)) i)

def uniformInverseRadiusOfLip (r L : ℝ) : ℝ :=
  min r (1 / (40 * (L + 1)))

theorem uniformInverseRadiusOfLip_pos {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    0 < uniformInverseRadiusOfLip r L := by
  have h40 : 0 < 40 * (L + 1) := by linarith
  exact lt_min hr (div_pos zero_lt_one h40)

theorem uniformInverseRadiusOfLip_le_left (r L : ℝ) :
    uniformInverseRadiusOfLip r L ≤ r :=
  min_le_left _ _

theorem uniformInverseRadiusOfLip_le_right (r L : ℝ) :
    uniformInverseRadiusOfLip r L ≤ 1 / (40 * (L + 1)) :=
  min_le_right _ _

theorem uniform_inverse_on_radius {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hrC : ∀ t, r ≤ (C t).radius)
    (hcol : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ i : Fin 10,
      ‖(C t).columns x i - Pi.single i (1 : ℂ)‖ ≤ L * ‖x‖) :
    0 < uniformInverseRadiusOfLip r L ∧ uniformInverseRadiusOfLip r L ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t))
        (Metric.ball 0 (uniformInverseRadiusOfLip r L))) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 (uniformInverseRadiusOfLip r L) →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 := by
  let s : ℝ := uniformInverseRadiusOfLip r L
  have h40 : 0 < 40 * (L + 1) := by linarith
  have hs : 0 < s := uniformInverseRadiusOfLip_pos hr hL
  have hsr : s ≤ r := uniformInverseRadiusOfLip_le_left r L
  have hsL : s ≤ 1 / (40 * (L + 1)) := uniformInverseRadiusOfLip_le_right r L
  have hclose (t : ι) (x : Column) (hx : x ∈ Metric.ball (0 : Column) s) :
      ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) := by
    have hxr : x ∈ Metric.ball (0 : Column) r := Metric.ball_subset_ball hsr hx
    have hxnorm : ‖x‖ < s := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hxs : ‖x‖ < 1 / (40 * (L + 1)) := hxnorm.trans_le hsL
    have hmul : ‖x‖ * (40 * (L + 1)) < 1 := (lt_div_iff₀ h40).mp hxs
    have hbound : 10 * (L * ‖x‖) < (1 / 2 : ℝ) := by
      have h1 : L * ‖x‖ ≤ (L + 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)
      have h2 : 40 * (L * ‖x‖) ≤ ‖x‖ * (40 * (L + 1)) := by
        calc
          40 * (L * ‖x‖) ≤ 40 * ((L + 1) * ‖x‖) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = ‖x‖ * (40 * (L + 1)) := by ring
      linarith
    have hco : ‖coframe (C t) x - 1‖ ≤ 10 * (L * ‖x‖) :=
      coframe_norm_sub_one_le (C t) x (L * ‖x‖) (mul_nonneg hL (norm_nonneg x)) (hcol t x hxr)
    calc
      ‖1 - coframe (C t) x‖ = ‖coframe (C t) x - 1‖ := norm_sub_rev _ _
      _ ≤ 10 * (L * ‖x‖) := hco
      _ < (1 / 2 : ℝ) := hbound
  refine ⟨hs, hsr, ?_, ?_⟩
  · intro t x hx
    exact analyticAt_inverseCoframe (C t) x
      (Metric.ball_subset_ball (hsr.trans (hrC t)) hx) (hclose t x hx)
  · intro t x hx
    exact ⟨hclose t x hx, coframe_inverse (C t) x (hclose t x hx),
      inverse_coframe (C t) x (hclose t x hx), norm_inverse_le_two _ (hclose t x hx)⟩

theorem exists_uniform_inverse_radius {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hrC : ∀ t, r ≤ (C t).radius)
    (hcol : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ i : Fin 10,
      ‖(C t).columns x i - Pi.single i (1 : ℂ)‖ ≤ L * ‖x‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t)) (Metric.ball 0 s)) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 s →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 :=
  ⟨uniformInverseRadiusOfLip r L, uniform_inverse_on_radius X C r L hr hL hrC hcol⟩

theorem one_eq_id : (1 : End) = ContinuousLinearMap.id ℂ Column := by
  ext v
  simp

private theorem one_le_two_pow (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    linarith

private theorem two_pow_le_two_pow {m n : ℕ} (hmn : m ≤ n) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_two_pow k
  have hm0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  nlinarith

theorem norm_pi_single_one_le (k : Fin 10) :
    ‖(Pi.single k (1 : ℂ) : Column)‖ ≤ (1 : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem norm_last_le {m : ℕ} (x : Fin (m + 1) → ℂ) : ‖x (Fin.last m)‖ ≤ ‖x‖ :=
  norm_le_pi_norm x (Fin.last m)

/-- One literal append step of the finite Cartan column transport:
apply `T` to every previous column and append the standard unit column `Pi.single n 1`. -/
def transportStep (n : Fin 10) (T : End) {m : ℕ} (prev : Fin m → Column) :
    Fin (m + 1) → Column :=
  Fin.snoc (fun i => T (prev i)) (Pi.single n (1 : ℂ))

theorem transportStep_last (n : Fin 10) (T : End) {m : ℕ} (prev : Fin m → Column) :
    transportStep n T prev (Fin.last m) = Pi.single n (1 : ℂ) := by
  simp only [transportStep, Fin.snoc_last]

theorem transportStep_castSucc (n : Fin 10) (T : End) {m : ℕ} (prev : Fin m → Column)
    (i : Fin m) :
    transportStep n T prev i.castSucc = T (prev i) := by
  simp only [transportStep, Fin.snoc_castSucc]

theorem transportStep_id (n : Fin 10) {m : ℕ} (w : Fin m → Fin 10)
    (prev : Fin m → Column) (hprev : ∀ i : Fin m, prev i = Pi.single (w i) (1 : ℂ))
    (j : Fin (m + 1)) :
    transportStep n (1 : End) prev j =
      Pi.single ((Fin.snoc w n : Fin (m + 1) → Fin 10) j) (1 : ℂ) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [transportStep_last, Fin.snoc_last]
  · simp only [transportStep_castSucc, one_apply_eq_self, Fin.snoc_castSucc]
    exact hprev i

theorem transportStep_norm_le (n : Fin 10) (T : End) {m : ℕ} (prev : Fin m → Column)
    {B : ℝ} (hT : ‖T‖ ≤ 2) (hprev : ∀ i : Fin m, ‖prev i‖ ≤ B) (hB : 1 ≤ 2 * B)
    (j : Fin (m + 1)) :
    ‖transportStep n T prev j‖ ≤ 2 * B := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [transportStep_last]
    exact (norm_pi_single_one_le n).trans hB
  · rw [transportStep_castSucc]
    calc
      ‖T (prev i)‖ ≤ ‖T‖ * ‖prev i‖ := ContinuousLinearMap.le_opNorm T (prev i)
      _ ≤ 2 * B := mul_le_mul hT (hprev i) (norm_nonneg _) (by norm_num)

theorem transportStep_sub_single_norm_le (n : Fin 10) (T : End) {m : ℕ}
    (w : Fin m → Fin 10) (prev : Fin m → Column) {eta δ : ℝ}
    (hT : ‖T‖ ≤ 2) (hdev : ‖T - 1‖ ≤ eta) (hδ : 0 ≤ δ)
    (hprev : ∀ i : Fin m, ‖prev i - Pi.single (w i) (1 : ℂ)‖ ≤ δ)
    (j : Fin (m + 1)) :
    ‖transportStep n T prev j -
        Pi.single ((Fin.snoc w n : Fin (m + 1) → Fin 10) j) (1 : ℂ)‖ ≤ 2 * δ + eta := by
  have heta : 0 ≤ eta := (norm_nonneg _).trans hdev
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [transportStep_last, Fin.snoc_last, sub_self, norm_zero]
    linarith
  · simp only [transportStep_castSucc, Fin.snoc_castSucc]
    let e : Column := Pi.single (w i) (1 : ℂ)
    have hid_eq : T (prev i) - e = T (prev i - e) + (T - 1) e := by
      rw [map_sub, sub_apply, one_apply_eq_self]
      abel
    calc
      ‖T (prev i) - e‖
        = ‖T (prev i - e) + (T - 1) e‖ := by rw [hid_eq]
      _ ≤ ‖T (prev i - e)‖ + ‖(T - 1) e‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖prev i - e‖ + ‖T - 1‖ * ‖e‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ 2 * δ + eta * 1 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hT (hprev i) (norm_nonneg _) (by norm_num)
          · exact mul_le_mul hdev (norm_pi_single_one_le (w i)) (norm_nonneg _) heta
      _ = 2 * δ + eta := by ring

/-- Literal recursive finite transport columns starting from the empty prefix `Fin.elim0`. -/
def transportColumns : {m : ℕ} → (Fin m → Fin 10) → (Fin m → End) → (Fin m → Column)
  | 0, _, _ => Fin.elim0
  | m + 1, w, T =>
    transportStep (w (Fin.last m)) (T (Fin.last m))
      (transportColumns (Fin.init w) (Fin.init T))

theorem transportColumns_zero (w : Fin 0 → Fin 10) (T : Fin 0 → End) :
    transportColumns w T = Fin.elim0 := rfl

theorem transportColumns_succ {m : ℕ} (w : Fin (m + 1) → Fin 10) (T : Fin (m + 1) → End) :
    transportColumns w T =
      transportStep (w (Fin.last m)) (T (Fin.last m))
        (transportColumns (Fin.init w) (Fin.init T)) := rfl

theorem transportColumns_last {m : ℕ} (w : Fin (m + 1) → Fin 10) (T : Fin (m + 1) → End) :
    transportColumns w T (Fin.last m) = Pi.single (w (Fin.last m)) (1 : ℂ) := by
  rw [transportColumns_succ, transportStep_last]

theorem transportColumns_castSucc {m : ℕ} (w : Fin (m + 1) → Fin 10) (T : Fin (m + 1) → End)
    (i : Fin m) :
    transportColumns w T i.castSucc =
      T (Fin.last m) (transportColumns (Fin.init w) (Fin.init T) i) := by
  rw [transportColumns_succ, transportStep_castSucc]

theorem transportColumns_id {m : ℕ} (w : Fin m → Fin 10) (i : Fin m) :
    transportColumns w (fun _ => (1 : End)) i = Pi.single (w i) (1 : ℂ) := by
  have hmain : ∀ (k : ℕ) (w : Fin k → Fin 10) (i : Fin k),
      transportColumns w (fun _ => (1 : End)) i = Pi.single (w i) (1 : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro w i
      exact Fin.elim0 i
    | succ k ih =>
      intro w i
      rw [transportColumns_succ]
      have hsnoc : (Fin.snoc (Fin.init w) (w (Fin.last k)) : Fin (k + 1) → Fin 10) = w :=
        Fin.snoc_init_self w
      rw [transportStep_id (w (Fin.last k)) (Fin.init w)
        (transportColumns (Fin.init w) (Fin.init (fun _ : Fin (k + 1) => (1 : End))))
        (fun j => ih (Fin.init w) j) i, hsnoc]
  exact hmain m w i

theorem transportColumns_norm_le {m : ℕ} (w : Fin m → Fin 10) (T : Fin m → End)
    (hT : ∀ j : Fin m, ‖T j‖ ≤ 2) (i : Fin m) :
    ‖transportColumns w T i‖ ≤ (2 : ℝ) ^ m := by
  have hmain : ∀ (k : ℕ) (w : Fin k → Fin 10) (T : Fin k → End),
      (∀ j : Fin k, ‖T j‖ ≤ 2) → ∀ i : Fin k, ‖transportColumns w T i‖ ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro w T _ i
      exact Fin.elim0 i
    | succ k ih =>
      intro w T hT i
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      rw [transportColumns_succ, hpow]
      exact transportStep_norm_le (w (Fin.last k)) (T (Fin.last k))
        (transportColumns (Fin.init w) (Fin.init T))
        (hT (Fin.last k))
        (ih (Fin.init w) (Fin.init T) (fun j => hT j.castSucc))
        (by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_two_pow k
          linarith)
        i
  exact hmain m w T hT i

theorem transportColumns_norm_le_ten {m : ℕ} (hm : m ≤ 10) (w : Fin m → Fin 10)
    (T : Fin m → End) (hT : ∀ j : Fin m, ‖T j‖ ≤ 2) (i : Fin m) :
    ‖transportColumns w T i‖ ≤ 1024 := by
  have hpow : (2 : ℝ) ^ m ≤ 1024 :=
    (two_pow_le_two_pow hm).trans_eq (by norm_num)
  exact (transportColumns_norm_le w T hT i).trans hpow

theorem transportColumns_sub_single_norm_le {m : ℕ} (w : Fin m → Fin 10)
    (T : Fin m → End) (eta : Fin m → ℝ)
    (hT : ∀ j : Fin m, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin m, ‖T j - 1‖ ≤ eta j) (i : Fin m) :
    ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤ (2 : ℝ) ^ m * ∑ j : Fin m, eta j := by
  have hmain : ∀ (k : ℕ) (w : Fin k → Fin 10) (T : Fin k → End) (eta : Fin k → ℝ),
      (∀ j : Fin k, ‖T j‖ ≤ 2) → (∀ j : Fin k, ‖T j - 1‖ ≤ eta j) →
      ∀ i : Fin k,
        ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤ (2 : ℝ) ^ k * ∑ j : Fin k, eta j := by
    intro k
    induction k with
    | zero =>
      intro w T eta _ _ i
      exact Fin.elim0 i
    | succ k ih =>
      intro w T eta hT hdev i
      have heta_nonneg : ∀ j : Fin (k + 1), 0 ≤ eta j :=
        fun j => (norm_nonneg _).trans (hdev j)
      have hsum_nonneg : 0 ≤ (2 : ℝ) ^ k * ∑ j : Fin k, eta j.castSucc :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => heta_nonneg j.castSucc)
      have hstep := transportStep_sub_single_norm_le (w (Fin.last k)) (T (Fin.last k))
        (Fin.init w) (transportColumns (Fin.init w) (Fin.init T))
        (hT (Fin.last k)) (hdev (Fin.last k)) hsum_nonneg
        (ih (Fin.init w) (Fin.init T) (fun j => eta j.castSucc)
          (fun j => hT j.castSucc) (fun j => hdev j.castSucc)) i
      have hsnoc : (Fin.snoc (Fin.init w) (w (Fin.last k)) : Fin (k + 1) → Fin 10) = w :=
        Fin.snoc_init_self w
      rw [transportColumns_succ]
      rw [hsnoc] at hstep
      refine hstep.trans ?_
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_two_pow (k + 1)
      calc
        2 * ((2 : ℝ) ^ k * ∑ j : Fin k, eta j.castSucc) + eta (Fin.last k)
          = (2 : ℝ) ^ (k + 1) * ∑ j : Fin k, eta j.castSucc + 1 * eta (Fin.last k) := by
              rw [hpow]
              ring
        _ ≤ (2 : ℝ) ^ (k + 1) * ∑ j : Fin k, eta j.castSucc +
              (2 : ℝ) ^ (k + 1) * eta (Fin.last k) := by
              refine add_le_add le_rfl ?_
              exact mul_le_mul_of_nonneg_right h2pow (heta_nonneg (Fin.last k))
        _ = (2 : ℝ) ^ (k + 1) * ∑ j : Fin (k + 1), eta j := by
              rw [Fin.sum_univ_castSucc, mul_add]
  exact hmain m w T eta hT hdev i

theorem transportColumns_sub_single_norm_le_ten {m : ℕ} (hm : m ≤ 10)
    (w : Fin m → Fin 10) (T : Fin m → End) (eta : Fin m → ℝ)
    (hT : ∀ j : Fin m, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin m, ‖T j - 1‖ ≤ eta j) (i : Fin m) :
    ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤ 1024 * ∑ j : Fin m, eta j := by
  have heta_nonneg : ∀ j : Fin m, 0 ≤ eta j := fun j => (norm_nonneg _).trans (hdev j)
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, eta j := Finset.sum_nonneg fun j _ => heta_nonneg j
  have hpow : (2 : ℝ) ^ m ≤ 1024 :=
    (two_pow_le_two_pow hm).trans_eq (by norm_num)
  exact (transportColumns_sub_single_norm_le w T eta hT hdev i).trans
    (mul_le_mul_of_nonneg_right hpow hsum_nonneg)

theorem transportColumns_eq_single_of_norm_zero {m : ℕ} (w : Fin m → Fin 10)
    (T : Fin m → End) (hT : ∀ j : Fin m, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin m, ‖T j - 1‖ ≤ 0) (i : Fin m) :
    transportColumns w T i = Pi.single (w i) (1 : ℂ) := by
  have hle : ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤ 0 := by
    calc
      ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖
        ≤ (2 : ℝ) ^ m * ∑ _j : Fin m, (0 : ℝ) :=
          transportColumns_sub_single_norm_le w T (fun _ => 0) hT hdev i
      _ = 0 := by simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

def uniformTransportLip (K : Fin 10 → ℝ) : ℝ :=
  2048 * ∑ j : Fin 10, K j

theorem uniformTransportLip_nonneg (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j) :
    0 ≤ uniformTransportLip K :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hK j)

def uniformInverseRadius (r : ℝ) (K : Fin 10 → ℝ) : ℝ :=
  uniformInverseRadiusOfLip r (uniformTransportLip K)

theorem uniformInverseRadius_pos {r : ℝ} (hr : 0 < r)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j) :
    0 < uniformInverseRadius r K :=
  uniformInverseRadiusOfLip_pos hr (uniformTransportLip_nonneg K hK)

theorem uniformInverseRadius_le_left (r : ℝ) (K : Fin 10 → ℝ) :
    uniformInverseRadius r K ≤ r :=
  uniformInverseRadiusOfLip_le_left r (uniformTransportLip K)

theorem transportColumns_linear_deviation {m : ℕ} (w : Fin m → Fin 10)
    (x : Fin m → ℂ) (T : Fin m → End) (eta K : Fin m → ℝ)
    (hT : ∀ j : Fin m, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin m, ‖T j - 1‖ ≤ eta j)
    (heta : ∀ j : Fin m, eta j ≤ 2 * ‖x‖ * K j) (i : Fin m) :
    ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤
      ((2 : ℝ) ^ (m + 1) * ∑ j : Fin m, K j) * ‖x‖ := by
  have hsum : ∑ j : Fin m, eta j ≤ ∑ j : Fin m, 2 * ‖x‖ * K j :=
    Finset.sum_le_sum fun j _ => heta j
  have hlin : (2 : ℝ) ^ m * ∑ j : Fin m, eta j ≤
      ((2 : ℝ) ^ (m + 1) * ∑ j : Fin m, K j) * ‖x‖ := by
    calc
      (2 : ℝ) ^ m * ∑ j : Fin m, eta j
        ≤ (2 : ℝ) ^ m * ∑ j : Fin m, 2 * ‖x‖ * K j :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ) ^ m * (2 * ‖x‖ * ∑ j : Fin m, K j) := by
          rw [← Finset.mul_sum]
      _ = ((2 : ℝ) ^ (m + 1) * ∑ j : Fin m, K j) * ‖x‖ := by
          rw [pow_succ]
          ring
  exact (transportColumns_sub_single_norm_le w T eta hT hdev i).trans hlin

theorem ten_transportColumns_linear_deviation (w : Fin 10 → Fin 10)
    (x : Column) (T : Fin 10 → End) (eta K : Fin 10 → ℝ)
    (hT : ∀ j : Fin 10, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin 10, ‖T j - 1‖ ≤ eta j)
    (heta : ∀ j : Fin 10, eta j ≤ 2 * ‖x‖ * K j) (i : Fin 10) :
    ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤
      uniformTransportLip K * ‖x‖ := by
  have hpow : (2 : ℝ) ^ (10 + 1) = 2048 := by norm_num
  rw [uniformTransportLip, ← hpow]
  exact transportColumns_linear_deviation w x T eta K hT hdev heta i

theorem ten_transportColumns_linear_deviation_of_coord (w : Fin 10 → Fin 10)
    (x : Column) (T : Fin 10 → End) (K : Fin 10 → ℝ)
    (hK : ∀ j : Fin 10, 0 ≤ K j)
    (hT : ∀ j : Fin 10, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin 10, ‖T j - 1‖ ≤ 2 * ‖x j‖ * K j) (i : Fin 10) :
    ‖transportColumns w T i - Pi.single (w i) (1 : ℂ)‖ ≤
      uniformTransportLip K * ‖x‖ := by
  refine ten_transportColumns_linear_deviation w x T (fun j => 2 * ‖x j‖ * K j) K hT hdev
    (fun j => ?_) i
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (by norm_num)) (hK j)

/-- Inductive representation of a finite column map generated by sequential literal
`transportStep` appends on a common coordinate ball `Metric.ball 0 r`. -/
inductive StepTransportChain (r : ℝ) :
    {m : ℕ} → (Fin m → Fin 10) → ((Fin m → ℂ) → Fin m → Column) → (Fin m → ℝ) → Prop
  | nil (w : Fin 0 → Fin 10) (cols : (Fin 0 → ℂ) → Fin 0 → Column) (K : Fin 0 → ℝ) :
      StepTransportChain r w cols K
  | snoc {m : ℕ} {w : Fin m → Fin 10} {cols : (Fin m → ℂ) → Fin m → Column}
      {K : Fin m → ℝ} (prev : StepTransportChain r w cols K)
      (label : Fin 10) (kLast : ℝ) (hkLast : 0 ≤ kLast)
      (colsNext : (Fin (m + 1) → ℂ) → Fin (m + 1) → Column)
      (T : (Fin (m + 1) → ℂ) → End)
      (hbridge : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r,
        colsNext x = transportStep label (T x) (cols (Fin.init x)))
      (hT : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r, ‖T x‖ ≤ 2)
      (hdev : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r,
        ‖T x - 1‖ ≤ 2 * ‖x‖ * kLast) :
      StepTransportChain r (Fin.snoc w label) colsNext (Fin.snoc K kLast)

theorem StepTransportChain.snoc_of_last_bound {r : ℝ} {m : ℕ}
    {w : Fin m → Fin 10} {cols : (Fin m → ℂ) → Fin m → Column} {K : Fin m → ℝ}
    (prev : StepTransportChain r w cols K)
    (label : Fin 10) (kLast : ℝ) (hkLast : 0 ≤ kLast)
    (colsNext : (Fin (m + 1) → ℂ) → Fin (m + 1) → Column)
    (T : (Fin (m + 1) → ℂ) → End)
    (hbridge : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r,
      colsNext x = transportStep label (T x) (cols (Fin.init x)))
    (hT : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r, ‖T x‖ ≤ 2)
    (hdev : ∀ x ∈ Metric.ball (0 : Fin (m + 1) → ℂ) r,
      ‖T x - 1‖ ≤ 2 * ‖x (Fin.last m)‖ * kLast) :
    StepTransportChain r (Fin.snoc w label) colsNext (Fin.snoc K kLast) := by
  refine StepTransportChain.snoc prev label kLast hkLast colsNext T hbridge hT fun x hx => ?_
  exact (hdev x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_last_le x) (by norm_num)) hkLast)

theorem StepTransportChain.mono {r s : ℝ} (hsr : s ≤ r) {m : ℕ}
    {w : Fin m → Fin 10} {cols : (Fin m → ℂ) → Fin m → Column} {K : Fin m → ℝ}
    (h : StepTransportChain r w cols K) : StepTransportChain s w cols K := by
  induction h with
  | nil w cols K => exact StepTransportChain.nil w cols K
  | @snoc m w cols K _ label kLast hkLast colsNext T hbridge hT hdev ih =>
    exact StepTransportChain.snoc ih label kLast hkLast colsNext T
      (fun x hx => hbridge x (Metric.ball_subset_ball hsr hx))
      (fun x hx => hT x (Metric.ball_subset_ball hsr hx))
      (fun x hx => hdev x (Metric.ball_subset_ball hsr hx))

theorem stepTransportChain_exists_transportColumns {r : ℝ} {m : ℕ}
    {w : Fin m → Fin 10} {cols : (Fin m → ℂ) → Fin m → Column} {K : Fin m → ℝ}
    (h : StepTransportChain r w cols K) :
    (∀ j : Fin m, 0 ≤ K j) ∧
    ∀ x ∈ Metric.ball (0 : Fin m → ℂ) r,
      ∃ T : Fin m → End,
        cols x = transportColumns w T ∧
        (∀ j : Fin m, ‖T j‖ ≤ 2) ∧
        (∀ j : Fin m, ‖T j - 1‖ ≤ 2 * ‖x‖ * K j) := by
  induction h with
  | nil w cols K =>
    refine ⟨fun j => Fin.elim0 j, fun x _ => ⟨Fin.elim0, ?_, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩⟩
    funext i
    exact Fin.elim0 i
  | @snoc m w cols K _ label kLast hkLast colsNext T hbridge hT hdev ih =>
    have hKnext : ∀ j : Fin (m + 1), 0 ≤ (Fin.snoc K kLast : Fin (m + 1) → ℝ) j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using hkLast
      · simpa only [Fin.snoc_castSucc] using ih.1 i
    refine ⟨hKnext, ?_⟩
    intro x hx
    have hxnorm : ‖x‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinit : Fin.init x ∈ Metric.ball (0 : Fin m → ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (init_norm_le x).trans_lt hxnorm
    obtain ⟨Tprev, hcols, hTprev, hdevprev⟩ := ih.2 (Fin.init x) hinit
    let Tall : Fin (m + 1) → End := Fin.snoc Tprev (T x)
    refine ⟨Tall, ?_, ?_, ?_⟩
    · rw [hbridge x hx, hcols, transportColumns_succ]
      simp only [Tall, Fin.snoc_last, Fin.init_snoc]
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Tall, Fin.snoc_last] using hT x hx
      · simpa only [Tall, Fin.snoc_castSucc] using hTprev i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Tall, Fin.snoc_last] using hdev x hx
      · simp only [Tall, Fin.snoc_castSucc]
        exact (hdevprev i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (init_norm_le x) (by norm_num)) (ih.1 i))

theorem stepTransportChain_linear_deviation {r : ℝ} {m : ℕ}
    {w : Fin m → Fin 10} {cols : (Fin m → ℂ) → Fin m → Column} {K : Fin m → ℝ}
    (h : StepTransportChain r w cols K) (x : Fin m → ℂ)
    (hx : x ∈ Metric.ball (0 : Fin m → ℂ) r) (i : Fin m) :
    ‖cols x i - Pi.single (w i) (1 : ℂ)‖ ≤
      ((2 : ℝ) ^ (m + 1) * ∑ j : Fin m, K j) * ‖x‖ := by
  obtain ⟨_, hcol⟩ := stepTransportChain_exists_transportColumns h
  obtain ⟨T, hcols, hT, hdev⟩ := hcol x hx
  rw [hcols]
  exact transportColumns_linear_deviation w x T (fun j => 2 * ‖x‖ * K j) K
    hT hdev (fun _ => le_rfl) i

theorem ten_stepTransportChain_linear_deviation {r : ℝ}
    {w : Fin 10 → Fin 10} {cols : Column → Fin 10 → Column} {K : Fin 10 → ℝ}
    (h : StepTransportChain r w cols K) (x : Column)
    (hx : x ∈ Metric.ball (0 : Column) r) (i : Fin 10) :
    ‖cols x i - Pi.single (w i) (1 : ℂ)‖ ≤ uniformTransportLip K * ‖x‖ := by
  have hpow : (2 : ℝ) ^ (10 + 1) = 2048 := by norm_num
  rw [uniformTransportLip, ← hpow]
  exact stepTransportChain_linear_deviation h x hx i

theorem coframe_norm_sub_one_of_transportColumns
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column)
    (T : Fin 10 → End) (eta : Fin 10 → ℝ)
    (hbridge : C.columns x = transportColumns (fun i : Fin 10 => i) T)
    (hT : ∀ j : Fin 10, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin 10, ‖T j - 1‖ ≤ eta j) :
    ‖coframe C x - 1‖ ≤ 10240 * ∑ j : Fin 10, eta j := by
  have heta_nonneg : ∀ j : Fin 10, 0 ≤ eta j := fun j => (norm_nonneg _).trans (hdev j)
  have hsum_nonneg : 0 ≤ 1024 * ∑ j : Fin 10, eta j :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => heta_nonneg j)
  have hcol : ∀ i : Fin 10,
      ‖C.columns x i - Pi.single i (1 : ℂ)‖ ≤ 1024 * ∑ j : Fin 10, eta j := by
    intro i
    rw [hbridge]
    exact transportColumns_sub_single_norm_le_ten le_rfl (fun j => j) T eta hT hdev i
  have hco := coframe_norm_sub_one_le C x (1024 * ∑ j : Fin 10, eta j) hsum_nonneg hcol
  calc
    ‖coframe C x - 1‖ ≤ 10 * (1024 * ∑ j : Fin 10, eta j) := hco
    _ = 10240 * ∑ j : Fin 10, eta j := by ring

theorem coframe_norm_sub_one_linear_of_transportColumns
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column)
    (T : Fin 10 → End) (eta K : Fin 10 → ℝ)
    (hbridge : C.columns x = transportColumns (fun i : Fin 10 => i) T)
    (hK : ∀ j : Fin 10, 0 ≤ K j)
    (hT : ∀ j : Fin 10, ‖T j‖ ≤ 2)
    (hdev : ∀ j : Fin 10, ‖T j - 1‖ ≤ eta j)
    (heta : ∀ j : Fin 10, eta j ≤ 2 * ‖x‖ * K j) :
    ‖coframe C x - 1‖ ≤ 10 * (uniformTransportLip K * ‖x‖) := by
  have hcol : ∀ i : Fin 10,
      ‖C.columns x i - Pi.single i (1 : ℂ)‖ ≤ uniformTransportLip K * ‖x‖ := by
    intro i
    rw [hbridge]
    exact ten_transportColumns_linear_deviation (fun j : Fin 10 => j) x T eta K hT hdev heta i
  exact coframe_norm_sub_one_le C x (uniformTransportLip K * ‖x‖)
    (mul_nonneg (uniformTransportLip_nonneg K hK) (norm_nonneg x)) hcol

theorem coframe_norm_sub_one_of_stepTransportChain
    (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (r : ℝ) (K : Fin 10 → ℝ)
    (hchain : StepTransportChain r (fun i : Fin 10 => i) C.columns K)
    (x : Column) (hx : x ∈ Metric.ball 0 r) :
    ‖coframe C x - 1‖ ≤ 10 * (uniformTransportLip K * ‖x‖) := by
  obtain ⟨hK, _⟩ := stepTransportChain_exists_transportColumns hchain
  exact coframe_norm_sub_one_le C x (uniformTransportLip K * ‖x‖)
    (mul_nonneg (uniformTransportLip_nonneg K hK) (norm_nonneg x))
    (fun i => ten_stepTransportChain_linear_deviation hchain x hx i)

/-- Uniform coframe closeness, analytic `Ring.inverse`, both inverse identities,
and inverse norm bound `≤ 2` on the explicit positive radius `uniformInverseRadius r K`
for any family of accepted `Chart` objects whose columns satisfy the literal
`transportColumns` representation bridge. -/
theorem uniform_coframe_inverse_of_transportColumns {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r : ℝ) (hr : 0 < r) (hrC : ∀ t, r ≤ (C t).radius)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j)
    (T : ι → Column → Fin 10 → End)
    (eta : ι → Column → Fin 10 → ℝ)
    (hbridge : ∀ t (x : Column), x ∈ Metric.ball 0 r →
      (C t).columns x = transportColumns (fun i : Fin 10 => i) (T t x))
    (hT : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, ‖T t x j‖ ≤ 2)
    (hdev : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, ‖T t x j - 1‖ ≤ eta t x j)
    (heta : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, eta t x j ≤ 2 * ‖x‖ * K j) :
    0 < uniformInverseRadius r K ∧ uniformInverseRadius r K ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t))
        (Metric.ball 0 (uniformInverseRadius r K))) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 (uniformInverseRadius r K) →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 := by
  refine uniform_inverse_on_radius X C r (uniformTransportLip K) hr
    (uniformTransportLip_nonneg K hK) hrC ?_
  intro t x hx i
  rw [hbridge t x hx]
  exact ten_transportColumns_linear_deviation (fun j : Fin 10 => j) x (T t x) (eta t x) K
    (hT t x hx) (hdev t x hx) (heta t x hx) i

theorem exists_uniform_coframe_inverse_of_transportColumns {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r : ℝ) (hr : 0 < r) (hrC : ∀ t, r ≤ (C t).radius)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j)
    (T : ι → Column → Fin 10 → End)
    (eta : ι → Column → Fin 10 → ℝ)
    (hbridge : ∀ t (x : Column), x ∈ Metric.ball 0 r →
      (C t).columns x = transportColumns (fun i : Fin 10 => i) (T t x))
    (hT : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, ‖T t x j‖ ≤ 2)
    (hdev : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, ‖T t x j - 1‖ ≤ eta t x j)
    (heta : ∀ t (x : Column), x ∈ Metric.ball 0 r → ∀ j : Fin 10, eta t x j ≤ 2 * ‖x‖ * K j) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t)) (Metric.ball 0 s)) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 s →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 :=
  ⟨uniformInverseRadius r K,
    uniform_coframe_inverse_of_transportColumns X C r hr hrC K hK T eta hbridge hT hdev heta⟩

/-- Uniform coframe closeness, analytic `Ring.inverse`, both inverse identities,
and inverse norm bound `≤ 2` on `uniformInverseRadius r K` for any family of
accepted `Chart` objects whose columns are generated by `StepTransportChain`. -/
theorem uniform_coframe_inverse_of_stepTransportChain {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r : ℝ) (hr : 0 < r) (hrC : ∀ t, r ≤ (C t).radius)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j)
    (hchain : ∀ t : ι, StepTransportChain r (fun i : Fin 10 => i) (C t).columns K) :
    0 < uniformInverseRadius r K ∧ uniformInverseRadius r K ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t))
        (Metric.ball 0 (uniformInverseRadius r K))) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 (uniformInverseRadius r K) →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 := by
  refine uniform_inverse_on_radius X C r (uniformTransportLip K) hr
    (uniformTransportLip_nonneg K hK) hrC ?_
  intro t x hx i
  exact ten_stepTransportChain_linear_deviation (hchain t) x hx i

theorem exists_uniform_coframe_inverse_of_stepTransportChain {ι : Type*}
    (X : ι → Record R)
    (C : ∀ t : ι, Chart A R M (fun i : Fin 10 => i) (X t))
    (r : ℝ) (hr : 0 < r) (hrC : ∀ t, r ≤ (C t).radius)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j)
    (hchain : ∀ t : ι, StepTransportChain r (fun i : Fin 10 => i) (C t).columns K) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      (∀ t, AnalyticOnNhd ℂ (inverseCoframe (C t)) (Metric.ball 0 s)) ∧
      ∀ t (x : Column), x ∈ Metric.ball 0 s →
        ‖1 - coframe (C t) x‖ < (1 / 2 : ℝ) ∧
        coframe (C t) x * inverseCoframe (C t) x = 1 ∧
        inverseCoframe (C t) x * coframe (C t) x = 1 ∧
        ‖inverseCoframe (C t) x‖ ≤ 2 :=
  ⟨uniformInverseRadius r K,
    uniform_coframe_inverse_of_stepTransportChain X C r hr hrC K hK hchain⟩

end ProjectiveTwistorEinsteinGerms.UniformCoframeInverse
