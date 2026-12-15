module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_normal_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

/-!
# Solution for `T_7_1_holomorphic_normal_frame` (Block OBX-1)

Constructs a holomorphic preliminary frame `E₀` (`E₀ 0 = 1`) and jointly holomorphic normal
marking `uN` on a ball around `0` from `IsOrdinaryUnlabeled` alone, using jointly holomorphic
Weierstrass division by `ζ`, north/south symmetry, and `H⁰(ℙ¹, 𝒪(0)) = ℂ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-! ### Part A: Weierstrass division by `ζ` and linear algebra helpers -/

section Obx1Utils

private lemma obx1_prod_le_prod {α : Type} (s : Finset α) (a b : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hle : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := h0 x (Finset.mem_insert_self _ _)
    have hbx : a x ≤ b x := hle x (Finset.mem_insert_self _ _)
    have hps : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hbx hih hps (hax.trans hbx)

private lemma obx1_contAt_sum {α β : Type} [TopologicalSpace α] {a : α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert b s hb ih =>
    have h1 : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma obx1_contAt_prod {α β : Type} [TopologicalSpace α] {a : α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert b s hb ih =>
    have h1 : (fun x => ∏ i ∈ insert b s, f i x) = fun x => f b x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma obx1_analyticAt_det3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v₀ v₁ v₂ : E → Fin 3 → ℂ} {x : E}
    (h0 : AnalyticAt ℂ v₀ x) (h1 : AnalyticAt ℂ v₁ x) (h2 : AnalyticAt ℂ v₂ x) :
    AnalyticAt ℂ (fun p => (Matrix.of ![v₀ p, v₁ p, v₂ p]).det) x := by
  have hc : ∀ (v : E → Fin 3 → ℂ), AnalyticAt ℂ v x → ∀ c : Fin 3, AnalyticAt ℂ (fun p => v p c) x :=
    fun _ hv c => ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hv
  have heq : (fun p => (Matrix.of ![v₀ p, v₁ p, v₂ p]).det) = fun p =>
      v₀ p 0 * v₁ p 1 * v₂ p 2 - v₀ p 0 * v₁ p 2 * v₂ p 1 -
      v₀ p 1 * v₁ p 0 * v₂ p 2 + v₀ p 1 * v₁ p 2 * v₂ p 0 +
      v₀ p 2 * v₁ p 0 * v₂ p 1 - v₀ p 2 * v₁ p 1 * v₂ p 0 := by
    funext p
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [heq]
  have t1 := ((hc v₀ h0 0).fun_mul (hc v₁ h1 1)).fun_mul (hc v₂ h2 2)
  have t2 := ((hc v₀ h0 0).fun_mul (hc v₁ h1 2)).fun_mul (hc v₂ h2 1)
  have t3 := ((hc v₀ h0 1).fun_mul (hc v₁ h1 0)).fun_mul (hc v₂ h2 2)
  have t4 := ((hc v₀ h0 1).fun_mul (hc v₁ h1 2)).fun_mul (hc v₂ h2 0)
  have t5 := ((hc v₀ h0 2).fun_mul (hc v₁ h1 0)).fun_mul (hc v₂ h2 1)
  have t6 := ((hc v₀ h0 2).fun_mul (hc v₁ h1 1)).fun_mul (hc v₂ h2 0)
  exact ((((t1.fun_sub t2).fun_sub t3).fun_add t4).fun_add t5).fun_sub t6

private def obx1_insVec {E : Type} [Zero E] {n : ℕ} (k : Fin (n + 1)) (v : Fin n → E × ℂ)
    (i : Fin (n + 1)) : E × ℂ :=
  if hlt : i.1 < k.1 then v ⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.2)⟩
  else if heq : i.1 = k.1 then (0, 1)
  else ((v ⟨i.1 - 1, by omega⟩).1, 0)

private lemma obx1_succAbove_val {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    (k.succAbove j).1 = if j.1 < k.1 then j.1 else j.1 + 1 := by
  by_cases h : j.castSucc < k
  · have hlt : j.1 < k.1 := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [hlt, ite_true]; rfl
  · have hge : ¬ j.1 < k.1 := h
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    simp only [hge, ite_false]; rfl

private lemma obx1_insVec_self {E : Type} [Zero E] {n : ℕ} (k : Fin (n + 1)) (v : Fin n → E × ℂ) :
    obx1_insVec k v k = (0, 1) := by
  unfold obx1_insVec
  split_ifs with h1 h2
  · exact (lt_irrefl _ h1).elim
  · rfl
  · exact (h2 rfl).elim

private lemma obx1_insVec_succAbove {E : Type} [Zero E] {n : ℕ} (k : Fin (n + 1))
    (v : Fin n → E × ℂ) (j : Fin n) :
    obx1_insVec k v (k.succAbove j) = if j.1 < k.1 then v j else ((v j).1, 0) := by
  have hs := obx1_succAbove_val k j
  have hj : j.1 < n := j.2
  unfold obx1_insVec
  by_cases h : j.1 < k.1
  · simp only [h, ite_true] at hs ⊢
    split_ifs with h1 h2
    · congr 1; exact Fin.ext hs
    · omega
    · omega
  · simp only [h, ite_false] at hs ⊢
    split_ifs with h1 h2
    · omega
    · omega
    · have hfin : (⟨(k.succAbove j).1 - 1, by omega⟩ : Fin n) = j :=
        Fin.ext (show (k.succAbove j).1 - 1 = j.1 by omega)
      simp only [hfin]

private lemma obx1_insVec_update {E : Type} [Zero E] {n : ℕ} [DecidableEq (Fin n)]
    (k : Fin (n + 1)) (v : Fin n → E × ℂ) (j : Fin n) (z : E × ℂ) :
    obx1_insVec k (Function.update v j z) =
      Function.update (obx1_insVec k v) (k.succAbove j) (if j.1 < k.1 then z else (z.1, 0)) := by
  have hex : ∀ i : Fin (n + 1), i ≠ k → ∃ m : Fin n, k.succAbove m = i := fun i hik => by
    have hi : i.1 < n + 1 := i.2
    have hk : k.1 < n + 1 := k.2
    by_cases hlt : i.1 < k.1
    · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
      rw [obx1_succAbove_val]; simp only [hlt, ite_true]
    · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
      rw [obx1_succAbove_val]
      have hnot : ¬ i.1 - 1 < k.1 := by omega
      simp only [hnot, ite_false]; omega
  funext i
  by_cases hik : i = k
  · rw [hik, obx1_insVec_self, Function.update_of_ne (Fin.succAbove_ne k j).symm, obx1_insVec_self]
  · obtain ⟨m, rfl⟩ := hex i hik
    rw [obx1_insVec_succAbove]
    by_cases hm : m = j
    · subst hm; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hm,
        Function.update_of_ne (k.succAbove_right_injective.ne hm), obx1_insVec_succAbove]

private def obx1_qTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => E × ℂ) ℂ)
    (k : Fin (n + 1)) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => f (obx1_insVec k v)
      map_update_add' := fun v j x y => by
        rw [obx1_insVec_update, obx1_insVec_update, obx1_insVec_update]
        have hadd : (if j.1 < k.1 then x + y else ((x + y).1, (0 : ℂ))) =
            (if j.1 < k.1 then x else (x.1, 0)) + (if j.1 < k.1 then y else (y.1, 0)) := by
          split_ifs <;> simp
        rw [hadd, f.map_update_add]
      map_update_smul' := fun v j c x => by
        rw [obx1_insVec_update, obx1_insVec_update]
        have hsmul : (if j.1 < k.1 then c • x else ((c • x).1, (0 : ℂ))) =
            c • (if j.1 < k.1 then x else (x.1, 0)) := by
          split_ifs <;> simp
        rw [hsmul, f.map_update_smul] }
    ‖f‖
    (fun v => by
      change ‖f (obx1_insVec k v)‖ ≤ ‖f‖ * ∏ j : Fin n, ‖v j‖
      calc ‖f (obx1_insVec k v)‖
          ≤ ‖f‖ * ∏ i : Fin (n + 1), ‖obx1_insVec k v i‖ := f.le_opNorm _
        _ ≤ ‖f‖ * ∏ j : Fin n, ‖v j‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)
            rw [Fin.prod_univ_succAbove (fun i => ‖obx1_insVec k v i‖) k, obx1_insVec_self]
            have h01 : ‖((0 : E), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
            rw [h01, one_mul]
            refine obx1_prod_le_prod Finset.univ _ _ (fun j _ => norm_nonneg _) (fun j _ => ?_)
            rw [obx1_insVec_succAbove]
            split_ifs
            · exact le_rfl
            · simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
              exact le_max_left _ _)

private lemma obx1_telescope {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => E × ℂ) ℂ) (h : E) (ζ : ℂ) :
    f (fun _ => (h, ζ)) - f (fun _ => (h, 0)) =
      ζ * ∑ k : Fin (n + 1), obx1_qTerm f k (fun _ => (h, ζ)) := by
  let vec : Fin (n + 2) → Fin (n + 1) → E × ℂ := fun m i =>
    if i.1 < m.1 then (h, ζ) else (h, 0)
  have hstep : ∀ k : Fin (n + 1),
      f (vec k.succ) - f (vec k.castSucc) = ζ * obx1_qTerm f k (fun _ => (h, ζ)) := by
    intro k
    have hupd_succ : vec k.succ = Function.update (vec k.castSucc) k ((h, 0) + ζ • (0, 1)) := by
      funext i
      simp only [vec, Fin.val_succ, Fin.val_castSucc, Function.update]
      by_cases hik : i = k
      · subst hik
        simp only [Nat.lt_succ_self, ite_true, dite_true, Prod.smul_mk, smul_zero, smul_eq_mul,
          mul_one, Prod.mk_add_mk, add_zero, zero_add]
      · simp only [hik, dite_false]
        have hne : i.1 ≠ k.1 := fun he => hik (Fin.ext he)
        have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by omega
        simp only [hiff]
    have hupd_base : Function.update (vec k.castSucc) k (h, 0) = vec k.castSucc := by
      funext i; simp only [vec, Fin.val_castSucc, Function.update]
      by_cases hik : i = k
      · subst hik; simp only [lt_irrefl, ite_false, dite_true]
      · simp only [hik, dite_false]
    have hupd_ins : Function.update (vec k.castSucc) k (0, 1) = obx1_insVec k (fun _ => (h, ζ)) := by
      funext i; simp only [vec, Fin.val_castSucc, Function.update, obx1_insVec]
      by_cases hik : i = k
      · subst hik; simp only [lt_irrefl, dite_true, dite_false]
      · have hne : i.1 ≠ k.1 := fun he => hik (Fin.ext he)
        simp only [hik, hne, dite_false]
        split_ifs <;> rfl
    rw [hupd_succ, f.map_update_add, f.map_update_smul, hupd_base, hupd_ins]
    change (f (vec k.castSucc) + ζ * obx1_qTerm f k (fun _ => (h, ζ))) - f (vec k.castSucc) = _
    ring
  have hsum : ∀ m : ℕ, (hm : m ≤ n + 1) →
      f (vec ⟨m, Nat.lt_succ_of_le hm⟩) - f (vec 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => k.1 < m),
          (f (vec k.succ) - f (vec k.castSucc)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ n + 1 := Nat.le_of_succ_le hm
      let km : Fin (n + 1) := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => k.1 < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin (n + 1) => k.1 < m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, km]; omega
      rw [hfilt, Finset.sum_insert (by simp [km]), ← ih hm']
      have h1 : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (n + 2)) = km.succ := rfl
      have h2 : (⟨m, Nat.lt_succ_of_le hm'⟩ : Fin (n + 2)) = km.castSucc := rfl
      rw [h1, h2]; ring
  have hfull := hsum (n + 1) le_rfl
  have hall : Finset.univ.filter (fun k : Fin (n + 1) => k.1 < n + 1) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact k.2
  have h0 : vec 0 = fun _ => (h, 0) := funext fun i => by simp [vec]
  have hlast : vec ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = fun _ => (h, ζ) :=
    funext fun i => by simp only [vec, i.2, ite_true]
  rw [hall, hlast, h0] at hfull
  rw [hfull, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hstep k

private lemma obx1_nat_succ_le_two_pow (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢; linarith

private theorem obx1_weierstrass_div_zeta {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : E × ℂ → ℂ} {x₀ : E}
    (hs : AnalyticAt ℂ s (x₀, 0)) (h0 : ∀ᶠ x in 𝓝 x₀, s (x, 0) = 0) :
    AnalyticAt ℂ
      (fun p : E × ℂ => if p.2 = 0 then deriv (fun w => s (p.1, w)) 0 else p.2⁻¹ * s p)
      (x₀, 0) := by
  obtain ⟨p, r, hpr⟩ := hs
  have hR₂_ex : ∃ R₂ : ℝ, 0 < R₂ ∧ ENNReal.ofReal R₂ < r := by
    by_cases hr_top : r = ⊤
    · exact ⟨1, one_pos, by rw [hr_top]; exact ENNReal.ofReal_lt_top⟩
    · have hrt : 0 < r.toReal := ENNReal.toReal_pos hpr.r_pos.ne' hr_top
      refine ⟨r.toReal / 2, half_pos hrt, ?_⟩
      calc ENNReal.ofReal (r.toReal / 2)
          < ENNReal.ofReal r.toReal := (ENNReal.ofReal_lt_ofReal_iff hrt).mpr (half_lt_self hrt)
        _ = r := ENNReal.ofReal_toReal hr_top
  obtain ⟨R₂, hR₂_pos, hR₂_lt_r⟩ := hR₂_ex
  have hR₂_lt_rad : ENNReal.ofReal R₂ < p.radius := lt_of_lt_of_le hR₂_lt_r hpr.r_le
  rw [FormalMultilinearSeries.radius] at hR₂_lt_rad
  simp only [lt_iSup_iff] at hR₂_lt_rad
  obtain ⟨r', C, hC, hr'_gt⟩ := hR₂_lt_rad
  have hR₂_le_r' : R₂ ≤ (r' : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r')).mp
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hr'_gt.le)
  have hC_bound : ∀ n : ℕ, ‖p n‖ * R₂ ^ n ≤ C := fun n =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂_pos.le hR₂_le_r' n) (norm_nonneg _)).trans
      (hC n)
  let Q : FormalMultilinearSeries ℂ (E × ℂ) ℂ :=
    fun n => ∑ k : Fin (n + 1), obx1_qTerm (p (n + 1)) k
  set R₁ : ℝ := R₂ / 2 with hR₁_def
  have hR₁_pos : 0 < R₁ := by positivity
  have hQ_bound : ∀ n : ℕ, ‖Q n‖ * R₁ ^ n ≤ C / R₂ := by
    intro n
    have hnorm : ‖Q n‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖p (n + 1)‖ := by
      calc ‖Q n‖ ≤ ∑ k : Fin (n + 1), ‖obx1_qTerm (p (n + 1)) k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n + 1), ‖p (n + 1)‖ := Finset.sum_le_sum fun k _ =>
            MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
        _ = ((n + 1 : ℕ) : ℝ) * ‖p (n + 1)‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : R₁ ^ n = R₂ ^ n / (2 : ℝ) ^ n := by rw [hR₁_def, div_pow]
    have hratio : ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
      exact obx1_nat_succ_le_two_pow n
    calc ‖Q n‖ * R₁ ^ n
        = ‖Q n‖ * (R₂ ^ n / (2 : ℝ) ^ n) := by rw [hpow]
      _ ≤ (((n + 1 : ℕ) : ℝ) * ‖p (n + 1)‖) * (R₂ ^ n / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hnorm (div_nonneg (pow_nonneg hR₂_pos.le n) (pow_nonneg (by norm_num) n))
      _ = (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (‖p (n + 1)‖ * R₂ ^ (n + 1)) / R₂ := by
          rw [pow_succ]; field_simp [hR₂_pos.ne']
      _ ≤ 1 * C / R₂ := div_le_div_of_nonneg_right
          (mul_le_mul hratio (hC_bound (n + 1))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hR₂_pos.le _)) zero_le_one) hR₂_pos.le
      _ = C / R₂ := by ring
  have hQ_rad : ENNReal.ofReal R₁ ≤ Q.radius :=
    FormalMultilinearSeries.le_radius_of_bound Q (C / R₂) (r := R₁.toNNReal) fun n => by
      rw [Real.coe_toNNReal _ hR₁_pos.le]; exact hQ_bound n
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp h0
  set R₃ : ℝ := min R₁ R₀
  have hR₃_pos : 0 < R₃ := lt_min hR₁_pos hR₀_pos
  have hQ_fps : HasFPowerSeriesOnBall (fun y : E × ℂ => ∑' n, Q n (fun _ => y - (x₀, 0))) Q
      (x₀, 0) (ENNReal.ofReal R₃) := by
    refine ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hQ_rad,
      ENNReal.ofReal_pos.mpr hR₃_pos, fun {y} hy => ?_⟩
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    have hy1 : ‖y‖ < R₁ := lt_of_lt_of_le hy (min_le_left _ _)
    have hsum : Summable (fun n : ℕ => Q n (fun _ => y)) := by
      refine Summable.of_norm_bounded (g := fun n => (C / R₂) * (‖y‖ / R₁) ^ n)
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg y) hR₁_pos.le)
          ((div_lt_one hR₁_pos).mpr hy1)).mul_left (C / R₂)) fun n => ?_
      calc ‖Q n (fun _ => y)‖ ≤ ‖Q n‖ * ∏ _i : Fin n, ‖y‖ := (Q n).le_opNorm _
        _ = (‖Q n‖ * R₁ ^ n) * (‖y‖ / R₁) ^ n := by simp [div_pow]; field_simp [hR₁_pos.ne']
        _ ≤ (C / R₂) * (‖y‖ / R₁) ^ n :=
            mul_le_mul_of_nonneg_right (hQ_bound n)
              (pow_nonneg (div_nonneg (norm_nonneg y) hR₁_pos.le) n)
    simpa only [add_sub_cancel_left] using hsum.hasSum
  let F : E × ℂ → ℂ := fun y => ∑' n, Q n (fun _ => y - (x₀, 0))
  have hmul_eq : ∀ h : E, ∀ ζ : ℂ, ‖(h, ζ)‖ < R₃ → ζ * F (x₀ + h, ζ) = s (x₀ + h, ζ) := by
    intro h ζ hnorm
    have hs0 : s (x₀ + h, 0) = 0 := hR₀_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (le_max_left ‖h‖ ‖ζ‖) (lt_of_lt_of_le hnorm (min_le_right _ _)))
    have hy_in_r : (h, ζ) ∈ Metric.eball (0 : E × ℂ) r := by
      have h1 : edist (h, ζ) 0 < ENNReal.ofReal R₂ := by
        rw [edist_dist, dist_zero_right]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₂_pos).mpr (by
          have : R₃ ≤ R₁ := min_le_left _ _; linarith)
      exact lt_trans h1 hR₂_lt_r
    have hy0_in_r : (h, (0 : ℂ)) ∈ Metric.eball (0 : E × ℂ) r := by
      have h1 : edist (h, (0 : ℂ)) 0 < ENNReal.ofReal R₂ := by
        rw [edist_dist, dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg h)]
        have hh : ‖h‖ < R₃ := lt_of_le_of_lt (le_max_left ‖h‖ ‖ζ‖) hnorm
        have : R₃ ≤ R₁ := min_le_left _ _
        exact (ENNReal.ofReal_lt_ofReal_iff hR₂_pos).mpr (by linarith)
      exact lt_trans h1 hR₂_lt_r
    have hdiff : HasSum (fun n => p n (fun _ => (h, ζ)) - p n (fun _ => (h, 0))) (s (x₀ + h, ζ)) := by
      have h1 : HasSum (fun n => p n (fun _ => (h, ζ))) (s (x₀ + h, ζ)) := by
        simpa only [Prod.mk_add_mk, zero_add] using hpr.hasSum hy_in_r
      have h2 : HasSum (fun n => p n (fun _ => (h, 0))) (s (x₀ + h, 0)) := by
        simpa only [Prod.mk_add_mk, zero_add] using hpr.hasSum hy0_in_r
      simpa only [hs0, sub_zero] using h1.sub h2
    have h0eq : p 0 (fun _ => (h, ζ)) - p 0 (fun _ => (h, 0)) = 0 := by
      rw [show (fun _ : Fin 0 => (h, ζ)) = (fun _ : Fin 0 => (h, 0)) from Subsingleton.elim _ _,
        sub_self]
    have hshift : HasSum (fun n => ζ * Q n (fun _ => (h, ζ))) (s (x₀ + h, ζ)) := by
      have h' := (hasSum_nat_add_iff' 1 (f := fun n => p n (fun _ => (h, ζ)) -
        p n (fun _ => (h, 0)))).mpr hdiff
      simp only [Finset.sum_range_one, h0eq, sub_zero] at h'
      have hfn : (fun n => p (n + 1) (fun _ => (h, ζ)) - p (n + 1) (fun _ => (h, 0))) =
          fun n => ζ * Q n (fun _ => (h, ζ)) := by
        funext n
        rw [obx1_telescope (p (n + 1)) h ζ]
        congr 1
        simp [Q]
      rwa [hfn] at h'
    have hQsum : HasSum (fun n => Q n (fun _ => (h, ζ))) (F (x₀ + h, ζ)) := by
      have hy3 : (h, ζ) ∈ Metric.eball (0 : E × ℂ) (ENNReal.ofReal R₃) := by
        rw [Metric.eball_ofReal, mem_ball_zero_iff]; exact hnorm
      simpa only [Prod.mk_add_mk, zero_add] using hQ_fps.hasSum hy3
    exact (hQsum.mul_left ζ).unique hshift
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (x₀, (0 : ℂ)) R₃) := fun y hy =>
    hQ_fps.analyticAt_of_mem (by rwa [Metric.eball_ofReal])
  refine (hF_an (x₀, 0) (Metric.mem_ball_self hR₃_pos)).congr ?_
  filter_upwards [Metric.ball_mem_nhds (x₀, (0 : ℂ)) hR₃_pos] with ⟨x, ζ⟩ hy
  rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at hy
  by_cases hζ : ζ = 0
  · subst hζ
    simp only [ite_true]
    have hx_dist : dist x x₀ < R₃ := lt_of_le_of_lt (le_max_left _ _) hy
    have hF_diff : DifferentiableAt ℂ (fun w : ℂ => F (x, w)) 0 :=
      ((hF_an (x, 0) (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx_dist)).differentiableAt).comp
        0 ((differentiableAt_const x).prodMk differentiableAt_id)
    have hs_ev : (fun w : ℂ => s (x, w)) =ᶠ[𝓝 (0 : ℂ)] fun w => w * F (x, w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₃_pos] with w hw
      rw [mem_ball_zero_iff] at hw
      have h1 := hmul_eq (x - x₀) w (by rw [Prod.norm_def, ← dist_eq_norm]; exact max_lt hx_dist hw)
      simpa only [add_sub_cancel] using h1.symm
    have hd : HasDerivAt (fun w : ℂ => w * F (x, w))
        (1 * F (x, 0) + 0 * deriv (fun w : ℂ => F (x, w)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hF_diff.hasDerivAt
    rw [hs_ev.deriv_eq, hd.deriv]; ring
  · simp only [hζ, ite_false]
    have h1 := hmul_eq (x - x₀) ζ (by rw [Prod.norm_def, ← dist_eq_norm]; exact hy)
    simp only [add_sub_cancel] at h1
    rw [← h1]; field_simp [hζ]

private lemma obx1_det_ne_zero_iff_li (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![v₀, v₁, v₂]).det ≠ 0 ↔ LinearIndependent ℂ ![v₀, v₁, v₂] := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![v₀, v₁, v₂]
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : M.transpose.mulVec g = 0 := by
      ext c; have hc := congrFun hg c
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hc ⊢
      linear_combination hc
    have hunit : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
    have hg0 : g = 0 := by
      calc g = (M.transpose⁻¹ * M.transpose).mulVec g := by
              rw [Matrix.nonsing_inv_mul M.transpose hunit, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
    intro i; rw [hg0]; rfl
  · intro hli hdet
    have hinj : Function.Injective M.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro g hg
      have hsum : ∑ i : Fin 3, g i • ![v₀, v₁, v₂] i = 0 := by
        ext c; have hc := congrFun hg c
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.sum_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc ⊢
        linear_combination hc
      exact funext ((Fintype.linearIndependent_iff.mp hli) g hsum)
    let e := LinearEquiv.ofBijective M.transpose.mulVecLin
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let N : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M.transpose * N = 1 := by
      ext r c
      have h1 : ((M.transpose * N).mulVec (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) r =
          (Pi.single c (1 : ℂ) : Fin 3 → ℂ) r := by
        rw [← Matrix.mulVec_mulVec,
          show N.mulVec (Pi.single c (1 : ℂ) : Fin 3 → ℂ) = e.symm (Pi.single c (1 : ℂ) : Fin 3 → ℂ)
            from LinearMap.toMatrix'_mulVec _ _]
        exact congrFun (e.apply_symm_apply (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) r
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply] using h1
    have hdet1 : M.transpose.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [Matrix.det_transpose, hdet, zero_mul] at hdet1
    exact zero_ne_one hdet1

private lemma obx1_det_add_row0 (a c₀ c₁ : ℂ) (v u₀ u₁ : Fin 3 → ℂ) :
    (Matrix.of ![a • v, u₀ + c₀ • v, u₁ + c₁ • v]).det = (Matrix.of ![a • v, u₀, u₁]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

private lemma obx1_det_smul_rows (c₀ c₁ c₂ : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![c₀ • v₀, c₁ • v₁, c₂ • v₂]).det =
      c₀ * c₁ * c₂ * (Matrix.of ![v₀, v₁, v₂]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]; ring

private lemma obx1_det_mulVec (J : Matrix (Fin 3) (Fin 3) ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![J.mulVec v₀, J.mulVec v₁, J.mulVec v₂]).det =
      (Matrix.of ![v₀, v₁, v₂]).det * J.det := by
  have heq : Matrix.of ![J.mulVec v₀, J.mulVec v₁, J.mulVec v₂] =
      Matrix.of ![v₀, v₁, v₂] * J.transpose := by
    ext r c
    fin_cases r <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [heq, Matrix.det_mul, Matrix.det_transpose]

private lemma obx1_compact_tube_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set ℂ} (hK : IsCompact K) {P : E → ℂ → Prop}
    (hP : ∀ ζ₀ ∈ K, ∃ ρ > 0, ∃ η > 0, ∀ x ∈ Metric.ball (0 : E) ρ,
      ∀ ζ ∈ Metric.ball ζ₀ η, P x ζ) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : E) ρ, ∀ ζ ∈ K, P x ζ := by
  classical
  choose ρ hρ_pos η hη_pos hball using hP
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
    (fun p : {ζ₀ : ℂ // ζ₀ ∈ K} => Metric.ball p.1 (η p.1 p.2))
    (fun _ => Metric.isOpen_ball)
    (fun ζ hζ => Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (hη_pos ζ hζ)⟩)
  by_cases hFe : F.Nonempty
  · refine ⟨(F.image (fun p => ρ p.1 p.2)).min' (hFe.image _), ?_, fun x hx ζ hζ => ?_⟩
    · have hmem := Finset.min'_mem (F.image (fun p => ρ p.1 p.2)) (hFe.image _)
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
      rw [← hp]; exact hρ_pos p.1 p.2
    · obtain ⟨p, hpF, hζp⟩ := Set.mem_iUnion₂.mp (hF_cov hζ)
      exact hball p.1 p.2 x (Metric.ball_subset_ball
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpF, rfl⟩)) hx) ζ hζp
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨1, one_pos, fun _ _ ζ hζ => ?_⟩
    have hmem := hF_cov hζ; rw [hFe] at hmem; simp at hmem

/-- Shared limit lemma: if `u(w) ≡ u0_A(w) (mod v(w))` for `w ≠ 0` near `0`, and `v, u0_0, u0_1, u`
are continuous at `0` with `![v 0, u0_0 0, u0_1 0]` independent, then `u(0) ≡ u0_A(0) (mod v(0))`. -/
private lemma obx1_mod_vel_at_zero (A : FixedTangent.SpinIndex)
    (v u0 u1 u : ℂ → Fin 3 → ℂ)
    (hv : ContinuousAt v 0) (hu0 : ContinuousAt u0 0) (hu1 : ContinuousAt u1 0)
    (hu : ContinuousAt u 0)
    (hli : ∀ᶠ w in 𝓝 (0 : ℂ), LinearIndependent ℂ ![v w, u0 w, u1 w])
    (hmod : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ t : ℂ, u w = (if A = 0 then u0 w else u1 w) + t • v w) :
    ∃ t : ℂ, u 0 = (if A = 0 then u0 0 else u1 0) + t • v 0 := by
  let B0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun w => (Matrix.of ![v w, u0 w, u1 w]).transpose
  have hB0_det : (B0 0).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (obx1_det_ne_zero_iff_li _ _ _).mpr hli.self_of_nhds
  have hB0_c : ∀ r c, ContinuousAt (fun w => B0 w r c) 0 := by
    intro r c
    fin_cases c
    · exact (ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp hv
    · exact (ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp hu0
    · exact (ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp hu1
  have hinv_c : ∀ r c, ContinuousAt (fun w => (B0 w)⁻¹ r c) 0 := by
    intro r c
    have hdet_c : ContinuousAt (fun w => (B0 w).det) 0 := by
      simp_rw [Matrix.det_apply']
      exact obx1_contAt_sum _ _ fun σ _ =>
        continuousAt_const.mul (obx1_contAt_prod _ _ fun j _ => hB0_c (σ j) j)
    have hadj_c : ContinuousAt (fun w => (B0 w).adjugate r c) 0 := by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
      exact obx1_contAt_sum _ _ fun σ _ =>
        continuousAt_const.mul (obx1_contAt_prod _ _ fun j _ => by
          by_cases hσ : σ j = c
          · simp only [Matrix.updateRow_apply, hσ, ite_true]; exact continuousAt_const
          · simpa only [Matrix.updateRow_apply, hσ, ite_false] using hB0_c (σ j) j)
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    exact (hdet_c.inv₀ hB0_det).mul hadj_c
  have hsol_c : ContinuousAt (fun w => (B0 w)⁻¹.mulVec (u w)) 0 := by
    refine continuousAt_pi.mpr fun r => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact obx1_contAt_sum _ _ fun c _ =>
      (hinv_c r c).mul ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp hu)
  let target : Fin 3 → ℂ := ![0, if A = 0 then 1 else 0, if A = 1 then 1 else 0]
  have hlim : ∀ c : Fin 2, ((B0 0)⁻¹.mulVec (u 0)) c.succ = target c.succ := by
    intro c
    have hpunc : (fun w => ((B0 w)⁻¹.mulVec (u w)) c.succ) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun _ => target c.succ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hli, hmod] with w hliw ⟨tw, htw⟩
      have hdetw : (B0 w).det ≠ 0 := by
        rw [Matrix.det_transpose]; exact (obx1_det_ne_zero_iff_li _ _ _).mpr hliw
      have hmv : (B0 w).mulVec ![tw, if A = 0 then 1 else 0, if A = 1 then 1 else 0] = u w := by
        rw [htw]; ext r
        fin_cases A <;> simp [B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_comm]
      have hsol : (B0 w)⁻¹.mulVec (u w) = ![tw, if A = 0 then 1 else 0, if A = 1 then 1 else 0] := by
        rw [← hmv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetw), Matrix.one_mulVec]
      rw [hsol]; fin_cases c <;> simp [target]
    exact tendsto_nhds_unique
      (((ContinuousLinearMap.proj c.succ : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp
        hsol_c).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hpunc.symm)
  let w0 := (B0 0)⁻¹.mulVec (u 0)
  refine ⟨w0 0, ?_⟩
  have hrec : (B0 0).mulVec w0 = u 0 := by
    simp only [w0, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB0_det), Matrix.one_mulVec]
  rw [← hrec]
  have hv1 : w0 1 = if A = 0 then 1 else 0 := hlim 0
  have hv2 : w0 2 = if A = 1 then 1 else 0 := hlim 1
  ext r
  fin_cases A <;>
    simp [B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1, hv2, mul_comm, add_comm]

end Obx1Utils

/-! ### Part B: Atlas Helpers -/

section Obx1Atlas

private lemma obx1_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) : atlasCoord φ p i ∈ O i j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  exact (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).1

private lemma obx1_atlasCoord_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h4 := (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).2
  simpa only [atlasCoord, h2] using h4.symm

private lemma obx1_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {i : ι}
    (hs : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h1 := hA.2.2.2.2.1 p.1 q.1 hs.1
  have h2 := hA.2.2.2.2.2.1 p.1 q.1 p.2 hs.1
  have ⟨hmem, heq⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 i _ h1 (by rwa [h2])
  have hq : φ p.1 q.1 p.2 = q.2 := hs.2
  rw [h2] at heq
  rw [hq] at hmem heq
  exact ⟨hmem, heq.symm⟩

private lemma obx1_transJac_det_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) :
    (transJac (φ i j) y).det ≠ 0 := by
  have hopen := (hA.2.1 i j).1
  have hd1 := ((hA.2.2.2.1 i j).differentiableAt (hopen.mem_nhds hy)).hasFDerivAt
  have hφy := hA.2.2.2.2.1 i j hy
  have hd2 := ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hφy)).hasFDerivAt
  have hev : (φ j i ∘ φ i j) =ᶠ[𝓝 y] id := by
    filter_upwards [hopen.mem_nhds hy] with z hz; exact hA.2.2.2.2.2.1 i j z hz
  have hid := (hd2.comp y hd1).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev)
  have hmat : transJac (φ j i) (φ i j y) * transJac (φ i j) y = 1 := by
    ext r c
    have h1 : ((transJac (φ j i) (φ i j y) * transJac (φ i j) y).mulVec
        (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) r = (Pi.single c (1 : ℂ) : Fin 3 → ℂ) r := by
      rw [← Matrix.mulVec_mulVec]
      simp only [transJac, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
      exact congrFun (congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) =>
        L (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) hid) r
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply] using h1
  have hdet1 : (transJac (φ j i) (φ i j y)).det * (transJac (φ i j) y).det = 1 := by
    rw [← Matrix.det_mul, hmat, Matrix.det_one]
  intro h0; rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1

private lemma obx1_isOpen_and_diffOn {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (a : Bool) (i : ι) :
    IsOpen {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} ∧
    DifferentiableOn ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i)
      {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} := by
  let S : Set (MPt × ℂ) := {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hloc : ∀ p₀ ∈ S, S ∈ 𝓝 p₀ ∧
      DifferentiableAt ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) p₀ := by
    intro p₀ hp₀
    obtain ⟨j, hj_in, hj_diff⟩ := hℓ_hol a p₀ ⟨hp₀.1, Set.mem_univ _⟩
    have hmemO : atlasCoord φ (ℓ p₀.1 a p₀.2) j ∈ O j i :=
      obx1_atlasCoord_mem_O hA hj_in.self_of_nhds hp₀.2
    have hpreO : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, atlasCoord φ (ℓ p.1 a p.2) j ∈ O j i :=
      hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hmemO)
    have hW_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p.1 ∈ W :=
      continuous_fst.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hp₀.1)
    have hS_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p ∈ S := by
      filter_upwards [hW_ev, hj_in, hpreO] with p hpW hpj hpO
      exact ⟨hpW, (hA.2.2.2.2.2.2.1 _ j i _ hpj hpO).1⟩
    have hcomp : DifferentiableAt ℂ (fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j)) p₀ :=
      ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hmemO)).comp p₀ hj_diff
    have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) =ᶠ[𝓝 p₀]
        fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j) := by
      filter_upwards [hj_in, hS_ev] with p hpj hpS
      exact (obx1_atlasCoord_trans hA hpj hpS.2).symm
    exact ⟨hS_ev, hcomp.congr_of_eventuallyEq hev⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => (hloc p₀ hp₀).1,
    fun p₀ hp₀ => (hloc p₀ hp₀).2.differentiableWithinAt⟩

private lemma obx1_an_fin3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hOsg : T_holo_osgood) {U : Set E} (hU : IsOpen U)
    {f : E → Fin 3 → ℂ} (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := fun x hx =>
  AnalyticAt.pi fun c => hOsg E U (fun y => f y c) hU
    (fun y hy => (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt
      y (hf y hy)) x hx

private lemma obx1_curveVel_eq_fderiv {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {a : Bool} {i : ι} {x : MPt} {ζ : ℂ} (hx : x ∈ W) (hi : AtlasInChart O (ℓ x a ζ) i) :
    curveVel φ (ℓ x) a ζ i =
      fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (0, 1) := by
  have ⟨hSo, hSd⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol a i
  have hF := (hSd.differentiableAt (hSo.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩)).hasFDerivAt
  have hd := (hF.comp ζ (hasFDerivAt_prodMk_right x ζ)).hasDerivAt.deriv
  change deriv (fun w : ℂ => atlasCoord φ (ℓ x a w) i) ζ = _ at hd
  simpa only [curveVel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hd

private lemma obx1_dirDeriv_eq_fderiv {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {a : Bool} {i : ι} {x : MPt} {ζ : ℂ} (v : MPt)
    (hx : x ∈ W) (hi : AtlasInChart O (ℓ x a ζ) i) :
    deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 =
      fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (v, 0) := by
  have ⟨hSo, hSd⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol a i
  have hF := (hSd.differentiableAt (hSo.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩)).hasFDerivAt
  let L : ℂ →L[ℂ] MPt × ℂ := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).prod 0
  have hg : HasFDerivAt (fun s : ℂ => (x + s • v, ζ)) L 0 := by
    have h1 : HasFDerivAt ((fun _ : ℂ => x) + (fun s : ℂ => id s • v))
        ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 := by
      simpa only [zero_add] using (hasFDerivAt_const x (0 : ℂ)).add
        ((hasFDerivAt_id (0 : ℂ)).smul_const v)
    exact h1.prodMk (hasFDerivAt_const ζ (0 : ℂ))
  have hF0 : HasFDerivAt (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i)
      (fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ))
      (x + (0 : ℂ) • v, ζ) := by simpa only [zero_smul, add_zero] using hF
  have hd := (hF0.comp 0 hg).hasDerivAt.deriv
  change deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 = _ at hd
  have hL1 : L 1 = (v, 0) := by ext <;> simp [L]
  rw [ContinuousLinearMap.comp_apply, hL1] at hd
  exact hd

private lemma obx1_fderiv_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {a : Bool} {i j : ι} {x : MPt} {ζ : ℂ} (w : MPt × ℂ)
    (hx : x ∈ W) (hi : AtlasInChart O (ℓ x a ζ) i) (hj : AtlasInChart O (ℓ x a ζ) j) :
    fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) j) (x, ζ) w =
      (transJac (φ i j) (atlasCoord φ (ℓ x a ζ) i)).mulVec
        (fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) w) := by
  have ⟨hSo_i, hSd_i⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol a i
  have ⟨hSo_j, _⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol a j
  have hFi := (hSd_i.differentiableAt (hSo_i.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩)).hasFDerivAt
  have hmemO := obx1_atlasCoord_mem_O hA hi hj
  have hφ := ((hA.2.2.2.1 i j).differentiableAt ((hA.2.1 i j).1.mem_nhds hmemO)).hasFDerivAt
  have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) j) =ᶠ[𝓝 (x, ζ)]
      fun p : MPt × ℂ => φ i j (atlasCoord φ (ℓ p.1 a p.2) i) := by
    filter_upwards [hSo_i.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩,
      hSo_j.mem_nhds (x := (x, ζ)) ⟨hx, hj⟩] with p hpi hpj
    exact (obx1_atlasCoord_trans hA hpi.2 hpj.2).symm
  rw [((hφ.comp (x, ζ) hFi).congr_of_eventuallyEq hev).fderiv]
  simp only [transJac, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

private lemma obx1_curveVel_p1 {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {x : MPt} {ζ : ℂ} {i : ι} (hx : x ∈ W) (hemb : IsLineEmbedding O φ (ℓ x)) (hζ : ζ ≠ 0)
    (hi : AtlasInChart O (ℓ x false ζ) i) :
    curveVel φ (ℓ x) false ζ i = -(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i := by
  have ⟨hi', _⟩ := obx1_atlasSame_inChart hA
    (hemb.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hi
  have ⟨hSo_t, hSd_t⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol true i
  have hFt : HasDerivAt (fun ξ => atlasCoord φ (ℓ x true ξ) i) (curveVel φ (ℓ x) true ζ⁻¹ i) ζ⁻¹ :=
    ((hSd_t.differentiableAt (hSo_t.mem_nhds (x := (x, ζ⁻¹)) ⟨hx, hi'⟩)).comp ζ⁻¹
      ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i)
      (-(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i) ζ :=
    hFt.scomp ζ (hasDerivAt_inv hζ)
  have hev : (fun w : ℂ => atlasCoord φ (ℓ x false w) i) =ᶠ[𝓝 ζ]
      fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i := by
    have ⟨hSo_f, _⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol false i
    have hc : ContinuousAt (fun w : ℂ => (x, w)) ζ := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (hSo_f.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩),
      isOpen_ne.mem_nhds hζ] with w hw hw0
    exact (obx1_atlasSame_inChart hA
      (hemb.1 false w true w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩)) hw.2).2.symm
  exact (hcomp.congr_of_eventuallyEq hev).deriv

private lemma obx1_dirDeriv_p1 {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    {x : MPt} {ζ : ℂ} {i : ι} (v : MPt)
    (hx : x ∈ W) (hemb : ∀ᶠ y in 𝓝 x, IsLineEmbedding O φ (ℓ y)) (hζ : ζ ≠ 0)
    (hi : AtlasInChart O (ℓ x false ζ) i) :
    deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) false ζ) i) 0 =
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) true ζ⁻¹) i) 0 := by
  have ⟨hSo_f, _⟩ := obx1_isOpen_and_diffOn hA hW_open hℓ_hol false i
  have hcx : ContinuousAt (fun s : ℂ => x + s • v) 0 := by fun_prop
  have hcp : ContinuousAt (fun s : ℂ => (x + s • v, ζ)) 0 := hcx.prodMk continuousAt_const
  have hemb' : {y : MPt | IsLineEmbedding O φ (ℓ y)} ∈ 𝓝 (x + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]; exact hemb
  have hS' : {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 false p.2) i} ∈
      𝓝 (x + (0 : ℂ) • v, ζ) := by
    rw [zero_smul, add_zero]; exact hSo_f.mem_nhds (x := (x, ζ)) ⟨hx, hi⟩
  have hev : (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) false ζ) i) =ᶠ[𝓝 (0 : ℂ)]
      fun s : ℂ => atlasCoord φ (ℓ (x + s • v) true ζ⁻¹) i := by
    filter_upwards [hcp.preimage_mem_nhds hS', hcx.preimage_mem_nhds hemb'] with s hs_in hs_emb
    exact (obx1_atlasSame_inChart hA
      (hs_emb.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hs_in.2).2.symm
  exact hev.deriv_eq

end Obx1Atlas


/-! ### Part C: Modular Construction of `uN`, `uS`, Matching Matrix `Mmat`, and Frame `E₀` -/

/-- Step 1 of OBX-1: build jointly analytic twist `-1` sections `uN, uS` and tangent fields
`w1, w0` on a ball `B₁ ⊆ B₀` around `0`. -/
private theorem obx1_build_uN_uS
    (hOsg : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₀ : ℝ} {u0 : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hr₀_pos : 0 < r₀)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₀ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hemb_B₀ : ∀ x ∈ Metric.ball (0 : MPt) r₀, IsLineEmbedding O φ (ℓ x))
    (hu0_mark : IsOrdinaryMarking O φ ℓ u0) :
    ∃ (r₁ : ℝ) (w1 w0 : FixedTangent.SpinIndex → MPt → MPt)
      (uN uS : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ),
      0 < r₁ ∧ r₁ ≤ r₀ ∧
      (∀ A r, AnalyticOnNhd ℂ (fun x => w1 A x r) (Metric.ball (0 : MPt) r₁)) ∧
      (∀ A r, AnalyticOnNhd ℂ (fun x => w0 A x r) (Metric.ball (0 : MPt) r₁)) ∧
      (∀ A, w1 A 0 = Pi.single (A, (1 : FixedTangent.SpinIndex)) (1 : ℂ)) ∧
      (∀ A, w0 A 0 = Pi.single (A, (0 : FixedTangent.SpinIndex)) (1 : ℂ)) ∧
      (∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uN A p.1 a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
      (∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uS A p.1 a p.2 i)
        {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
      (∀ A, ∀ x ∈ Metric.ball (0 : MPt) r₁,
        IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (uN A x)) ∧
      (∀ A, ∀ x ∈ Metric.ball (0 : MPt) r₁,
        IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (uS A x)) ∧
      (∀ A x a ζ i, x ∈ Metric.ball (0 : MPt) r₁ → AtlasInChart O (ℓ x a ζ) i → ∃ t : ℂ,
        deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w1 A x) a ζ) i) 0 -
          p1LinearCoeff a ζ 1 • uN A x a ζ i = t • curveVel φ (ℓ x) a ζ i) ∧
      (∀ A x a ζ i, x ∈ Metric.ball (0 : MPt) r₁ → AtlasInChart O (ℓ x a ζ) i → ∃ t : ℂ,
        deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w0 A x) a ζ) i) 0 -
          p1LinearCoeff a ζ 0 • uS A x a ζ i = t • curveVel φ (ℓ x) a ζ i) ∧
      (∀ A a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
        uN A 0 a ζ i = u0 A a ζ i + t • curveVel φ (ℓ 0) a ζ i) ∧
      (∀ A a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
        uS A 0 a ζ i = u0 A a ζ i + t • curveVel φ (ℓ 0) a ζ i) := by
  let B₀ : Set MPt := Metric.ball (0 : MPt) r₀
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have h0B₀ : (0 : MPt) ∈ B₀ := Metric.mem_ball_self hr₀_pos
  let F : Bool → ι → MPt × ℂ → Fin 3 → ℂ := fun a i p => atlasCoord φ (ℓ p.1 a p.2) i
  let S_ch : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₀ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS_open : ∀ a i, IsOpen (S_ch a i) := fun a i =>
    (obx1_isOpen_and_diffOn hA hB₀_open hℓ_hol a i).1
  have hF_an : ∀ a i, AnalyticOnNhd ℂ (F a i) (S_ch a i) := fun a i =>
    obx1_an_fin3 hOsg (hS_open a i) (obx1_isOpen_and_diffOn hA hB₀_open hℓ_hol a i).2
  have hvel_eq : ∀ a i x ζ, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i →
      curveVel φ (ℓ x) a ζ i = fderiv ℂ (F a i) (x, ζ) (0, 1) := fun a i x ζ hx hi =>
    obx1_curveVel_eq_fderiv hA hB₀_open hℓ_hol hx hi
  have hdir_eq : ∀ a i x ζ v, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i →
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 =
        fderiv ℂ (F a i) (x, ζ) (v, 0) := fun a i x ζ v hx hi =>
    obx1_dirDeriv_eq_fderiv hA hB₀_open hℓ_hol v hx hi
  have hvel_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => curveVel φ (ℓ p.1) a p.2 i) (S_ch a i) := by
    intro a i p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ => fderiv ℂ (F a i) q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : MPt), (1 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS_open a i).mem_nhds hp) fun q hq =>
      (hvel_eq a i q.1 q.2 hq.1 hq.2).symm)
  have hdir_an : ∀ a i (v : MPt),
      AnalyticOnNhd ℂ
        (fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • v) a p.2) i) 0)
        (S_ch a i) := by
    intro a i v p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ => fderiv ℂ (F a i) q (v, 0)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (v, (0 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS_open a i).mem_nhds hp) fun q hq =>
      (hdir_eq a i q.1 q.2 v hq.1 hq.2).symm)
  have hown_chart : ∀ x ∈ B₀, ∀ a ζ, AtlasInChart O (ℓ x a ζ) (ℓ x a ζ).1 := by
    intro x hx a ζ
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hU : (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := (hA.2.1 _ j).2 hj_in.self_of_nhds
    show (ℓ x a ζ).2 ∈ O (ℓ x a ζ).1 (ℓ x a ζ).1
    rwa [(hA.2.2.1 _).1]
  let eb : FixedTangent.SpinIndex → FixedTangent.SpinIndex → MPt :=
    fun A A' => Pi.single (A, A') (1 : ℂ)
  have heb_mark0 : ∀ A A' a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (s • eb A A') a ζ) i) 0 -
        p1LinearCoeff a ζ A' • u0 A a ζ i = t • curveVel φ (ℓ 0) a ζ i := by
    intro A A' a ζ i hi
    obtain ⟨t, ht⟩ := hu0_mark.2.2 (eb A A') a ζ i hi
    refine ⟨t, ?_⟩
    have hsum : ∑ B, (∑ B', eb A A' (B, B') * p1LinearCoeff a ζ B') • u0 B a ζ i =
        p1LinearCoeff a ζ A' • u0 A a ζ i := by
      rw [Finset.sum_eq_single A]
      · rw [Finset.sum_eq_single A']
        · simp [eb]
        · intro B' _ hB'
          change (Pi.single (A, A') (1 : ℂ) : MPt) (A, B') * p1LinearCoeff a ζ B' = 0
          rw [Pi.single_eq_of_ne (show (A, B') ≠ (A, A') from fun h => hB' (congrArg Prod.snd h)),
            zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro B _ hB
        have hz : ∑ B', eb A A' (B, B') * p1LinearCoeff a ζ B' = 0 :=
          Finset.sum_eq_zero fun B' _ => by
            change (Pi.single (A, A') (1 : ℂ) : MPt) (B, B') * p1LinearCoeff a ζ B' = 0
            rw [Pi.single_eq_of_ne (show (B, B') ≠ (A, A') from fun h => hB (congrArg Prod.fst h)),
              zero_mul]
        rw [hz, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hsum] at ht
  let iN : ι := (ℓ 0 false 0).1
  let iS : ι := (ℓ 0 true 0).1
  have hiN0 : AtlasInChart O (ℓ 0 false 0) iN := hown_chart 0 h0B₀ false 0
  have hiS0 : AtlasInChart O (ℓ 0 true 0) iS := hown_chart 0 h0B₀ true 0
  let AN : MPt → Matrix (Fin 3) (Fin 3) ℂ := fun x =>
    (Matrix.of ![curveVel φ (ℓ x) false 0 iN,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 0) false 0) iN) 0,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 0) false 0) iN) 0]).transpose
  let AS : MPt → Matrix (Fin 3) (Fin 3) ℂ := fun x =>
    (Matrix.of ![curveVel φ (ℓ x) true 0 iS,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 1) true 0) iS) 0,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 1) true 0) iS) 0]).transpose
  have hAN_an : ∀ r c, AnalyticAt ℂ (fun x => AN x r c) 0 := by
    intro r c; have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    fin_cases c
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hvel_an false iN (0, 0) ⟨h0B₀, hiN0⟩).comp
          (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) false p.2 iN)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hdir_an false iN (eb 0 0) (0, 0) ⟨h0B₀, hiN0⟩).comp
          (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb 0 0) false p.2) iN) 0)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hdir_an false iN (eb 1 0) (0, 0) ⟨h0B₀, hiN0⟩).comp
          (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb 1 0) false p.2) iN) 0)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
  have hAS_an : ∀ r c, AnalyticAt ℂ (fun x => AS x r c) 0 := by
    intro r c; have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    fin_cases c
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hvel_an true iS (0, 0) ⟨h0B₀, hiS0⟩).comp
          (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) true p.2 iS)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hdir_an true iS (eb 0 1) (0, 0) ⟨h0B₀, hiS0⟩).comp
          (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb 0 1) true p.2) iS) 0)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
    · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        ((hdir_an true iS (eb 1 1) (0, 0) ⟨h0B₀, hiS0⟩).comp
          (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb 1 1) true p.2) iS) 0)
          (f := fun x : MPt => (x, (0 : ℂ))) hc0)
  have hAN0_det : (AN 0).det ≠ 0 := by
    obtain ⟨t0, ht0⟩ := heb_mark0 0 0 false 0 iN hiN0
    obtain ⟨t1, ht1⟩ := heb_mark0 1 0 false 0 iN hiN0
    have h0eq : deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb 0 0) false 0) iN) 0 =
        u0 0 false 0 iN + t0 • curveVel φ (ℓ 0) false 0 iN := by
      simp only [zero_add, p1LinearCoeff, Bool.false_eq_true, ite_false, ite_true, one_smul] at ht0 ⊢
      exact eq_add_of_sub_eq' ht0
    have h1eq : deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb 1 0) false 0) iN) 0 =
        u0 1 false 0 iN + t1 • curveVel φ (ℓ 0) false 0 iN := by
      simp only [zero_add, p1LinearCoeff, Bool.false_eq_true, ite_false, ite_true, one_smul] at ht1 ⊢
      exact eq_add_of_sub_eq' ht1
    rw [Matrix.det_transpose]; change (Matrix.of ![curveVel φ (ℓ 0) false 0 iN, _, _]).det ≠ 0
    rw [h0eq, h1eq]
    have hdet_eq := obx1_det_add_row0 1 t0 t1
      (curveVel φ (ℓ 0) false 0 iN) (u0 0 false 0 iN) (u0 1 false 0 iN)
    simp only [one_smul] at hdet_eq; rw [hdet_eq]
    exact (obx1_det_ne_zero_iff_li _ _ _).mpr (hu0_mark.2.1 false 0 iN hiN0)
  have hAS0_det : (AS 0).det ≠ 0 := by
    obtain ⟨t0, ht0⟩ := heb_mark0 0 1 true 0 iS hiS0
    obtain ⟨t1, ht1⟩ := heb_mark0 1 1 true 0 iS hiS0
    have h0eq : deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb 0 1) true 0) iS) 0 =
        u0 0 true 0 iS + t0 • curveVel φ (ℓ 0) true 0 iS := by
      simp only [zero_add, p1LinearCoeff, ite_true, one_ne_zero, ite_false, one_smul] at ht0 ⊢
      exact eq_add_of_sub_eq' ht0
    have h1eq : deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb 1 1) true 0) iS) 0 =
        u0 1 true 0 iS + t1 • curveVel φ (ℓ 0) true 0 iS := by
      simp only [zero_add, p1LinearCoeff, ite_true, one_ne_zero, ite_false, one_smul] at ht1 ⊢
      exact eq_add_of_sub_eq' ht1
    rw [Matrix.det_transpose]; change (Matrix.of ![curveVel φ (ℓ 0) true 0 iS, _, _]).det ≠ 0
    rw [h0eq, h1eq]
    have hdet_eq := obx1_det_add_row0 1 t0 t1
      (curveVel φ (ℓ 0) true 0 iS) (u0 0 true 0 iS) (u0 1 true 0 iS)
    simp only [one_smul] at hdet_eq; rw [hdet_eq]
    exact (obx1_det_ne_zero_iff_li _ _ _).mpr (hu0_mark.2.1 true 0 iS hiS0)
  let solN : FixedTangent.SpinIndex → MPt → Fin 3 → ℂ := fun A x =>
    (AN x)⁻¹.mulVec (deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 1) false 0) iN) 0)
  let solS : FixedTangent.SpinIndex → MPt → Fin 3 → ℂ := fun A x =>
    (AS x)⁻¹.mulVec (deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 0) true 0) iS) 0)
  have hsolN_an : ∀ A r, AnalyticAt ℂ (fun x => solN A x r) 0 := fun A r => by
    have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    simp only [solN, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun c _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component AN hAN_an hAN0_det r c).fun_mul
        (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((hdir_an false iN (eb A 1) (0, 0) ⟨h0B₀, hiN0⟩).comp
            (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb A 1) false p.2) iN) 0)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0))
  have hsolS_an : ∀ A r, AnalyticAt ℂ (fun x => solS A x r) 0 := fun A r => by
    have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    simp only [solS, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun c _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component AS hAS_an hAS0_det r c).fun_mul
        (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((hdir_an true iS (eb A 0) (0, 0) ⟨h0B₀, hiS0⟩).comp
            (g := fun p : MPt × ℂ => deriv (fun s : ℂ => atlasCoord φ (ℓ (p.1 + s • eb A 0) true p.2) iS) 0)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0))
  let w1 : FixedTangent.SpinIndex → MPt → MPt := fun A x =>
    eb A 1 - solN A x 1 • eb 0 0 - solN A x 2 • eb 1 0
  let w0 : FixedTangent.SpinIndex → MPt → MPt := fun A x =>
    eb A 0 - solS A x 1 • eb 0 1 - solS A x 2 • eb 1 1
  have hw1_0 : ∀ A, w1 A 0 = eb A 1 := fun A => by
    obtain ⟨tA, htA⟩ := heb_mark0 A 1 false 0 iN hiN0
    simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, one_ne_zero, zero_smul, sub_zero] at htA
    have hmul : (AN 0).mulVec ![tA, 0, 0] =
        deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb A 1) false 0) iN) 0 := by
      ext c
      simp only [AN, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, zero_add]
      rw [mul_comm, ← smul_eq_mul]; exact (congrFun htA c).symm
    have hsol0 : solN A 0 = ![tA, 0, 0] := by
      simp only [solN, ← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAN0_det), Matrix.one_mulVec]
    simp [w1, hsol0]
  have hw0_0 : ∀ A, w0 A 0 = eb A 0 := fun A => by
    obtain ⟨tA, htA⟩ := heb_mark0 A 0 true 0 iS hiS0
    simp only [p1LinearCoeff, ite_true, zero_smul, sub_zero] at htA
    have hmul : (AS 0).mulVec ![tA, 0, 0] =
        deriv (fun s : ℂ => atlasCoord φ (ℓ (0 + s • eb A 0) true 0) iS) 0 := by
      ext c
      simp only [AS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, zero_add]
      rw [mul_comm, ← smul_eq_mul]; exact (congrFun htA c).symm
    have hsol0 : solS A 0 = ![tA, 0, 0] := by
      simp only [solS, ← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAS0_det), Matrix.one_mulVec]
    simp [w0, hsol0]
  let sN : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ := fun A x a ζ i =>
    deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w1 A x) a ζ) i) 0 -
      solN A x 0 • (if a then -ζ ^ 2 else 1) • curveVel φ (ℓ x) a ζ i
  let uN : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ := fun A x a ζ i =>
    if a then sN A x true ζ i
    else if ζ = 0 then deriv (fun w : ℂ => sN A x false w i) 0
    else ζ⁻¹ • sN A x false ζ i
  let sS : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ := fun A x a ζ i =>
    deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w0 A x) a ζ) i) 0 -
      solS A x 0 • (if a then 1 else -ζ ^ 2) • curveVel φ (ℓ x) a ζ i
  let uS : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ := fun A x a ζ i =>
    if a then (if ζ = 0 then deriv (fun w : ℂ => sS A x true w i) 0 else ζ⁻¹ • sS A x true ζ i)
    else sS A x false ζ i
  have hB1_ev : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ B₀ ∧
      AtlasInChart O (ℓ x false 0) iN ∧ AtlasInChart O (ℓ x true 0) iS ∧
      (AN x).det ≠ 0 ∧ (AS x).det ≠ 0 ∧
      (∀ A r, AnalyticAt ℂ (fun y => solN A y r) x) ∧
      (∀ A r, AnalyticAt ℂ (fun y => solS A y r) x) := by
    have hcont0 : ContinuousAt (fun x : MPt => (x, (0 : ℂ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [
      hcont0.preimage_mem_nhds ((hS_open false iN).mem_nhds ⟨h0B₀, hiN0⟩),
      hcont0.preimage_mem_nhds ((hS_open true iS).mem_nhds ⟨h0B₀, hiS0⟩),
      (AnalyticMatrixInverse.analyticAt_det AN hAN_an).continuousAt.eventually_ne hAN0_det,
      (AnalyticMatrixInverse.analyticAt_det AS hAS_an).continuousAt.eventually_ne hAS0_det,
      eventually_all.mpr fun A => eventually_all.mpr fun r => (hsolN_an A r).eventually_analyticAt,
      eventually_all.mpr fun A => eventually_all.mpr fun r => (hsolS_an A r).eventually_analyticAt]
      with x h1 h2 h3 h4 h5 h6
    exact ⟨h1.1, h1.2, h2.2, h3, h4, h5, h6⟩
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hB1_ev
  set r₁ : ℝ := min r₁' r₀
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos hr₀_pos
  have hr₁_le : r₁ ≤ r₀ := min_le_right _ _
  have hr₁_sub : ∀ x ∈ Metric.ball (0 : MPt) r₁, x ∈ B₀ ∧
      AtlasInChart O (ℓ x false 0) iN ∧ AtlasInChart O (ℓ x true 0) iS ∧
      (AN x).det ≠ 0 ∧ (AS x).det ≠ 0 ∧
      (∀ A r, AnalyticAt ℂ (fun y => solN A y r) x) ∧
      (∀ A r, AnalyticAt ℂ (fun y => solS A y r) x) := fun x hx =>
    hr₁'_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
  let B₁ : Set MPt := Metric.ball (0 : MPt) r₁
  have hB₁_sub : B₁ ⊆ B₀ := fun x hx => (hr₁_sub x hx).1
  have h0B₁ : (0 : MPt) ∈ B₁ := Metric.mem_ball_self hr₁_pos
  have hsN_tr : ∀ A x a ζ i j, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
      sN A x a ζ j = (transJac (φ i j) (atlasCoord φ (ℓ x a ζ) i)).mulVec (sN A x a ζ i) := by
    intro A x a ζ i j hx hi hj
    simp only [sN, hdir_eq a i x ζ _ hx hi, hdir_eq a j x ζ _ hx hj,
      hvel_eq a i x ζ hx hi, hvel_eq a j x ζ hx hj, F,
      obx1_fderiv_trans hA hB₀_open hℓ_hol _ hx hi hj, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsS_tr : ∀ A x a ζ i j, x ∈ B₀ → AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
      sS A x a ζ j = (transJac (φ i j) (atlasCoord φ (ℓ x a ζ) i)).mulVec (sS A x a ζ i) := by
    intro A x a ζ i j hx hi hj
    simp only [sS, hdir_eq a i x ζ _ hx hi, hdir_eq a j x ζ _ hx hj,
      hvel_eq a i x ζ hx hi, hvel_eq a j x ζ hx hj, F,
      obx1_fderiv_trans hA hB₀_open hℓ_hol _ hx hi hj, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsN_zero : ∀ A x i, x ∈ B₁ → AtlasInChart O (ℓ x false 0) i → sN A x false 0 i = 0 := by
    intro A x i hx hi
    rw [hsN_tr A x false 0 iN i (hB₁_sub hx) (hr₁_sub x hx).2.1 hi]
    have hz : sN A x false 0 iN = 0 := by
      have hlin : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w1 A x) false 0) iN) 0 =
          deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 1) false 0) iN) 0 -
          solN A x 1 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 0) false 0) iN) 0 -
          solN A x 2 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 0) false 0) iN) 0 := by
        rw [hdir_eq false iN x 0 (w1 A x) (hB₁_sub hx) (hr₁_sub x hx).2.1,
          hdir_eq false iN x 0 (eb A 1) (hB₁_sub hx) (hr₁_sub x hx).2.1,
          hdir_eq false iN x 0 (eb 0 0) (hB₁_sub hx) (hr₁_sub x hx).2.1,
          hdir_eq false iN x 0 (eb 1 0) (hB₁_sub hx) (hr₁_sub x hx).2.1]
        have hw : (w1 A x, (0 : ℂ)) =
            (eb A 1, (0 : ℂ)) - solN A x 1 • (eb 0 0, (0 : ℂ)) - solN A x 2 • (eb 1 0, (0 : ℂ)) := by
          ext <;> simp [w1]
        rw [hw, map_sub, map_sub, map_smul, map_smul]
      have hsolve : (AN x).mulVec (solN A x) =
          deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 1) false 0) iN) 0 := by
        simp only [solN, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr₁_sub x hx).2.2.2.1), Matrix.one_mulVec]
      have hexp : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 1) false 0) iN) 0 =
          solN A x 0 • curveVel φ (ℓ x) false 0 iN +
          solN A x 1 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 0) false 0) iN) 0 +
          solN A x 2 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 0) false 0) iN) 0 := by
        ext r
        have hr := (congrFun hsolve r).symm
        simp only [AN, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        linear_combination hr
      simp only [sN, Bool.false_eq_true, ite_false, one_smul, hlin, hexp]; abel
    rw [hz, Matrix.mulVec_zero]
  have hsS_zero : ∀ A x i, x ∈ B₁ → AtlasInChart O (ℓ x true 0) i → sS A x true 0 i = 0 := by
    intro A x i hx hi
    rw [hsS_tr A x true 0 iS i (hB₁_sub hx) (hr₁_sub x hx).2.2.1 hi]
    have hz : sS A x true 0 iS = 0 := by
      have hlin : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w0 A x) true 0) iS) 0 =
          deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 0) true 0) iS) 0 -
          solS A x 1 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 1) true 0) iS) 0 -
          solS A x 2 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 1) true 0) iS) 0 := by
        rw [hdir_eq true iS x 0 (w0 A x) (hB₁_sub hx) (hr₁_sub x hx).2.2.1,
          hdir_eq true iS x 0 (eb A 0) (hB₁_sub hx) (hr₁_sub x hx).2.2.1,
          hdir_eq true iS x 0 (eb 0 1) (hB₁_sub hx) (hr₁_sub x hx).2.2.1,
          hdir_eq true iS x 0 (eb 1 1) (hB₁_sub hx) (hr₁_sub x hx).2.2.1]
        have hw : (w0 A x, (0 : ℂ)) =
            (eb A 0, (0 : ℂ)) - solS A x 1 • (eb 0 1, (0 : ℂ)) - solS A x 2 • (eb 1 1, (0 : ℂ)) := by
          ext <;> simp [w0]
        rw [hw, map_sub, map_sub, map_smul, map_smul]
      have hsolve : (AS x).mulVec (solS A x) =
          deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 0) true 0) iS) 0 := by
        simp only [solS, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr₁_sub x hx).2.2.2.2.1), Matrix.one_mulVec]
      have hexp : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb A 0) true 0) iS) 0 =
          solS A x 0 • curveVel φ (ℓ x) true 0 iS +
          solS A x 1 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 0 1) true 0) iS) 0 +
          solS A x 2 • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • eb 1 1) true 0) iS) 0 := by
        ext r
        have hr := (congrFun hsolve r).symm
        simp only [AS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        linear_combination hr
      simp only [sS, ite_true, one_smul, hlin, hexp]; abel
    rw [hz, Matrix.mulVec_zero]
  let S1 : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS1_open : ∀ a i, IsOpen (S1 a i) := fun a i => by
    have heq : S1 a i = (B₁ ×ˢ Set.univ) ∩ S_ch a i := by
      ext ⟨x, ζ⟩
      exact ⟨fun h => ⟨⟨h.1, trivial⟩, hB₁_sub h.1, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
    rw [heq]; exact (Metric.isOpen_ball.prod isOpen_univ).inter (hS_open a i)
  have hsN_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => sN A p.1 a p.2 i) (S1 a i) := by
    intro A a i p hp
    have hpS : p ∈ S_ch a i := ⟨hB₁_sub hp.1, hp.2⟩
    have hsol_p := (hr₁_sub p.1 hp.1).2.2.2.2.2.1 A
    have hdir_lin : (fun q : MPt × ℂ =>
        deriv (fun s : ℂ => atlasCoord φ (ℓ (q.1 + s • w1 A q.1) a q.2) i) 0) =ᶠ[𝓝 p]
        fun q : MPt × ℂ => fderiv ℂ (F a i) q (eb A 1, 0) -
          solN A q.1 1 • fderiv ℂ (F a i) q (eb 0 0, 0) -
          solN A q.1 2 • fderiv ℂ (F a i) q (eb 1 0, 0) := by
      filter_upwards [(hS_open a i).mem_nhds hpS] with q hq
      rw [hdir_eq a i q.1 q.2 (w1 A q.1) hq.1 hq.2]
      have hw : (w1 A q.1, (0 : ℂ)) =
          (eb A 1, (0 : ℂ)) - solN A q.1 1 • (eb 0 0, (0 : ℂ)) - solN A q.1 2 • (eb 1 0, (0 : ℂ)) := by
        ext <;> simp [w1]
      rw [hw, map_sub, map_sub, map_smul, map_smul]
    have hfd_an : ∀ v : MPt, AnalyticAt ℂ (fun q : MPt × ℂ => fderiv ℂ (F a i) q (v, 0)) p :=
      fun v => ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (v, (0 : ℂ))).analyticAt _).comp
        (hF_an a i p hpS).fderiv
    have hcoef : AnalyticAt ℂ (fun q : MPt × ℂ => (if a then -q.2 ^ 2 else (1 : ℂ))) p := by
      cases a
      · exact analyticAt_const
      · exact ((analyticAt_const (v := (-1 : ℂ))).fun_mul
          ((analyticAt_snd (p := p)).fun_mul (analyticAt_snd (p := p)))).congr
            (Filter.Eventually.of_forall fun q => by simp only [ite_true]; ring)
    exact ((((hfd_an (eb A 1)).sub (((hsol_p 1).comp analyticAt_fst).smul (hfd_an (eb 0 0)))).sub
      (((hsol_p 2).comp analyticAt_fst).smul (hfd_an (eb 1 0)))).congr hdir_lin.symm).sub
      (((hsol_p 0).comp analyticAt_fst).smul (hcoef.smul (hvel_an a i p hpS)))
  have hsS_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => sS A p.1 a p.2 i) (S1 a i) := by
    intro A a i p hp
    have hpS : p ∈ S_ch a i := ⟨hB₁_sub hp.1, hp.2⟩
    have hsol_p := (hr₁_sub p.1 hp.1).2.2.2.2.2.2 A
    have hdir_lin : (fun q : MPt × ℂ =>
        deriv (fun s : ℂ => atlasCoord φ (ℓ (q.1 + s • w0 A q.1) a q.2) i) 0) =ᶠ[𝓝 p]
        fun q : MPt × ℂ => fderiv ℂ (F a i) q (eb A 0, 0) -
          solS A q.1 1 • fderiv ℂ (F a i) q (eb 0 1, 0) -
          solS A q.1 2 • fderiv ℂ (F a i) q (eb 1 1, 0) := by
      filter_upwards [(hS_open a i).mem_nhds hpS] with q hq
      rw [hdir_eq a i q.1 q.2 (w0 A q.1) hq.1 hq.2]
      have hw : (w0 A q.1, (0 : ℂ)) =
          (eb A 0, (0 : ℂ)) - solS A q.1 1 • (eb 0 1, (0 : ℂ)) - solS A q.1 2 • (eb 1 1, (0 : ℂ)) := by
        ext <;> simp [w0]
      rw [hw, map_sub, map_sub, map_smul, map_smul]
    have hfd_an : ∀ v : MPt, AnalyticAt ℂ (fun q : MPt × ℂ => fderiv ℂ (F a i) q (v, 0)) p :=
      fun v => ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (v, (0 : ℂ))).analyticAt _).comp
        (hF_an a i p hpS).fderiv
    have hcoef : AnalyticAt ℂ (fun q : MPt × ℂ => (if a then (1 : ℂ) else -q.2 ^ 2)) p := by
      cases a
      · exact ((analyticAt_const (v := (-1 : ℂ))).fun_mul
          ((analyticAt_snd (p := p)).fun_mul (analyticAt_snd (p := p)))).congr
            (Filter.Eventually.of_forall fun q => by simp only [Bool.false_eq_true, ite_false]; ring)
      · exact analyticAt_const
    exact ((((hfd_an (eb A 0)).sub (((hsol_p 1).comp analyticAt_fst).smul (hfd_an (eb 0 1)))).sub
      (((hsol_p 2).comp analyticAt_fst).smul (hfd_an (eb 1 1)))).congr hdir_lin.symm).sub
      (((hsol_p 0).comp analyticAt_fst).smul (hcoef.smul (hvel_an a i p hpS)))
  have huN_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uN A p.1 a p.2 i) (S1 a i) := by
    intro A a i p hp
    cases a
    · by_cases hζ : p.2 = 0
      · rcases p with ⟨x, ζ⟩; simp only at hζ; subst hζ
        refine AnalyticAt.pi fun c => ?_
        have hcomp := ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          (hsN_an A false i (x, 0) hp)
        have h0ev : ∀ᶠ y in 𝓝 x, sN A y false 0 i c = 0 := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
            ((hS1_open false i).mem_nhds hp)] with y hy
          rw [hsN_zero A y i hy.1 hy.2]; rfl
        refine (obx1_weierstrass_div_zeta hcomp h0ev).congr ?_
        filter_upwards [(hS1_open false i).mem_nhds hp] with ⟨qx, qζ⟩ hq
        change (if qζ = 0 then deriv (fun w : ℂ => sN A qx false w i c) 0
          else qζ⁻¹ * sN A qx false qζ i c) =
          (if qζ = 0 then deriv (fun w : ℂ => sN A qx false w i) 0
          else qζ⁻¹ • sN A qx false qζ i) c
        split_ifs with hq2
        · subst hq2
          have hd : HasDerivAt (fun w : ℂ => sN A qx false w i)
              (deriv (fun w : ℂ => sN A qx false w i) 0) 0 :=
            ((hsN_an A false i (qx, 0) hq).differentiableAt.comp 0
              ((differentiableAt_const qx).prodMk differentiableAt_id)).hasDerivAt
          have hc : HasDerivAt (fun w : ℂ => sN A qx false w i c)
              (deriv (fun w : ℂ => sN A qx false w i) 0 c) 0 :=
            (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
          exact hc.deriv
        · rfl
      · refine (((analyticAt_snd (p := p)).inv hζ).smul (hsN_an A false i p hp)).congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually_ne hζ] with q hq
        simp [uN, hq]
    · simpa only [uN, ite_true] using hsN_an A true i p hp
  have huS_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uS A p.1 a p.2 i) (S1 a i) := by
    intro A a i p hp
    cases a
    · simpa only [uS, Bool.false_eq_true, ite_false] using hsS_an A false i p hp
    · by_cases hζ : p.2 = 0
      · rcases p with ⟨x, ζ⟩; simp only at hζ; subst hζ
        refine AnalyticAt.pi fun c => ?_
        have hcomp := ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          (hsS_an A true i (x, 0) hp)
        have h0ev : ∀ᶠ y in 𝓝 x, sS A y true 0 i c = 0 := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
            ((hS1_open true i).mem_nhds hp)] with y hy
          rw [hsS_zero A y i hy.1 hy.2]; rfl
        refine (obx1_weierstrass_div_zeta hcomp h0ev).congr ?_
        filter_upwards [(hS1_open true i).mem_nhds hp] with ⟨qx, qζ⟩ hq
        change (if qζ = 0 then deriv (fun w : ℂ => sS A qx true w i c) 0
          else qζ⁻¹ * sS A qx true qζ i c) =
          (if qζ = 0 then deriv (fun w : ℂ => sS A qx true w i) 0
          else qζ⁻¹ • sS A qx true qζ i) c
        split_ifs with hq2
        · subst hq2
          have hd : HasDerivAt (fun w : ℂ => sS A qx true w i)
              (deriv (fun w : ℂ => sS A qx true w i) 0) 0 :=
            ((hsS_an A true i (qx, 0) hq).differentiableAt.comp 0
              ((differentiableAt_const qx).prodMk differentiableAt_id)).hasDerivAt
          have hc : HasDerivAt (fun w : ℂ => sS A qx true w i c)
              (deriv (fun w : ℂ => sS A qx true w i) 0 c) 0 :=
            (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
          exact hc.deriv
        · rfl
      · refine (((analyticAt_snd (p := p)).inv hζ).smul (hsS_an A true i p hp)).congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually_ne hζ] with q hq
        simp [uS, hq]
  have htr_at0 : ∀ (b : Bool) (x : MPt) (i j : ι) (u : ℂ → ι → Fin 3 → ℂ),
      x ∈ B₁ → AtlasInChart O (ℓ x b 0) i → AtlasInChart O (ℓ x b 0) j →
      ContinuousAt (fun w => u w i) 0 → ContinuousAt (fun w => u w j) 0 →
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), AtlasInChart O (ℓ x b w) i → AtlasInChart O (ℓ x b w) j →
        u w j = (transJac (φ i j) (atlasCoord φ (ℓ x b w) i)).mulVec (u w i)) →
      u 0 j = (transJac (φ i j) (atlasCoord φ (ℓ x b 0) i)).mulVec (u 0 i) := by
    intro b x i j u hx hi hj hui huj hpunc
    have hF_an_w : AnalyticAt ℂ (fun w : ℂ => atlasCoord φ (ℓ x b w) i) 0 :=
      (hF_an b i (x, 0) ⟨hB₁_sub hx, hi⟩).comp
        (g := fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 b p.2) i)
        (f := fun w : ℂ => (x, w)) (analyticAt_const.prod analyticAt_id)
    have hφ_an : AnalyticAt ℂ (φ i j) (atlasCoord φ (ℓ x b 0) i) :=
      obx1_an_fin3 hOsg (hA.2.1 i j).1 (hA.2.2.2.1 i j) _ (obx1_atlasCoord_mem_O hA hi hj)
    have hL_an : AnalyticAt ℂ (fun w : ℂ => fderiv ℂ (φ i j) (atlasCoord φ (ℓ x b w) i)) 0 :=
      hφ_an.fderiv.comp (g := fderiv ℂ (φ i j)) (f := fun w : ℂ => atlasCoord φ (ℓ x b w) i) hF_an_w
    have h2 : ContinuousAt (fun w : ℂ =>
        (transJac (φ i j) (atlasCoord φ (ℓ x b w) i)).mulVec (u w i)) 0 := by
      refine continuousAt_pi.mpr fun r => ?_
      simp only [Matrix.mulVec, dotProduct, transJac, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      refine obx1_contAt_sum _ _ fun c _ => ContinuousAt.mul ?_
        ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).continuous.continuousAt.comp hui)
      exact (((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (Pi.single c (1 : ℂ) : Fin 3 → ℂ)).analyticAt _).comp
          hL_an)).continuousAt
    have heq : (fun w => u w j) =ᶠ[𝓝[≠] (0 : ℂ)] fun w =>
        (transJac (φ i j) (atlasCoord φ (ℓ x b w) i)).mulVec (u w i) := by
      have hc : ContinuousAt (fun w : ℂ => (x, w)) 0 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [
        eventually_nhdsWithin_of_eventually_nhds (hc.preimage_mem_nhds ((hS1_open b i).mem_nhds ⟨hx, hi⟩)),
        eventually_nhdsWithin_of_eventually_nhds (hc.preimage_mem_nhds ((hS1_open b j).mem_nhds ⟨hx, hj⟩)),
        hpunc] with w hwi hwj hpw
      exact hpw hwi.2 hwj.2
    exact tendsto_nhds_unique (huj.tendsto.mono_left nhdsWithin_le_nhds)
      ((h2.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  have hw1_mod : ∀ A x a ζ i, x ∈ B₁ → AtlasInChart O (ℓ x a ζ) i → ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w1 A x) a ζ) i) 0 -
        p1LinearCoeff a ζ 1 • uN A x a ζ i = t • curveVel φ (ℓ x) a ζ i := by
    intro A x a ζ i hx hi
    cases a
    · by_cases hζ : ζ = 0
      · subst hζ
        have h0 := hsN_zero A x i hx hi
        simp only [sN, Bool.false_eq_true, ite_false, one_smul, sub_eq_zero] at h0
        refine ⟨solN A x 0, ?_⟩
        simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, one_ne_zero, zero_smul, sub_zero]
        exact h0
      · refine ⟨solN A x 0, ?_⟩
        ext c
        simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, one_ne_zero, uN, hζ, sN,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hζ]; ring
    · refine ⟨-solN A x 0 * ζ ^ 2, ?_⟩
      simp only [p1LinearCoeff, ite_true, one_ne_zero, ite_false, one_smul, uN, sN, smul_smul]
      ext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw0_mod : ∀ A x a ζ i, x ∈ B₁ → AtlasInChart O (ℓ x a ζ) i → ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • w0 A x) a ζ) i) 0 -
        p1LinearCoeff a ζ 0 • uS A x a ζ i = t • curveVel φ (ℓ x) a ζ i := by
    intro A x a ζ i hx hi
    cases a
    · refine ⟨-solS A x 0 * ζ ^ 2, ?_⟩
      simp only [p1LinearCoeff, Bool.false_eq_true, ite_false, ite_true, one_smul, uS, sS, smul_smul]
      ext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · by_cases hζ : ζ = 0
      · subst hζ
        have h0 := hsS_zero A x i hx hi
        simp only [sS, ite_true, one_smul, sub_eq_zero] at h0
        refine ⟨solS A x 0, ?_⟩
        simp only [p1LinearCoeff, ite_true, zero_smul, sub_zero]; exact h0
      · refine ⟨solS A x 0, ?_⟩
        ext c
        simp only [p1LinearCoeff, ite_true, uS, hζ, ite_false, sS,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hζ]; ring
  refine ⟨r₁, w1, w0, uN, uS, hr₁_pos, hr₁_le, ?_, ?_, hw1_0, hw0_0, huN_an, huS_an,
    ?_, ?_, hw1_mod, hw0_mod, ?_, ?_⟩
  · intro A r x hx
    have hsol := (hr₁_sub x hx).2.2.2.2.2.1 A
    simp only [w1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (analyticAt_const.sub ((hsol 1).mul analyticAt_const)).sub ((hsol 2).mul analyticAt_const)
  · intro A r x hx
    have hsol := (hr₁_sub x hx).2.2.2.2.2.2 A
    simp only [w0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (analyticAt_const.sub ((hsol 1).mul analyticAt_const)).sub ((hsol 2).mul analyticAt_const)
  · intro A x hx
    refine ⟨fun a i ζ hζ => ((huN_an A a i (x, ζ) ⟨hx, hζ⟩).differentiableAt.comp ζ
        ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt, ?_, ?_⟩
    · intro a ζ i j hi hj
      cases a
      · by_cases hζ : ζ = 0
        · subst hζ
          exact htr_at0 false x i j (fun w k => uN A x false w k) hx hi hj
            ((huN_an A false i (x, 0) ⟨hx, hi⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
            ((huN_an A false j (x, 0) ⟨hx, hj⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
            (by filter_upwards [self_mem_nhdsWithin] with w hw hwi hwj
                have hw0 : w ≠ 0 := hw
                simp only [uN, Bool.false_eq_true, ite_false, hw0]
                rw [hsN_tr A x false w i j (hB₁_sub hx) hwi hwj, Matrix.mulVec_smul])
        · simp only [uN, Bool.false_eq_true, ite_false, hζ]
          rw [hsN_tr A x false ζ i j (hB₁_sub hx) hi hj, Matrix.mulVec_smul]
      · simp only [uN, ite_true]; exact hsN_tr A x true ζ i j (hB₁_sub hx) hi hj
    · intro ζ i hζ hi _hi'
      simp only [uN, Bool.false_eq_true, ite_false, ite_true, hζ, zpow_neg_one]
      congr 1
      have hd_eq := obx1_dirDeriv_p1 hA hB₀_open hℓ_hol (w1 A x) (hB₁_sub hx)
        (Filter.eventually_of_mem (hB₀_open.mem_nhds (hB₁_sub hx)) hemb_B₀) hζ hi
      have hv_eq := obx1_curveVel_p1 hA hB₀_open hℓ_hol (hB₁_sub hx) (hemb_B₀ x (hB₁_sub hx)) hζ hi
      simp only [sN, Bool.false_eq_true, ite_false, ite_true, hd_eq, hv_eq, smul_smul]
      congr 2; field_simp [hζ]
  · intro A x hx
    refine ⟨fun a i ζ hζ => ((huS_an A a i (x, ζ) ⟨hx, hζ⟩).differentiableAt.comp ζ
        ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt, ?_, ?_⟩
    · intro a ζ i j hi hj
      cases a
      · simp only [uS, Bool.false_eq_true, ite_false]; exact hsS_tr A x false ζ i j (hB₁_sub hx) hi hj
      · by_cases hζ : ζ = 0
        · subst hζ
          exact htr_at0 true x i j (fun w k => uS A x true w k) hx hi hj
            ((huS_an A true i (x, 0) ⟨hx, hi⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
            ((huS_an A true j (x, 0) ⟨hx, hj⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
            (by filter_upwards [self_mem_nhdsWithin] with w hw hwi hwj
                have hw0 : w ≠ 0 := hw
                simp only [uS, ite_true, hw0, ite_false]
                rw [hsS_tr A x true w i j (hB₁_sub hx) hwi hwj, Matrix.mulVec_smul])
        · simp only [uS, ite_true, hζ, ite_false]
          rw [hsS_tr A x true ζ i j (hB₁_sub hx) hi hj, Matrix.mulVec_smul]
    · intro ζ i hζ hi _hi'
      have hζinv : ζ⁻¹ ≠ 0 := inv_ne_zero hζ
      simp only [uS, Bool.false_eq_true, ite_false, ite_true, hζinv, zpow_neg_one,
        smul_smul, inv_inv, inv_mul_cancel₀ hζ, one_smul]
      have hd_eq := obx1_dirDeriv_p1 hA hB₀_open hℓ_hol (w0 A x) (hB₁_sub hx)
        (Filter.eventually_of_mem (hB₀_open.mem_nhds (hB₁_sub hx)) hemb_B₀) hζ hi
      have hv_eq := obx1_curveVel_p1 hA hB₀_open hℓ_hol (hB₁_sub hx) (hemb_B₀ x (hB₁_sub hx)) hζ hi
      simp only [sS, Bool.false_eq_true, ite_false, ite_true, hd_eq, hv_eq, smul_smul]
      congr 2; field_simp [hζ]
  · intro A a ζ i hi
    have hne : ∀ b w, AtlasInChart O (ℓ 0 b w) i → p1LinearCoeff b w 1 ≠ 0 → ∃ t : ℂ,
        uN A 0 b w i = u0 A b w i + t • curveVel φ (ℓ 0) b w i := by
      intro b w hwi hpne
      obtain ⟨t1, ht1⟩ := hw1_mod A 0 b w i h0B₁ hwi
      obtain ⟨t0, ht0⟩ := heb_mark0 A 1 b w i hwi
      rw [hw1_0 A] at ht1; simp only [zero_add] at ht1
      refine ⟨(p1LinearCoeff b w 1)⁻¹ * (t0 - t1), ?_⟩
      have hdiff : p1LinearCoeff b w 1 • (uN A 0 b w i - u0 A b w i) =
          (t0 - t1) • curveVel φ (ℓ 0) b w i := by
        ext c; have h1 := congrFun ht1 c; have h2 := congrFun ht0 c
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h2 - h1
      have hsc := congrArg (fun v => (p1LinearCoeff b w 1)⁻¹ • v) hdiff
      simp only [smul_smul, inv_mul_cancel₀ hpne, one_smul] at hsc
      exact eq_add_of_sub_eq' hsc
    cases a
    · by_cases hζ : ζ = 0
      · subst hζ
        have hc : ContinuousAt (fun w : ℂ => ((0 : MPt), w)) 0 := continuousAt_const.prodMk continuousAt_id
        have hS_nhds : {w : ℂ | AtlasInChart O (ℓ 0 false w) i} ∈ 𝓝 (0 : ℂ) :=
          Filter.mem_of_superset (hc.preimage_mem_nhds ((hS_open false i).mem_nhds ⟨h0B₀, hi⟩)) fun w hw => hw.2
        have hres := obx1_mod_vel_at_zero A
          (fun w => curveVel φ (ℓ 0) false w i) (fun w => u0 0 false w i) (fun w => u0 1 false w i)
          (fun w => uN A 0 false w i)
          ((hvel_an false i (0, 0) ⟨h0B₀, hi⟩).continuousAt.comp hc)
          (((hu0_mark.1 0).1 false i).continuousOn.continuousAt hS_nhds)
          (((hu0_mark.1 1).1 false i).continuousOn.continuousAt hS_nhds)
          ((huN_an A false i (0, 0) ⟨h0B₁, hi⟩).continuousAt.comp hc)
          (Filter.eventually_of_mem hS_nhds fun w hw => hu0_mark.2.1 false w i hw)
          (by filter_upwards [eventually_nhdsWithin_of_eventually_nhds hS_nhds, self_mem_nhdsWithin]
                with w hw hw0
              have ⟨tw, htw⟩ := hne false w hw (by simpa [p1LinearCoeff] using hw0)
              refine ⟨tw, ?_⟩; fin_cases A <;> simpa using htw)
        fin_cases A <;> simpa using hres
      · exact hne false ζ hi (by simpa [p1LinearCoeff] using hζ)
    · exact hne true ζ hi (by simp [p1LinearCoeff])
  · intro A a ζ i hi
    have hne : ∀ b w, AtlasInChart O (ℓ 0 b w) i → p1LinearCoeff b w 0 ≠ 0 → ∃ t : ℂ,
        uS A 0 b w i = u0 A b w i + t • curveVel φ (ℓ 0) b w i := by
      intro b w hwi hpne
      obtain ⟨t1, ht1⟩ := hw0_mod A 0 b w i h0B₁ hwi
      obtain ⟨t0, ht0⟩ := heb_mark0 A 0 b w i hwi
      rw [hw0_0 A] at ht1; simp only [zero_add] at ht1
      refine ⟨(p1LinearCoeff b w 0)⁻¹ * (t0 - t1), ?_⟩
      have hdiff : p1LinearCoeff b w 0 • (uS A 0 b w i - u0 A b w i) =
          (t0 - t1) • curveVel φ (ℓ 0) b w i := by
        ext c; have h1 := congrFun ht1 c; have h2 := congrFun ht0 c
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h2 - h1
      have hsc := congrArg (fun v => (p1LinearCoeff b w 0)⁻¹ • v) hdiff
      simp only [smul_smul, inv_mul_cancel₀ hpne, one_smul] at hsc
      exact eq_add_of_sub_eq' hsc
    cases a
    · exact hne false ζ hi (by simp [p1LinearCoeff])
    · by_cases hζ : ζ = 0
      · subst hζ
        have hc : ContinuousAt (fun w : ℂ => ((0 : MPt), w)) 0 := continuousAt_const.prodMk continuousAt_id
        have hS_nhds : {w : ℂ | AtlasInChart O (ℓ 0 true w) i} ∈ 𝓝 (0 : ℂ) :=
          Filter.mem_of_superset (hc.preimage_mem_nhds ((hS_open true i).mem_nhds ⟨h0B₀, hi⟩)) fun w hw => hw.2
        have hres := obx1_mod_vel_at_zero A
          (fun w => curveVel φ (ℓ 0) true w i) (fun w => u0 0 true w i) (fun w => u0 1 true w i)
          (fun w => uS A 0 true w i)
          ((hvel_an true i (0, 0) ⟨h0B₀, hi⟩).continuousAt.comp hc)
          (((hu0_mark.1 0).1 true i).continuousOn.continuousAt hS_nhds)
          (((hu0_mark.1 1).1 true i).continuousOn.continuousAt hS_nhds)
          ((huS_an A true i (0, 0) ⟨h0B₁, hi⟩).continuousAt.comp hc)
          (Filter.eventually_of_mem hS_nhds fun w hw => hu0_mark.2.1 true w i hw)
          (by filter_upwards [eventually_nhdsWithin_of_eventually_nhds hS_nhds, self_mem_nhdsWithin]
                with w hw hw0
              have ⟨tw, htw⟩ := hne true w hw (by simpa [p1LinearCoeff] using hw0)
              refine ⟨tw, ?_⟩; fin_cases A <;> simpa using htw)
        fin_cases A <;> simpa using hres
      · exact hne true ζ hi (by simpa [p1LinearCoeff] using hζ)

/-- Step 2a of OBX-1: prove uniform linear independence of `(curveVel, uN 0, uN 1)` on a smaller
ball `Metric.ball 0 r₂_pre ⊆ Metric.ball 0 r₁`. -/
private theorem obx1_build_li_radius
    (hOsg : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₁ : ℝ} {u0 : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {uN : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hr₁_pos : 0 < r₁)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₁ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hemb_B₁ : ∀ x ∈ Metric.ball (0 : MPt) r₁, IsLineEmbedding O φ (ℓ x))
    (hu0_mark : IsOrdinaryMarking O φ ℓ u0)
    (huN_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uN A p.1 a p.2 i)
      {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i})
    (huN_sec : ∀ A, ∀ x ∈ Metric.ball (0 : MPt) r₁,
      IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (uN A x))
    (huN0_mod : ∀ A a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
      uN A 0 a ζ i = u0 A a ζ i + t • curveVel φ (ℓ 0) a ζ i) :
    ∃ r₂_pre : ℝ, 0 < r₂_pre ∧ r₂_pre ≤ r₁ ∧
      (∀ x ∈ Metric.ball (0 : MPt) r₂_pre, AtlasInChart O (ℓ x false 0) (ℓ 0 false 0).1) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r₂_pre, ∀ a ζ j, AtlasInChart O (ℓ x a ζ) j →
        (Matrix.of ![curveVel φ (ℓ x) a ζ j, uN 0 x a ζ j, uN 1 x a ζ j]).det ≠ 0) := by
  let B₁ : Set MPt := Metric.ball (0 : MPt) r₁
  have hB₁_open : IsOpen B₁ := Metric.isOpen_ball
  have h0B₁ : (0 : MPt) ∈ B₁ := Metric.mem_ball_self hr₁_pos
  let S1 : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS1_open : ∀ a i, IsOpen (S1 a i) := fun a i =>
    (obx1_isOpen_and_diffOn hA hB₁_open hℓ_hol a i).1
  have hF_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (S1 a i) :=
    fun a i => obx1_an_fin3 hOsg (hS1_open a i) (obx1_isOpen_and_diffOn hA hB₁_open hℓ_hol a i).2
  have hvel_eq : ∀ a i x ζ, x ∈ B₁ → AtlasInChart O (ℓ x a ζ) i →
      curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (0, 1) :=
    fun a i x ζ hx hi => obx1_curveVel_eq_fderiv hA hB₁_open hℓ_hol hx hi
  have hvel_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => curveVel φ (ℓ p.1) a p.2 i) (S1 a i) := by
    intro a i p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ =>
        fderiv ℂ (fun r : MPt × ℂ => atlasCoord φ (ℓ r.1 a r.2) i) q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : MPt), (1 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS1_open a i).mem_nhds hp) fun q hq =>
      (hvel_eq a i q.1 q.2 hq.1 hq.2).symm)
  have hown_chart : ∀ x ∈ B₁, ∀ a ζ, AtlasInChart O (ℓ x a ζ) (ℓ x a ζ).1 := by
    intro x hx a ζ
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hU : (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := (hA.2.1 _ j).2 hj_in.self_of_nhds
    show (ℓ x a ζ).2 ∈ O (ℓ x a ζ).1 (ℓ x a ζ).1
    rwa [(hA.2.2.1 _).1]
  have hli_tube : ∀ a : Bool, ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
        x ∈ B₁ ∧ ∃ i : ι, AtlasInChart O (ℓ x a ζ) i ∧
          (Matrix.of ![curveVel φ (ℓ x) a ζ i, uN 0 x a ζ i, uN 1 x a ζ i]).det ≠ 0 := by
    intro a
    refine obx1_compact_tube_ball (isCompact_closedBall (0 : ℂ) 1) fun ζ₀ _ => ?_
    let i₀ := (ℓ 0 a ζ₀).1
    have hi₀ : AtlasInChart O (ℓ 0 a ζ₀) i₀ := hown_chart 0 h0B₁ a ζ₀
    have hdet0 : (Matrix.of ![curveVel φ (ℓ 0) a ζ₀ i₀, uN 0 0 a ζ₀ i₀, uN 1 0 a ζ₀ i₀]).det ≠ 0 := by
      obtain ⟨t0, ht0⟩ := huN0_mod 0 a ζ₀ i₀ hi₀
      obtain ⟨t1, ht1⟩ := huN0_mod 1 a ζ₀ i₀ hi₀
      rw [ht0, ht1]
      have heq := obx1_det_add_row0 1 t0 t1
        (curveVel φ (ℓ 0) a ζ₀ i₀) (u0 0 a ζ₀ i₀) (u0 1 a ζ₀ i₀)
      simp only [one_smul] at heq; rw [heq]
      exact (obx1_det_ne_zero_iff_li _ _ _).mpr (hu0_mark.2.1 a ζ₀ i₀ hi₀)
    have hdet_an : AnalyticAt ℂ (fun p : MPt × ℂ =>
        (Matrix.of ![curveVel φ (ℓ p.1) a p.2 i₀, uN 0 p.1 a p.2 i₀, uN 1 p.1 a p.2 i₀]).det)
        (0, ζ₀) :=
      obx1_analyticAt_det3 (hvel_an a i₀ (0, ζ₀) ⟨h0B₁, hi₀⟩)
        (huN_an 0 a i₀ (0, ζ₀) ⟨h0B₁, hi₀⟩) (huN_an 1 a i₀ (0, ζ₀) ⟨h0B₁, hi₀⟩)
    have hev_li : ∀ᶠ p : MPt × ℂ in 𝓝 (0, ζ₀), p ∈ S1 a i₀ ∧
        (Matrix.of ![curveVel φ (ℓ p.1) a p.2 i₀, uN 0 p.1 a p.2 i₀, uN 1 p.1 a p.2 i₀]).det ≠ 0 := by
      filter_upwards [(hS1_open a i₀).mem_nhds ⟨h0B₁, hi₀⟩,
        hdet_an.continuousAt.eventually_ne hdet0] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_li
    refine ⟨ρ, hρ_pos, ρ, hρ_pos, fun x hx ζ hζ => ?_⟩
    have hp : (x, ζ) ∈ Metric.ball ((0 : MPt), ζ₀) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hζ)
    have ⟨hpS1, hdet⟩ := hρ_sub hp
    exact ⟨hpS1.1, i₀, hpS1.2, hdet⟩
  obtain ⟨ρ_f, hρf_pos, hρf⟩ := hli_tube false
  obtain ⟨ρ_t, hρt_pos, hρt⟩ := hli_tube true
  let iN : ι := (ℓ 0 false 0).1
  have hiN0 : AtlasInChart O (ℓ 0 false 0) iN := hown_chart 0 h0B₁ false 0
  have hiN_ev : ∀ᶠ x in 𝓝 (0 : MPt), (x, (0 : ℂ)) ∈ S1 false iN :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      ((hS1_open false iN).mem_nhds ⟨h0B₁, hiN0⟩)
  obtain ⟨ρ_iN, hρiN_pos, hρiN_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hiN_ev
  set r₂_pre : ℝ := min r₁ (min ρ_iN (min ρ_f ρ_t))
  have hr₂_pre_pos : 0 < r₂_pre := lt_min hr₁_pos (lt_min hρiN_pos (lt_min hρf_pos hρt_pos))
  have hpre_sub1 : Metric.ball (0 : MPt) r₂_pre ⊆ B₁ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨r₂_pre, hr₂_pre_pos, min_le_left _ _, fun x hx =>
    (hρiN_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)).2, ?_⟩
  intro x hx a ζ j hj
  have hxB1 : x ∈ B₁ := hpre_sub1 hx
  have hchart : ∀ b w k, AtlasInChart O (ℓ x b w) k →
      (∃ i, AtlasInChart O (ℓ x b w) i ∧
        (Matrix.of ![curveVel φ (ℓ x) b w i, uN 0 x b w i, uN 1 x b w i]).det ≠ 0) →
      (Matrix.of ![curveVel φ (ℓ x) b w k, uN 0 x b w k, uN 1 x b w k]).det ≠ 0 := by
    intro b w k hk ⟨i, hi, hdeti⟩
    have hv : curveVel φ (ℓ x) b w k =
        (transJac (φ i k) (atlasCoord φ (ℓ x b w) i)).mulVec (curveVel φ (ℓ x) b w i) := by
      rw [hvel_eq b i x w hxB1 hi, hvel_eq b k x w hxB1 hk]
      exact obx1_fderiv_trans hA hB₁_open hℓ_hol (0, 1) hxB1 hi hk
    rw [hv, (huN_sec 0 x hxB1).2.1 b w i k hi hk, (huN_sec 1 x hxB1).2.1 b w i k hi hk,
      obx1_det_mulVec]
    exact mul_ne_zero hdeti (obx1_transJac_det_ne_zero hA (obx1_atlasCoord_mem_O hA hi hk))
  have hx_f : x ∈ Metric.ball (0 : MPt) ρ_f :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hx
  have hx_t : x ∈ Metric.ball (0 : MPt) ρ_t :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hx
  by_cases hnorm : ‖ζ‖ ≤ 1
  · refine hchart a ζ j hj ?_
    cases a
    · exact (hρf x hx_f ζ (mem_closedBall_zero_iff.mpr hnorm)).2
    · exact (hρt x hx_t ζ (mem_closedBall_zero_iff.mpr hnorm)).2
  · have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hinv_le : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hnorm)
    have hemb_x := hemb_B₁ x hxB1
    cases a
    · have ⟨hj', _⟩ := obx1_atlasSame_inChart hA
        (hemb_x.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hj
      have hdet_t := hchart true ζ⁻¹ j hj' (hρt x hx_t ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv_le)).2
      rw [obx1_curveVel_p1 hA hB₁_open hℓ_hol hxB1 hemb_x hζ0 hj,
        (huN_sec 0 x hxB1).2.2 ζ j hζ0 hj hj', (huN_sec 1 x hxB1).2.2 ζ j hζ0 hj hj',
        zpow_neg_one, obx1_det_smul_rows]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hζ0))) (inv_ne_zero hζ0)) (inv_ne_zero hζ0)) hdet_t
    · have hζinv0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
      have ⟨hj', _⟩ := obx1_atlasSame_inChart hA
        (hemb_x.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)) hj
      have hdet_f := hchart false ζ⁻¹ j hj' (hρf x hx_f ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv_le)).2
      have hv := obx1_curveVel_p1 hA hB₁_open hℓ_hol hxB1 hemb_x hζinv0 hj'
      rw [inv_inv] at hv
      have hv' : curveVel φ (ℓ x) true ζ j = -(ζ⁻¹ ^ 2) • curveVel φ (ℓ x) false ζ⁻¹ j := by
        rw [hv, smul_smul]
        have hcoeff : -(ζ⁻¹ ^ 2) * -(ζ⁻¹ ^ 2)⁻¹ = 1 := by field_simp [hζ0]
        rw [hcoeff, one_smul]
      have hu0 := (huN_sec 0 x hxB1).2.2 ζ⁻¹ j hζinv0 hj' (by simpa only [inv_inv] using hj)
      have hu1 := (huN_sec 1 x hxB1).2.2 ζ⁻¹ j hζinv0 hj' (by simpa only [inv_inv] using hj)
      simp only [inv_inv, zpow_neg_one] at hu0 hu1
      have hu0' : uN 0 x true ζ j = ζ⁻¹ • uN 0 x false ζ⁻¹ j := by
        rw [hu0, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
      have hu1' : uN 1 x true ζ j = ζ⁻¹ • uN 1 x false ζ⁻¹ j := by
        rw [hu1, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
      rw [hv', hu0', hu1', obx1_det_smul_rows]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero 2 hζinv0)) hζinv0) hζinv0) hdet_f

/-- Step 2b of OBX-1: build the analytic invertible matching matrix `Mmat` relating `uS` to `uN`
modulo `curveVel`, using `H⁰(ℙ¹, 𝒪(0)) = ℂ`. -/
private theorem obx1_build_matching
    (hOsg : T_holo_osgood) (hPoly : T_holo_entire_polynomial_growth)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₁ r₂_pre : ℝ} {u0 : FixedTangent.SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {uN uS : FixedTangent.SpinIndex → MPt → Bool → ℂ → ι → Fin 3 → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hr₁_pos : 0 < r₁) (hr₂_pre_pos : 0 < r₂_pre) (hr₂_pre_le : r₂_pre ≤ r₁)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₁ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hemb_B₁ : ∀ x ∈ Metric.ball (0 : MPt) r₁, IsLineEmbedding O φ (ℓ x))
    (huN_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uN A p.1 a p.2 i)
      {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i})
    (huS_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uS A p.1 a p.2 i)
      {p : MPt × ℂ | p.1 ∈ Metric.ball (0 : MPt) r₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i})
    (huN_sec : ∀ A, ∀ x ∈ Metric.ball (0 : MPt) r₁,
      IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (uN A x))
    (huS_sec : ∀ A, ∀ x ∈ Metric.ball (0 : MPt) r₁,
      IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (uS A x))
    (huN0_mod : ∀ A a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
      uN A 0 a ζ i = u0 A a ζ i + t • curveVel φ (ℓ 0) a ζ i)
    (huS0_mod : ∀ A a ζ i, AtlasInChart O (ℓ 0 a ζ) i → ∃ t : ℂ,
      uS A 0 a ζ i = u0 A a ζ i + t • curveVel φ (ℓ 0) a ζ i)
    (hpre_iN : ∀ x ∈ Metric.ball (0 : MPt) r₂_pre, AtlasInChart O (ℓ x false 0) (ℓ 0 false 0).1)
    (hdet_uN_ne : ∀ x ∈ Metric.ball (0 : MPt) r₂_pre, ∀ a ζ j, AtlasInChart O (ℓ x a ζ) j →
      (Matrix.of ![curveVel φ (ℓ x) a ζ j, uN 0 x a ζ j, uN 1 x a ζ j]).det ≠ 0) :
    ∃ (r₂ : ℝ) (Mmat : MPt → Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ),
      0 < r₂ ∧ r₂ ≤ r₂_pre ∧ Mmat 0 = 1 ∧
      (∀ x ∈ Metric.ball (0 : MPt) r₂, (Mmat x).det ≠ 0 ∧
        ∀ A B, AnalyticAt ℂ (fun y => (Mmat y)⁻¹ A B) x) ∧
      (∀ x ∈ Metric.ball (0 : MPt) r₂, ∀ B a ζ j, AtlasInChart O (ℓ x a ζ) j →
        ∃ qB : ℂ, uS B x a ζ j =
          qB • curveVel φ (ℓ x) a ζ j + ∑ C, Mmat x B C • uN C x a ζ j) := by
  let B₁ : Set MPt := Metric.ball (0 : MPt) r₁
  have hB₁_open : IsOpen B₁ := Metric.isOpen_ball
  have h0B₁ : (0 : MPt) ∈ B₁ := Metric.mem_ball_self hr₁_pos
  have hpre_sub1 : Metric.ball (0 : MPt) r₂_pre ⊆ B₁ := Metric.ball_subset_ball hr₂_pre_le
  let S1 : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₁ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS1_open : ∀ a i, IsOpen (S1 a i) := fun a i =>
    (obx1_isOpen_and_diffOn hA hB₁_open hℓ_hol a i).1
  have hF_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (S1 a i) :=
    fun a i => obx1_an_fin3 hOsg (hS1_open a i) (obx1_isOpen_and_diffOn hA hB₁_open hℓ_hol a i).2
  have hvel_eq : ∀ a i x ζ, x ∈ B₁ → AtlasInChart O (ℓ x a ζ) i →
      curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (0, 1) :=
    fun a i x ζ hx hi => obx1_curveVel_eq_fderiv hA hB₁_open hℓ_hol hx hi
  have hvel_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => curveVel φ (ℓ p.1) a p.2 i) (S1 a i) := by
    intro a i p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ =>
        fderiv ℂ (fun r : MPt × ℂ => atlasCoord φ (ℓ r.1 a r.2) i) q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : MPt), (1 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS1_open a i).mem_nhds hp) fun q hq =>
      (hvel_eq a i q.1 q.2 hq.1 hq.2).symm)
  have hown_chart : ∀ x ∈ B₁, ∀ a ζ, AtlasInChart O (ℓ x a ζ) (ℓ x a ζ).1 := by
    intro x hx a ζ
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hU : (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := (hA.2.1 _ j).2 hj_in.self_of_nhds
    show (ℓ x a ζ).2 ∈ O (ℓ x a ζ).1 (ℓ x a ζ).1
    rwa [(hA.2.2.1 _).1]
  let iN : ι := (ℓ 0 false 0).1
  have hiN0 : AtlasInChart O (ℓ 0 false 0) iN := hown_chart 0 h0B₁ false 0
  let Bmat : MPt → Bool → ℂ → ι → Matrix (Fin 3) (Fin 3) ℂ := fun x a ζ i =>
    (Matrix.of ![curveVel φ (ℓ x) a ζ i, uN 0 x a ζ i, uN 1 x a ζ i]).transpose
  let Mentry : MPt → FixedTangent.SpinIndex → FixedTangent.SpinIndex → Bool → ℂ → ι → ℂ :=
    fun x A B a ζ i => ((Bmat x a ζ i)⁻¹.mulVec (uS A x a ζ i)) (if B = 0 then 1 else 2)
  let Mmat : MPt → Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ :=
    fun x A B => Mentry x A B false 0 iN
  have hMmat_an : ∀ A B, AnalyticAt ℂ (fun x => Mmat x A B) 0 := fun A B => by
    have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    have hB_an : ∀ r c, AnalyticAt ℂ (fun x => Bmat x false 0 iN r c) 0 := fun r c => by
      fin_cases c
      · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((hvel_an false iN (0, 0) ⟨h0B₁, hiN0⟩).comp
            (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) false p.2 iN)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0)
      · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((huN_an 0 false iN (0, 0) ⟨h0B₁, hiN0⟩).comp
            (g := fun p : MPt × ℂ => uN 0 p.1 false p.2 iN)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0)
      · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((huN_an 1 false iN (0, 0) ⟨h0B₁, hiN0⟩).comp
            (g := fun p : MPt × ℂ => uN 1 p.1 false p.2 iN)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0)
    have hB0_det : (Bmat 0 false 0 iN).det ≠ 0 := by
      rw [Matrix.det_transpose]; exact hdet_uN_ne 0 (Metric.mem_ball_self hr₂_pre_pos) false 0 iN hiN0
    simp only [Mmat, Mentry, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun c _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun x => Bmat x false 0 iN)
        hB_an hB0_det (if B = 0 then 1 else 2) c).fun_mul
        (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((huS_an A false iN (0, 0) ⟨h0B₁, hiN0⟩).comp
            (g := fun p : MPt × ℂ => uS A p.1 false p.2 iN)
            (f := fun x : MPt => (x, (0 : ℂ))) hc0))
  have hMmat0 : Mmat 0 = 1 := by
    have hdet0 : (Bmat 0 false 0 iN).det ≠ 0 := by
      rw [Matrix.det_transpose]; exact hdet_uN_ne 0 (Metric.mem_ball_self hr₂_pre_pos) false 0 iN hiN0
    ext A B
    by_cases hA0 : A = 0
    · subst hA0
      obtain ⟨tS, htS⟩ := huS0_mod 0 false 0 iN hiN0
      obtain ⟨t0, ht0⟩ := huN0_mod 0 false 0 iN hiN0
      have hmv : (Bmat 0 false 0 iN).mulVec ![tS - t0, 1, 0] = uS 0 0 false 0 iN := by
        ext r; have hS := congrFun htS r; have h0 := congrFun ht0 r
        simp only [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hS h0 ⊢
        linear_combination h0 - hS
      have hsol : (Bmat 0 false 0 iN)⁻¹.mulVec (uS 0 0 false 0 iN) = ![tS - t0, 1, 0] := by
        rw [← hmv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]
      change ((Bmat 0 false 0 iN)⁻¹.mulVec (uS 0 0 false 0 iN)) (if B = 0 then 1 else 2) =
        (1 : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ) 0 B
      rw [hsol]
      by_cases hB0 : B = 0
      · subst hB0; simp
      · have hB1 : B = 1 := Fin.ext (by have := B.isLt; have : B.1 ≠ 0 := fun h => hB0 (Fin.ext h); omega)
        subst hB1; simp
    · have hA1 : A = 1 := Fin.ext (by have := A.isLt; have : A.1 ≠ 0 := fun h => hA0 (Fin.ext h); omega)
      subst hA1
      obtain ⟨tS, htS⟩ := huS0_mod 1 false 0 iN hiN0
      obtain ⟨t1, ht1⟩ := huN0_mod 1 false 0 iN hiN0
      have hmv : (Bmat 0 false 0 iN).mulVec ![tS - t1, 0, 1] = uS 1 0 false 0 iN := by
        ext r; have hS := congrFun htS r; have h1 := congrFun ht1 r
        simp only [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hS h1 ⊢
        linear_combination h1 - hS
      have hsol : (Bmat 0 false 0 iN)⁻¹.mulVec (uS 1 0 false 0 iN) = ![tS - t1, 0, 1] := by
        rw [← hmv, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]
      change ((Bmat 0 false 0 iN)⁻¹.mulVec (uS 1 0 false 0 iN)) (if B = 0 then 1 else 2) =
        (1 : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ) 1 B
      rw [hsol]
      by_cases hB0 : B = 0
      · subst hB0; simp
      · have hB1 : B = 1 := Fin.ext (by have := B.isLt; have : B.1 ≠ 0 := fun h => hB0 (Fin.ext h); omega)
        subst hB1; simp
  have hMmat_const : ∀ x ∈ Metric.ball (0 : MPt) r₂_pre, ∀ A B a ζ i,
      AtlasInChart O (ℓ x a ζ) i → Mentry x A B a ζ i = Mmat x A B := by
    intro x hx A B a ζ i hi
    have hxB1 : x ∈ B₁ := hpre_sub1 hx
    have hchart_indep : ∀ b w i₁ i₂, AtlasInChart O (ℓ x b w) i₁ → AtlasInChart O (ℓ x b w) i₂ →
        Mentry x A B b w i₁ = Mentry x A B b w i₂ := by
      intro b w i₁ i₂ hi₁ hi₂
      have hdet1 : (Bmat x b w i₁).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_uN_ne x hx b w i₁ hi₁
      have hdet2 : (Bmat x b w i₂).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_uN_ne x hx b w i₂ hi₂
      let v1 := (Bmat x b w i₁)⁻¹.mulVec (uS A x b w i₁)
      have hrec1 : (Bmat x b w i₁).mulVec v1 = uS A x b w i₁ := by
        simp only [v1, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1), Matrix.one_mulVec]
      have hJ : transJac (φ i₁ i₂) (atlasCoord φ (ℓ x b w) i₁) * Bmat x b w i₁ = Bmat x b w i₂ := by
        ext r c
        have hv : curveVel φ (ℓ x) b w i₂ =
            (transJac (φ i₁ i₂) (atlasCoord φ (ℓ x b w) i₁)).mulVec (curveVel φ (ℓ x) b w i₁) := by
          rw [hvel_eq b i₁ x w hxB1 hi₁, hvel_eq b i₂ x w hxB1 hi₂]
          exact obx1_fderiv_trans hA hB₁_open hℓ_hol (0, 1) hxB1 hi₁ hi₂
        fin_cases c
        · simpa [Bmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun hv r).symm
        · simpa [Bmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
            (congrFun ((huN_sec 0 x hxB1).2.1 b w i₁ i₂ hi₁ hi₂) r).symm
        · simpa [Bmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
            (congrFun ((huN_sec 1 x hxB1).2.1 b w i₁ i₂ hi₁ hi₂) r).symm
      have hmv2 : (Bmat x b w i₂).mulVec v1 = uS A x b w i₂ := by
        rw [← hJ, ← Matrix.mulVec_mulVec, hrec1]
        exact ((huS_sec A x hxB1).2.1 b w i₁ i₂ hi₁ hi₂).symm
      have hsol2 : (Bmat x b w i₂)⁻¹.mulVec (uS A x b w i₂) = v1 := by
        rw [← hmv2, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet2), Matrix.one_mulVec]
      simp only [Mentry, hsol2, v1]
    let fN : ℂ → ℂ := fun w => Mentry x A B false w (ℓ x false w).1
    let fS : ℂ → ℂ := fun w => Mentry x A B true w (ℓ x true w).1
    have hf_diff : ∀ b : Bool, Differentiable ℂ (fun w => Mentry x A B b w (ℓ x b w).1) := by
      intro b w₀
      let i₀ := (ℓ x b w₀).1
      have hi₀ := hown_chart x hxB1 b w₀
      have hc : AnalyticAt ℂ (fun w : ℂ => (x, w)) w₀ := analyticAt_const.prod analyticAt_id
      have hB_an_w : ∀ r c, AnalyticAt ℂ (fun w => Bmat x b w i₀ r c) w₀ := fun r c => by
        fin_cases c
        · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
            ((hvel_an b i₀ (x, w₀) ⟨hxB1, hi₀⟩).comp
              (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) b p.2 i₀)
              (f := fun w : ℂ => (x, w)) hc)
        · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
            ((huN_an 0 b i₀ (x, w₀) ⟨hxB1, hi₀⟩).comp
              (g := fun p : MPt × ℂ => uN 0 p.1 b p.2 i₀)
              (f := fun w : ℂ => (x, w)) hc)
        · exact ((ContinuousLinearMap.proj r : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
            ((huN_an 1 b i₀ (x, w₀) ⟨hxB1, hi₀⟩).comp
              (g := fun p : MPt × ℂ => uN 1 p.1 b p.2 i₀)
              (f := fun w : ℂ => (x, w)) hc)
      have hdet0 : (Bmat x b w₀ i₀).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_uN_ne x hx b w₀ i₀ hi₀
      have hloc_an : AnalyticAt ℂ (fun w => Mentry x A B b w i₀) w₀ := by
        simp only [Mentry, Matrix.mulVec, dotProduct]
        refine Finset.analyticAt_fun_sum _ fun c _ =>
          (AnalyticMatrixInverse.analyticAt_inverse_component (fun w => Bmat x b w i₀)
            hB_an_w hdet0 (if B = 0 then 1 else 2) c).fun_mul
            (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
              ((huS_an A b i₀ (x, w₀) ⟨hxB1, hi₀⟩).comp
                (g := fun p : MPt × ℂ => uS A p.1 b p.2 i₀)
                (f := fun w : ℂ => (x, w)) hc))
      have hev : (fun w => Mentry x A B b w (ℓ x b w).1) =ᶠ[𝓝 w₀] fun w => Mentry x A B b w i₀ := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
          ((hS1_open b i₀).mem_nhds ⟨hxB1, hi₀⟩)] with w hw
        exact hchart_indep b w (ℓ x b w).1 i₀ (hown_chart x hxB1 b w) hw.2
      exact (hloc_an.congr hev.symm).differentiableAt
    have hoverlap : ∀ w : ℂ, w ≠ 0 → fN w = fS w⁻¹ := by
      intro w hw0
      let j := (ℓ x false w).1
      have hj := hown_chart x hxB1 false w
      have ⟨hj', _⟩ := obx1_atlasSame_inChart hA
        ((hemb_B₁ x hxB1).1 false w true w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩)) hj
      rw [show fN w = Mentry x A B false w j from rfl,
        show fS w⁻¹ = Mentry x A B true w⁻¹ j from
          hchart_indep true w⁻¹ (ℓ x true w⁻¹).1 j (hown_chart x hxB1 true w⁻¹) hj']
      have hdet_f : (Bmat x false w j).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_uN_ne x hx false w j hj
      have hdet_t : (Bmat x true w⁻¹ j).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_uN_ne x hx true w⁻¹ j hj'
      let vt := (Bmat x true w⁻¹ j)⁻¹.mulVec (uS A x true w⁻¹ j)
      have hrect : (Bmat x true w⁻¹ j).mulVec vt = uS A x true w⁻¹ j := by
        simp only [vt, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_t), Matrix.one_mulVec]
      let vf : Fin 3 → ℂ := ![-w * vt 0, vt 1, vt 2]
      have hmvf : (Bmat x false w j).mulVec vf = uS A x false w j := by
        have hv := obx1_curveVel_p1 hA hB₁_open hℓ_hol hxB1 (hemb_B₁ x hxB1) hw0 hj
        have hu0 := (huN_sec 0 x hxB1).2.2 w j hw0 hj hj'
        have hu1 := (huN_sec 1 x hxB1).2.2 w j hw0 hj hj'
        have huS := (huS_sec A x hxB1).2.2 w j hw0 hj hj'
        simp only [zpow_neg_one] at hu0 hu1 huS
        rw [huS, ← hrect]; ext r
        have hvr := congrFun hv r; have hu0r := congrFun hu0 r; have hu1r := congrFun hu1 r
        simp only [Pi.smul_apply, smul_eq_mul] at hvr hu0r hu1r
        simp only [Bmat, vf, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
        rw [hvr, hu0r, hu1r]
        have hmul : -(w ^ 2)⁻¹ * -w = w⁻¹ := by
          rw [neg_mul_neg, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
        linear_combination (curveVel φ (ℓ x) true w⁻¹ j r * vt 0) * hmul
      have hsolf : (Bmat x false w j)⁻¹.mulVec (uS A x false w j) = vf := by
        rw [← hmvf, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_f), Matrix.one_mulVec]
      simp only [Mentry, hsolf, vf]; split_ifs <;> rfl
    have hfN_const : ∀ w : ℂ, fN w = fN 0 := fun w => by
      have hpoly := hPoly 0 fN fS (hf_diff false) (hf_diff true).continuous
        (fun z hz => by simpa only [pow_zero, one_mul] using hoverlap z hz) w
      simpa only [Nat.zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
        iteratedDeriv_zero, one_mul, pow_zero, mul_one] using hpoly
    have hfN0 : fN 0 = Mmat x A B :=
      hchart_indep false 0 (ℓ x false 0).1 iN (hown_chart x hxB1 false 0) (hpre_iN x hx)
    rw [hchart_indep a ζ i (ℓ x a ζ).1 hi (hown_chart x hxB1 a ζ)]
    cases a
    · exact (hfN_const ζ).trans hfN0
    · by_cases hζ : ζ = 0
      · subst hζ
        have heq_punc : fS =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => fN 0 := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have h1 := hoverlap w⁻¹ (inv_ne_zero hw); rw [inv_inv] at h1; rw [← h1, hfN_const w⁻¹]
        exact (tendsto_nhds_unique
          ((hf_diff true).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' heq_punc.symm)).trans hfN0
      · have h1 := hoverlap ζ⁻¹ (inv_ne_zero hζ); rw [inv_inv] at h1
        change fS ζ = Mmat x A B
        rw [← h1, hfN_const ζ⁻¹, hfN0]
  have hMmat0_det : (Mmat 0).det ≠ 0 := by rw [hMmat0, Matrix.det_one]; exact one_ne_zero
  have hB2_ev : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ Metric.ball (0 : MPt) r₂_pre ∧
      (Mmat x).det ≠ 0 ∧ (∀ A B, AnalyticAt ℂ (fun y => (Mmat y)⁻¹ A B) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr₂_pre_pos,
      (AnalyticMatrixInverse.analyticAt_det Mmat hMmat_an).continuousAt.eventually_ne hMmat0_det,
      eventually_all.mpr fun A => eventually_all.mpr fun B =>
        (AnalyticMatrixInverse.analyticAt_inverse_component Mmat hMmat_an hMmat0_det A B).eventually_analyticAt]
      with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₂', hr₂'_pos, hr₂'_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hB2_ev
  set r₂ : ℝ := min r₂' r₂_pre
  have hr₂_pos : 0 < r₂ := lt_min hr₂'_pos hr₂_pre_pos
  have hr₂_sub_pre : Metric.ball (0 : MPt) r₂ ⊆ Metric.ball (0 : MPt) r₂_pre :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨r₂, Mmat, hr₂_pos, min_le_right _ _, hMmat0,
    fun x hx => (hr₂'_sub (Metric.ball_subset_ball (min_le_left _ _) hx)).2, ?_⟩
  intro x hx B a ζ j hj
  have hdetB : (Bmat x a ζ j).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hdet_uN_ne x (hr₂_sub_pre hx) a ζ j hj
  let vB := (Bmat x a ζ j)⁻¹.mulVec (uS B x a ζ j)
  have hrec : (Bmat x a ζ j).mulVec vB = uS B x a ζ j := by
    simp only [vB, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetB), Matrix.one_mulVec]
  have h1 : vB 1 = Mmat x B 0 := by simpa [Mentry] using hMmat_const x (hr₂_sub_pre hx) B 0 a ζ j hj
  have h2 : vB 2 = Mmat x B 1 := by simpa [Mentry] using hMmat_const x (hr₂_sub_pre hx) B 1 a ζ j hj
  refine ⟨vB 0, ?_⟩
  rw [← hrec]; ext r
  simp only [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  ring

/-- Proof of `T_7_1_holomorphic_normal_frame` (Block OBX-1). -/
theorem S_7_1_holomorphic_normal_frame_v1
    (hOsg : T_holo_osgood) (hPoly : T_holo_entire_polynomial_growth) :
    T_7_1_holomorphic_normal_frame := by
  intro ι U O φ ℓ lam aK τ β κ hUnl
  rcases hUnl with ⟨hData, u0, hu0_mark, hu0_cal⟩
  rcases hData with ⟨hA, _hLB, ⟨W₀, hW₀_nhds, hℓ_hol₀⟩, hemb_ev, _⟩
  have hcomb : W₀ ∩ {x | IsLineEmbedding O φ (ℓ x)} ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hW₀_nhds (hemb_ev.mono fun x hx => hx.1)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hcomb
  have hℓ_hol0 : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₀ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2) := fun a p hp => hℓ_hol₀ a p ⟨(hr₀_sub hp.1).1, hp.2⟩
  have hemb_B₀ : ∀ x ∈ Metric.ball (0 : MPt) r₀, IsLineEmbedding O φ (ℓ x) :=
    fun x hx => (hr₀_sub hx).2
  obtain ⟨r₁, w1, w0, uN, uS, hr₁_pos, hr₁_le, hw1_an, hw0_an, hw1_0, hw0_0, huN_an, huS_an,
    huN_sec, huS_sec, hw1_mod, hw0_mod, huN0_mod, huS0_mod⟩ :=
    obx1_build_uN_uS hOsg hA hr₀_pos hℓ_hol0 hemb_B₀ hu0_mark
  have hB₁_sub0 : Metric.ball (0 : MPt) r₁ ⊆ Metric.ball (0 : MPt) r₀ :=
    Metric.ball_subset_ball hr₁_le
  have hℓ_hol1 : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₁ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2) := fun a p hp => hℓ_hol0 a p ⟨hB₁_sub0 hp.1, hp.2⟩
  have hemb_B₁ : ∀ x ∈ Metric.ball (0 : MPt) r₁, IsLineEmbedding O φ (ℓ x) :=
    fun x hx => hemb_B₀ x (hB₁_sub0 hx)
  obtain ⟨r₂_pre, hr₂_pre_pos, hr₂_pre_le, hpre_iN, hdet_uN_ne⟩ :=
    obx1_build_li_radius hOsg hA hr₁_pos hℓ_hol1 hemb_B₁ hu0_mark huN_an huN_sec huN0_mod
  obtain ⟨r₂, Mmat, hr₂_pos, hr₂_le_pre, hMmat0, hMmat_inv, huS_exp⟩ :=
    obx1_build_matching hOsg hPoly hA hr₁_pos hr₂_pre_pos hr₂_pre_le hℓ_hol1 hemb_B₁
      huN_an huS_an huN_sec huS_sec huN0_mod huS0_mod hpre_iN hdet_uN_ne
  let B₂ : Set MPt := Metric.ball (0 : MPt) r₂
  have hB₂_open : IsOpen B₂ := Metric.isOpen_ball
  have hB₂_sub_pre : B₂ ⊆ Metric.ball (0 : MPt) r₂_pre := Metric.ball_subset_ball hr₂_le_pre
  have hB₂_sub1 : B₂ ⊆ Metric.ball (0 : MPt) r₁ := Metric.ball_subset_ball (hr₂_le_pre.trans hr₂_pre_le)
  have hℓ_hol2 : ∀ a, IsAtlasHolOn O φ (B₂ ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2) :=
    fun a p hp => hℓ_hol1 a p ⟨hB₂_sub1 hp.1, hp.2⟩
  let F : Bool → ι → MPt × ℂ → Fin 3 → ℂ := fun a i p => atlasCoord φ (ℓ p.1 a p.2) i
  have hdir_eq : ∀ a i x ζ v, x ∈ B₂ → AtlasInChart O (ℓ x a ζ) i →
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 =
        fderiv ℂ (F a i) (x, ζ) (v, 0) := fun a i x ζ v hx hi =>
    obx1_dirDeriv_eq_fderiv hA hB₂_open hℓ_hol2 v hx hi
  let w0' : FixedTangent.SpinIndex → MPt → MPt := fun A x =>
    ∑ B : FixedTangent.SpinIndex, (Mmat x)⁻¹ A B • w0 B x
  let E₀ : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ := fun x r c =>
    if c.2 = 0 then w0' c.1 x r else w1 c.1 x r
  have hE₀_0_col : ∀ y r A, E₀ y r (A, 0) = w0' A y r := fun _ _ _ => by simp [E₀]
  have hE₀_1_col : ∀ y r A, E₀ y r (A, 1) = w1 A y r := fun _ _ _ => by simp [E₀]
  refine ⟨r₂, E₀, fun x A => uN A x, hr₂_pos, hℓ_hol2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c x hx
    rcases c with ⟨A, A'⟩
    have hxB1 := hB₂_sub1 hx
    by_cases hA'0 : A' = 0
    · subst hA'0
      simp only [hE₀_0_col, w0', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.analyticAt_fun_sum _ fun B _ => ?_
      exact ((hMmat_inv x hx).2 A B).fun_mul (hw0_an B r x hxB1)
    · have hA'1 : A' = 1 := Fin.ext (by have := A'.isLt; have : A'.1 ≠ 0 := fun h => hA'0 (Fin.ext h); omega)
      subst hA'1
      simp only [hE₀_1_col]
      exact hw1_an A r x hxB1
  · have h1inv : (1 : Matrix FixedTangent.SpinIndex FixedTangent.SpinIndex ℂ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1⁻¹), Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
    ext r ⟨A, A'⟩
    by_cases hA'0 : A' = 0
    · subst hA'0
      simp only [hE₀_0_col, w0', hMmat0, h1inv, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hw0_0]
      rw [Finset.sum_eq_single A]
      · rw [Matrix.one_apply_eq, one_mul]
        by_cases hr : r = (A, 0)
        · subst hr; simp
        · rw [Pi.single_eq_of_ne hr, Matrix.one_apply_ne hr]
      · intro B _ hBA; rw [Matrix.one_apply_ne (Ne.symm hBA), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hA'1 : A' = 1 := Fin.ext (by have := A'.isLt; have : A'.1 ≠ 0 := fun h => hA'0 (Fin.ext h); omega)
      subst hA'1
      simp only [hE₀_1_col, hw1_0]
      by_cases hr : r = (A, 1)
      · subst hr; simp
      · rw [Pi.single_eq_of_ne hr, Matrix.one_apply_ne hr]
  · intro x hx
    have hxB1 := hB₂_sub1 hx
    have hm0 : (fun y => ℓ (x + (E₀ x).mulVec y)) 0 = ℓ x := by simp only [Matrix.mulVec_zero, add_zero]
    refine ⟨hemb_B₁ x hxB1, fun A => by simpa only [hm0] using huN_sec A x hxB1,
      fun a ζ j hj => by
        rw [hm0] at hj ⊢
        exact (obx1_det_ne_zero_iff_li _ _ _).mp (hdet_uN_ne x (hB₂_sub_pre hx) a ζ j hj),
      fun v a ζ j hj => ?_⟩
    rw [hm0] at hj ⊢
    have hEv : (E₀ x).mulVec v =
        ∑ A : FixedTangent.SpinIndex, (v (A, 0) • w0' A x + v (A, 1) • w1 A x) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        hE₀_0_col, hE₀_1_col, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hchain : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + (E₀ x).mulVec (s • v)) a ζ) j) 0 =
        deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • (E₀ x).mulVec v) a ζ) j) 0 := by
      congr 1; funext s; rw [Matrix.mulVec_smul]
    rw [hchain, hdir_eq a j x ζ _ hx hj, hEv]
    have hfd_sum : ∀ (S : Finset FixedTangent.SpinIndex) (g : FixedTangent.SpinIndex → MPt),
        fderiv ℂ (F a j) (x, ζ) (∑ A ∈ S, g A, 0) = ∑ A ∈ S, fderiv ℂ (F a j) (x, ζ) (g A, 0) := by
      intro S g
      have hpair : (∑ A ∈ S, g A, (0 : ℂ)) = ∑ A ∈ S, (g A, (0 : ℂ)) := by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
          exact Prod.ext rfl (add_zero (0 : ℂ)).symm
      rw [hpair, map_sum]
    have hfd_add : ∀ v₁ v₂ : MPt, fderiv ℂ (F a j) (x, ζ) (v₁ + v₂, 0) =
        fderiv ℂ (F a j) (x, ζ) (v₁, 0) + fderiv ℂ (F a j) (x, ζ) (v₂, 0) :=
      fun v₁ v₂ => by rw [show (v₁ + v₂, (0 : ℂ)) = (v₁, 0) + (v₂, 0) from by ext <;> simp, map_add]
    have hfd_smul : ∀ (c : ℂ) (w : MPt), fderiv ℂ (F a j) (x, ζ) (c • w, 0) =
        c • fderiv ℂ (F a j) (x, ζ) (w, 0) :=
      fun c w => by rw [show (c • w, (0 : ℂ)) = c • (w, (0 : ℂ)) from by ext <;> simp, map_smul]
    have hw0'_mod : ∀ A, ∃ t : ℂ,
        fderiv ℂ (F a j) (x, ζ) (w0' A x, 0) - p1LinearCoeff a ζ 0 • uN A x a ζ j =
          t • curveVel φ (ℓ x) a ζ j := by
      intro A
      choose qB hqB using fun B => huS_exp x hx B a ζ j hj
      choose tB htB using fun B => hw0_mod B x a ζ j hxB1 hj
      refine ⟨∑ B, (Mmat x)⁻¹ A B * (tB B + p1LinearCoeff a ζ 0 * qB B), ?_⟩
      simp only [w0', hfd_sum, hfd_smul]
      have hterm : ∀ B, fderiv ℂ (F a j) (x, ζ) (w0 B x, 0) =
          (tB B + p1LinearCoeff a ζ 0 * qB B) • curveVel φ (ℓ x) a ζ j +
            p1LinearCoeff a ζ 0 • ∑ C, Mmat x B C • uN C x a ζ j := fun B => by
        have h1 := htB B; rw [hdir_eq a j x ζ (w0 B x) hx hj] at h1
        rw [eq_add_of_sub_eq' h1, hqB B]
        ext r; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
      simp_rw [hterm, smul_add, Finset.sum_add_distrib, smul_smul]
      have hM_id : ∑ B : FixedTangent.SpinIndex,
          ((Mmat x)⁻¹ A B * p1LinearCoeff a ζ 0) • ∑ C, Mmat x B C • uN C x a ζ j =
          p1LinearCoeff a ζ 0 • uN A x a ζ j := by
        have hinv := Matrix.nonsing_inv_mul (Mmat x) (isUnit_iff_ne_zero.mpr (hMmat_inv x hx).1)
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsc : ∀ C : FixedTangent.SpinIndex,
            ∑ B, (Mmat x)⁻¹ A B * p1LinearCoeff a ζ 0 * (Mmat x B C * uN C x a ζ j r) =
              p1LinearCoeff a ζ 0 * (((Mmat x)⁻¹ * Mmat x) A C) * uN C x a ζ j r := fun C => by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun B _ => by ring
        simp_rw [hsc, hinv]
        rw [Finset.sum_eq_single A]
        · simp
        · intro C _ hCA; rw [Matrix.one_apply_ne (Ne.symm hCA), mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hM_id, ← Finset.sum_smul]; abel
    choose t0' ht0' using hw0'_mod
    choose t1' ht1' using fun A => hw1_mod A x a ζ j hxB1 hj
    refine ⟨∑ A, (v (A, 0) * t0' A + v (A, 1) * t1' A), ?_⟩
    rw [hfd_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hfd_add, hfd_smul, hfd_smul, Fin.sum_univ_two]
    have h0 := ht0' A; have h1 := ht1' A; rw [hdir_eq a j x ζ (w1 A x) hx hj] at h1
    ext r; have hr0 := congrFun h0 r; have hr1 := congrFun h1 r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr0 hr1 ⊢
    linear_combination v (A, 0) * hr0 + v (A, 1) * hr1
  · intro a ζ i hi
    obtain ⟨t0, ht0⟩ := huN0_mod 0 a ζ i hi
    obtain ⟨t1, ht1⟩ := huN0_mod 1 a ζ i hi
    dsimp only
    rw [ht0, ht1, obx1_det_add_row0 (if a then 1 else -1) t0 t1]
    exact hu0_cal a ζ i hi
  · intro A a i p hp
    exact (huN_an A a i p ⟨hB₂_sub1 hp.1, hp.2⟩).differentiableAt.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
