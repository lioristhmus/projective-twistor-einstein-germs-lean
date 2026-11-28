module

public import ProjectiveTwistorEinsteinGerms.Analysis.HeterogeneousMultilinearBlocks
public import Mathlib.Analysis.Analytic.CPolynomialDef
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteHeterogeneousSubstitution

open HeterogeneousMultilinearBlocks NormalFamilyPowerSeriesSum
open scoped BigOperators ENNReal

variable {𝕜 I E F : Type*} [NontriviallyNormedField 𝕜] [Fintype I]
  {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

local instance : DecidableEq I := Classical.decEq I

def degree (N : I → ℕ) (a : ∀ i, Fin (N i)) : ℕ := ∑ i, (a i : ℕ)

def cutoff (N : I → ℕ) : ℕ := (∑ i, N i)+1

/-- Every bounded ordinary degree tuple occurs once,including zero degrees. -/
def boundedAllocationEquiv (N : I → ℕ) :
    (∀ i, Fin (N i)) ≃ {m : I → ℕ // ∀ i, m i < N i} where
  toFun a := ⟨fun i => (a i : ℕ),fun i => (a i).isLt⟩
  invFun m := fun i => ⟨m.1 i,m.2 i⟩
  left_inv a := by funext i; rfl
  right_inv m := by apply Subtype.ext; rfl

theorem degree_lt_cutoff (N : I → ℕ) (a : ∀ i, Fin (N i)) : degree N a < cutoff N := by
  unfold degree cutoff
  exact Nat.lt_succ_of_le (Finset.sum_le_sum (fun i _ => (a i).isLt.le))

def allocationSlots (N : I → ℕ) (a : ∀ i, Fin (N i)) {n : ℕ} (h : degree N a = n) :
    (Σ i, Fin (a i : ℕ)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [degree,Fintype.card_sigma,Fintype.card_fin] using h)

def substitute (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) : FormalMultilinearSeries 𝕜 E F := by
  classical
  exact fun n => ∑ a : ∀ i, Fin (N i), if h : degree N a = n then
    flatCompose (allocationSlots N a h) C (fun i => P i (a i : ℕ)) else 0

theorem substitute_zero_above (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) (n : ℕ) (hn : cutoff N ≤ n) :
    substitute N C P n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _ha
  exact dite_eq_right (ne_of_lt ((degree_lt_cutoff N a).trans_le hn))

theorem substitute_diagonal (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) (n : ℕ) (y : E) :
    substitute N C P n (fun _ => y) = ∑ a : ∀ i, Fin (N i),
      if degree N a = n then C (fun i => P i (a i : ℕ) (fun _ => y)) else 0 := by
  classical
  change (evaluate n y) (∑ a : ∀ i, Fin (N i), if h : degree N a = n then
    flatCompose (allocationSlots N a h) C (fun i => P i (a i : ℕ)) else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases h : degree N a = n
  · simp only [dite_eq_left h,ite_eq_left h]
    exact flatCompose_diagonal (allocationSlots N a h) C (fun i => P i (a i : ℕ)) y
  · simp only [dite_eq_right h,ite_eq_right h,map_zero]

theorem substitute_coefficient_norm_le (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) (n : ℕ) :
    ‖substitute N C P n‖ ≤ ∑ a : ∀ i, Fin (N i),
      if degree N a = n then ‖C‖*∏ i, ‖P i (a i : ℕ)‖ else 0 := by
  classical
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _ha
  by_cases h : degree N a = n
  · simp only [dite_eq_left h,ite_eq_left h]
    exact norm_flatCompose_le (allocationSlots N a h) C (fun i => P i (a i : ℕ))
  · simp only [dite_eq_right h,ite_eq_right h,norm_zero,le_refl]

theorem sum_by_degree {H : Type*} [AddCommMonoid H] (N : I → ℕ) (v : (∀ i, Fin (N i)) → H) :
    (∑ n ∈ Finset.range (cutoff N), ∑ a : ∀ i, Fin (N i), if degree N a = n then v a else 0) =
      ∑ a : ∀ i, Fin (N i), v a := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  calc
    _ = if degree N a = degree N a then v a else 0 := by
      apply Finset.sum_eq_single (degree N a)
      · intro b _hb hba
        exact ite_eq_right (Ne.symm hba)
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (degree_lt_cutoff N a))).elim
    _ = v a := by simp

/-- A GLOBAL finite-polynomial identity,not merely a local analytic composition. -/
theorem finite_sum_identity (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) (y : E) :
    (∑ n ∈ Finset.range (cutoff N), substitute N C P n (fun _ => y)) =
      C (fun i => ∑ m : Fin (N i), P i (m : ℕ) (fun _ => y)) := by
  classical
  calc
    _ = ∑ n ∈ Finset.range (cutoff N), ∑ a : ∀ i, Fin (N i),
        if degree N a = n then C (fun i => P i (a i : ℕ) (fun _ => y)) else 0 :=
      Finset.sum_congr rfl (fun n _ => substitute_diagonal N C P n y)
    _ = ∑ a : ∀ i, Fin (N i), C (fun i => P i (a i : ℕ) (fun _ => y)) := sum_by_degree N _
    _ = _ := (C.toMultilinearMap.map_sum (fun i (m : Fin (N i)) => P i (m : ℕ) (fun _ => y))).symm

theorem substitute_hasFiniteFPowerSeriesOnBall (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) :
    HasFiniteFPowerSeriesOnBall
      (fun y => C (fun i => ∑ m : Fin (N i), P i (m : ℕ) (fun _ => y)))
      (substitute N C P) (0 : E) (cutoff N) ⊤ := by
  apply HasFiniteFPowerSeriesOnBall.mk' (substitute_zero_above N C P) ENNReal.zero_lt_top
  intro y _hy
  simpa only [zero_add] using finite_sum_identity N C P y

theorem substitute_norm_summable (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) : Summable (fun n => ‖substitute N C P n‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (cutoff N))
  intro n hn
  rw [Finset.mem_range,not_lt] at hn
  rw [substitute_zero_above N C P n hn,norm_zero]

/-- Sharp TOTAL operator-norm bound,retaining the separate heterogeneous input masses. -/
theorem substitute_norm_sum_le (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) :
    (∑' n, ‖substitute N C P n‖) ≤ ‖C‖*∏ i, ∑ m : Fin (N i), ‖P i (m : ℕ)‖ := by
  classical
  rw [tsum_eq_sum (s := Finset.range (cutoff N)) (fun n hn => by
    rw [Finset.mem_range,not_lt] at hn
    rw [substitute_zero_above N C P n hn,norm_zero])]
  calc
    _ ≤ ∑ n ∈ Finset.range (cutoff N), ∑ a : ∀ i, Fin (N i),
        if degree N a = n then ‖C‖*∏ i, ‖P i (a i : ℕ)‖ else 0 :=
      Finset.sum_le_sum (fun n _ => substitute_coefficient_norm_le N C P n)
    _ = ∑ a : ∀ i, Fin (N i), ‖C‖*∏ i, ‖P i (a i : ℕ)‖ := sum_by_degree N _
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only using! (Fintype.prod_sum (fun i (m : Fin (N i)) => ‖P i (m : ℕ)‖)).symm

theorem finite_norm_sum_eq_tsum {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (P : FormalMultilinearSeries 𝕜 E H) (N : ℕ) (hP : ∀ n, N ≤ n → P n = 0) :
    (∑ m : Fin N, ‖P (m : ℕ)‖) = ∑' m, ‖P m‖ := by
  classical
  calc
    _ = ∑ m ∈ Finset.range N, ‖P m‖ := (Finset.sum_range _).symm
    _ = _ := (tsum_eq_sum (s := Finset.range N) (fun m hm => by
      rw [Finset.mem_range,not_lt] at hm
      rw [hP m hm,norm_zero])).symm

theorem substitute_norm_tsum_le (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i))
    (hP : ∀ i n, N i ≤ n → P i n = 0) :
    (∑' n, ‖substitute N C P n‖) ≤ ‖C‖*∏ i, ∑' m, ‖P i m‖ := by
  calc
    _ ≤ ‖C‖*∏ i, ∑ m : Fin (N i), ‖P i (m : ℕ)‖ := substitute_norm_sum_le N C P
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _hi
      exact finite_norm_sum_eq_tsum (P i) (N i) (hP i)

theorem finite_witness_value {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (f : E → H) (P : FormalMultilinearSeries 𝕜 E H) (N : ℕ)
    (hf : HasFiniteFPowerSeriesOnBall f P (0 : E) N ⊤) (y : E) :
    (∑ m : Fin N, P (m : ℕ) (fun _ => y)) = f y := by
  calc
    _ = ∑ m ∈ Finset.range N, P m (fun _ => y) := (Finset.sum_range _).symm
    _ = P.sum y := (P.sum_of_finite hf.finite y).symm
    _ = f y := by simpa only [zero_add] using (hf.sum (by simp)).symm

/-- Actual finite witnesses give the SAME composed functions on the ENTIRE space. -/
theorem finite_witness_substitution (N : I → ℕ) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, FormalMultilinearSeries 𝕜 E (G i)) (f : ∀ i, E → G i)
    (hf : ∀ i, HasFiniteFPowerSeriesOnBall (f i) (P i) (0 : E) (N i) ⊤) :
    HasFiniteFPowerSeriesOnBall (fun y => C (fun i => f i y)) (substitute N C P) (0 : E) (cutoff N) ⊤ := by
  have he : (fun y => C (fun i => ∑ m : Fin (N i), P i (m : ℕ) (fun _ => y))) =
      fun y => C (fun i => f i y) := by
    funext y
    apply congrArg C
    funext i
    exact finite_witness_value (f i) (P i) (N i) (hf i) y
  rw [← he]
  exact substitute_hasFiniteFPowerSeriesOnBall N C P

end ProjectiveTwistorEinsteinGerms.FiniteHeterogeneousSubstitution
