module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteHeterogeneousSubstitution
public import Mathlib.Analysis.Analytic.CPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSeriesNormCalculus

open FiniteHeterogeneousSubstitution
open scoped BigOperators ENNReal

variable {𝕜 E F H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- A certificate to be CONSTRUCTED,with a global actual finite-series identity and sharp norm budget. -/
def HasBound (f : E → F) (B : ℝ) : Prop :=
  ∃ P : FormalMultilinearSeries 𝕜 E F, ∃ N : ℕ,
    HasFiniteFPowerSeriesOnBall f P (0 : E) N ⊤ ∧ (∑' n, ‖P n‖) ≤ B

theorem finite_norm_summable (P : FormalMultilinearSeries 𝕜 E F) (N : ℕ)
    (hP : ∀ n, N ≤ n → P n = 0) : Summable (fun n => ‖P n‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  rw [Finset.mem_range,not_lt] at hn
  rw [hP n hn,norm_zero]

theorem hasBound_nonneg {f : E → F} {B : ℝ} (h : HasBound (𝕜 := 𝕜) f B) : 0 ≤ B := by
  obtain ⟨P,N,_hP,hB⟩ := h
  exact (tsum_nonneg (fun n => norm_nonneg (P n))).trans hB

theorem hasBound_mono {f : E → F} {B C : ℝ} (h : HasBound (𝕜 := 𝕜) f B) (hBC : B ≤ C) :
    HasBound (𝕜 := 𝕜) f C := by
  obtain ⟨P,N,hP,hB⟩ := h
  exact ⟨P,N,hP,hB.trans hBC⟩

theorem linear_series_norm_sum (L : E →L[𝕜] F) : (∑' n, ‖L.fpowerSeries (0 : E) n‖) = ‖L‖ := by
  have hf := L.hasFiniteFPowerSeriesOnBall (0 : E)
  have hzero : L.fpowerSeries (0 : E) 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change L (0 : E) = 0
    exact map_zero L
  have hone : ‖L.fpowerSeries (0 : E) 1‖ = ‖L‖ := by
    rw [ContinuousLinearMap.fpowerSeries_apply_one]
    exact (continuousMultilinearCurryFin1 𝕜 E F).symm.norm_map L
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    rw [Finset.mem_range,not_lt] at hn
    rw [hf.finite n hn,norm_zero])]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hzero,hone,norm_zero,zero_add,add_zero]

theorem hasBound_linear (L : E →L[𝕜] F) : HasBound (𝕜 := 𝕜) L ‖L‖ :=
  ⟨L.fpowerSeries 0,2,L.hasFiniteFPowerSeriesOnBall 0,(linear_series_norm_sum L).le⟩

theorem hasBound_zero : HasBound (𝕜 := 𝕜) (fun _ : E => (0 : F)) 0 := by
  have he : (fun x => (0 : E →L[𝕜] F) x) = (fun _ : E => (0 : F)) := by
    funext x
    rfl
  rw [← he]
  simpa only [norm_zero] using hasBound_linear (0 : E →L[𝕜] F)

theorem hasBound_add {f g : E → F} {B C : ℝ}
    (hf : HasBound (𝕜 := 𝕜) f B) (hg : HasBound (𝕜 := 𝕜) g C) :
    HasBound (𝕜 := 𝕜) (fun x => f x+g x) (B+C) := by
  obtain ⟨P,N,hP,hB⟩ := hf
  obtain ⟨Q,M,hQ,hC⟩ := hg
  have hsP := finite_norm_summable P N hP.finite
  have hsQ := finite_norm_summable Q M hQ.finite
  have hterm : ∀ n, ‖(P+Q) n‖ ≤ ‖P n‖+‖Q n‖ := by
    intro n
    simpa only [FormalMultilinearSeries.add_apply] using! norm_add_le (P n) (Q n)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hsP.add hsQ)
  refine ⟨P+Q,max N M,hP.add hQ,?_⟩
  calc
    _ ≤ ∑' n, (‖P n‖+‖Q n‖) := hs.tsum_le_tsum hterm (hsP.add hsQ)
    _ = (∑' n, ‖P n‖)+(∑' n, ‖Q n‖) := hsP.tsum_add hsQ
    _ ≤ _ := add_le_add hB hC

theorem hasBound_postcompose {f : E → F} {B : ℝ}
    (hf : HasBound (𝕜 := 𝕜) f B) (L : F →L[𝕜] H) :
    HasBound (𝕜 := 𝕜) (fun x => L (f x)) (‖L‖*B) := by
  obtain ⟨P,N,hP,hB⟩ := hf
  have hsP := finite_norm_summable P N hP.finite
  have hterm : ∀ n, ‖L.compFormalMultilinearSeries P n‖ ≤ ‖L‖*‖P n‖ := by
    intro n
    rw [ContinuousLinearMap.compFormalMultilinearSeries_apply]
    exact L.norm_compContinuousMultilinearMap_le (P n)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hsP.mul_left ‖L‖)
  refine ⟨L.compFormalMultilinearSeries P,N,L.comp_hasFiniteFPowerSeriesOnBall hP,?_⟩
  calc
    _ ≤ ∑' n, ‖L‖*‖P n‖ := hs.tsum_le_tsum hterm (hsP.mul_left ‖L‖)
    _ = ‖L‖*(∑' n, ‖P n‖) := by
      simpa only using! (tsum_mul_left (f := fun n => ‖P n‖) (a := ‖L‖))
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (norm_nonneg L)

theorem hasBound_smul {f : E → F} {B : ℝ} (hf : HasBound (𝕜 := 𝕜) f B) (c : 𝕜) :
    HasBound (𝕜 := 𝕜) (fun x => c • f x) (‖c‖*B) := by
  let L : F →L[𝕜] F := c • ContinuousLinearMap.id 𝕜 F
  have hL : ‖L‖ ≤ ‖c‖ := by
    apply L.opNorm_le_bound (norm_nonneg c)
    intro y
    change ‖c • y‖ ≤ ‖c‖*‖y‖
    exact (norm_smul c y).le
  have h := hasBound_mono (hasBound_postcompose hf L)
    (mul_le_mul_of_nonneg_right hL (hasBound_nonneg hf))
  exact h

theorem hasBound_finset_sum {J : Type*} (S : Finset J) (f : J → E → F) (B : J → ℝ)
    (hf : ∀ j ∈ S, HasBound (𝕜 := 𝕜) (f j) (B j)) :
    HasBound (𝕜 := 𝕜) (fun x => ∑ j ∈ S, f j x) (∑ j ∈ S, B j) := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty =>
    intro _hf
    simpa only [Finset.sum_empty] using (hasBound_zero (𝕜 := 𝕜) (E := E) (F := F))
  | @insert j S hj ih =>
    intro hf
    have ha := hf j (Finset.mem_insert_self j S)
    have hb := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hj] using hasBound_add ha hb

section Multilinear

variable {I : Type*} [Fintype I]
  {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

theorem hasBound_multilinear (C : ContinuousMultilinearMap 𝕜 G F)
    (f : ∀ i, E → G i) (B : I → ℝ)
    (hf : ∀ i, HasBound (𝕜 := 𝕜) (f i) (B i)) :
    HasBound (𝕜 := 𝕜) (fun x => C (fun i => f i x)) (‖C‖*∏ i, B i) := by
  classical
  choose P N hP hB using hf
  refine ⟨substitute N C P,cutoff N,finite_witness_substitution N C P f hP,?_⟩
  calc
    _ ≤ ‖C‖*∏ i, ∑' n, ‖P i n‖ := substitute_norm_tsum_le N C P (fun i => (hP i).finite)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => tsum_nonneg (fun n => norm_nonneg (P i n))) (fun i _ => hB i))
      (norm_nonneg C)

theorem hasBound_multilinear_of_norm_le (C : ContinuousMultilinearMap 𝕜 G F)
    (f : ∀ i, E → G i) (B : I → ℝ) (K : ℝ) (hC : ‖C‖ ≤ K)
    (hf : ∀ i, HasBound (𝕜 := 𝕜) (f i) (B i)) :
    HasBound (𝕜 := 𝕜) (fun x => C (fun i => f i x)) (K*∏ i, B i) := by
  apply hasBound_mono (hasBound_multilinear C f B hf)
  exact mul_le_mul_of_nonneg_right hC (Finset.prod_nonneg (fun i _ => hasBound_nonneg (hf i)))

end Multilinear

end ProjectiveTwistorEinsteinGerms.FiniteSeriesNormCalculus
