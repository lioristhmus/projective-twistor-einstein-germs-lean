module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The power series of `z ↦ P(z) + z^{N+1} h(z)` at `0`. -/
theorem S_6_jet_trunc_of_remainder_v1.series (N : ℕ) (h : ℂ → ℂ) (P : Polynomial ℂ)
    (hh : AnalyticAt ℂ h 0) :
    HasFPowerSeriesAt (fun z => P.eval z + z ^ (N + 1) * h z)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => P.coeff n +
        if N + 1 ≤ n then iteratedDeriv (n - (N + 1)) h 0 / ((n - (N + 1)).factorial : ℂ)
        else 0)) 0 := by
  have hb := hh.hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff] at hb ⊢
  filter_upwards [hb] with z hz
  simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add] at hz ⊢
  have hP : HasSum (fun n => z ^ n • P.coeff n) (P.eval z) := by
    have h0 : ∀ n ∉ Finset.range (P.natDegree + 1), z ^ n • P.coeff n = 0 := by
      intro n hn
      have hlt : P.natDegree < n := by
        simp only [Finset.mem_range, not_lt] at hn
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    have hs : HasSum (fun n => z ^ n • P.coeff n)
        (∑ n ∈ Finset.range (P.natDegree + 1), z ^ n • P.coeff n) :=
      hasSum_sum_of_ne_finset_zero h0
    rw [Polynomial.eval_eq_sum_range]
    convert hs using 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_eq_mul, mul_comm]
  have hT : HasSum (fun n => z ^ n • (if N + 1 ≤ n then
      iteratedDeriv (n - (N + 1)) h 0 / ((n - (N + 1)).factorial : ℂ) else 0))
      (z ^ (N + 1) * h z) := by
    have hinj : Function.Injective (fun n : ℕ => n + (N + 1)) := add_left_injective (N + 1)
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro x hx
      have hlt : ¬ N + 1 ≤ x := fun hle => hx ⟨x - (N + 1), Nat.sub_add_cancel hle⟩
      simp [hlt]
    · convert hz.mul_left (z ^ (N + 1)) using 1
      funext n
      have hc : N + 1 ≤ n + (N + 1) := Nat.le_add_left _ _
      simp only [Function.comp_apply, hc, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
      ring
  simpa only [smul_add] using hP.add hT

theorem S_6_jet_trunc_of_remainder_v1 : T_6_jet_trunc_of_remainder := by
  unfold T_6_jet_trunc_of_remainder
  intro N f h P hh hfe
  have hs := S_6_jet_trunc_of_remainder_v1.series N h P hh
  have hf := hs.congr (hfe.mono fun ε hε => hε.symm)
  have heq := hf.eq_formalMultilinearSeries hf.analyticAt.hasFPowerSeriesAt
  have hcoef : ∀ n ≤ N, ampTaylorCoeff f n = P.coeff n := by
    intro n hn
    have h1 := congrArg (fun p => FormalMultilinearSeries.coeff p n) heq
    have hlt : ¬ N + 1 ≤ n := by omega
    simp only [FormalMultilinearSeries.coeff_ofScalars, hlt, ↓reduceIte, add_zero] at h1
    rw [ampTaylorCoeff, h1, smul_eq_mul, div_eq_inv_mul]
  unfold jetTrunc
  rw [AdjoinRoot.mk_eq_mk, vanishingPolynomial, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, jetTruncPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hd, ↓reduceIte]
  rw [hcoef d (by omega), sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
