module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Iterated slopes at `0`: `f z = Σ_{k<n} z^k g_k(0) + z^n g_n(z)`, `g_k` the `k`-th slope. -/
theorem S_6_jet_trunc_remainder_v1.expand (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    f z = ∑ k ∈ Finset.range n, z ^ k * (Function.swap dslope (0 : ℂ))^[k] f 0 +
      z ^ n * (Function.swap dslope (0 : ℂ))^[n] f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (Function.swap dslope (0 : ℂ))^[n] f z =
        (Function.swap dslope (0 : ℂ))^[n] f 0 +
          z * (Function.swap dslope (0 : ℂ))^[n + 1] f z := by
      rw [Function.iterate_succ_apply']
      have h := sub_smul_dslope ((Function.swap dslope (0 : ℂ))^[n] f) 0 z
      simp only [sub_zero, smul_eq_mul] at h
      change _ = _ + z * dslope ((Function.swap dslope (0 : ℂ))^[n] f) 0 z
      rw [h]
      ring
    rw [ih, Finset.sum_range_succ, hstep]
    ring

theorem S_6_jet_trunc_remainder_v1.iter_zero (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    (Function.swap dslope (0 : ℂ))^[k] f 0 = ampTaylorCoeff f k := by
  have hp := hf.hasFPowerSeriesAt
  rw [← (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    FormalMultilinearSeries.coeff_ofScalars]
  simp only [ampTaylorCoeff, smul_eq_mul, div_eq_inv_mul]

theorem S_6_jet_trunc_remainder_v1 : T_6_jet_trunc_remainder := by
  unfold T_6_jet_trunc_remainder
  intro N f hf
  refine ⟨(Function.swap dslope (0 : ℂ))^[N + 1] f,
    (hf.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope (N + 1)).analyticAt, ?_⟩
  intro ε
  rw [S_6_jet_trunc_remainder_v1.expand f (N + 1) ε]
  congr 1
  unfold jetTruncPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S_6_jet_trunc_remainder_v1.iter_zero f hf k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
