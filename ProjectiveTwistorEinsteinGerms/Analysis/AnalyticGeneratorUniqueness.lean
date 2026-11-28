module

public import ProjectiveTwistorEinsteinGerms.Analysis.BanachSeriesDerivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AnalyticGeneratorUniqueness

open scoped Topology

/-- Scalar differentiation follows the SAME generator at ALL orders on the whole open set. -/
theorem iteratedDeriv_generator {P : Type*} (D : P → P) (f : P → ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hD : ∀ p z, z ∈ U → HasDerivAt (f p) (f (D p) z) z)
    (n : ℕ) (p : P) (z : ℂ) (hz : z ∈ U) :
    iteratedDeriv n (f p) z = f (D^[n] p) z := by
  induction n generalizing p z with
  | zero => simp only [iteratedDeriv_zero,Function.iterate_zero,id_eq]
  | succ n ih =>
    have he : iteratedDeriv n (f p) =ᶠ[𝓝 z] f (D^[n] p) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih p w hw
    rw [iteratedDeriv_succ]
    calc
      deriv (iteratedDeriv n (f p)) z = deriv (f (D^[n] p)) z := he.deriv_eq
      _ = f (D (D^[n] p)) z := (hD (D^[n] p) z hz).deriv
      _ = f (D^[n+1] p) z := by rw [Function.iterate_succ_apply']

theorem eventuallyEq_of_analytic_jets (f g : ℂ → ℂ) (x : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hjet : ∀ n, iteratedDeriv n f x = iteratedDeriv n g x) : f =ᶠ[𝓝 x] g := by
  have hp := hf.hasFPowerSeriesAt
  have hq := hg.hasFPowerSeriesAt
  have hc : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f x/n.factorial) =
      FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n g x/n.factorial) := by
    congr 1
    funext n
    rw [hjet n]
  rw [hc] at hp
  filter_upwards [hp.eventually_hasSum_sub,hq.eventually_hasSum_sub] with y hyf hyg
  exact hyf.unique hyg

/-- Extend EACH observation to the common connected domain BEFORE quantifying over all observations. -/
theorem analytic_generator_family_unique {P : Type*} (D : P → P) (f g : P → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hconnected : IsPreconnected U) (hzero : (0 : ℂ) ∈ U)
    (hf : ∀ p, AnalyticOnNhd ℂ (f p) U) (hg : ∀ p, AnalyticOnNhd ℂ (g p) U)
    (hDf : ∀ p z, z ∈ U → HasDerivAt (f p) (f (D p) z) z)
    (hDg : ∀ p z, z ∈ U → HasDerivAt (g p) (g (D p) z) z)
    (hinitial : ∀ p, f p 0 = g p 0) : ∀ p, Set.EqOn (f p) (g p) U := by
  intro p
  apply (hf p).eqOn_of_preconnected_of_eventuallyEq (hg p) hconnected hzero
  apply eventuallyEq_of_analytic_jets (f p) (g p) 0 (hf p 0 hzero) (hg p 0 hzero)
  intro n
  rw [iteratedDeriv_generator D f U hU hDf n p 0 hzero,
    iteratedDeriv_generator D g U hU hDg n p 0 hzero,hinitial (D^[n] p)]

end ProjectiveTwistorEinsteinGerms.AnalyticGeneratorUniqueness
