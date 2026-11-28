module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AnalyticDerivativeChain

open Filter Set
open scoped Topology

/-- An arbitrary, possibly infinite, label space is retained. No finite
closure of the derivative chain and no common all-label germ are assumed. -/
theorem iterated_deriv_germ {P : Type*} (D : P → P) (F : P → ℂ → ℂ)
    (hD : ∀ p, deriv (F p) =ᶠ[𝓝 0] F (D p)) (n : ℕ) (p : P) :
    iteratedDeriv n (F p) =ᶠ[𝓝 0] F ((D^[n]) p) := by
  induction n with
  | zero =>
      rw [iteratedDeriv_zero]
      exact Filter.EventuallyEq.rfl
  | succ n ih =>
      rw [iteratedDeriv_succ]
      simpa only [Function.iterate_succ_apply'] using
        ih.deriv.trans (hD ((D^[n]) p))

/-- Holomorphy and zero initial values of the entire derivative-indexed
family imply a zero germ separately for EVERY label. -/
theorem zero_germ {P : Type*} (D : P → P) (F : P → ℂ → ℂ)
    (hF : ∀ p, AnalyticAt ℂ (F p) 0)
    (hD : ∀ p, ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (F p) (F (D p) z) z)
    (h0 : ∀ p, F p 0 = 0) (p : P) : F p =ᶠ[𝓝 0] 0 := by
  have hd (q : P) : deriv (F q) =ᶠ[𝓝 0] F (D q) :=
    (hD q).mono (fun _ h => h.deriv)
  have hjet (n : ℕ) : iteratedDeriv n (F p) 0 = 0 :=
    (iterated_deriv_germ D F hd n p).eq_of_nhds.trans (h0 _)
  have hcoeff : (fun n : ℕ => iteratedDeriv n (F p) 0 / (n.factorial : ℂ)) = 0 := by
    funext n
    simp only [hjet, zero_div, Pi.zero_apply]
  have hs : HasFPowerSeriesAt (F p) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
    simpa only [hcoeff, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] using
      (hF p).hasFPowerSeriesAt
  exact hs.eventually_eq_zero

/-- One GIVEN connected analytic domain works for all labels. Identity
continuation replaces an invalid intersection of infinitely many germ domains. -/
theorem zero_on_preconnected {P : Type*} (D : P → P) (F : P → ℂ → ℂ)
    (S : Set ℂ) (hS : IsPreconnected S) (hN : S ∈ 𝓝 (0 : ℂ))
    (hF : ∀ p, AnalyticOnNhd ℂ (F p) S)
    (hD : ∀ p z, z ∈ S → HasDerivAt (F p) (F (D p) z) z)
    (h0 : ∀ p, F p 0 = 0) : ∀ p z, z ∈ S → F p z = 0 := by
  have hz : (0 : ℂ) ∈ S := mem_of_mem_nhds hN
  have hd (p : P) : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (F p) (F (D p) z) z :=
    Filter.mem_of_superset hN (fun z h => hD p z h)
  intro p z hzs
  exact (hF p).eqOn_zero_of_preconnected_of_eventuallyEq_zero hS hz
    (zero_germ D F (fun q => hF q 0 hz) hd h0 p) hzs

end ProjectiveTwistorEinsteinGerms.AnalyticDerivativeChain
