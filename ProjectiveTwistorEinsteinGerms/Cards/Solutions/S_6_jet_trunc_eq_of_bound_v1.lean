module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_of_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_vanish_of_bound
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_trunc_eq_of_bound_v1 (h₁ : T_6_jet_trunc_remainder)
    (h₂ : T_6_jet_trunc_of_remainder) (h₃ : T_6_jet_coeff_vanish_of_bound) :
    T_6_jet_trunc_eq_of_bound := by
  unfold T_6_jet_trunc_remainder at h₁
  unfold T_6_jet_trunc_of_remainder at h₂
  unfold T_6_jet_coeff_vanish_of_bound at h₃
  unfold T_6_jet_trunc_eq_of_bound
  intro N f g r C hr hf hg hb
  have hball : Metric.ball (0 : ℂ) r ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hr
  have hdd : DifferentiableOn ℂ (fun ε => f ε - g ε) (Metric.ball 0 r) := hf.fun_sub hg
  have hvan := h₃ ℂ (fun ε => f ε - g ε) N r C hr hdd hb
  have hpoly : jetTruncPoly N (fun ε => f ε - g ε) = 0 := by
    unfold jetTruncPoly
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [hvan n hnN, Polynomial.C_0, zero_mul]
  obtain ⟨k, hk, hke⟩ := h₁ N (fun ε => f ε - g ε) (hdd.analyticAt hball)
  obtain ⟨v, hv, hgv⟩ := h₁ N g (hg.analyticAt hball)
  have e := h₂ N f (fun ε => v ε + k ε) (jetTruncPoly N g) (by fun_prop)
    (Filter.Eventually.of_forall fun ε => by
      have h1 : f ε - g ε =
          (jetTruncPoly N (fun ε => f ε - g ε)).eval ε + ε ^ (N + 1) * k ε := hke ε
      rw [hpoly, Polynomial.eval_zero, zero_add] at h1
      show f ε = (jetTruncPoly N g).eval ε + ε ^ (N + 1) * (v ε + k ε)
      linear_combination h1 + hgv ε)
  rw [e]
  rfl

end ProjectiveTwistorEinsteinGerms.Cards
