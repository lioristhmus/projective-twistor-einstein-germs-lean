module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Substituting an analytic function into a polynomial gives an analytic function. -/
theorem S_6_jet_trunc_eq_iff_congruent_v1.poly_analytic (p : Polynomial ℂ) (u : ℂ → ℂ)
    (hu : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (fun ε => p.eval (u ε)) 0 := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    fun_prop
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    fun_prop
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    fun_prop

theorem S_6_jet_trunc_eq_iff_congruent_v1 (h₁ : T_6_jet_trunc_remainder)
    (h₂ : T_6_jet_trunc_of_remainder) : T_6_jet_trunc_eq_iff_congruent := by
  unfold T_6_jet_trunc_remainder at h₁
  unfold T_6_jet_trunc_of_remainder at h₂
  unfold T_6_jet_trunc_eq_iff_congruent
  intro N f g hf hg
  unfold JetCongruent
  obtain ⟨u, hu, hfu⟩ := h₁ N f hf
  obtain ⟨v, hv, hgv⟩ := h₁ N g hg
  constructor
  · intro H
    unfold jetTrunc at H
    rw [AdjoinRoot.mk_eq_mk, vanishingPolynomial] at H
    obtain ⟨Q, hQ⟩ := H
    have hQa : AnalyticAt ℂ (fun ε => Q.eval ε) 0 :=
      S_6_jet_trunc_eq_iff_congruent_v1.poly_analytic Q (fun ε => ε) analyticAt_id
    refine ⟨fun ε => Q.eval ε + (u ε - v ε), by fun_prop,
      Filter.Eventually.of_forall fun ε => ?_⟩
    show f ε - g ε = ε ^ (N + 1) • (Q.eval ε + (u ε - v ε))
    have hQε := congrArg (fun P : Polynomial ℂ => P.eval ε) hQ
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X] at hQε
    rw [hfu ε, hgv ε, smul_eq_mul]
    linear_combination hQε
  · rintro ⟨k, hk, hke⟩
    have e := h₂ N f (fun ε => v ε + k ε) (jetTruncPoly N g) (by fun_prop)
      (hke.mono fun ε hε => by
        rw [smul_eq_mul] at hε
        show f ε = (jetTruncPoly N g).eval ε + ε ^ (N + 1) * (v ε + k ε)
        linear_combination hε + hgv ε)
    rw [e]
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
