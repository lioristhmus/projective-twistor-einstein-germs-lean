module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_trunc_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_5_5_marked_trunc_germ_v1.trunc_germ (C_5_jet_coeff_basic : T_5_jet_coeff_basic)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    {n : ℕ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc n f = jetTrunc n g := by
  apply (C_5_jet_coeff_basic n).2.2.2.2.2
  intro k hk
  rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
  simp only [hk, ↓reduceIte, ampTaylorCoeff, h.iteratedDeriv_eq k]

/-- Proof: an element of `A_n` is determined by its coefficients; each retained coefficient
of a truncation is an iterated derivative at zero, which only depends on the germ. -/
theorem S_5_5_marked_trunc_germ_v1 (h₁ : T_5_jet_coeff_basic) (h₂ : T_6_jet_coeff_trunc_formula) :
    T_5_5_marked_trunc_germ := by
  unfold T_5_5_marked_trunc_germ
  exact S_5_5_marked_trunc_germ_v1.trunc_germ h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
