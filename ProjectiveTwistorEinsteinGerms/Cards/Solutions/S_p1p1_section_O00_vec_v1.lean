module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_section_O00_vec_v1 (h0 : T_p1p1_section_O00) : T_p1p1_section_O00_vec := by
  unfold T_p1p1_section_O00 at h0
  unfold T_p1p1_section_O00_vec
  intro r s hd h1 h2
  have hk : ∀ k : Fin r, ∃ c : ℂ, ∀ (i j : Bool) (p : ℂ × ℂ), s i j p k = c := by
    intro k
    exact h0 (fun i j p => s i j p k) (fun i j => differentiable_pi.1 (hd i j) k)
      (fun j p hp => congrFun (h1 j p hp) k) (fun i p hp => congrFun (h2 i p hp) k)
  choose c hc using hk
  exact ⟨c, fun i j p => funext fun k => hc k i j p⟩

end ProjectiveTwistorEinsteinGerms.Cards
