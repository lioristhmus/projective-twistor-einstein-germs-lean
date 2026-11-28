module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_explicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_solves
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_structure

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_potential_explicit_v1.mono {r r' : ℝ} (h : r ≤ r') :
    c1Polydisc r ⊆ c1Polydisc r' :=
  Metric.ball_subset_ball h

theorem S_c_1_potential_explicit_v1 (h₁ : T_c_1_potential_solves)
    (h₂ : T_c_1_potential_structure) : T_c_1_potential_explicit := by
  have hs := h₁
  unfold T_c_1_potential_solves at hs
  have ht := h₂
  unfold T_c_1_potential_structure at ht
  unfold T_c_1_potential_explicit
  intro ε hε
  obtain ⟨c₁, C, hc₁, hC, h1⟩ := hs ε hε
  obtain ⟨c₂, hc₂, h2, h3, h4, h5⟩ := ht ε hε
  have hsub1 : ∀ R : ℝ, 0 < R → c1Polydisc (min c₁ c₂ * R) ⊆ c1Polydisc (c₁ * R) :=
    fun R hR => S_c_1_potential_explicit_v1.mono
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hR.le)
  have hsub2 : ∀ R : ℝ, 0 < R → c1Polydisc (min c₁ c₂ * R) ⊆ c1Polydisc (c₂ * R) :=
    fun R hR => S_c_1_potential_explicit_v1.mono
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hR.le)
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  unfold IsC1BoundedPotential
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · intro R M S hR hS hM
    obtain ⟨hd, hsy, hric, hb⟩ := h1 R M S hR hS hM
    refine ⟨hd.mono (hsub1 R hR), fun x hx => hsy x (hsub1 R hR hx),
      fun x hx => hric x (hsub1 R hR hx), fun x hx => hb x (hsub1 R hR hx)⟩
  · intro R S S' z z' hR hS hS' x hx
    exact h2 R S S' z z' hR hS hS' x (hsub2 R hR hx)
  · intro k U R M S hU hR hd hS hM
    exact (h4 k U R M S hU hR hd hS hM).mono (Set.prod_mono subset_rfl (hsub2 R hR))
  · intro hε' R S hR hS hreal y hy a b
    exact h5 hε' R S hR hS hreal y (hsub2 R hR hy) a b

end ProjectiveTwistorEinsteinGerms.Cards
