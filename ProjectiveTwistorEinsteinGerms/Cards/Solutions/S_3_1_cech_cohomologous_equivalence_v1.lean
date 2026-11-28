module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_cohomologous_equivalence_v1.chart_iff (δ ρ : ℝ) (p : CechPt) :
    p ∈ cechChartDomain δ ρ ↔ (‖p.1‖ < δ ∧ ‖p.2‖ < ρ) :=
  Iff.rfl

theorem S_3_1_cech_cohomologous_equivalence_v1.raw_iff (δ ρ : ℝ) (p : CechPt) :
    p ∈ cechOverlapDomain δ ρ ↔
      (p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ) :=
  Iff.rfl

theorem S_3_1_cech_cohomologous_equivalence_v1.mono (δ ρ δ' ρ' : ℝ) (hδ : δ' ≤ δ)
    (hρ : ρ' ≤ ρ) :
    cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ ∧
      cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ := by
  have hc : cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ := by
    intro p hp
    obtain ⟨h1, h2⟩ := (S_3_1_cech_cohomologous_equivalence_v1.chart_iff δ' ρ' p).1 hp
    exact (S_3_1_cech_cohomologous_equivalence_v1.chart_iff δ ρ p).2
      ⟨lt_of_lt_of_le h1 hδ, lt_of_lt_of_le h2 hρ⟩
  refine ⟨hc, ?_⟩
  intro p hp
  obtain ⟨hp1, h0, hs⟩ := (S_3_1_cech_cohomologous_equivalence_v1.raw_iff δ' ρ' p).1 hp
  exact (S_3_1_cech_cohomologous_equivalence_v1.raw_iff δ ρ p).2 ⟨hc hp1, h0, hc hs⟩

theorem S_3_1_cech_cohomologous_equivalence_v1 : T_3_1_cech_cohomologous_equivalence := by
  unfold T_3_1_cech_cohomologous_equivalence
  intro m
  constructor
  · intro x
    obtain ⟨⟨δ₁, ρ₁, F₁⟩, hx⟩ := x
    have hx' : 0 < δ₁ ∧ 1 < ρ₁ ∧ DifferentiableOn ℂ F₁ (cechOverlapDomain δ₁ ρ₁) := hx
    show CechCohomologous m δ₁ ρ₁ F₁ δ₁ ρ₁ F₁
    unfold CechCohomologous CechCoboundaryOn
    refine ⟨δ₁, ρ₁, hx'.1, hx'.2.1, le_refl δ₁, le_refl δ₁, le_refl ρ₁, le_refl ρ₁,
      fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
    intro p _
    show F₁ p - F₁ p = p.2 ^ m * 0 - 0
    rw [sub_self, mul_zero, sub_zero]
  · intro x y hxy
    obtain ⟨⟨δ₁, ρ₁, F₁⟩, _hx⟩ := x
    obtain ⟨⟨δ₂, ρ₂, F₂⟩, _hy⟩ := y
    have h : CechCohomologous m δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ := hxy
    unfold CechCohomologous CechCoboundaryOn at h
    obtain ⟨δ, ρ, hδ, hρ, h1, h2, h3, h4, aN, aS, hN, hS, e⟩ := h
    show CechCohomologous m δ₂ ρ₂ F₂ δ₁ ρ₁ F₁
    unfold CechCohomologous CechCoboundaryOn
    refine ⟨δ, ρ, hδ, hρ, h2, h1, h4, h3, fun p => -aN p, fun p => -aS p,
      DifferentiableOn.fun_neg hN, DifferentiableOn.fun_neg hS, ?_⟩
    intro p hp
    have e' : F₁ p - F₂ p = p.2 ^ m * aS (cechSouthCoord p) - aN p := e p hp
    show F₂ p - F₁ p = p.2 ^ m * -aS (cechSouthCoord p) - -aN p
    linear_combination -e'
  · intro x y z hxy hyz
    obtain ⟨⟨δ₁, ρ₁, F₁⟩, _hx⟩ := x
    obtain ⟨⟨δ₂, ρ₂, F₂⟩, _hy⟩ := y
    obtain ⟨⟨δ₃, ρ₃, F₃⟩, _hz⟩ := z
    have h₁ : CechCohomologous m δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ := hxy
    have h₂ : CechCohomologous m δ₂ ρ₂ F₂ δ₃ ρ₃ F₃ := hyz
    unfold CechCohomologous CechCoboundaryOn at h₁ h₂
    obtain ⟨δ, ρ, hδ, hρ, a1, -, a3, -, aN, aS, hN, hS, e₁⟩ := h₁
    obtain ⟨δ', ρ', hδ', hρ', -, b2, -, b4, bN, bS, hN', hS', e₂⟩ := h₂
    show CechCohomologous m δ₁ ρ₁ F₁ δ₃ ρ₃ F₃
    unfold CechCohomologous CechCoboundaryOn
    obtain ⟨c1, o1⟩ := S_3_1_cech_cohomologous_equivalence_v1.mono δ ρ (min δ δ') (min ρ ρ')
      (min_le_left δ δ') (min_le_left ρ ρ')
    obtain ⟨c2, o2⟩ := S_3_1_cech_cohomologous_equivalence_v1.mono δ' ρ' (min δ δ') (min ρ ρ')
      (min_le_right δ δ') (min_le_right ρ ρ')
    refine ⟨min δ δ', min ρ ρ', lt_min hδ hδ', lt_min hρ hρ',
      le_trans (min_le_left δ δ') a1, le_trans (min_le_right δ δ') b2,
      le_trans (min_le_left ρ ρ') a3, le_trans (min_le_right ρ ρ') b4,
      fun p => aN p + bN p, fun p => aS p + bS p,
      DifferentiableOn.fun_add (DifferentiableOn.mono hN c1) (DifferentiableOn.mono hN' c2),
      DifferentiableOn.fun_add (DifferentiableOn.mono hS c1) (DifferentiableOn.mono hS' c2), ?_⟩
    intro p hp
    have e₁' : F₁ p - F₂ p = p.2 ^ m * aS (cechSouthCoord p) - aN p := e₁ p (o1 hp)
    have e₂' : F₂ p - F₃ p = p.2 ^ m * bS (cechSouthCoord p) - bN p := e₂ p (o2 hp)
    show F₁ p - F₃ p =
      p.2 ^ m * (aS (cechSouthCoord p) + bS (cechSouthCoord p)) - (aN p + bN p)
    linear_combination e₁' + e₂'

end ProjectiveTwistorEinsteinGerms.Cards
