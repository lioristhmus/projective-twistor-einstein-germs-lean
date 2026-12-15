module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_glue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- `A i = A₁ i + h₁` on `U₁ ∩ V₁` and `A₂ i + h₂` elsewhere; the two formulas agree on the
overlap inside `B`, so near every point `A i` is one of them. -/
theorem S_cousin_glue_v1 : T_cousin_glue := by
  intro X _ _ ι W c U₁ U₂ V₁ V₂ B A₁ A₂ h₁ h₂ hW hU₁ hU₂ hV₁ hV₂ hB hA₁ hA₂ hr₁ hr₂ hh₁ hh₂ hsp
  classical
  let A : ι → X → ℂ := fun i p => if p ∈ U₁ ∩ V₁ then A₁ i p + h₁ p else A₂ i p + h₂ p
  have k1 : ∀ i p, p ∈ U₁ ∩ V₁ → A i p = A₁ i p + h₁ p := by
    intro i p hp
    exact ite_eq_left hp
  have k2 : ∀ i p, p ∈ W i → p ∈ B → p ∈ U₂ ∩ V₂ → A i p = A₂ i p + h₂ p := by
    intro i p hpi hpB hp2
    show (if p ∈ U₁ ∩ V₁ then A₁ i p + h₁ p else A₂ i p + h₂ p) = _
    split_ifs with h
    · have e := hsp i p ⟨⟨⟨⟨⟨hpi, h.1⟩, hp2.1⟩, h.2⟩, hp2.2⟩, hpB⟩
      linear_combination e
    · rfl
  refine ⟨A, fun i p hp => ?_, fun i j p hp => ?_⟩
  · obtain ⟨hpi, hpB, hpU⟩ := hp
    by_cases h1 : p ∈ U₁ ∩ V₁
    · have hN : IsOpen (W i ∩ (U₁ ∩ V₁)) := (hW i).inter (hU₁.inter hV₁)
      have d1 : DifferentiableAt ℂ (A₁ i) p :=
        (hA₁ i).differentiableAt (((hW i).inter hU₁).mem_nhds ⟨hpi, h1.1⟩)
      have d2 : DifferentiableAt ℂ h₁ p := hh₁.differentiableAt (hV₁.mem_nhds h1.2)
      have hev : A i =ᶠ[𝓝 p] fun q => A₁ i q + h₁ q :=
        Filter.eventually_of_mem (hN.mem_nhds ⟨hpi, h1⟩) (fun q hq => k1 i q hq.2)
      exact ((d1.add d2).congr_of_eventuallyEq hev).differentiableWithinAt
    · have h2 : p ∈ U₂ ∩ V₂ := hpU.resolve_left h1
      have hN : IsOpen (W i ∩ B ∩ (U₂ ∩ V₂)) := ((hW i).inter hB).inter (hU₂.inter hV₂)
      have d1 : DifferentiableAt ℂ (A₂ i) p :=
        (hA₂ i).differentiableAt (((hW i).inter hU₂).mem_nhds ⟨hpi, h2.1⟩)
      have d2 : DifferentiableAt ℂ h₂ p := hh₂.differentiableAt (hV₂.mem_nhds h2.2)
      have hev : A i =ᶠ[𝓝 p] fun q => A₂ i q + h₂ q :=
        Filter.eventually_of_mem (hN.mem_nhds ⟨⟨hpi, hpB⟩, h2⟩)
          (fun q hq => k2 i q hq.1.1 hq.1.2 hq.2)
      exact ((d1.add d2).congr_of_eventuallyEq hev).differentiableWithinAt
  · obtain ⟨⟨hpi, hpj⟩, hpB, hpU⟩ := hp
    by_cases h1 : p ∈ U₁ ∩ V₁
    · rw [k1 i p h1, k1 j p h1, hr₁ i j p ⟨⟨hpi, hpj⟩, h1.1⟩]
      ring
    · have h2 : p ∈ U₂ ∩ V₂ := hpU.resolve_left h1
      rw [k2 i p hpi hpB h2, k2 j p hpj hpB h2, hr₂ i j p ⟨⟨hpi, hpj⟩, h2.1⟩]
      ring

end ProjectiveTwistorEinsteinGerms.Cards
