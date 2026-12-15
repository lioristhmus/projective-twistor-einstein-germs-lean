module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_difference
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- `g = A₂ i - A₁ i` for a chosen `i`; independent of `i` because both solve the same
cocycle, hence locally equal to one difference of holomorphic functions. -/
theorem S_cousin_difference_v1 : T_cousin_difference := by
  intro X _ _ ι W c U₁ U₂ A₁ A₂ hW hU₁ hU₂ hA₁ hA₂ hr₁ hr₂
  classical
  let g : X → ℂ := fun p =>
    if h : ∃ i, p ∈ W i then A₂ h.choose p - A₁ h.choose p else 0
  have key : ∀ i, ∀ p ∈ W i ∩ U₁ ∩ U₂, g p = A₂ i p - A₁ i p := by
    intro i p hp
    obtain ⟨⟨hpi, hp1⟩, hp2⟩ := hp
    have hex : ∃ i, p ∈ W i := ⟨i, hpi⟩
    have hj : p ∈ W hex.choose := hex.choose_spec
    have e1 := hr₁ i hex.choose p ⟨⟨hpi, hj⟩, hp1⟩
    have e2 := hr₂ i hex.choose p ⟨⟨hpi, hj⟩, hp2⟩
    show (if h : ∃ i, p ∈ W i then A₂ h.choose p - A₁ h.choose p else 0) = _
    split_ifs
    linear_combination e1 - e2
  refine ⟨g, fun p hp => ?_, key⟩
  obtain ⟨⟨hp1, hp2⟩, hpW⟩ := hp
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hpW
  have hN : IsOpen (W i ∩ U₁ ∩ U₂) := ((hW i).inter hU₁).inter hU₂
  have hpN : p ∈ W i ∩ U₁ ∩ U₂ := ⟨⟨hpi, hp1⟩, hp2⟩
  have d2 : DifferentiableAt ℂ (A₂ i) p :=
    (hA₂ i).differentiableAt (((hW i).inter hU₂).mem_nhds ⟨hpi, hp2⟩)
  have d1 : DifferentiableAt ℂ (A₁ i) p :=
    (hA₁ i).differentiableAt (((hW i).inter hU₁).mem_nhds ⟨hpi, hp1⟩)
  have hev : g =ᶠ[𝓝 p] fun q => A₂ i q - A₁ i q :=
    Filter.eventually_of_mem (hN.mem_nhds hpN) (fun q hq => key i q hq)
  exact ((d2.sub d1).congr_of_eventuallyEq hev).differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
