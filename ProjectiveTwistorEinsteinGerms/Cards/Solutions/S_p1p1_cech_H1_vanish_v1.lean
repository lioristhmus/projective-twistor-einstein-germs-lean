module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_cech_H1_vanish_v1 (hfam : T_p1p1_cech_H1_vanish_family) :
    T_p1p1_cech_H1_vanish := by
  unfold T_p1p1_cech_H1_vanish_family at hfam
  unfold T_p1p1_cech_H1_vanish
  intro a b R R' c ha hb hR' hR'R hc hcoc
  have hc' : IsP1P1Family1 (Set.univ : Set ℂ) R (fun σ τ (_ : ℂ) => c σ τ) := by
    intro σ τ
    exact (hc σ τ).comp differentiableOn_snd (fun q hq => hq.2)
  obtain ⟨f, hf, heq⟩ := hfam ℂ Set.univ a b R R' (fun σ τ _ => c σ τ) isOpen_univ ha hb hR'
    hR'R hc' (fun _ _ => hcoc)
  refine ⟨fun σ => f σ 0, fun σ => ?_, fun σ τ p hp => heq 0 (Set.mem_univ 0) σ τ p hp⟩
  exact (hf σ).comp ((differentiableOn_const (0 : ℂ)).prodMk differentiableOn_id)
    (fun p hp => ⟨Set.mem_univ 0, hp⟩)

end ProjectiveTwistorEinsteinGerms.Cards
