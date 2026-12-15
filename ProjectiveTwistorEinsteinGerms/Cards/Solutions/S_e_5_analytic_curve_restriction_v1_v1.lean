module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_analytic_curve_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

private theorem curve_prod {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Set P} {W : Set ℂ} {γ : ℂ → P} {D : Set X}
    {F : P × X → Y} (hγ : AnalyticOnNhd ℂ γ W) (hm : Set.MapsTo γ W I)
    (hF : AnalyticOnNhd ℂ F (I ×ˢ D)) :
    AnalyticOnNhd ℂ (fun z : ℂ × X => F (γ z.1,z.2)) (W ×ˢ D) := by
  intro z hz
  have hmap : AnalyticAt ℂ (fun w : ℂ × X => (γ w.1,w.2)) z :=
    ((hγ z.1 hz.1).comp ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt z)).prod
      ((ContinuousLinearMap.snd ℂ ℂ X).analyticAt z)
  exact (hF (γ z.1,z.2) ⟨hm hz.1,hz.2⟩).comp_of_eq hmap rfl

theorem S_e_5_analytic_curve_restriction_v1_v1 (hE5 : T_e_5_filtration_families) :
    T_e_5_analytic_curve_restriction_v1 := by
  intro P _ _ _ I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h W γ hW h0 hγ hm
  obtain ⟨_,_,hr,hU,hO,hD,hL,hA,hg,hE,hφ,hH,hΓ⟩ := h
  have hc : IsHoloShortLeafFamily W (Λ ∘ γ) (g ∘ γ) ρ (E ∘ γ) R₀ r ε
      (U ∘ γ) (O ∘ γ) U_in O_in (φ ∘ γ) (H ∘ γ) (Γ ∘ γ) :=
    ⟨hW,⟨0,h0⟩,hr,hU,hO,fun t ht => hD (γ t) (hm ht),hL,hA,
      fun i j => curve_prod hγ hm (hg i j), fun i j => curve_prod hγ hm (hE i j),
      curve_prod hγ hm hφ, fun a => curve_prod hγ hm (hH a), fun a => curve_prod hγ hm (hΓ a)⟩
  exact ⟨hc,fun N => hE5.2.2.1 N W _ _ ρ _ R₀ r ε _ _ U_in O_in _ _ _ h0 hc⟩

end ProjectiveTwistorEinsteinGerms.Cards
