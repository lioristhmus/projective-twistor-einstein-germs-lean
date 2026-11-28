module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_trunc_inv_v1 (h₁ : T_6_jet_trunc_of_remainder) (h₂ : T_6_jet_trunc_ring_hom) :
    T_6_jet_trunc_inv := by
  unfold T_6_jet_trunc_of_remainder at h₁
  unfold T_6_jet_trunc_ring_hom at h₂
  unfold T_6_jet_trunc_inv
  intro N f hf hf0
  have hinv : AnalyticAt ℂ (fun ε => (f ε)⁻¹) 0 := hf.inv hf0
  have hmul := (h₂ N (fun ε => (f ε)⁻¹) f hinv hf).2.1
  have hne : ∀ᶠ ε in nhds (0 : ℂ), f ε ≠ 0 := hf.continuousAt.eventually_ne hf0
  have hone := h₁ N (fun ε => (f ε)⁻¹ * f ε) (fun _ => 0) 1 analyticAt_const
    (hne.mono fun ε hε => by simp [hε])
  rw [← hmul]
  exact hone.trans (map_one _)

end ProjectiveTwistorEinsteinGerms.Cards
