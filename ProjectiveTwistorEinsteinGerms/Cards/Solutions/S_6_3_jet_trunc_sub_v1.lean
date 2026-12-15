module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_sub

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Amplitude
open scoped Topology

theorem S_6_3_jet_trunc_sub_v1.main (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g := by
  have hadd := (hRing N (fun ε => f ε - g ε) g (hf.sub hg) hg).1
  rw [show (fun ε => f ε - g ε + g ε) = f from funext fun _ => sub_add_cancel _ _] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

theorem S_6_3_jet_trunc_sub_v1 (h₁ : T_6_jet_trunc_ring_hom) : T_6_3_jet_trunc_sub := by
  unfold T_6_3_jet_trunc_sub
  exact S_6_3_jet_trunc_sub_v1.main h₁

end ProjectiveTwistorEinsteinGerms.Cards
