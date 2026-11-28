module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_congr_germ

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter

open scoped Topology

/-- Amplitude jets only see the germ at `ε = 0`. -/
private theorem tgJetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

/-- The card `T_6_3_tg_jet_trunc_congr_germ`. -/
theorem S_6_3_tg_jet_trunc_congr_germ_v1 :
    T_6_3_tg_jet_trunc_congr_germ := by
  unfold T_6_3_tg_jet_trunc_congr_germ
  intro N f g h
  exact @tgJetTrunc_congr_germ N f g h

end ProjectiveTwistorEinsteinGerms.Cards
