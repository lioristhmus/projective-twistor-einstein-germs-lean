module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_ring_hom_v1 (h₁ : T_6_jet_trunc_remainder)
    (h₂ : T_6_jet_trunc_of_remainder) : T_6_jet_trunc_ring_hom := by
  unfold T_6_jet_trunc_remainder at h₁
  unfold T_6_jet_trunc_of_remainder at h₂
  unfold T_6_jet_trunc_ring_hom
  intro N f g hf hg
  obtain ⟨u, hu, hfu⟩ := h₁ N f hf
  obtain ⟨v, hv, hgv⟩ := h₁ N g hg
  refine ⟨?_, ?_, ?_⟩
  · have e := h₂ N (fun ε => f ε + g ε) (fun ε => u ε + v ε)
      (jetTruncPoly N f + jetTruncPoly N g) (by fun_prop)
      (Filter.Eventually.of_forall fun ε => by
        show f ε + g ε = (jetTruncPoly N f + jetTruncPoly N g).eval ε + ε ^ (N + 1) * (u ε + v ε)
        rw [hfu ε, hgv ε, Polynomial.eval_add]
        ring)
    rw [e]
    unfold jetTrunc
    exact map_add _ _ _
  · have e := h₂ N (fun ε => f ε * g ε)
      (fun ε => (f ε - ε ^ (N + 1) * u ε) * v ε + u ε * g ε)
      (jetTruncPoly N f * jetTruncPoly N g) (by fun_prop)
      (Filter.Eventually.of_forall fun ε => by
        show f ε * g ε = (jetTruncPoly N f * jetTruncPoly N g).eval ε +
          ε ^ (N + 1) * ((f ε - ε ^ (N + 1) * u ε) * v ε + u ε * g ε)
        rw [Polynomial.eval_mul, hfu ε, hgv ε]
        ring)
    rw [e]
    unfold jetTrunc
    exact map_mul _ _ _
  · intro c
    have e := h₂ N (fun _ => c) (fun _ => 0) (Polynomial.C c) analyticAt_const
      (Filter.Eventually.of_forall fun ε => by simp)
    rw [e]
    exact AdjoinRoot.mk_C c

end ProjectiveTwistorEinsteinGerms.Cards
