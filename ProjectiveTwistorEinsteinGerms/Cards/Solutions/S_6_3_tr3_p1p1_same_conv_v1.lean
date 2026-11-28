module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology NNReal

private theorem tr3_p1Same_conv {a a' : Bool} {u u' : ℂ} (h : P1Same a u a' u') :
    tr3P1Conv a a' u = u' ∧ ContinuousAt (tr3P1Conv a a') u ∧
      ∀ᶠ y in 𝓝 u, P1Same a y a' (tr3P1Conv a a' y) := by
  rcases h with ⟨hab, huu⟩ | ⟨hab, hu0, hu'⟩
  · have hc : tr3P1Conv a a' = fun y => y := by
      funext y
      simp [tr3P1Conv, hab]
    refine ⟨?_, ?_, ?_⟩
    · rw [hc]
      exact huu
    · rw [hc]
      exact continuousAt_id
    · exact Filter.Eventually.of_forall fun y => Or.inl ⟨hab, by rw [hc]⟩
  · have hc : tr3P1Conv a a' = fun y => y⁻¹ := by
      funext y
      simp [tr3P1Conv, hab]
    refine ⟨?_, ?_, ?_⟩
    · rw [hc, hu']
    · rw [hc]
      exact continuousAt_inv₀ hu0
    · filter_upwards [eventually_ne_nhds hu0] with y hy
      exact Or.inr ⟨hab, hy, by rw [hc]⟩

private theorem tr3_p1p1Same_conv {A B a' b' : Bool} {u u' : ℂ × ℂ} (h : P1P1Same A B u a' b' u') :
    tr3Conv A B a' b' u = u' ∧ ContinuousAt (tr3Conv A B a' b') u ∧
      ∀ᶠ y in 𝓝 u, P1P1Same A B y a' b' (tr3Conv A B a' b' y) := by
  obtain ⟨e1, c1, ev1⟩ := tr3_p1Same_conv h.1
  obtain ⟨e2, c2, ev2⟩ := tr3_p1Same_conv h.2
  refine ⟨Prod.ext e1 e2, ?_, ?_⟩
  · exact (c1.tendsto.comp (continuous_fst.tendsto u)).prodMk_nhds
      (c2.tendsto.comp (continuous_snd.tendsto u))
  · filter_upwards [(continuous_fst.tendsto u).eventually ev1,
      (continuous_snd.tendsto u).eventually ev2] with y hy1 hy2
    exact ⟨hy1, hy2⟩

/-- The card `T_6_3_tr3_p1p1_same_conv`. -/
theorem S_6_3_tr3_p1p1_same_conv_v1 :
    T_6_3_tr3_p1p1_same_conv := by
  unfold T_6_3_tr3_p1p1_same_conv
  intro A B a' b' u u' h
  exact @tr3_p1p1Same_conv A B a' b' u u' h

end ProjectiveTwistorEinsteinGerms.Cards
