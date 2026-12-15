module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_incidence_jet_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

theorem S_9_7_finite_incidence_jet_uniqueness_v1_v1
    (hInverse : T_6_2_compact_parameter_inverse)
    (hCompose : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_incidence_jet_uniqueness_v1 := by
  intro ι _ N F G X Y x D hF hG hD hX hY hX0 hY0 hGerm hObs
  let x₀ : ℂ × (ι → ℂ) := (0, x)
  let C : Set (ℂ × (ι → ℂ)) := {x₀}
  have hCenter : x₀ ∈ C := Set.mem_singleton x₀
  obtain ⟨U, V, J, hU, hCU, _, hCV, _, hLeft, _, hJ⟩ :=
    hInverse F C isCompact_singleton (by
      intro u hu v hv _
      exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) (by
      intro u hu
      have hu' : u = x₀ := Set.mem_singleton_iff.mp hu
      rwa [hu']) (by
      intro u hu
      have hu' : u = x₀ := Set.mem_singleton_iff.mp hu
      rw [hu']
      exact ⟨D, hD⟩)
  have hJA : AnalyticAt ℂ J (0, F (0, x)) := hJ _ (hCV ⟨x₀, hCenter, rfl⟩)
  let F_X := fun ε => F (ε, X ε)
  let F_Y := fun ε => F (ε, Y ε)
  have hPairX : AnalyticAt ℂ (fun ε : ℂ => (ε, X ε)) 0 := analyticAt_id.prod hX
  have hPairY : AnalyticAt ℂ (fun ε : ℂ => (ε, Y ε)) 0 := analyticAt_id.prod hY
  have hAnalX : AnalyticAt ℂ F_X 0 := by
    have h : AnalyticAt ℂ F (0, X 0) := by rwa [hX0]
    exact h.comp (f := fun ε : ℂ => (ε, X ε)) hPairX
  have hAnalY : AnalyticAt ℂ F_Y 0 := by
    have h : AnalyticAt ℂ F (0, Y 0) := by rwa [hY0]
    exact h.comp (f := fun ε : ℂ => (ε, Y ε)) hPairY
  have hComposeY : jetTruncVec N F_Y = jetTruncVec N (fun ε => G (ε, Y ε)) := by
    funext a
    let pr : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj a
    have haF : AnalyticAt ℂ (fun u : ℂ × (ι → ℂ) => F u a) (0, Y 0) := by
      rw [hY0]
      exact (pr.analyticAt _).comp hF
    have haG : AnalyticAt ℂ (fun u : ℂ × (ι → ℂ) => G u a) (0, Y 0) := by
      rw [hY0]
      exact (pr.analyticAt _).comp hG
    have ha : ∀ᶠ y in 𝓝 (Y 0), jetTrunc N (fun ε => F (ε, y) a) =
        jetTrunc N (fun ε => G (ε, y) a) := by
      rw [hY0]
      exact hGerm.mono fun _ h => congrArg (fun v : ι → JetAlgebra N => v a) h
    change jetTrunc N (fun ε => F (ε, Y ε) a) = jetTrunc N (fun ε => G (ε, Y ε) a)
    exact hCompose ι N (fun u => F u a) (fun u => G u a) Y Y hY hY haF haG ha rfl
  have hSame : jetTruncVec N F_X = jetTruncVec N F_Y := hObs.trans hComposeY.symm
  have hRestr (B : ℂ → ι → ℂ) (hB : AnalyticAt ℂ (fun ε : ℂ => (ε, B ε)) 0) (hB0 : B 0 = x) :
      ∀ᶠ ε in 𝓝 (0 : ℂ), J (ε, F (ε, B ε)) = B ε := by
    have hLoc : U ∈ 𝓝 ((0 : ℂ), B 0) := by rw [hB0]; exact hU.mem_nhds (hCU hCenter)
    exact (hB.continuousAt.eventually hLoc).mono fun ε he => hLeft (ε, B ε) he
  funext a
  let Jₐ := fun u : ℂ × (ι → ℂ) => J u a
  let pr : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj a
  have hJₐ : AnalyticAt ℂ Jₐ (0, F_X 0) := by
    change AnalyticAt ℂ Jₐ (0, F (0, X 0))
    rw [hX0]
    exact (pr.analyticAt _).comp hJA
  have hSameJ := hCompose ι N Jₐ Jₐ F_X F_Y hAnalX hAnalY hJₐ hJₐ
    (Filter.Eventually.of_forall fun _ => rfl) hSame
  have hJL := hCal.1.2.1 N ((hRestr X hPairX hX0).mono fun _ h => congrArg (fun v : ι → ℂ => v a) h)
  have hJR := hCal.1.2.1 N ((hRestr Y hPairY hY0).mono fun _ h => congrArg (fun v : ι → ℂ => v a) h)
  exact hJL.symm.trans (hSameJ.trans hJR)

end ProjectiveTwistorEinsteinGerms.Cards

end
