module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_normal_metric_composition_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_highest_direction_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_9_7_flat_normal_metric_composition_jet_v1_v1
    (hShift : T_6_3_highest_direction_variation)
    (hLift : T_5_jet_lift)
    (hTrunc : T_6_jet_trunc_truncate)
    (hTop : T_5_ft13_defect_and_constant_v1)
    (hCalc : T_5_ft14_step_jet_calculus_v1)
    (hCompose : T_6_jet_multivariate_comp_congruent) :
    T_9_7_flat_normal_metric_composition_jet_v1 := by
  classical
  intro ι _ N F G u v hu hv hF hG hFlat hSame hLow
  have hInc (a : ι) : ∃ c : ℂ,
      jetTrunc (N + 1) (fun ε => v ε a) =
        jetTrunc (N + 1) (fun ε => u ε a) + c • highestGenerator N := by
    let f := fun ε => u ε a
    let g := fun ε => v ε a
    have hl : jetTrunc N f = jetTrunc N g := congrArg (fun V : ι → JetAlgebra N => V a) hLow
    have hu' := (hLift N).2.2.2.2.1 (jetTrunc N f) (jetTrunc (N + 1) f)
    have hv' := (hLift N).2.2.2.2.1 (jetTrunc N f) (jetTrunc (N + 1) g)
    obtain ⟨c₁, hc₁, _⟩ := hu'.1 (hTrunc N (N + 1) (Nat.le_succ N) f)
    obtain ⟨c₂, hc₂, _⟩ := hv'.1 ((hTrunc N (N + 1) (Nat.le_succ N) g).trans hl.symm)
    refine ⟨c₂ - c₁, ?_⟩
    change jetTrunc (N + 1) g = jetTrunc (N + 1) f + (c₂ - c₁) • highestGenerator N
    rw [hc₂, hc₁, sub_smul]
    abel
  choose δ hδ using hInc
  let u' := fun ε => u ε + ε ^ (N + 1) • δ
  have hPart (a : ι) : AnalyticAt ℂ (fun ε => u ε a) 0 :=
    ((ContinuousLinearMap.proj a : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp hu
  have hPoly (a : ι) : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1) * δ a) 0 :=
    (analyticAt_id.pow (N + 1)).fun_mul analyticAt_const
  have hu' : AnalyticAt ℂ u' 0 := AnalyticAt.pi fun a => (hPart a).fun_add (hPoly a)
  have h0 : u' 0 = u 0 := by simp [u']
  have hEq : jetTruncVec (N + 1) u' = jetTruncVec (N + 1) v := by
    funext a
    change jetTrunc (N + 1) (fun ε => u ε a + ε ^ (N + 1) * δ a) =
      jetTrunc (N + 1) (fun ε => v ε a)
    have hm := hTop.2.2.2.2.2.2.2.1 N (fun _ => δ a) analyticAt_const
    exact ((hCalc.1.2.2.2.2.2.1 (N + 1) (hPart a) (hPoly a)).trans
      (congrArg (jetTrunc (N + 1) (fun ε => u ε a) + ·)
        hm)).trans (hδ a).symm
  have hFG : jetTrunc (N + 1) (fun ε => F (ε, u' ε)) =
      jetTrunc (N + 1) (fun ε => G (ε, v ε)) :=
    hCompose ι (N + 1) F G u' v hu' hv (by rwa [h0]) (by rwa [h0]) (by rwa [h0]) hEq
  have hDzero : fderiv ℂ F (0, u 0) (0, δ) = 0 := by
    let line := fun x : ι → ℂ => ((0 : ℂ), x)
    have hD : HasFDerivAt line (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) (u 0) :=
      (hasFDerivAt_const (0 : ℂ) (u 0)).prodMk (hasFDerivAt_id (u 0))
    have hf : fderiv ℂ (fun x => F (0, x)) (u 0) =
        (fderiv ℂ F (0, u 0)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) :=
      (hF.differentiableAt.hasFDerivAt.comp (u 0) hD).fderiv
    have hz : fderiv ℂ (fun x => F (0, x)) (u 0) = 0 := by
      have he : (fun x => F (0, x)) =ᶠ[𝓝 (u 0)] (fun _ => F (0, u 0)) := hFlat
      rw [he.fderiv_eq (𝕜 := ℂ)]
      exact (hasFDerivAt_const (F (0, u 0)) (u 0)).fderiv
    have hh := congrArg (fun D : (ι → ℂ) →L[ℂ] ℂ => D δ) (hf.symm.trans hz)
    exact hh
  have hSpecial := hShift N F u δ hu hF
  rw [hDzero, zero_smul, add_zero] at hSpecial
  exact hSpecial.symm.trans hFG

end ProjectiveTwistorEinsteinGerms.Cards

end
