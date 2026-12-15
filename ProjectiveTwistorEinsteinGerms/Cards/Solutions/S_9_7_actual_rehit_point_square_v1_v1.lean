module

public import Mathlib.Analysis.Analytic.Constructions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_rehit_point_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem normalizedPointConjugacy (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (phys S : RayTuple K5Chart)
    (hNorm : IsLaunchChartNormalization P D Y phys S)
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ S.2.1 i j) :
    S.2.2.1 i j w =
      storedMoser Y j true (phys.2.2.1 i j (storedMoser Y i false w)) := by
  rcases phys with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases S with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact (hNorm.2.1 i j w hw).2.2.1

theorem S_9_7_actual_rehit_point_square_v1_v1
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_actual_rehit_point_square_v1 := by
  intro N P Λ C D L A R Y S i j z Phys old H Z left right I hPhysical hz hNear hL hR hI
  have hInput : jetTruncVec N left = jetTruncVec N right := by
    funext a
    exact hPhysical.2.2.2.1 i j z hz a
  funext a
  let comp := fun p : ℂ × P9Pt => I p a
  let pr : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  have hCompA : AnalyticAt ℂ comp (0, left 0) := (pr.analyticAt _).comp hI
  have hQ := hComp (Fin 5) N comp comp left right hL hR hCompA hCompA
    (Filter.Eventually.of_forall fun _ => rfl) hInput
  have hEqual : (fun ε => comp (ε, right ε)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => (S ε).2.2.1 i j (Z ε i z) a) := by
    filter_upwards [hNear] with ε hε
    have h := normalizedPointConjugacy P D (Y ε) (Phys ε) (S ε) hε.1 i j (Z ε i z) hε.2.1
    rw [← hε.2.2] at h
    exact (congrArg (fun p : P9Pt => p a) h).symm
  exact hQ.trans (hCal.1.2.1 N hEqual)

end ProjectiveTwistorEinsteinGerms.Cards

end
