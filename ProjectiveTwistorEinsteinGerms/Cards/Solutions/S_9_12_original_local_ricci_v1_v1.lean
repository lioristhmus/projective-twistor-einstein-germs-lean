module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_ricci_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
Read the original vertical pairing near the mark. Uniqueness in Proposition
5.7 identifies this representative with the recovered Einstein germ. Continue
each Ricci component by contracting the analytic full curvature with the
ordinary matrix inverse throughout the same parent.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology

theorem S_9_12_original_local_ricci_v1_v1
    (hEquiv : T_5_7_calibrated_affine_equivalence_v1)
    (hCongr : T_4_3_marked_einstein_germ_congr) :
    T_9_12_original_local_ricci_v1 := by
  intro ι Λ O hO U g ho hzero hconn hLift hg hsym hdet
  have hc : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr : CalibratedAffineRecovers (opToCalibratedAffine O) g := by
    refine ⟨hg 0 hzero, ?_⟩
    filter_upwards [ho.mem_nhds hzero] with y hy
    exact ⟨hsym y hy, hdet y hy, (hLift y hy).2.2.2.2.2⟩
  obtain ⟨g', _, _, _, _, _, _, _, _, _, hu, he, _⟩ :=
    hEquiv.1.2.1 Λ ι (opToCalibratedAffine O) hc
  have hein : IsMarkedEinsteinGerm Λ g := hCongr Λ g g' (hu g hr) he
  refine ⟨hr, hc.2.2.2.2.2.2.2.2.2.2 g hr, hein, ?_⟩
  intro y hy i j
  have hRic : AnalyticOnNhd ℂ
      (fun z => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) z i j) U := by
    intro x hx
    unfold WaveMetricGeometry.ricci
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (AnalyticMatrixInverse.analyticAt_inverse_component g (hg x hx) (hdet x hx) a d).fun_mul
          (ActualFullRiemannJets.analyticAt_curvature g x (hg x hx) (hdet x hx) a i j d)
  have hRhs : AnalyticOnNhd ℂ (fun z => Λ * g z i j) U :=
    fun x hx => analyticAt_const.fun_mul (hg x hx i j)
  exact hRic.eqOn_of_preconnected_of_eventuallyEq hRhs hconn hzero
    (hein.2.2.2.mono fun _ h => h i j) hy

end ProjectiveTwistorEinsteinGerms.Cards
end
