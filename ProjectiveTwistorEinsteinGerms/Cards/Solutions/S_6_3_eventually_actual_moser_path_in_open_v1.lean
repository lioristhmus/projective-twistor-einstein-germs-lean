module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_eventually_actual_moser_path_in_open
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter Set

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

local notation "Covector" => (P9Pt →L[ℂ] ℂ)

private theorem eventually_actualMoser_path_in_open
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (p : U) (z : P9Pt) (Φ : U × P9Pt → MoserPath) (hΦ : ContinuousAt Φ (p,z))
    (h0 : Φ (p,z) = ContinuousMap.const Segment z)
    (O : Set (U × ℂ × P9Pt)) (hO : IsOpen O)
    (hCenter : ∀ s : Segment, (p,((s : ℝ) : ℂ),z) ∈ O) :
    ∀ᶠ q in 𝓝 (p,z), ∀ s : Segment, (q.1,((s : ℝ) : ℂ),Φ q s) ∈ O := by
  let track := fun q : Segment × (U × P9Pt) => (q.2.1, ((q.1 : ℝ) : ℂ), Φ q.2 q.1)
  have hSub : (Set.univ : Set Segment) ×ˢ ({(p,z)} : Set (U × P9Pt)) ⊆
      interior (track ⁻¹' O) := by
    rintro ⟨s,q⟩ hq
    have hq' : q = (p,z) := hq.2
    subst q
    let intoEval := fun q : Segment × (U × P9Pt) => (Φ q.2,q.1)
    have hE : ContinuousAt intoEval (s,(p,z)) :=
      (hΦ.comp (f := fun q : Segment × (U × P9Pt) => q.2) (x := (s,(p,z)))
        continuous_snd.continuousAt).prodMk continuous_fst.continuousAt
    have hTrack : ContinuousAt track (s,(p,z)) :=
      (continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.prodMk
          (continuous_eval.continuousAt.comp hE))
    have hv : track (s,(p,z)) ∈ O := by
      change (p,((s : ℝ) : ℂ),Φ (p,z) s) ∈ O
      rw [h0]
      exact hCenter s
    exact mem_interior_iff_mem_nhds.mpr (hTrack.tendsto (hO.mem_nhds hv))
  obtain ⟨W,V,_,hV,hW,hVbase,hWV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hSub
  filter_upwards [hV.mem_nhds (hVbase (by simp : (p,z) ∈ ({(p,z)} : Set (U × P9Pt))))] with q hq
  intro s
  have h : (s,q) ∈ interior (track ⁻¹' O) := hWV ⟨hW (Set.mem_univ s),hq⟩
  exact (show (s,q) ∈ track ⁻¹' O from interior_subset h)

/-- The card `T_6_3_eventually_actual_moser_path_in_open`. -/
theorem S_6_3_eventually_actual_moser_path_in_open_v1 :
    T_6_3_eventually_actual_moser_path_in_open := by
  unfold T_6_3_eventually_actual_moser_path_in_open
  intro U x_2 x_3 p z Φ hΦ h0 O hO hCenter
  exact @eventually_actualMoser_path_in_open U x_2 x_3 p z Φ hΦ h0 O hO hCenter

end ProjectiveTwistorEinsteinGerms.Cards
