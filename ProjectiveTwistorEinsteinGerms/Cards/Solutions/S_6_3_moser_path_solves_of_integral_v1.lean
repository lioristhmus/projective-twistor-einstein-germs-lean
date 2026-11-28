module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_path_solves_of_integral
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter AnalyticRadialLift

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

/-- The integral equation constructed before evaluation at time one
supplies the ordinary real ODE on the interior of the rescaled interval. -/
private theorem moserPathSolves_of_integral
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f : MoserPath)
    (hA : ∀ s : Segment, AnalyticAt ℂ Y (q.1,((s : ℝ) : ℂ),f s))
    (hI : ∀ s : Segment, f s = q.2 + (∫ t in (moserInitialTime : ℝ)..(s : ℝ),
      Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),moserPathAt f t))) :
    MoserPathSolves Y q f := by
  refine ⟨by simpa only [intervalIntegral.integral_same, add_zero] using hI moserInitialTime,
    hA, ?_⟩
  let V := fun s : Segment => Y (q.1,((s : ℝ) : ℂ),f s)
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun s =>
    (hA s).continuousAt.comp (f := fun u : Segment => (q.1,((u : ℝ) : ℂ),f u))
      (x := s) (continuousAt_const.prodMk
        ((Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt.prodMk
          f.continuous.continuousAt))
  let v := fun t : ℝ => V (Set.projIcc 0 1 zero_le_one t)
  have hv : Continuous v := hV.comp continuous_projIcc
  intro t ht
  have hcl (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      (Set.projIcc 0 1 zero_le_one u : ℝ) = u :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu))
  have heq : moserPathAt f =ᶠ[𝓝 t] fun u => q.2 + ∫ s in (moserInitialTime : ℝ)..u, v s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h := hI (Set.projIcc 0 1 zero_le_one s)
    rw [hcl s hs] at h
    exact h
  have hd := ((hv.integral_hasStrictDerivAt (moserInitialTime : ℝ) t).hasDerivAt).const_add q.2
  have he : v t = Y (q.1,(t : ℂ),moserPathAt f t) := by
    change Y (q.1,((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),moserPathAt f t) = _
    rw [hcl t ht]
  rw [← he]
  exact hd.congr_of_eventuallyEq heq

/-- The card `T_6_3_moser_path_solves_of_integral`. -/
theorem S_6_3_moser_path_solves_of_integral_v1 :
    T_6_3_moser_path_solves_of_integral := by
  unfold T_6_3_moser_path_solves_of_integral
  intro U x_2 x_3 Y q f hA hI
  exact @moserPathSolves_of_integral U x_2 x_3 Y q f hA hI

end ProjectiveTwistorEinsteinGerms.Cards
