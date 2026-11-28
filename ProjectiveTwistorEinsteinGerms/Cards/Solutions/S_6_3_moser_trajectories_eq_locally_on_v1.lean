module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_trajectories_eq_locally_on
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

private theorem trajectory_eq_forward
    (V : ℝ → P9Pt → P9Pt) (f g : ℝ → P9Pt) (B : Set P9Pt) (L : NNReal)
    (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzOnWith L (V t) B)
    (hfD : ∀ t ∈ Icc a b, HasDerivAt f (V t (f t)) t ∧ f t ∈ B)
    (hgD : ∀ t ∈ Icc a b, HasDerivAt g (V t (g t)) t ∧ g t ∈ B)
    (he : f a = g a) : f b = g b := by
  have hd := dist_le_of_trajectories_ODE_of_mem (v := V) (s := fun _ => B)
    (fun t ht => hL t (Ico_subset_Icc_self ht)) hf
    (fun t ht => (hfD t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hfD t (Ico_subset_Icc_self ht)).2) hg
    (fun t ht => (hgD t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hgD t (Ico_subset_Icc_self ht)).2)
    (δ := 0) (by simp only [he,dist_self,le_refl])
  apply dist_le_zero.mp
  simpa only [zero_mul] using hd b ⟨hab,le_rfl⟩

/-- Local equality can be tested on a closed time interval, including at
its endpoints, if the two derivatives are given there. -/
private theorem moserTrajectories_eq_locallyOn
    (V : ℝ → P9Pt → P9Pt) (f g : ℝ → P9Pt) (B : Set P9Pt) (L : NNReal) (a : ℝ)
    (I : Set ℝ) (hI : OrdConnected I) (ha : a ∈ I)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hL : ∀ᶠ t in 𝓝 a, LipschitzOnWith L (V t) B)
    (hfD : ∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt f (V t (f t)) t ∧ f t ∈ B)
    (hgD : ∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt g (V t (g t)) t ∧ g t ∈ B)
    (he : f a = g a) : ∀ᶠ b in 𝓝 a, b ∈ I → f b = g b := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hL.and (hfD.and hgD))
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb
  intro hbI
  rw [Real.ball_eq_Ioo] at hb
  rcases le_total a b with hab | hba
  · have hh (t : ℝ) (ht : t ∈ Icc a b) := h (y := t) (by
      change t ∈ Metric.ball a r
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1],ht.2.trans_lt hb.2⟩)
    have hsub : Icc a b ⊆ I := hI.out ha hbI
    exact trajectory_eq_forward V f g B L a b hab (hf.mono hsub) (hg.mono hsub)
      (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2.1 (hsub ht))
      (fun t ht => (hh t ht).2.2 (hsub ht)) he
  · have hh (t : ℝ) (ht : t ∈ Icc (-a) (-b)) := h (y := -t) (by
      change -t ∈ Metric.ball a r
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hb.1,ht.2],by linarith [ht.1]⟩)
    have hsub : MapsTo (fun t : ℝ => -t) (Icc (-a) (-b)) I := by
      intro t ht
      exact hI.out hbI ha ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hRevL (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        LipschitzOnWith L (fun x => -V (-t) x) B := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_neg_neg] using (hh t ht).1.dist_le_mul x hx y hy
    have hRevF (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        HasDerivAt (fun s => f (-s)) (-V (-t) (f (-t))) t ∧ f (-t) ∈ B := by
      have hfAt := (hh t ht).2.1 (hsub ht)
      refine ⟨?_,hfAt.2⟩
      simpa only [Function.comp_def,neg_one_smul] using
        (hfAt.1.scomp t (hasDerivAt_neg t))
    have hRevG (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        HasDerivAt (fun s => g (-s)) (-V (-t) (g (-t))) t ∧ g (-t) ∈ B := by
      have hgAt := (hh t ht).2.2 (hsub ht)
      refine ⟨?_,hgAt.2⟩
      simpa only [Function.comp_def,neg_one_smul] using
        (hgAt.1.scomp t (hasDerivAt_neg t))
    have hh' := trajectory_eq_forward (fun t x => -V (-t) x) (fun t => f (-t))
      (fun t => g (-t)) B L (-a) (-b) (neg_le_neg hba)
      (hf.comp continuous_neg.continuousOn hsub) (hg.comp continuous_neg.continuousOn hsub)
      hRevL hRevF hRevG (by simpa only [neg_neg] using he)
    simpa only [neg_neg] using hh'

/-- The card `T_6_3_moser_trajectories_eq_locally_on`. -/
theorem S_6_3_moser_trajectories_eq_locally_on_v1 :
    T_6_3_moser_trajectories_eq_locally_on := by
  unfold T_6_3_moser_trajectories_eq_locally_on
  intro V f g B L a I hI ha hf hg hL hfD hgD he
  exact @moserTrajectories_eq_locallyOn V f g B L a I hI ha hf hg hL hfD hgD he

end ProjectiveTwistorEinsteinGerms.Cards
