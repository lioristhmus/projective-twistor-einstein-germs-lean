module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_prescribed_moser_eq_actual_forward
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_field_lipschitz_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_trajectories_eq_locally_on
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

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter

open scoped Topology

set_option maxHeartbeats 1100000 in
/-- A real trajectory with the same initial point and the prescribed
horizontal equations agrees with the constructed actual trajectory on the
physical interval. Its velocity field can be arbitrary off that trajectory. -/
private theorem actualMoserRealFlow_eq_of_horizontal (actualMoserRealFlow_hasDerivAt : T_6_3_actual_moser_real_flow_has_deriv_at) (actualMoserRealFlow_zero : T_6_3_actual_moser_real_flow_zero) (analyticMoserField_lipschitzNear : T_6_3_analytic_moser_field_lipschitz_near) (moserTrajectories_eq_locallyOn : T_6_3_moser_trajectories_eq_locally_on)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt)
    (Φ : C(Segment, P9Pt)) (m : ℂ) (path : ActualMoserPathData P i g F q Φ m)
    (f : ℝ → P9Pt) (V : ℝ → P9Pt → P9Pt)
    (init : f 0 = q.2)
    (eqs : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (V t (f t)) t ∧
      actualMoserHorizontal P i g F (q.1,(t : ℂ),f t) (V t (f t))) :
    EqOn f (actualMoserRealFlow Φ) (Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  let b := actualMoserRealFlow Φ
  let field := fun w : ℂ × P9Pt => actualGenerationMoserField P i g F (q.1,w)
  let v := fun (t : ℝ) (x : P9Pt) => field ((t : ℂ),x)
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivAt b (v t (b t)) t :=
    actualMoserRealFlow_hasDerivAt P i g F q Φ path.solves t ht
  have hf : ContinuousOn f I := fun t ht => (eqs t ht).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn b I := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  let agree := {t : I | f t = b t}
  have hc : IsClosed agree := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hf) (continuousOn_iff_continuous_domRestrict.mp hb)
  have ho : IsOpen agree := isOpen_iff_mem_nhds.mpr fun a ha => by
    have he : f a = b a := ha
    have hR := path.regular a a.2
    have hA : AnalyticAt ℂ field (((a : ℝ) : ℂ),b a) :=
      hR.1.comp (f := fun w : ℂ × P9Pt => (q.1,w)) (x := (((a : ℝ) : ℂ),b a))
        (analyticAt_const.prod analyticAt_id)
    obtain ⟨r,L,hr,hLip⟩ := analyticMoserField_lipschitzNear field a (b a) hA
    let B := Metric.ball (b a) r
    have hB : B ∈ 𝓝 (b a) := Metric.ball_mem_nhds _ hr
    have hFball : B ∈ 𝓝 (f a) := by rw [he]; exact hB
    let line := fun s : ℝ => (q.1,(s : ℂ),f s)
    have hLine : ContinuousAt line (a : ℝ) :=
      continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.prodMk
        (eqs a a.2).1.continuousAt)
    have hLinePt : line a = (q.1,((a : ℝ) : ℂ),b a) := by simp only [line,he]
    have hUnique : ∀ᶠ t : ℝ in 𝓝 (a : ℝ), ∀ y,
      y = actualGenerationMoserField P i g F (line t) ↔ actualMoserHorizontal P i g F (line t) y :=
      hLine.tendsto.eventually (hLinePt.symm ▸ hR.2)
    have hFnear : ∀ᶠ t in 𝓝 (a : ℝ), t ∈ I → HasDerivAt f (v t (f t)) t ∧ f t ∈ B := by
      filter_upwards [hUnique,(eqs a a.2).1.continuousAt hFball] with t hu htB
      intro ht
      have h := eqs t ht
      exact ⟨h.1.congr_deriv ((hu (V t (f t))).mpr h.2),htB⟩
    have hBnear : ∀ᶠ t in 𝓝 (a : ℝ), t ∈ I → HasDerivAt b (v t (b t)) t ∧ b t ∈ B := by
      filter_upwards [(hD a a.2).continuousAt hB] with t htB
      exact fun ht => ⟨hD t ht,htB⟩
    have heNear := moserTrajectories_eq_locallyOn v f b B L (a : ℝ) I
      ordConnected_Icc a.2 hf hb hLip hFnear hBnear he
    have hsub : Tendsto (fun t : I => (t : ℝ)) (𝓝 a) (𝓝 (a : ℝ)) :=
      continuous_subtype_val.continuousAt
    exact (hsub.eventually heNear).mono fun t ht => ht t.2
  have hb0 : b 0 = q.2 := (actualMoserRealFlow_zero Φ).trans path.solves.1
  have hn : agree.Nonempty := ⟨⟨0,le_rfl,zero_le_one⟩,init.trans hb0.symm⟩
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hall : agree = Set.univ := (show IsClopen agree from ⟨hc,ho⟩).eq_univ hn
  intro t ht
  have ht' : (⟨t,ht⟩ : I) ∈ agree := by rw [hall]; exact Set.mem_univ _
  exact ht'

/-- The stored forward Moser map is the physical endpoint of the actual
initialized flow whenever the stored prescription uses the same Hilbert
form. The stored trajectories need only the real equations in their
prescription. -/
private theorem storedPrescribedMoser_eq_actualForward (actualMoserRealFlow_hasDerivAt : T_6_3_actual_moser_real_flow_has_deriv_at) (actualMoserRealFlow_one : T_6_3_actual_moser_real_flow_one) (actualMoserRealFlow_zero : T_6_3_actual_moser_real_flow_zero) (analyticMoserField_lipschitzNear : T_6_3_analytic_moser_field_lipschitz_near) (moserTrajectories_eq_locallyOn : T_6_3_moser_trajectories_eq_locally_on)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt)
    (Φ : C(Segment, P9Pt)) (m : ℂ) (path : ActualMoserPathData P i g F q Φ m)
    (α : K5Chart → P9Pt → P9Pt →L[ℂ] ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (prescribed : IsPrescribedMoser P α D Y) (hq : q.2 ∈ D.chart i)
    (forms : α i = hilbertForm (g q.1) (F q.1) P.physicalChart i) :
    storedMoser Y i false q.2 = P.toPhysical i (Φ moserFinalTime) := by
  obtain ⟨flow,V,h⟩ := prescribed
  have hq' := h i q.2 hq
  let f := fun t : ℝ => flow i t q.2
  have eqs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (V i t (f t)) t ∧
        actualMoserHorizontal P i g F (q.1,(t : ℂ),f t) (V i t (f t)) := by
    have ht' := hq'.2.2.2.2.2.2 t ht
    refine ⟨ht'.2.1,?_⟩
    have gap : actualHilbertGap P (g q.1) (F q.1) i = fun w =>
        (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp
          (fderiv ℂ (P.toPhysical i) w) - k5AlphaCLM w := by
      funext w
      unfold actualHilbertGap
      rw [forms]
    unfold actualMoserHorizontal
    rw [gap]
    exact ht'.2.2
  have e := (actualMoserRealFlow_eq_of_horizontal actualMoserRealFlow_hasDerivAt actualMoserRealFlow_zero analyticMoserField_lipschitzNear moserTrajectories_eq_locallyOn) P i g F q Φ m path f (V i) hq'.1 eqs
  have hEnd : f 1 = Φ moserFinalTime :=
    (e (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).trans
      (actualMoserRealFlow_one Φ)
  exact hq'.2.1.symm.trans (congrArg (P.toPhysical i) hEnd)

/-- The card `T_6_3_stored_prescribed_moser_eq_actual_forward`. -/
theorem S_6_3_stored_prescribed_moser_eq_actual_forward_v1
    (card_h1 : T_6_3_actual_moser_real_flow_has_deriv_at)
    (card_h2 : T_6_3_actual_moser_real_flow_one)
    (card_h3 : T_6_3_actual_moser_real_flow_zero)
    (card_h4 : T_6_3_analytic_moser_field_lipschitz_near)
    (card_h5 : T_6_3_moser_trajectories_eq_locally_on) :
    T_6_3_stored_prescribed_moser_eq_actual_forward := by
  unfold T_6_3_stored_prescribed_moser_eq_actual_forward
  intro U x_2 x_3 P i g F q Φ m path α D Y prescribed hq forms
  exact @storedPrescribedMoser_eq_actualForward card_h1 card_h2 card_h3 card_h4 card_h5 U x_2 x_3 P i g F q Φ m path α D Y prescribed hq forms

end ProjectiveTwistorEinsteinGerms.Cards
