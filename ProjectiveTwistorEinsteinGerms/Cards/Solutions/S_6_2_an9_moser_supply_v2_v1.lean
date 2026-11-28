module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_moser_supply_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Solution card `S_6_2_an9_moser_supply_v2_v1`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator
  AnalyticRadialLift Set Filter
open scoped Topology Interval BigOperators

local notation "MoserPath" => C(Segment, P9Pt)
local notation "Covector" => (P9Pt →L[ℂ] ℂ)

/-! ### Part 1: Flat chart analyticity and compactness of `CompactModelSky` -/

private theorem flatForwardAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatToPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 3).fun_neg
  · exact proj 1
  · exact (proj 0).fun_add ((proj 4).fun_mul (proj 3))
  · exact (proj 2).fun_neg
  · exact (proj 4).fun_neg

private theorem compactModelSky_isCompact_local : IsCompact {z : P9Pt | CompactModelSky z} := by
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  let j := fun q : ℂ × ℂ => (![0, 0, q.1, 0, q.2] : P9Pt)
  have hj : Continuous j := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [j] <;> fun_prop
  have eq : {z : P9Pt | CompactModelSky z} = j '' K := by
    ext z
    constructor
    · rintro ⟨⟨z0, z1, z3⟩, z2, z4⟩
      refine ⟨(z 2, z 4), ⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using z2
      · simpa [Metric.mem_closedBall, dist_zero_right] using z4
      · funext k
        fin_cases k <;> simp [j, z0, z1, z3]
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩,
        by change ‖r‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hr,
        by change ‖s‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hs⟩
  rw [eq]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hj

/-! ### Part 2: Marked Hilbert jet (`MarkedHilbertJet`) -/

private theorem actualMarkedNormalAndRadialFrame_firstDerivative {Λ : ℂ} {g : MetricField}
    {ρ R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F) :
    (∀ b c, HasFDerivAt (fun x => g x b c) (0 : Point →L[ℂ] ℂ) 0) ∧
    ∀ m k, HasFDerivAt (fun x => F x m k) (0 : Point →L[ℂ] ℂ) 0 := by
  obtain ⟨hρ, h0, hball⟩ := hg
  have ha := (hball 0 (Metric.mem_ball_self hρ)).1
  have hdet := (hball 0 (Metric.mem_ball_self hρ)).2.1
  have hsym : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c, g x b c = g x c b := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
    exact (hball x hx).2.2.1
  have hrad : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index, connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
    exact (hball x hx).2.2.2.2
  have hm : FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g ha) := by
    refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g ha hsym, ?_⟩
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0]
    rfl
  have hn := ActualRadialNormalBridge.geodesicNormal_of_actual_radial g ha hdet hsym hrad
  constructor
  · intro b c
    have h := (ha b c).differentiableAt.hasFDerivAt
    rwa [ActualNormalMetricFirstJet.actual_fderiv_zero g ha hm hn b c] at h
  · intro m k
    have hFa := (hF.2 0 (Metric.mem_ball_self hR)).1
    let f := fun x : Point => F x m k
    have hf : AnalyticAt ℂ f 0 := hFa m k
    have hd : HasFDerivAt (fun x => fderiv ℂ f x x) (fderiv ℂ f 0) 0 := by
      simpa using hf.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : Point))
    have hprod (a b : Index) :
        HasFDerivAt (fun x : Point => connection g (ordinaryMetricInverse g) x a b m *
          x a * F x b k) (0 : Point →L[ℂ] ℂ) 0 := by
      have hΓ := (analyticAt_connection g 0 ha hdet a b m).differentiableAt.hasFDerivAt
      have hx : HasFDerivAt (fun x : Point => x a)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a) (0 : Point) :=
        hasFDerivAt_apply (𝕜 := ℂ) a 0
      have hΓ0 := ActualNormalMetricFirstJet.actual_connection_zero g ha hdet hsym hm hn a b m
      have hz : HasFDerivAt (fun x : Point => connection g (ordinaryMetricInverse g) x a b m *
          x a) (0 : Point →L[ℂ] ℂ) 0 := by
        have h := hΓ.fun_mul hx
        have he : (connection g (ordinaryMetricInverse g) 0 a b m •
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a) +
            (0 : Point) a • fderiv ℂ (fun y => connection g (ordinaryMetricInverse g) y a b m) 0) =
            (0 : Point →L[ℂ] ℂ) := by
          apply ContinuousLinearMap.ext
          intro v
          simp [hΓ0]
        rwa [he] at h
      convert hz.fun_mul (hFa b k).differentiableAt.hasFDerivAt using 1
      ext v
      simp
    have hsumInner (a : Index) :
        HasFDerivAt (fun x : Point => ∑ b : Index, connection g (ordinaryMetricInverse g) x a b m *
          x a * F x b k) (0 : Point →L[ℂ] ℂ) 0 := by
      simpa only [Finset.sum_const_zero] using
        (HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => hprod a b))
    have hsum :
        HasFDerivAt (fun x : Point => ∑ a : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) x a b m * x a * F x b k)
          (0 : Point →L[ℂ] ℂ) 0 := by
      simpa only [Finset.sum_const_zero] using
        (HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ => hsumInner a))
    have hz := hd.add hsum
    have he : (fun x : Point => fderiv ℂ f x x + ∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * F x b k)
        =ᶠ[𝓝 (0 : Point)] fun _ => (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hR] with x hx
      exact (hF.2 x hx).2.2 m k
    have hfzero : fderiv ℂ f 0 = 0 := by
      simpa only [add_zero] using (hz.congr_of_eventuallyEq he.symm).unique
        (hasFDerivAt_const (0 : ℂ) (0 : Point))
    have h := hf.differentiableAt.hasFDerivAt
    rwa [hfzero] at h

private def SameFirstJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : P9Pt) (f f₀ : P9Pt → E) : Prop :=
  f w = f₀ w ∧ ∃ L : P9Pt →L[ℂ] E, HasFDerivAt f L w ∧ HasFDerivAt f₀ L w

private theorem SameFirstJet.mul {w : P9Pt} {f f₀ h h₀ : P9Pt → ℂ}
    (hf : SameFirstJet w f f₀) (hh : SameFirstJet w h h₀) :
    SameFirstJet w (fun v => f v * h v) (fun v => f₀ v * h₀ v) := by
  obtain ⟨hf0, Lf, hdf, hdf₀⟩ := hf
  obtain ⟨hh0, Lh, hdh, hdh₀⟩ := hh
  refine ⟨?_, f w • Lh + h w • Lf, hdf.mul hdh, ?_⟩
  · change f w * h w = f₀ w * h₀ w
    rw [hf0, hh0]
  · rw [hf0, hh0]
    exact hdf₀.mul hdh₀

private theorem SameFirstJet.sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : P9Pt} {f f₀ : ι → P9Pt → E} (s : Finset ι)
    (h : ∀ j ∈ s, SameFirstJet w (f j) (f₀ j)) :
    SameFirstJet w (fun v => ∑ j ∈ s, f j v) (fun v => ∑ j ∈ s, f₀ j v) := by
  classical
  have hd : ∀ j, ∃ L : P9Pt →L[ℂ] E, j ∈ s →
      HasFDerivAt (f j) L w ∧ HasFDerivAt (f₀ j) L w := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨L, hL⟩ := (h j hj).2
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun hjs => False.elim (hj hjs)⟩
  choose L hL using hd
  exact ⟨Finset.sum_congr rfl (fun j hj => (h j hj).1), ∑ j ∈ s, L j,
    HasFDerivAt.fun_sum (fun j hj => (hL j hj).1),
    HasFDerivAt.fun_sum (fun j hj => (hL j hj).2)⟩

private theorem SameFirstJet.smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : P9Pt} {f f₀ : P9Pt → ℂ} (h : SameFirstJet w f f₀) (L : E) :
    SameFirstJet w (fun v => f v • L) (fun v => f₀ v • L) := by
  obtain ⟨h0, _, hd, hd₀⟩ := h
  exact ⟨congrArg (fun c => c • L) h0, _, hd.smul_const L, hd₀.smul_const L⟩

private theorem modelCoordinate_analyticAt (w : P9Pt) (j : Fin 5) :
    AnalyticAt ℂ (fun x : P9Pt => x j) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt w

private theorem hitBase_analyticAt_local (c : Bool × Bool) (w : P9Pt) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact modelCoordinate_analyticAt w 0
  · exact modelCoordinate_analyticAt w 1
  · exact modelCoordinate_analyticAt w 2

private theorem nullDir_analyticAt (c : Bool × Bool) (w : P9Pt) (p : Index) :
    AnalyticAt ℂ (fun v => nullDir c (hitDir v) p) w := by
  unfold nullDir hitDir p1Spinor
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const.fun_mul (modelCoordinate_analyticAt w 4)
  · exact (modelCoordinate_analyticAt w 3).fun_mul analyticAt_const
  · exact (modelCoordinate_analyticAt w 3).fun_mul (modelCoordinate_analyticAt w 4)

private theorem actualHilbertDifference_firstJet {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    {Λ : ℂ} {g : MetricField} {ρ R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F)
    (w : P9Pt) (hw : hitBase (e i) w = 0) :
    let gap := fun v => hilbertForm g F e i v -
      hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) e i v
    gap w = 0 ∧ HasFDerivAt gap (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) w := by
  have ⟨hG, hE⟩ := actualMarkedNormalAndRadialFrame_firstDerivative hg hR hF
  have hbase := (hitBase_analyticAt_local (e i) w).differentiableAt.hasFDerivAt
  have hmetric (p q : Index) :
      SameFirstJet w (fun v => g (hitBase (e i) v) p q) (fun _ => FixedTangent.metric p q) := by
    refine ⟨by simp only [hw, hg.2.1], 0, ?_, hasFDerivAt_const _ _⟩
    have h := hG p q
    rw [← hw] at h
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using h.comp w hbase
  have hframe (p q : Index) : SameFirstJet w (fun v => F (hitBase (e i) v) p q)
      (fun _ => (1 : Matrix Index Index ℂ) p q) := by
    refine ⟨by simp only [hw, hF.1], 0, ?_, hasFDerivAt_const _ _⟩
    have h := hE p q
    rw [← hw] at h
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using h.comp w hbase
  have hdir (p : Index) :
      SameFirstJet w (fun v => canonDir F (e i) v p) (fun v => canonDir (fun _ => 1) (e i) v p) := by
    unfold canonDir Matrix.mulVec dotProduct
    apply SameFirstJet.sum Finset.univ
    intro q _
    have hd := (nullDir_analyticAt (e i) w q).differentiableAt.hasFDerivAt
    exact (hframe p q).mul ⟨rfl, _, hd, hd⟩
  have hcovec (q : Index) : SameFirstJet w (fun v => hilbertCovec g F (e i) v q)
      (fun v => hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) (e i) v q) := by
    unfold hilbertCovec
    apply SameFirstJet.sum Finset.univ
    intro p _
    exact (hdir p).mul (hmetric p q)
  have h : SameFirstJet w (hilbertForm g F e i)
      (hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) e i) := by
    unfold hilbertForm
    apply SameFirstJet.sum Finset.univ
    intro q _
    exact (hcovec q).smul_const (hitCoordCLM (e i) q)
  obtain ⟨hv, _, hd, hd₀⟩ := h
  exact ⟨sub_eq_zero.mpr hv, by simpa only [sub_self] using hd.fun_sub hd₀⟩

private theorem isOpen_modelTube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private def actualHilbertGap (P : GenerationPresentation) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (i : K5Chart) (z : P9Pt) : Covector :=
  (generationHilbertFrameSign i • hilbertForm g F P.physicalChart i (P.toPhysical i z)).comp
    (fderiv ℂ (P.toPhysical i) z) - k5AlphaCLM z

private theorem analyticAt_generationFlatModelForm (z : P9Pt) : AnalyticAt ℂ k5AlphaCLM z := by
  unfold k5AlphaCLM
  exact (analyticAt_const.fun_add
    ((modelCoordinate_analyticAt z 2).fun_smul analyticAt_const)).fun_add
    ((modelCoordinate_analyticAt z 3).fun_smul analyticAt_const)

private theorem analyticAt_actualHilbertForm_joint
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (v : U × P9Pt)
    (hg : ∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (e i) v.2))
    (hF : ∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (e i) v.2)) :
    AnalyticAt ℂ (fun w : U × P9Pt => hilbertForm (g w.1) (F w.1) e i w.2) v := by
  let base := fun w : U × P9Pt => (w.1, hitBase (e i) w.2)
  have hb : AnalyticAt ℂ base v :=
    analyticAt_fst.prod ((hitBase_analyticAt_local (e i) v.2).comp analyticAt_snd)
  have hdir (p : Index) :
      AnalyticAt ℂ (fun w : U × P9Pt => canonDir (F w.1) (e i) w.2 p) v := by
    unfold canonDir Matrix.mulVec dotProduct
    apply Finset.analyticAt_fun_sum
    intro q _
    exact ((hF p q).comp (f := base) (x := v) hb).fun_mul
      ((nullDir_analyticAt (e i) v.2 q).comp analyticAt_snd)
  have hcovec (q : Index) :
      AnalyticAt ℂ (fun w : U × P9Pt => hilbertCovec (g w.1) (F w.1) (e i) w.2 q) v := by
    unfold hilbertCovec
    apply Finset.analyticAt_fun_sum
    intro p _
    exact (hdir p).fun_mul ((hg p q).comp (f := base) (x := v) hb)
  unfold hilbertForm
  apply Finset.analyticAt_fun_sum
  intro q _
  exact (hcovec q).fun_smul analyticAt_const

private theorem analyticAt_actualHilbertGap_joint
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (v : U × P9Pt)
    (hχ : AnalyticAt ℂ (P.toPhysical i) v.2)
    (hg : ∀ p q, AnalyticAt ℂ (fun w : U × Point => g w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2)))
    (hF : ∀ p q, AnalyticAt ℂ (fun w : U × Point => F w.1 w.2 p q)
      (v.1, hitBase (P.physicalChart i) (P.toPhysical i v.2))) :
    AnalyticAt ℂ (fun w : U × P9Pt => actualHilbertGap P (g w.1) (F w.1) i w.2) v := by
  let χ := fun w : U × P9Pt => (w.1, P.toPhysical i w.2)
  have hLift : AnalyticAt ℂ χ v := analyticAt_fst.prod (hχ.comp analyticAt_snd)
  have hForm := (analyticAt_actualHilbertForm_joint P.physicalChart i g F (χ v) hg hF).comp hLift
  have hSigned := hForm.fun_const_smul (c := generationHilbertFrameSign i)
  have hD : AnalyticAt ℂ (fun w : U × P9Pt => fderiv ℂ (P.toPhysical i) w.2) v :=
    hχ.fderiv.comp analyticAt_snd
  have hComp := ((ContinuousLinearMap.compL ℂ P9Pt P9Pt ℂ).analyticAt_bilinear _).comp₂ hSigned hD
  exact hComp.fun_sub ((analyticAt_generationFlatModelForm v.2).comp analyticAt_snd)

private theorem actualHilbertGap_firstJet_on_compactSky {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {Λ : ℂ} {g : MetricField} {ρ R : ℝ}
    {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    actualHilbertGap P g F i z = 0 ∧
      HasFDerivAt (actualHilbertGap P g F i) (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z := by
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hcharts⟩ := hP
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have ht : z ∈ k5Tube δ D := by
    exact ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ,
      by simpa [hz3] using hδ, hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hb : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext q
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  let gp := fun v => hilbertForm g F P.physicalChart i v -
    hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i v
  have ⟨hgp, hdgp⟩ := actualHilbertDifference_firstJet P.physicalChart i hg hR hF
    (P.toPhysical i z) hb
  change gp (P.toPhysical i z) = 0 at hgp
  change HasFDerivAt gp (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) (P.toPhysical i z) at hdgp
  have ha := (hcharts i).1 z ht
  have hd : HasFDerivAt (fun u => generationHilbertFrameSign i • gp (P.toPhysical i u))
      (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z := by
    have hc : HasFDerivAt (fun u => gp (P.toPhysical i u))
        (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z := by
      simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using
        hdgp.comp z ha.differentiableAt.hasFDerivAt
    convert hc.fun_const_smul (c := generationHilbertFrameSign i) using 1
    ext v w
    simp only [_root_.zero_apply, _root_.smul_apply, smul_eq_mul, mul_zero]
  have hgps : generationHilbertFrameSign i • gp (P.toPhysical i z) = 0 := by
    rw [hgp]
    ext v
    simp only [_root_.zero_apply, _root_.smul_apply, smul_eq_mul, mul_zero]
  have hdcomp : HasFDerivAt (fun u => (generationHilbertFrameSign i •
      gp (P.toPhysical i u)).comp (fderiv ℂ (P.toPhysical i) u))
      (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z := by
    have h := hd.clm_comp ha.fderiv.differentiableAt.hasFDerivAt
    rw [hgps] at h
    convert h using 1
    ext v w
    simp
  have he (u : P9Pt) (hu : u ∈ k5Tube δ D) :
      (generationHilbertFrameSign i • gp (P.toPhysical i u)).comp
        (fderiv ℂ (P.toPhysical i) u) = actualHilbertGap P g F i u := by
    rw [actualHilbertGap, ← ((hcharts i).2 u hu).2.2]
    simp only [gp, smul_sub, ContinuousLinearMap.sub_comp]
  refine ⟨?_, hdcomp.congr_of_eventuallyEq ?_⟩
  · rw [← he z ht, hgps, ContinuousLinearMap.zero_comp]
  · filter_upwards [(isOpen_modelTube δ D).mem_nhds ht] with u hu
    exact (he u hu).symm

/-! ### Part 3: Prescribed Moser horizontal linear system (`PrescribedMoserField`) -/

private abbrev PmfBasis5 := Fin 5

private def pmfBasis (i : PmfBasis5) : P9Pt := Pi.single i 1

private def pmfSystem {K : Type} [CommRing K] (a : PmfBasis5 → K)
    (ω : Matrix PmfBasis5 PmfBasis5 K) : Matrix PmfBasis5 PmfBasis5 K := fun i j =>
  Fin.cases (a j) (fun r => a 0 * ω j r.succ - a r.succ * ω j 0) i

private def pmfRhs {K : Type} [CommRing K] (a γ : PmfBasis5 → K) : PmfBasis5 → K :=
  Fin.cases 0 (fun r => -(a 0 * γ r.succ - a r.succ * γ 0))

private theorem pmfExpansion (v : P9Pt) : (∑ j : PmfBasis5, v j • pmfBasis j) = v := by
  funext i
  simp [pmfBasis, Finset.sum_apply, Pi.single_apply]

private theorem pmfCovecSum (A : Covector) (v : P9Pt) :
    (∑ j : PmfBasis5, A (pmfBasis j) * v j) = A v := by
  conv_rhs => rw [← pmfExpansion v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pmfExteriorSum (α : P9Pt → Covector) (x v w : P9Pt) :
    (∑ j : PmfBasis5, formDeriv α x (pmfBasis j) w * v j) = formDeriv α x v w := by
  unfold formDeriv
  conv_rhs => rw [← pmfExpansion v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem pmfEvaluatedSystem (α : P9Pt → Covector) (γ : Covector) (x v : P9Pt)
    (horizontal : α x v = 0)
    (equation : ∀ w, α x w = 0 → formDeriv α x v w = -γ w) :
    (pmfSystem (fun i => α x (pmfBasis i)) (fun j i => formDeriv α x (pmfBasis j) (pmfBasis i))).mulVec v =
      pmfRhs (fun i => α x (pmfBasis i)) (fun i => γ (pmfBasis i)) := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · exact (pmfCovecSum (α x) v).trans horizontal
  · let u := pmfBasis r.succ
    let w := (α x (pmfBasis 0)) • u - (α x u) • (pmfBasis 0)
    have hkw : α x w = 0 := by simp [w, mul_comm]
    have hw := equation w hkw
    have linear (j : PmfBasis5) : formDeriv α x (pmfBasis j) w =
        α x (pmfBasis 0) * formDeriv α x (pmfBasis j) u -
          α x u * formDeriv α x (pmfBasis j) (pmfBasis 0) := by
      simp only [formDeriv, w, map_sub, map_smul, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      ring
    change (∑ j : PmfBasis5, (α x (pmfBasis 0) * formDeriv α x (pmfBasis j) u -
      α x u * formDeriv α x (pmfBasis j) (pmfBasis 0)) * v j) = _
    simp_rw [← linear]
    rw [pmfExteriorSum, hw]
    simp [pmfRhs, w, u]

private def pmfFlatRows (r s : ℂ) : Matrix PmfBasis5 PmfBasis5 ℂ :=
  ![![1, r, 0, 0, s], ![0, 0, 1, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 1, 0] ]

private theorem pmfFlatRowsUnit (r s : ℂ) : (pmfFlatRows r s).det ≠ 0 := by
  let B : Matrix PmfBasis5 PmfBasis5 ℂ :=
    ![![1, 0, r, s, 0], ![0, 0, -1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0] ]
  have inv : pmfFlatRows r s * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [pmfFlatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem pmfSystemOnMarkedSky (α : P9Pt → Covector) (x : P9Pt)
    (value : α x = k5AlphaCLM x)
    (derivative : fderiv ℂ α x = fderiv ℂ k5AlphaCLM x) :
    pmfSystem (fun i => α x (pmfBasis i)) (fun j i => formDeriv α x (pmfBasis j) (pmfBasis i)) =
      pmfFlatRows (x 2) (x 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] Covector) +
        (ContinuousLinearMap.proj 2 : Covector).smulRight
          (ContinuousLinearMap.proj 1 : Covector)) +
        (ContinuousLinearMap.proj 3 : Covector).smulRight
          (ContinuousLinearMap.proj 4 : Covector)) x :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : Covector) x).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 1 : Covector))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 4 : Covector))
  have eval (v w : P9Pt) : formDeriv α x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv
    rw [derivative, hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _
    simp
  ext i j
  refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [pmfSystem, pmfFlatRows, value, k5AlphaCLM, pmfBasis, Pi.single_apply]
  · simp only [pmfSystem, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;>
      norm_num [pmfFlatRows, value, k5AlphaCLM, eval, pmfBasis, Pi.single_apply]

private theorem pmfSystemImpliesContact
    (α : P9Pt → Covector) (γ : Covector) (x v : P9Pt)
    (unit : α x (pmfBasis 0) ≠ 0)
    (hv : (pmfSystem (fun i => α x (pmfBasis i))
        (fun j i => formDeriv α x (pmfBasis j) (pmfBasis i))).mulVec v =
      pmfRhs (fun i => α x (pmfBasis i)) (fun i => γ (pmfBasis i))) :
    α x v = 0 ∧ ∀ w, α x w = 0 → formDeriv α x v w = -γ w := by
  let L : Covector := fderiv ℂ α x v -
    (ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ α x) + γ
  have hL (w : P9Pt) : L w = formDeriv α x v w + γ w := rfl
  have row0 := congrFun hv 0
  refine ⟨(pmfCovecSum (α x) v).symm.trans row0, ?_⟩
  have rows (i : PmfBasis5) : α x (pmfBasis 0) * L (pmfBasis i) = α x (pmfBasis i) * L (pmfBasis 0) := by
    refine Fin.cases rfl (fun r => ?_) i
    have eq := congrFun hv r.succ
    change (∑ j : PmfBasis5, (α x (pmfBasis 0) * formDeriv α x (pmfBasis j) (pmfBasis r.succ) -
      α x (pmfBasis r.succ) * formDeriv α x (pmfBasis j) (pmfBasis 0)) * v j) =
      -(α x (pmfBasis 0) * γ (pmfBasis r.succ) - α x (pmfBasis r.succ) * γ (pmfBasis 0)) at eq
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, pmfExteriorSum] at eq
    rw [hL, hL]
    linear_combination eq
  intro w hw
  have eq : α x (pmfBasis 0) * L w = L (pmfBasis 0) * α x w := by
    rw [← pmfCovecSum L w, ← pmfCovecSum (α x) w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, rows j]
    ring
  rw [hw, mul_zero] at eq
  exact eq_neg_of_add_eq_zero_left ((hL w) ▸ (mul_eq_zero.mp eq).resolve_left unit)

private def pmfCanonicalField (α : P9Pt → Covector) (γ : Covector) (x : P9Pt) : P9Pt :=
  let a := fun i => α x (pmfBasis i)
  let ω : Matrix PmfBasis5 PmfBasis5 ℂ := fun j i => formDeriv α x (pmfBasis j) (pmfBasis i)
  ((pmfSystem a ω)⁻¹).mulVec (pmfRhs a (fun i => γ (pmfBasis i)))

private theorem pmfConstructAnalyticField {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : E → P9Pt → Covector) (γ : E → Covector)
    (x : E → P9Pt) (p : E)
    (aa : ∀ i, AnalyticAt ℂ (fun e => α e (x e) (pmfBasis i)) p)
    (ad : ∀ i, AnalyticAt ℂ (fun e => γ e (pmfBasis i)) p)
    (aw : ∀ j i, AnalyticAt ℂ (fun e => formDeriv (α e) (x e) (pmfBasis j) (pmfBasis i)) p)
    (value : α p (x p) = k5AlphaCLM (x p))
    (derivative : fderiv ℂ (α p) (x p) = fderiv ℂ k5AlphaCLM (x p)) :
    let field := fun e => pmfCanonicalField (α e) (γ e) (x e)
    AnalyticAt ℂ field p ∧
      ∀ᶠ e in 𝓝 p, ∀ v : P9Pt, v = field e ↔
        α e (x e) v = 0 ∧ ∀ w, α e (x e) w = 0 → formDeriv (α e) (x e) v w = -γ e w := by
  let a := fun e i => α e (x e) (pmfBasis i)
  let b := fun e => pmfRhs (a e) (fun i => γ e (pmfBasis i))
  let A : E → Matrix PmfBasis5 PmfBasis5 ℂ := fun e => pmfSystem (a e)
    (fun j i => formDeriv (α e) (x e) (pmfBasis j) (pmfBasis i))
  have hA (i j : PmfBasis5) : AnalyticAt ℂ (fun e => A e i j) p := by
    refine Fin.cases (aa j) (fun k => ?_) i
    exact ((aa 0).fun_mul (aw j k.succ)).sub ((aa k.succ).fun_mul (aw j 0))
  have hB (i : PmfBasis5) : AnalyticAt ℂ (fun e => b e i) p := by
    refine Fin.cases analyticAt_const (fun k => ?_) i
    exact (((aa 0).fun_mul (ad k.succ)).sub ((aa k.succ).fun_mul (ad 0))).neg
  have heq : A p = pmfFlatRows (x p 2) (x p 3) := pmfSystemOnMarkedSky _ _ value derivative
  have hd : (A p).det ≠ 0 := heq ▸ pmfFlatRowsUnit _ _
  let field := fun e => ((A e)⁻¹).mulVec (b e)
  have hfield : AnalyticAt ℂ field p := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun e => ∑ j : PmfBasis5, (A e)⁻¹ i j * b e j) p
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component A hA hd i j).fun_mul (hB j)
  have h0 : α p (x p) (pmfBasis 0) ≠ 0 := by simp [value, k5AlphaCLM, pmfBasis]
  refine ⟨hfield, ?_⟩
  filter_upwards [(AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hd,
    (aa 0).continuousAt.eventually_ne h0] with e he hu
  intro v
  have detUnit := isUnit_iff_ne_zero.mpr he
  constructor
  · rintro rfl
    apply pmfSystemImpliesContact _ _ _ _ hu
    change (A e).mulVec (((A e)⁻¹).mulVec (b e)) = b e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ detUnit, Matrix.one_mulVec]
  · rintro ⟨hor, eq⟩
    have hx := pmfEvaluatedSystem _ _ _ v hor eq
    change (A e).mulVec v = b e at hx
    change v = ((A e)⁻¹).mulVec (b e)
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ detUnit, Matrix.one_mulVec]

/-! ### Part 4: Actual Moser field first jet (`ActualMoserFieldJet`) -/

private def generationMoserPathForm (γ : P9Pt → Covector) (t : ℂ) (z : P9Pt) : Covector :=
  k5AlphaCLM z + t • γ z

private def actualGenerationMoserField {U : Type*} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (v : U × ℂ × P9Pt) : P9Pt :=
  let gap := actualHilbertGap P (g v.1) (F v.1) i
  pmfCanonicalField (generationMoserPathForm gap v.2.1) (gap v.2.2) v.2.2

private def actualMoserHorizontal {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (q : U × ℂ × P9Pt) (y : P9Pt) : Prop :=
  let gap := actualHilbertGap P (g q.1) (F q.1) i
  let form := generationMoserPathForm gap q.2.1
  form q.2.2 y = 0 ∧ ∀ w, form q.2.2 w = 0 →
    formDeriv form q.2.2 y w = -gap q.2.2 w

private theorem analyticAt_pathForm {γ : P9Pt → Covector} {z : P9Pt}
    (hγ : AnalyticAt ℂ γ z) (t : ℂ) :
    AnalyticAt ℂ (generationMoserPathForm γ t) z :=
  (analyticAt_generationFlatModelForm z).fun_add (hγ.fun_const_smul (c := t))

private theorem fderiv_pathForm {γ : P9Pt → Covector} {z : P9Pt}
    (hγ : DifferentiableAt ℂ γ z) (t : ℂ) :
    fderiv ℂ (generationMoserPathForm γ t) z =
      fderiv ℂ k5AlphaCLM z + t • fderiv ℂ γ z :=
  (((analyticAt_generationFlatModelForm z).differentiableAt.hasFDerivAt).fun_add
    (hγ.hasFDerivAt.fun_const_smul (c := t))).fderiv

private def evaluateDerivative (u v : P9Pt) : (P9Pt →L[ℂ] Covector) →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp (ContinuousLinearMap.apply ℂ Covector u)

private theorem scalar_mul_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {f b : E → ℂ} (hf : DifferentiableAt ℂ f z) (hb : HasFDerivAt b (0 : E →L[ℂ] ℂ) z)
    (hb0 : b z = 0) : HasFDerivAt (fun w => f w * b w) (0 : E →L[ℂ] ℂ) z := by
  have h := hf.hasFDerivAt.fun_mul hb
  have he : f z • (0 : E →L[ℂ] ℂ) + b z • fderiv ℂ f z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hb0]
  rwa [he] at h

private theorem prescribedMoserField_zero_firstJet {γ : P9Pt → Covector} (z : P9Pt) (t : ℂ)
    (hγA : AnalyticAt ℂ γ z) (hγ0 : γ z = 0)
    (hγD : HasFDerivAt γ (0 : P9Pt →L[ℂ] Covector) z) :
    let Y := fun w => pmfCanonicalField (generationMoserPathForm γ t) (γ w) w
    Y z = 0 ∧ HasFDerivAt Y (0 : P9Pt →L[ℂ] P9Pt) z := by
  let α := generationMoserPathForm γ t
  let a := fun w j => α w (pmfBasis j)
  let A : P9Pt → Matrix PmfBasis5 PmfBasis5 ℂ := fun w => pmfSystem (a w)
    (fun j i => formDeriv α w (pmfBasis j) (pmfBasis i))
  let b := fun w => pmfRhs (a w) (fun j => γ w (pmfBasis j))
  have hα : AnalyticAt ℂ α z := analyticAt_pathForm hγA t
  have hα0 : α z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • γ z = _
    rw [hγ0]
    ext v
    simp
  have hαD : fderiv ℂ α z = fderiv ℂ k5AlphaCLM z := by
    rw [show fderiv ℂ α z = _ from fderiv_pathForm hγA.differentiableAt t, hγD.fderiv]
    ext v w
    simp
  have hAflat : A z = pmfFlatRows (z 2) (z 3) := pmfSystemOnMarkedSky α z hα0 hαD
  have hdet : (A z).det ≠ 0 := hAflat ▸ pmfFlatRowsUnit _ _
  have ha (j : PmfBasis5) : AnalyticAt ℂ (fun w => a w j) z :=
    ((ContinuousLinearMap.apply ℂ ℂ (pmfBasis j)).analyticAt _).comp hα
  have hw (j i : PmfBasis5) : AnalyticAt ℂ (fun w => formDeriv α w (pmfBasis j) (pmfBasis i)) z :=
    (((evaluateDerivative (pmfBasis j) (pmfBasis i)).analyticAt _).comp hα.fderiv).fun_sub
      (((evaluateDerivative (pmfBasis i) (pmfBasis j)).analyticAt _).comp hα.fderiv)
  have hA (i j : PmfBasis5) : AnalyticAt ℂ (fun w => A w i j) z := by
    refine Fin.cases (ha j) (fun r => ?_) i
    exact ((ha 0).fun_mul (hw j r.succ)).fun_sub ((ha r.succ).fun_mul (hw j 0))
  have hg (j : PmfBasis5) : HasFDerivAt (fun w => γ w (pmfBasis j)) (0 : P9Pt →L[ℂ] ℂ) z := by
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.apply_apply, Function.comp_def] using
      ((ContinuousLinearMap.apply ℂ ℂ (pmfBasis j)).hasFDerivAt).comp z hγD
  have hg0 (j : PmfBasis5) : γ z (pmfBasis j) = 0 := by simp [hγ0]
  have hb0 : b z = 0 := by
    funext j
    refine Fin.cases ?_ (fun r => ?_) j
    · rfl
    · simp [b, pmfRhs, hg0]
  have hb (j : PmfBasis5) : HasFDerivAt (fun w => b w j) (0 : P9Pt →L[ℂ] ℂ) z := by
    refine Fin.cases (hasFDerivAt_const (0 : ℂ) z) (fun r => ?_) j
    have h1 := scalar_mul_hasFDerivAt_zero (ha 0).differentiableAt (hg r.succ) (hg0 r.succ)
    have h2 := scalar_mul_hasFDerivAt_zero (ha r.succ).differentiableAt (hg 0) (hg0 0)
    change HasFDerivAt (fun w => -(a w 0 * γ w (pmfBasis r.succ) -
      a w r.succ * γ w (pmfBasis 0))) (0 : P9Pt →L[ℂ] ℂ) z
    simpa only [sub_self, neg_zero] using (h1.fun_sub h2).fun_neg
  change (A z)⁻¹.mulVec (b z) = 0 ∧ HasFDerivAt
    (fun w => (A w)⁻¹.mulVec (b w)) (0 : P9Pt →L[ℂ] P9Pt) z
  refine ⟨by rw [hb0, Matrix.mulVec_zero], ?_⟩
  apply hasFDerivAt_pi''
  intro i
  change HasFDerivAt (fun w => ∑ j : PmfBasis5, (A w)⁻¹ i j * b w j) (0 : P9Pt →L[ℂ] ℂ) z
  simpa only [Finset.sum_const_zero] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      scalar_mul_hasFDerivAt_zero
        (AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j).differentiableAt
        (hb j) (congrFun hb0 j)))

private theorem fderiv_spatialSlice {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {γ : U × P9Pt → Covector} (q : U × P9Pt) (hγ : DifferentiableAt ℂ γ q) :
    fderiv ℂ (fun w => γ (q.1, w)) q.2 =
      (fderiv ℂ γ q).comp (ContinuousLinearMap.inr ℂ U P9Pt) := by
  have hSlice :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have h := (hγ.hasFDerivAt.comp q.2 hSlice).fderiv
  have hinr : (0 : P9Pt →L[ℂ] U).prod (ContinuousLinearMap.id ℂ P9Pt) =
      ContinuousLinearMap.inr ℂ U P9Pt := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  simpa only [Function.comp_def, id_eq, hinr] using h

private theorem actualGenerationMoserField_near_compactSky_with_uniqueness
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    (AnalyticAt ℂ (actualGenerationMoserField P i g F) (p, t, z) ∧
      (∀ᶠ v in 𝓝 (p, t, z), let gap := actualHilbertGap P (g v.1) (F v.1) i
        let form := generationMoserPathForm gap v.2.1
        let y := actualGenerationMoserField P i g F v
        form v.2.2 y = 0 ∧ ∀ w, form v.2.2 w = 0 →
          formDeriv form v.2.2 y w = -gap v.2.2 w) ∧
      actualGenerationMoserField P i g F (p, t, z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p, t, w)) (0 : P9Pt →L[ℂ] P9Pt) z) ∧
      ∀ᶠ v in 𝓝 (p, t, z), ∀ y,
        y = actualGenerationMoserField P i g F v ↔ actualMoserHorizontal P i g F v y := by
  have hPresentation := hP
  have hcompact := hz
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hcharts⟩ := hPresentation
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hcompact
  have htube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hbase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  let γ := fun q : U × P9Pt => actualHilbertGap P (g q.1) (F q.1) i q.2
  have hγA : AnalyticAt ℂ γ (p, z) :=
    analyticAt_actualHilbertGap_joint P i g F (p, z) ((hcharts i).1 z htube)
      (fun a b => by simpa only [hbase] using hG a b)
      (fun a b => by simpa only [hbase] using hF a b)
  have hγSlice : AnalyticAt ℂ (fun w => γ (p, w)) z :=
    hγA.comp (f := fun w => (p, w)) (analyticAt_const.prod analyticAt_id)
  have ⟨hγVal, hγDer⟩ := actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z hz
  let cut := fun v : U × ℂ × P9Pt => (v.1, v.2.2)
  let space := fun v : U × ℂ × P9Pt => v.2.2
  let theta := fun v : U × ℂ × P9Pt => v.2.1
  let form := fun v : U × ℂ × P9Pt => generationMoserPathForm (fun w => γ (v.1, w)) v.2.1
  have hSpace : AnalyticAt ℂ space (p, t, z) := analyticAt_snd.comp analyticAt_snd
  have hTheta : AnalyticAt ℂ theta (p, t, z) := analyticAt_fst.comp analyticAt_snd
  have hCut : AnalyticAt ℂ cut (p, t, z) := analyticAt_fst.prod hSpace
  have hGap : AnalyticAt ℂ (fun v => γ (cut v)) (p, t, z) := hγA.comp (f := cut) (x := (p, t, z)) hCut
  have hFlat : AnalyticAt ℂ (fun v => k5AlphaCLM (space v)) (p, t, z) :=
    (analyticAt_generationFlatModelForm z).comp (f := space) (x := (p, t, z)) hSpace
  have hAform : AnalyticAt ℂ (fun v => form v (space v)) (p, t, z) :=
    hFlat.fun_add (hTheta.fun_smul hGap)
  have hDflat : AnalyticAt ℂ (fun v => fderiv ℂ k5AlphaCLM (space v)) (p, t, z) :=
    (analyticAt_generationFlatModelForm z).fderiv.comp (f := space) (x := (p, t, z)) hSpace
  have hDgap : AnalyticAt ℂ (fun v => fderiv ℂ γ (cut v)) (p, t, z) :=
    hγA.fderiv.comp (f := cut) (x := (p, t, z)) hCut
  have hAnear : ∀ᶠ v in 𝓝 (p, t, z), AnalyticAt ℂ γ (cut v) :=
    hCut.continuousAt.tendsto.eventually hγA.eventually_analyticAt
  have hJac (u w : P9Pt) :
      AnalyticAt ℂ (fun v => fderiv ℂ (form v) (space v) u w) (p, t, z) := by
    let evalGap := (ContinuousLinearMap.apply ℂ ℂ w).comp
      (ContinuousLinearMap.apply ℂ Covector ((0 : U), u))
    have hAnalytic := (((evaluateDerivative u w).analyticAt _).comp hDflat).fun_add
      (hTheta.fun_mul ((evalGap.analyticAt _).comp hDgap))
    apply hAnalytic.congr
    filter_upwards [hAnear] with v hv
    have hSlice : AnalyticAt ℂ (fun w : P9Pt => γ (v.1, w)) (space v) :=
      hv.comp (f := fun w : P9Pt => (v.1, w)) (x := space v)
        (analyticAt_const.prod analyticAt_id)
    have h := fderiv_pathForm hSlice.differentiableAt v.2.1
    have hSliceD : fderiv ℂ (fun w : P9Pt => γ (v.1, w)) (space v) =
        (fderiv ℂ γ (cut v)).comp (ContinuousLinearMap.inr ℂ U P9Pt) :=
      fderiv_spatialSlice (cut v) hv.differentiableAt
    change _ = fderiv ℂ (generationMoserPathForm (fun w => γ (v.1, w)) v.2.1) (space v) u w
    rw [h, hSliceD]
    simp only [evaluateDerivative, evalGap, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, theta, Function.comp_def]
  have hFormDeriv (j l : PmfBasis5) :
      AnalyticAt ℂ (fun v => formDeriv (form v) (space v) (pmfBasis j) (pmfBasis l)) (p, t, z) :=
    (hJac (pmfBasis j) (pmfBasis l)).fun_sub (hJac (pmfBasis l) (pmfBasis j))
  have hValue : form (p, t, z) z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • actualHilbertGap P (g p) (F p) i z = _
    rw [hγVal]
    ext v
    simp
  have hDeriv : fderiv ℂ (form (p, t, z)) z = fderiv ℂ k5AlphaCLM z := by
    change fderiv ℂ (generationMoserPathForm (fun w => γ (p, w)) t) z = _
    rw [fderiv_pathForm hγSlice.differentiableAt t]
    change _ + t • fderiv ℂ (actualHilbertGap P (g p) (F p) i) z = _
    rw [hγDer.fderiv]
    ext v w
    simp
  have hAcomp (j : PmfBasis5) : AnalyticAt ℂ (fun v => form v (space v) (pmfBasis j)) (p, t, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (pmfBasis j)).analyticAt _).comp hAform
  have hGcomp (j : PmfBasis5) : AnalyticAt ℂ (fun v => γ (cut v) (pmfBasis j)) (p, t, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (pmfBasis j)).analyticAt _).comp hGap
  obtain ⟨hField, hUnique⟩ :=
    pmfConstructAnalyticField (E := U × ℂ × P9Pt)
      (α := form) (γ := fun v => γ (cut v)) (x := space) (p := (p, t, z))
      hAcomp hGcomp hFormDeriv hValue hDeriv
  refine ⟨⟨hField, ?_, prescribedMoserField_zero_firstJet z t hγSlice hγVal hγDer⟩, hUnique⟩
  filter_upwards [hUnique] with v hv
  exact (hv _).mp rfl

private theorem actualGenerationMoserField_near_compactSky
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    AnalyticAt ℂ (actualGenerationMoserField P i g F) (p, t, z) ∧
      (∀ᶠ v in 𝓝 (p, t, z), let gap := actualHilbertGap P (g v.1) (F v.1) i
        let form := generationMoserPathForm gap v.2.1
        let y := actualGenerationMoserField P i g F v
        form v.2.2 y = 0 ∧ ∀ w, form v.2.2 w = 0 →
          formDeriv form v.2.2 y w = -gap v.2.2 w) ∧
      actualGenerationMoserField P i g F (p, t, z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p, t, w)) (0 : P9Pt →L[ℂ] P9Pt) z :=
  (actualGenerationMoserField_near_compactSky_with_uniqueness P hP i g F p t z hz
    hNormal hR hRadial hG hF).1

/-! ### Part 5: Analytic Moser path lift (`AnalyticMoserPathLift`) -/

private def constantMoserPath : P9Pt →L[ℂ] MoserPath :=
  ({ toFun := ContinuousMap.const Segment
     map_add' := fun _ _ => by ext t; rfl
     map_smul' := fun _ _ => by ext t; rfl } : P9Pt →ₗ[ℂ] MoserPath).mkContinuous 1 (fun z => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr (fun _ => le_rfl))

private def constantInSecondTime : MoserPath →L[ℂ] C(Segment, MoserPath) := by
  let L : MoserPath →ₗ[ℂ] C(Segment, MoserPath) :=
    { toFun := fun f => ⟨fun s => constantMoserPath (f s), constantMoserPath.continuous.comp f.continuous⟩
      map_add' := fun _ _ => by ext s t; rfl
      map_smul' := fun _ _ => by ext s t; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := MoserPath)
    (F := C(Segment, MoserPath)) (σ := RingHom.id ℂ) L 1 (fun f => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le (L f) (norm_nonneg f)).mpr
  intro s
  change ‖constantMoserPath (f s)‖ ≤ ‖f‖
  exact (ContinuousMap.norm_le (constantMoserPath (f s)) (norm_nonneg f)).mpr (fun _ => f.norm_coe_le_norm s)

private def diagonalMoserPath : C(Segment, MoserPath) →L[ℂ] MoserPath := by
  let L : C(Segment, MoserPath) →ₗ[ℂ] MoserPath :=
    { toFun := fun f => ⟨fun s => f s s, continuous_eval.comp (f.continuous.prodMk continuous_id)⟩
      map_add' := fun _ _ => by ext s; rfl
      map_smul' := fun _ _ => by ext s; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := C(Segment, MoserPath))
    (F := MoserPath) (σ := RingHom.id ℂ) L 1 (fun f => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le (L f) (norm_nonneg f)).mpr
    (fun s => ((f s).norm_coe_le_norm s).trans (f.norm_coe_le_norm s))

private theorem actualMoserTimeField_pathComposition (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (p₀ : U) (z₀ : P9Pt)
    (hY : ∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀)) :
    ∃ N : U × MoserPath → MoserPath,
      AnalyticAt ℂ N (p₀, ContinuousMap.const Segment z₀) ∧
      ∀ᶠ q in 𝓝 (p₀, ContinuousMap.const Segment z₀),
        ∀ t : Segment, N q t = Y (q.1, ((t : ℝ) : ℂ), q.2 t) := by
  let B := fun q : (U × P9Pt) × ℂ => Y (q.1.1, q.2, q.1.2)
  have hB (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℂ B ((p₀, z₀), (s : ℂ)) :=
    (hY ⟨s, hs⟩).comp (f := fun q : (U × P9Pt) × ℂ => (q.1.1, q.2, q.1.2))
      (x := ((p₀, z₀), (s : ℂ)))
      ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)))
  obtain ⟨L, hL, hLe⟩ := lift (U × P9Pt) P9Pt B (p₀, z₀) hB
  let c := ContinuousMap.const Segment z₀
  let s₀ : Segment := ⟨0, le_rfl, zero_le_one⟩
  let A := fun q : U × MoserPath => L (q.1, q.2 s₀)
  let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s₀
  have heval : AnalyticAt ℂ (fun q : U × MoserPath => q.2 s₀) (p₀, c) := by
    have he (f : MoserPath) : ev f = f s₀ := rfl
    simpa only [Function.comp_def, he] using
      (ev.analyticAt c).comp (f := fun q : U × MoserPath => q.2) (x := (p₀, c)) analyticAt_snd
  have hA : AnalyticAt ℂ A (p₀, c) :=
    hL.comp (f := fun q : U × MoserPath => (q.1, q.2 s₀)) (x := (p₀, c))
      (analyticAt_fst.prod heval)
  obtain ⟨M, r, hr, hM, hMe⟩ :=
    AnalyticPathComposition.exists_path_composition_common_ball A p₀ c hA
  let enter := fun q : U × MoserPath => (q.1, constantInSecondTime q.2)
  have hConstPath : AnalyticAt ℂ (fun f : MoserPath => constantInSecondTime f) c :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := MoserPath) (F := C(Segment, MoserPath))
      constantInSecondTime c
  have hConst : AnalyticAt ℂ (fun q : U × MoserPath => constantInSecondTime q.2) (p₀, c) := by
    simpa only [Function.comp_def] using
      hConstPath.comp (f := fun q : U × MoserPath => q.2) (x := (p₀, c)) analyticAt_snd
  have henter : AnalyticAt ℂ enter (p₀, c) := analyticAt_fst.prod hConst
  have hcenter : enter (p₀, c) = (p₀, ContinuousMap.const Segment c) := by
    apply Prod.ext rfl
    ext s t
    rfl
  have hM' : AnalyticAt ℂ M (enter (p₀, c)) := hcenter.symm ▸ hM
  let N := fun q => diagonalMoserPath (M (enter q))
  have hDiagonal : AnalyticAt ℂ (fun f : C(Segment, MoserPath) => diagonalMoserPath f)
      (M (enter (p₀, c))) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, MoserPath)) (F := MoserPath)
      diagonalMoserPath _
  have hN : AnalyticAt ℂ N (p₀, c) :=
    hDiagonal.comp (f := fun q => M (enter q)) (x := (p₀, c))
      (hM'.comp (f := enter) (x := (p₀, c)) henter)
  have hEnterNear : ∀ᶠ q in 𝓝 (p₀, c),
      enter q ∈ Metric.ball (p₀, ContinuousMap.const Segment c) r :=
    henter.continuousAt (by rw [hcenter]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨ρ, hρ, hLρ⟩ := Metric.eventually_nhds_iff.mp hLe
  refine ⟨N, hN, ?_⟩
  filter_upwards [hEnterNear, Metric.ball_mem_nhds (p₀, c) hρ] with q hq hq'
  intro s
  have hs : (q.1, q.2 s) ∈ Metric.ball (p₀, z₀) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq' ⊢
    exact ⟨hq'.1, (ContinuousMap.dist_apply_le_dist s).trans_lt hq'.2⟩
  change M (enter q) s s = _
  rw [hMe _ hq s]
  change L (q.1, q.2 s) s = _
  exact hLρ hs s

private def parameterShear {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (L : E →L[ℂ] X) : (E × X) ≃L[ℂ] (E × X) where
  toFun v := (v.1, v.2 - L v.1)
  invFun v := (v.1, v.2 + L v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by
    apply Prod.ext
    · rfl
    · change u.2 + v.2 - L (u.1 + v.1) = (u.2 - L u.1) + (v.2 - L v.1)
      rw [map_add]
      abel
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · change c • v.2 - L (c • v.1) = c • (v.2 - L v.1)
      rw [map_smul, smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (L.continuous.comp continuous_fst))

private theorem analytic_fixedPoint_of_zero_stateDerivative
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : E × X → X) (q₀ : E) (x₀ : X) (hA : AnalyticAt ℂ A (q₀, x₀))
    (hFix : A (q₀, x₀) = x₀)
    (hD : HasFDerivAt (fun x => A (q₀, x)) (0 : X →L[ℂ] X) x₀) :
    ∃ f : E → X, AnalyticAt ℂ f q₀ ∧ f q₀ = x₀ ∧
      ∀ᶠ q in 𝓝 q₀, f q = A (q, f q) := by
  let B := fun v : E × X => (v.1, v.2 - A v)
  have hB : AnalyticAt ℂ B (q₀, x₀) := analyticAt_fst.prod (analyticAt_snd.fun_sub hA)
  let dA := fderiv ℂ A (q₀, x₀)
  let L := dA.comp (ContinuousLinearMap.inl ℂ E X)
  have hs : HasFDerivAt (fun x : X => (q₀, x)) (ContinuousLinearMap.inr ℂ E X) x₀ :=
    (hasFDerivAt_const q₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℂ) x₀)
  have hVert : dA.comp (ContinuousLinearMap.inr ℂ E X) = 0 :=
    (hA.differentiableAt.hasFDerivAt.comp x₀ hs).unique hD
  have hDA (v : E × X) : dA v = L v.1 := by
    have hv : dA (0, v.2) = 0 := congrArg (fun T : X →L[ℂ] X => T v.2) hVert
    calc
      dA v = dA ((v.1, 0) + (0, v.2)) := by simp
      _ = L v.1 := by rw [map_add, hv, add_zero]; rfl
  have hStrict : HasStrictFDerivAt B (parameterShear L).toContinuousLinearMap (q₀, x₀) := by
    have hRaw := (hasStrictFDerivAt_fst (p := (q₀, x₀))).prodMk
      (hasStrictFDerivAt_snd.sub hA.hasStrictFDerivAt)
    apply hRaw.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · rfl
    · exact congrArg (fun w => v.2 - w) (hDA v)
  let e := hStrict.toOpenPartialHomeomorph B
  have hb : e (q₀, x₀) = (q₀, 0) := by change (q₀, x₀ - A (q₀, x₀)) = _; rw [hFix, sub_self]
  have hsrc : (q₀, x₀) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hinv : AnalyticAt ℂ e.symm (q₀, 0) := by
    rw [← hb]
    exact e.analyticAt_symm' hsrc hB hStrict.hasFDerivAt.fderiv
  let pull := fun q : E => e.symm (q, (0 : X))
  let f := fun q => (pull q).2
  have hpull : AnalyticAt ℂ pull q₀ :=
    hinv.comp (f := fun q : E => (q, 0)) (x := q₀) (analyticAt_id.prod analyticAt_const)
  have hpull0 : pull q₀ = (q₀, x₀) := by
    change e.symm (q₀, (0 : X)) = (q₀, x₀)
    rw [← hb]
    exact e.left_inv hsrc
  have hfv : f q₀ = x₀ := congrArg Prod.snd hpull0
  have hRight := e.eventually_right_inverse' hsrc
  rw [hb] at hRight
  have hpair : ContinuousAt (fun q : E => (q, (0 : X))) q₀ :=
    continuousAt_id.prodMk continuousAt_const
  refine ⟨f, analyticAt_snd.comp hpull, hfv, ?_⟩
  filter_upwards [hpair.tendsto.eventually hRight] with q hq
  have hFirst : (pull q).1 = q := congrArg Prod.fst hq
  have hSecond : (pull q).2 - A (pull q) = 0 := congrArg Prod.snd hq
  have heq : pull q = (q, f q) := Prod.ext hFirst rfl
  exact sub_eq_zero.mp (by rw [heq] at hSecond; exact hSecond)

private def moserPrimitiveFrom (initial : Segment) : MoserPath →L[ℂ] MoserPath :=
  let P := VolterraPrimitive.primitiveCLM (F := P9Pt)
  P - (constantMoserPath.comp ((ContinuousMap.evalCLM ℂ initial).comp P))

set_option maxHeartbeats 900000 in
private theorem analyticMoserPath_with_velocity
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (Y : U × ℂ × P9Pt → P9Pt) (p₀ : U) (z₀ : P9Pt) (initial : Segment)
    (hY : ∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀))
    (hZero : ∀ t : Segment, Y (p₀, ((t : ℝ) : ℂ), z₀) = 0)
    (hJet : ∀ t : Segment,
      HasFDerivAt (fun w => Y (p₀, ((t : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z₀) :
    ∃ Φ V : U × P9Pt → MoserPath, AnalyticAt ℂ Φ (p₀, z₀) ∧
      Φ (p₀, z₀) = ContinuousMap.const Segment z₀ ∧
      AnalyticAt ℂ V (p₀, z₀) ∧
      (∀ᶠ q in 𝓝 (p₀, z₀),
        Φ q = ContinuousMap.const Segment q.2 + moserPrimitiveFrom initial (V q) ∧
        ∀ t : Segment, V q t = Y (q.1, ((t : ℝ) : ℂ), Φ q t)) ∧
      (∀ᶠ q in 𝓝 (p₀, z₀), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one s : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one s)))) ∧
      ∀ t : Segment, HasFDerivAt (fun w => Φ (p₀, w) t) (ContinuousLinearMap.id ℂ P9Pt) z₀ := by
  obtain ⟨N, hN, hNeq⟩ := actualMoserTimeField_pathComposition lift Y p₀ z₀ hY
  let c := ContinuousMap.const Segment z₀
  let P := moserPrimitiveFrom initial
  have hNc : N (p₀, c) = 0 := by
    apply ContinuousMap.ext
    intro s
    exact (hNeq.self_of_nhds s).trans (hZero s)
  have hNear : ∀ᶠ h in 𝓝 c, ∀ t : Segment, N (p₀, h) t = Y (p₀, ((t : ℝ) : ℂ), h t) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hNeq
  let state := fun h : MoserPath => N (p₀, h)
  have hState : AnalyticAt ℂ state c :=
    hN.comp (f := fun h : MoserPath => (p₀, h)) (x := c) (analyticAt_const.prod analyticAt_id)
  have hStateJet : HasFDerivAt state (0 : MoserPath →L[ℂ] MoserPath) c := by
    have hD := hState.differentiableAt.hasFDerivAt
    have he : fderiv ℂ state c = 0 := by
      apply ContinuousLinearMap.ext
      intro h
      apply ContinuousMap.ext
      intro s
      let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s
      have hev (f : MoserPath) : ev f = f s := rfl
      have hComp : HasFDerivAt (fun f : MoserPath => Y (p₀, ((s : ℝ) : ℂ), f s))
          (0 : MoserPath →L[ℂ] P9Pt) c := by
        simpa only [ContinuousLinearMap.zero_comp, Function.comp_def, hev] using
          (hJet s).comp c (ev.hasFDerivAt (x := c))
      have hComp' : HasFDerivAt (fun f => state f s) (0 : MoserPath →L[ℂ] P9Pt) c :=
        hComp.congr_of_eventuallyEq (hNear.mono (fun f hf => hf s))
      have hj := ((ev.hasFDerivAt).comp c hD).unique hComp'
      exact congrArg (fun T : MoserPath →L[ℂ] P9Pt => T h) hj
    rwa [he] at hD
  let A := fun v : (U × P9Pt) × MoserPath => constantMoserPath v.1.2 + P (N (v.1.1, v.2))
  have hNA : AnalyticAt ℂ (fun v : (U × P9Pt) × MoserPath => N (v.1.1, v.2)) ((p₀, z₀), c) :=
    hN.comp (f := fun v : (U × P9Pt) × MoserPath => (v.1.1, v.2)) (x := ((p₀, z₀), c))
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  have hXA : AnalyticAt ℂ (fun v : (U × P9Pt) × MoserPath => constantMoserPath v.1.2) ((p₀, z₀), c) :=
    (constantMoserPath.analyticAt z₀).comp
      (f := fun v : (U × P9Pt) × MoserPath => v.1.2) (x := ((p₀, z₀), c))
      (analyticAt_snd.comp analyticAt_fst)
  have hA : AnalyticAt ℂ A ((p₀, z₀), c) := hXA.fun_add ((P.analyticAt _).comp hNA)
  have hAc : A ((p₀, z₀), c) = c := by
    change c + P (N (p₀, c)) = c
    rw [hNc, map_zero, add_zero]
  have hStateA : HasFDerivAt (fun h => A ((p₀, z₀), h)) (0 : MoserPath →L[ℂ] MoserPath) c := by
    change HasFDerivAt (fun h => c + P (state h)) (0 : MoserPath →L[ℂ] MoserPath) c
    have h := (hasFDerivAt_const c c).fun_add ((P.hasFDerivAt).comp c hStateJet)
    simpa only [ContinuousLinearMap.comp_zero, add_zero, Function.comp_def] using h
  obtain ⟨Φ, hΦ, hΦc, hΦeq⟩ := analytic_fixedPoint_of_zero_stateDerivative A (p₀, z₀) c hA hAc hStateA
  have hParam : AnalyticAt ℂ (fun w => Φ (p₀, w)) z₀ :=
    hΦ.comp (f := fun w => (p₀, w)) (x := z₀) (analyticAt_const.prod analyticAt_id)
  have hCompose : HasFDerivAt (fun w => P (N (p₀, Φ (p₀, w)))) (0 : P9Pt →L[ℂ] MoserPath) z₀ := by
    have hh : HasFDerivAt state (0 : MoserPath →L[ℂ] MoserPath) (Φ (p₀, z₀)) := by
      rw [hΦc]
      exact hStateJet
    have h := (P.hasFDerivAt).comp z₀ (hh.comp z₀ hParam.differentiableAt.hasFDerivAt)
    simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, Function.comp_def] using h
  have hΦD : HasFDerivAt (fun w => Φ (p₀, w)) constantMoserPath z₀ := by
    have h := constantMoserPath.hasFDerivAt.fun_add hCompose
    rw [add_zero] at h
    apply h.congr_of_eventuallyEq
    have hc : ContinuousAt (fun w : P9Pt => (p₀, w)) z₀ := continuousAt_const.prodMk continuousAt_id
    exact (hc.tendsto.eventually hΦeq).mono fun _ hw => hw
  have hActual : ∀ᶠ q in 𝓝 (p₀, z₀), ∀ t : Segment,
      N (q.1, Φ q) t = Y (q.1, ((t : ℝ) : ℂ), Φ q t) := by
    have ht := (continuous_fst.continuousAt.prodMk hΦ.continuousAt).tendsto
    rw [hΦc] at ht
    exact ht.eventually hNeq
  let V := fun q => N (q.1, Φ q)
  have hV : AnalyticAt ℂ V (p₀, z₀) := by
    have hN' : AnalyticAt ℂ N (p₀, Φ (p₀, z₀)) := by rw [hΦc]; exact hN
    exact hN'.comp (f := fun q => (q.1, Φ q)) (x := (p₀, z₀)) (analyticAt_fst.prod hΦ)
  refine ⟨Φ, V, hΦ, hΦc, hV, ?_, ?_, ?_⟩
  · exact hΦeq.and hActual
  · filter_upwards [hΦeq, hActual] with q hq heq
    intro t
    have he (s : ℝ) : N (q.1, Φ q) (Set.projIcc 0 1 zero_le_one s) =
        Y (q.1, ((Set.projIcc 0 1 zero_le_one s : ℝ) : ℂ), Φ q (Set.projIcc 0 1 zero_le_one s)) :=
      heq (Set.projIcc 0 1 zero_le_one s)
    have hcont : Continuous (fun s : ℝ => N (q.1, Φ q) (Set.projIcc 0 1 zero_le_one s)) :=
      (N (q.1, Φ q)).continuous.comp continuous_projIcc
    have h := congrArg (fun w : MoserPath => w t) hq
    change Φ q t = q.2 + ((∫ s in (0 : ℝ)..(t : ℝ),
        N (q.1, Φ q) (Set.projIcc 0 1 zero_le_one s)) -
      (∫ s in (0 : ℝ)..(initial : ℝ), N (q.1, Φ q) (Set.projIcc 0 1 zero_le_one s))) at h
    rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)] at h
    simpa only [he] using h
  · intro t
    let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ t
    have h := ev.hasFDerivAt.comp z₀ hΦD
    have he : ev.comp constantMoserPath = ContinuousLinearMap.id ℂ P9Pt :=
      ContinuousLinearMap.ext (fun _ => rfl)
    have hev (f : MoserPath) : ev f = f t := rfl
    simpa only [he, Function.comp_def, hev] using h

private theorem moserPrimitivePath_hasDerivAt (initial : Segment) (A B : MoserPath) (u : P9Pt)
    (h : A = ContinuousMap.const Segment u + moserPrimitiveFrom initial B)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => A (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      (B (Set.projIcc (0 : ℝ) 1 zero_le_one t)) t := by
  let b := fun s => B (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hb : Continuous b := B.continuous.comp continuous_projIcc
  have hd := (((hb.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt).sub_const
    (∫ s in (0 : ℝ)..(initial : ℝ), b s)).const_add u
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [Set.projIcc_of_mem zero_le_one hs]
  exact congrArg (fun X : MoserPath => X (⟨s, hs⟩ : Segment)) h

private theorem moserEvaluatedPath_hasFDerivAt
    {A : P9Pt → MoserPath} {D : P9Pt →L[ℂ] MoserPath} {x : P9Pt}
    (h : HasFDerivAt A D x) (s : Segment) :
    HasFDerivAt (fun w => A w s) ((ContinuousMap.evalCLM ℂ s).comp D) x := by
  let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s
  have he (v : MoserPath) : ev v = v s := rfl
  simpa only [he, Function.comp_def] using (ev.hasFDerivAt.comp x h)

set_option maxHeartbeats 900000 in
private theorem analyticMoserTrajectory_variation
    (Φ V : P9Pt → MoserPath) (Y : ℝ → P9Pt → P9Pt) (initial : Segment) (x : P9Pt)
    (hΦ : DifferentiableAt ℂ Φ x) (hV : DifferentiableAt ℂ V x)
    (hEq : ∀ᶠ w in 𝓝 x, Φ w = ContinuousMap.const Segment w + moserPrimitiveFrom initial (V w) ∧
      ∀ t : Segment, V w t = Y (t : ℝ) (Φ w t))
    (hY : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ (Y t) (Φ x (Set.projIcc (0 : ℝ) 1 zero_le_one t))) :
    let flow := fun t w => Φ w (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    let J := fun t => fderiv ℂ (flow t) x
    flow (initial : ℝ) x = x ∧ J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => flow s x) (Y t (flow t x)) t ∧
        ∀ v : P9Pt, HasDerivAt (fun s => J s v) (fderiv ℂ (Y t) (flow t x) (J t v)) t := by
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let flow := fun t w => Φ w (clip t)
  let J := fun t => fderiv ℂ (flow t) x
  let DΦ := fderiv ℂ Φ x
  let DV := fderiv ℂ V x
  let prim := moserPrimitiveFrom initial
  have hInit : flow (initial : ℝ) =ᶠ[𝓝 x] fun w => w := by
    filter_upwards [hEq] with w hw
    have he : clip (initial : ℝ) = initial := Set.projIcc_of_mem zero_le_one initial.2
    change Φ w (clip (initial : ℝ)) = w
    rw [he, hw.1]
    change w + (VolterraPrimitive.primitiveCLM (V w) initial -
      VolterraPrimitive.primitiveCLM (V w) initial) = w
    rw [sub_self, add_zero]
  have hInitD : J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt := by
    have he := (hInit.fderiv (𝕜 := ℂ)).self_of_nhds
    change fderiv ℂ (flow (initial : ℝ)) x = fderiv ℂ id x at he
    rw [(hasFDerivAt_id (𝕜 := ℂ) x).fderiv] at he
    exact he
  refine ⟨hInit.self_of_nhds, hInitD, ?_⟩
  have hDerivative : DΦ = constantMoserPath + prim.comp DV := by
    have h := constantMoserPath.hasFDerivAt.fun_add (prim.hasFDerivAt.comp x hV.hasFDerivAt)
    have eq : Φ =ᶠ[𝓝 x] (fun w => constantMoserPath w + prim (V w)) := hEq.mono fun _ h => h.1
    exact (h.congr_of_eventuallyEq eq).fderiv
  have hPath (v : P9Pt) : DΦ v = ContinuousMap.const Segment v + prim (DV v) := by
    rw [hDerivative, _root_.add_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hEval (s : ℝ) (v : P9Pt) : J s v = (DΦ v) (clip s) :=
    congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v)
      (moserEvaluatedPath_hasFDerivAt hΦ.hasFDerivAt (clip s)).fderiv
  intro t ht
  have hCurrent := hEq.self_of_nhds
  have hclip : (clip t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht))
  refine ⟨?_, ?_⟩
  · have h := moserPrimitivePath_hasDerivAt initial (Φ x) (V x) x hCurrent.1 t ht
    rwa [hCurrent.2 (clip t), hclip] at h
  · intro v
    have he : (fun w => V w (clip t)) =ᶠ[𝓝 x] fun w => Y t ((flow t) w) := by
      filter_upwards [hEq] with w hw
      rw [hw.2 (clip t), hclip]
    have hd := (hY t ht).hasFDerivAt.comp x
      (moserEvaluatedPath_hasFDerivAt hΦ.hasFDerivAt (clip t))
    have hd' := (moserEvaluatedPath_hasFDerivAt hV.hasFDerivAt (clip t)).unique
      (hd.congr_of_eventuallyEq he)
    have hDv : DV v (clip t) = fderiv ℂ (Y t) ((flow t) x) (J t v) := by
      have he := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hd'
      change DV v (clip t) = fderiv ℂ (Y t) (flow t x) (DΦ v (clip t)) at he
      rwa [← hEval t v] at he
    have h := (moserPrimitivePath_hasDerivAt initial (DΦ v) (DV v) v (hPath v) t ht).congr_deriv hDv
    exact h.congr_of_eventuallyEq (Eventually.of_forall (fun s => hEval s v))

/-! ### Part 6: Marked Moser endpoint jet & contact pullback (`MarkedMoserFlow`, `MoserContactPullback`) -/

private theorem physicalMoserEndpoint_firstJet {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z)
    (flow : P9Pt → P9Pt) (fixed : flow z = z)
    (first : HasFDerivAt flow (ContinuousLinearMap.id ℂ P9Pt) z) :
    P.toPhysical i (flow z) = generationFlatToPhysical z ∧
    fderiv ℂ (fun w => P.toPhysical i (flow w)) z = fderiv ℂ generationFlatToPhysical z := by
  obtain ⟨_, _, _, _, hto, _, δ, R, hδ, hR, hA⟩ := hP
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have ht : z ∈ k5Tube δ R :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hR, hz4.trans_lt hR⟩
  have ha := ((hA i).1 z ht).differentiableAt.hasFDerivAt
  rw [← fixed] at ha
  have h := ha.comp z first
  rw [ContinuousLinearMap.comp_id, fixed] at h
  exact ⟨by rw [fixed, hto], by simpa only [hto, Function.comp_def] using h.fderiv⟩

private def contactMoserRate (γ : P9Pt → Covector) (θ ν : ℂ)
    (field : P9Pt → P9Pt) (x : P9Pt) : ℂ :=
  let α := generationMoserPathForm γ θ
  let e := pmfBasis 0
  (ν * γ x e + formDeriv α x (field x) e) / α x e

private theorem contactMoserRate_apply
    (γ : P9Pt → Covector) (θ ν : ℂ) (field : P9Pt → P9Pt) (x : P9Pt)
    (unit : generationMoserPathForm γ θ x (pmfBasis 0) ≠ 0)
    (equation : ∀ w, generationMoserPathForm γ θ x w = 0 →
      formDeriv (generationMoserPathForm γ θ) x (field x) w = -(ν * γ x w))
    (v : P9Pt) :
    ν * γ x v + formDeriv (generationMoserPathForm γ θ) x (field x) v =
      contactMoserRate γ θ ν field x * generationMoserPathForm γ θ x v := by
  let α := generationMoserPathForm γ θ
  let e := pmfBasis 0
  let y := field x
  let L : Covector := ν • γ x + fderiv ℂ α x y -
    (ContinuousLinearMap.apply ℂ ℂ y).comp (fderiv ℂ α x)
  have hL (w : P9Pt) : L w = ν * γ x w + formDeriv α x y w := by
    simp only [L, formDeriv, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  let w := α x e • v - α x v • e
  have hw : α x w = 0 := by simp [w, mul_comm]
  have h0 : L w = 0 := by
    rw [hL, equation w hw, add_neg_cancel]
  have hcross : α x e * L v = α x v * L e := by
    apply sub_eq_zero.mp
    simpa only [w, map_sub, map_smul, smul_eq_mul] using h0
  change ν * γ x v + formDeriv α x y v =
    ((ν * γ x e + formDeriv α x y e) / α x e) * α x v
  rw [← hL v, ← hL e]
  field_simp [show α x e ≠ 0 from unit]
  linear_combination hcross

private theorem realTime_complexCovector_apply
    {f : ℝ → Covector} {g : ℝ → P9Pt} {df : Covector} {dg : P9Pt} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s (g s)) (df (g t) + f t dg) t := by
  have hp : HasDerivAt (fun s => (f s, g s)) (df, dg) t := by
    simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  have h := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := P9Pt) (F := ℂ)).hasFDerivAt (f t, g t))
  have hd := (h.restrictScalars ℝ).comp_hasDerivAt t hp
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    IsBoundedBilinearMap.deriv_apply, add_comm] using hd

private theorem hasDerivAt_pathForm_alongCurve
    (γ : P9Pt → Covector) (θ : ℝ → ℂ) (ν : ℂ) (x : ℝ → P9Pt) (t : ℝ) (u : P9Pt)
    (hγ : DifferentiableAt ℂ γ (x t)) (hθ : HasDerivAt θ ν t) (hx : HasDerivAt x u t) :
    HasDerivAt (fun s => generationMoserPathForm γ (θ s) (x s))
      (fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) u + ν • γ (x t)) t := by
  have hFlat := (analyticAt_generationFlatModelForm (x t)).differentiableAt.hasFDerivAt
  have hF := (hFlat.restrictScalars ℝ).comp_hasDerivAt t hx
  have hG := (hγ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hx
  have hGroup := hF.fun_add (hθ.fun_smul hG)
  have hSpatial :
      fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) =
        fderiv ℂ k5AlphaCLM (x t) + θ t • fderiv ℂ γ (x t) :=
    (hFlat.fun_add (hγ.hasFDerivAt.fun_const_smul (c := θ t))).fderiv
  have hSlope : fderiv ℂ k5AlphaCLM (x t) u + (θ t • fderiv ℂ γ (x t) u + ν • γ (x t)) =
      fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) u + ν • γ (x t) := by
    rw [hSpatial, _root_.add_apply, _root_.smul_apply]
    abel
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    generationMoserPathForm, hSlope] using hGroup

private theorem contactMoserPullback_hasDerivAt
    (γ : P9Pt → Covector) (θ : ℝ → ℂ) (ν : ℂ) (field : ℝ → P9Pt → P9Pt)
    (x : ℝ → P9Pt) (J : ℝ → P9Pt →L[ℂ] P9Pt)
    (t : ℝ) (v : P9Pt)
    (hγ : DifferentiableAt ℂ γ (x t)) (hθ : HasDerivAt θ ν t)
    (hx : HasDerivAt x (field t (x t)) t)
    (hY : DifferentiableAt ℂ (field t) (x t))
    (hJ : HasDerivAt (fun s => J s v) (fderiv ℂ (field t) (x t) (J t v)) t)
    (hHorizontal : ∀ᶠ u in 𝓝 (x t), generationMoserPathForm γ (θ t) u (field t u) = 0)
    (hUnit : generationMoserPathForm γ (θ t) (x t) (pmfBasis 0) ≠ 0)
    (hKernel : ∀ w, generationMoserPathForm γ (θ t) (x t) w = 0 →
      formDeriv (generationMoserPathForm γ (θ t)) (x t) (field t (x t)) w = -(ν * γ (x t) w)) :
    let β := fun s => generationMoserPathForm γ (θ s) (x s) (J s v)
    HasDerivAt β (contactMoserRate γ (θ t) ν (field t) (x t) * β t) t := by
  let α := generationMoserPathForm γ (θ t)
  have hαDiff : DifferentiableAt ℂ α (x t) :=
    (analyticAt_generationFlatModelForm (x t)).differentiableAt.fun_add
      (hγ.fun_const_smul (c := θ t))
  have hHorizD :
      (α (x t)) (fderiv ℂ (field t) (x t) (J t v)) +
        fderiv ℂ α (x t) (J t v) (field t (x t)) = 0 := by
    have h := hαDiff.hasFDerivAt.clm_apply hY.hasFDerivAt
    have he : (fun u => α u (field t u)) =ᶠ[𝓝 (x t)] fun _ => (0 : ℂ) := hHorizontal
    have ez := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0 : ℂ) (x t))
    have hv := congrArg (fun D : P9Pt →L[ℂ] ℂ => D (J t v)) ez
    simpa only [_root_.add_apply, _root_.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hv
  have hTime := hasDerivAt_pathForm_alongCurve γ θ ν x t _ hγ hθ hx
  have hPull := realTime_complexCovector_apply hTime hJ
  refine hPull.congr_deriv ?_
  rw [← contactMoserRate_apply γ (θ t) ν (field t) (x t) hUnit hKernel (J t v)]
  change (fderiv ℂ α (x t) (field t (x t)) + ν • γ (x t)) (J t v) +
    α (x t) (fderiv ℂ (field t) (x t) (J t v)) =
      ν * γ (x t) (J t v) + formDeriv α (x t) (field t (x t)) (J t v)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, formDeriv]
  linear_combination hHorizD

private def contactMoserMultiplier (a : ℝ) (rate : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (∫ s in a..t, rate s)

private theorem contactMoserMultiplier_from_derivative {a b : ℝ} (hab : a ≤ b)
    (rate β : ℝ → ℂ)
    (hrate : Continuous rate)
    (hβ : ∀ t ∈ Set.Icc a b, HasDerivAt β (rate t * β t) t) :
    (∀ t, contactMoserMultiplier a rate t ≠ 0) ∧
    ∀ t ∈ Set.Icc a b, β t = contactMoserMultiplier a rate t * β a := by
  let P := contactMoserMultiplier a rate
  have hP0 : P a = 1 := by simp [P, contactMoserMultiplier]
  have hPD (t : ℝ) : HasDerivAt P (rate t * P t) t := by
    have h := ((hrate.integral_hasStrictDerivAt a t).hasDerivAt).cexp
    change HasDerivAt (fun s : ℝ => Complex.exp (∫ u in a..s, rate u))
      (rate t * Complex.exp (∫ u in a..t, rate u)) t
    simpa only [mul_comm] using! h
  let error := fun t => β t - P t * β a
  have hErr (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt error (rate t * error t) t := by
    simpa only [error, mul_sub, mul_assoc] using (hβ t ht).fun_sub ((hPD t).mul_const (β a))
  have hErr0 : error a = 0 := by simp [error, hP0]
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hrate.norm.continuousOn
  have hBound (t : ℝ) (ht : t ∈ Set.Ico a b) :
      ‖rate t * error t‖ ≤ ‖rate s‖ * ‖error t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax (Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hErr t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hErr t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hErr0 hBound
  exact ⟨fun _ => Complex.exp_ne_zero _, fun t ht => sub_eq_zero.mp (hz t ht)⟩

private theorem analyticAt_spatialCovectorDerivative_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E × P9Pt → Covector) (q₀ : E × P9Pt) (hA : AnalyticAt ℂ A q₀)
    (u v : P9Pt) :
    AnalyticAt ℂ (fun q : E × P9Pt => fderiv ℂ (fun x => A (q.1, x)) q.2 u v) q₀ := by
  let inj := ContinuousLinearMap.inr ℂ E P9Pt
  let eval := (ContinuousLinearMap.apply ℂ ℂ v).comp
    (ContinuousLinearMap.apply ℂ Covector ((0 : E), u))
  have hEval : AnalyticAt ℂ (fun D : (E × P9Pt) →L[ℂ] Covector => eval D) (fderiv ℂ A q₀) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := (E × P9Pt) →L[ℂ] Covector) (F := ℂ) eval _
  have hD : AnalyticAt ℂ (fun q => eval (fderiv ℂ A q)) q₀ :=
    hEval.comp (f := fderiv ℂ A) (x := q₀) hA.fderiv
  apply hD.congr
  filter_upwards [hA.eventually_analyticAt] with q hq
  have hi : HasFDerivAt (fun x : P9Pt => (q.1, x)) inj q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have h := (hq.differentiableAt.hasFDerivAt.comp q.2 hi).fderiv.symm
  have he := congrArg (fun D : P9Pt →L[ℂ] Covector => D u v) h
  simpa only [eval, inj, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply] using he

private theorem analyticAt_contactMoserRate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : E → P9Pt → Covector) (θ : E → ℂ) (ν : ℂ) (field : E → P9Pt → P9Pt)
    (q₀ : E × P9Pt)
    (hγ : AnalyticAt ℂ (fun q : E × P9Pt => γ q.1 q.2) q₀)
    (hθ : AnalyticAt ℂ θ q₀.1)
    (hY : AnalyticAt ℂ (fun q : E × P9Pt => field q.1 q.2) q₀)
    (unit : generationMoserPathForm (γ q₀.1) (θ q₀.1) q₀.2 (pmfBasis 0) ≠ 0) :
    AnalyticAt ℂ (fun q : E × P9Pt => contactMoserRate (γ q.1) (θ q.1) ν (field q.1) q.2) q₀ := by
  let α := fun q : E × P9Pt => generationMoserPathForm (γ q.1) (θ q.1) q.2
  let e := pmfBasis 0
  have hA : AnalyticAt ℂ α q₀ :=
    ((analyticAt_generationFlatModelForm q₀.2).comp analyticAt_snd).fun_add
      ((hθ.comp analyticAt_fst).fun_smul hγ)
  let β := fun (q : E × P9Pt) v => formDeriv (fun x => α (q.1, x)) q.2 v e
  have hβ (v : P9Pt) : AnalyticAt ℂ (fun q => β q v) q₀ :=
    (analyticAt_spatialCovectorDerivative_apply α q₀ hA v e).fun_sub
      (analyticAt_spatialCovectorDerivative_apply α q₀ hA e v)
  have hExpansion (v : P9Pt) : (∑ j : Fin 5, v j • pmfBasis j) = v := by
    funext j
    simp [pmfBasis, Finset.sum_apply, Pi.single_apply]
  have hSum (q : E × P9Pt) (v : P9Pt) :
      β q v = ∑ j : Fin 5, v j * β q (pmfBasis j) := by
    unfold β formDeriv
    conv_lhs => rw [← hExpansion v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, mul_sub]
  have hForm : AnalyticAt ℂ (fun q : E × P9Pt =>
      formDeriv (generationMoserPathForm (γ q.1) (θ q.1)) q.2 (field q.1 q.2) e) q₀ := by
    have h (j : Fin 5) : AnalyticAt ℂ (fun q : E × P9Pt => field q.1 q.2 j) q₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _).comp hY
    have hsum : AnalyticAt ℂ (fun q : E × P9Pt =>
        ∑ j : Fin 5, field q.1 q.2 j * β q (pmfBasis j)) q₀ := by
      apply Finset.analyticAt_fun_sum
      intro j _
      exact (h j).fun_mul (hβ (pmfBasis j))
    exact hsum.congr (Eventually.of_forall (fun q => (hSum q (field q.1 q.2)).symm))
  have hG : AnalyticAt ℂ (fun q : E × P9Pt => γ q.1 q.2 e) q₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp hγ
  have hDen : AnalyticAt ℂ (fun q : E × P9Pt => α q e) q₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp hA
  exact ((analyticAt_const.fun_mul hG).fun_add hForm).fun_div hDen unit

/-! ### Part 7: Analytic Moser contact & endpoint (`MoserAnalyticContact`, `ActualMoserContactEndpoint`) -/

private def firstCoordinatePath : MoserPath →L[ℂ] C(Segment, ℂ) := by
  let e : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let L : MoserPath →ₗ[ℂ] C(Segment, ℂ) :=
    { toFun := fun f => ⟨fun s => e (f s), e.continuous.comp f.continuous⟩
      map_add' := fun f g => by ext s; exact e.map_add (f s) (g s)
      map_smul' := fun c f => by ext s; exact e.map_smul c (f s) }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := MoserPath)
    (F := C(Segment, ℂ)) (σ := RingHom.id ℂ) L ‖e‖ (fun f => ?_)
  apply (ContinuousMap.norm_le (L f) (mul_nonneg (norm_nonneg e) (norm_nonneg f))).mpr
  intro s
  exact (e.le_opNorm (f s)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (norm_nonneg e))

private theorem analyticMoserRate_along_path
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (R : U × ℂ × P9Pt → ℂ) (p : U) (z : P9Pt) (Φ : U × P9Pt → MoserPath)
    (hΦ : AnalyticAt ℂ Φ (p, z)) (hΦ0 : Φ (p, z) = ContinuousMap.const Segment z)
    (hR : ∀ s : Segment, AnalyticAt ℂ R (p, ((s : ℝ) : ℂ), z)) :
    ∃ r : U × P9Pt → C(Segment, ℂ), AnalyticAt ℂ r (p, z) ∧
      ∀ᶠ q in 𝓝 (p, z), ∀ s : Segment, r q s = R (q.1, ((s : ℝ) : ℂ), Φ q s) := by
  let e : ℂ →L[ℂ] P9Pt := ContinuousLinearMap.toSpanSingleton ℂ (pmfBasis 0)
  let inject : U × ℂ × P9Pt → P9Pt := fun q => e (R q)
  have hI (s : Segment) : AnalyticAt ℂ inject (p, ((s : ℝ) : ℂ), z) := by
    have hEval : AnalyticAt ℂ (fun r : ℂ => e r) (R (p, ((s : ℝ) : ℂ), z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := P9Pt) e _
    exact hEval.comp (f := R) (x := (p, ((s : ℝ) : ℂ), z)) (hR s)
  obtain ⟨N, hN, hNeq⟩ := actualMoserTimeField_pathComposition lift inject p z hI
  let usePath := fun q : U × P9Pt => (q.1, Φ q)
  have hUse : AnalyticAt ℂ usePath (p, z) := analyticAt_fst.prod hΦ
  have hN' : AnalyticAt ℂ N (usePath (p, z)) := by
    change AnalyticAt ℂ N (p, Φ (p, z))
    rw [hΦ0]
    exact hN
  have hProj : AnalyticAt ℂ (fun f : MoserPath => firstCoordinatePath f) (N (usePath (p, z))) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := MoserPath) (F := C(Segment, ℂ)) firstCoordinatePath _
  let r := fun q => firstCoordinatePath (N (usePath q))
  have hR' : AnalyticAt ℂ r (p, z) :=
    hProj.comp (f := fun q => N (usePath q)) (x := (p, z)) (hN'.comp (f := usePath) (x := (p, z)) hUse)
  have hs : ∀ᶠ q in 𝓝 (p, z),
      ∀ s : Segment, N (usePath q) s = inject (q.1, ((s : ℝ) : ℂ), Φ q s) := by
    have hv := hUse.continuousAt.tendsto
    change Tendsto usePath (𝓝 (p, z)) (𝓝 (p, Φ (p, z))) at hv
    rw [hΦ0] at hv
    exact hv.eventually hNeq
  refine ⟨r, hR', ?_⟩
  filter_upwards [hs] with q hq
  intro s
  change N (usePath q) s 0 = _
  rw [hq s]
  simp [inject, e, pmfBasis, ContinuousLinearMap.toSpanSingleton_apply]

private theorem eventually_actualMoser_path_in_open
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (p : U) (z : P9Pt) (Φ : U × P9Pt → MoserPath) (hΦ : ContinuousAt Φ (p, z))
    (h0 : Φ (p, z) = ContinuousMap.const Segment z)
    (O : Set (U × ℂ × P9Pt)) (hO : IsOpen O)
    (hCenter : ∀ s : Segment, (p, ((s : ℝ) : ℂ), z) ∈ O) :
    ∀ᶠ q in 𝓝 (p, z), ∀ s : Segment, (q.1, ((s : ℝ) : ℂ), Φ q s) ∈ O := by
  let track := fun q : Segment × (U × P9Pt) => (q.2.1, ((q.1 : ℝ) : ℂ), Φ q.2 q.1)
  have hSub : (Set.univ : Set Segment) ×ˢ ({(p, z)} : Set (U × P9Pt)) ⊆
      interior (track ⁻¹' O) := by
    rintro ⟨s, q⟩ hq
    have hq' : q = (p, z) := hq.2
    subst q
    let intoEval := fun q : Segment × (U × P9Pt) => (Φ q.2, q.1)
    have hE : ContinuousAt intoEval (s, (p, z)) :=
      (hΦ.comp (f := fun q : Segment × (U × P9Pt) => q.2) (x := (s, (p, z)))
        continuous_snd.continuousAt).prodMk continuous_fst.continuousAt
    have hTrack : ContinuousAt track (s, (p, z)) :=
      (continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.prodMk
          (continuous_eval.continuousAt.comp hE))
    have hv : track (s, (p, z)) ∈ O := by
      change (p, ((s : ℝ) : ℂ), Φ (p, z) s) ∈ O
      rw [h0]
      exact hCenter s
    exact mem_interior_iff_mem_nhds.mpr (hTrack.tendsto (hO.mem_nhds hv))
  obtain ⟨W, V, _, hV, hW, hVbase, hWV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hSub
  filter_upwards [hV.mem_nhds (hVbase (by simp : (p, z) ∈ ({(p, z)} : Set (U × P9Pt))))] with q hq
  intro s
  have h : (s, q) ∈ interior (track ⁻¹' O) := hWV ⟨hW (Set.mem_univ s), hq⟩
  exact (show (s, q) ∈ track ⁻¹' O from interior_subset h)

set_option maxHeartbeats 1400000 in
private theorem analyticMoserTrajectory_contactMultiplier
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (γ : U → P9Pt → Covector) (θ : ℂ → ℂ) (ν : ℂ) (Y : U × ℂ × P9Pt → P9Pt)
    (p : U) (z : P9Pt) (initial endpoint : Segment)
    (ha : 0 < (initial : ℝ)) (hb : (endpoint : ℝ) < 1) (hab : (initial : ℝ) ≤ (endpoint : ℝ))
    (hθ0 : θ ((initial : ℝ) : ℂ) = 0)
    (hθ : ∀ s : ℂ, AnalyticAt ℂ θ s)
    (hClock : ∀ s : ℝ, HasDerivAt (fun t : ℝ => θ (t : ℂ)) ν s)
    (hγ : AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p, z))
    (hγ0 : γ p z = 0)
    (hY : ∀ s : Segment, AnalyticAt ℂ Y (p, ((s : ℝ) : ℂ), z))
    (hY0 : ∀ s : Segment, Y (p, ((s : ℝ) : ℂ), z) = 0)
    (hYd : ∀ s : Segment, HasFDerivAt (fun w => Y (p, ((s : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z)
    (hContact : ∀ s : Segment, ∀ᶠ q in 𝓝 (p, ((s : ℝ) : ℂ), z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧
      ∀ w, α q.2.2 w = 0 → formDeriv α q.2.2 (Y q) w = -(ν * γ q.1 q.2.2 w)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      AnalyticAt ℂ Φ (p, z) ∧ Φ (p, z) = ContinuousMap.const Segment z ∧
      (∀ s : Segment, HasFDerivAt (fun w => Φ (p, w) s) (ContinuousLinearMap.id ℂ P9Pt) z) ∧
      (∀ᶠ q in 𝓝 (p, z), ∀ s : Segment, Φ q s = q.2 +
        (∫ t in (initial : ℝ)..(s : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one t)))) ∧
      AnalyticAt ℂ m (p, z) ∧
      ∀ᶠ q in 𝓝 (p, z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (γ q.1) (θ (t : ℂ)) ν
            (fun w => Y (q.1, (t : ℂ), w)) (Φ q (Set.projIcc 0 1 zero_le_one t)))
          (endpoint : ℝ) ∧ m q ≠ 0 ∧
        (∀ w : P9Pt, generationMoserPathForm (γ q.1) (θ ((endpoint : ℝ) : ℂ))
          (Φ q endpoint) (fderiv ℂ (fun x => Φ (q.1, x) endpoint) q.2 w) =
            m q * k5AlphaCLM q.2 w) := by
  obtain ⟨Φ, V, hΦ, hΦ0, hV, hEquation, hIntegral, hJet⟩ :=
    analyticMoserPath_with_velocity lift Y p z initial hY hY0 hYd
  let e := pmfBasis 0
  let α := fun q : U × ℂ × P9Pt => generationMoserPathForm (γ q.1) (θ q.2.1)
  let read := fun q : U × ℂ × P9Pt => contactMoserRate (γ q.1) (θ q.2.1) ν
    (fun w => Y (q.1, q.2.1, w)) q.2.2
  let cut := fun q : U × ℂ × P9Pt => (q.1, q.2.2)
  let G := fun q : U × P9Pt => γ q.1 q.2
  have hCut (q : U × ℂ × P9Pt) : AnalyticAt ℂ cut q :=
    analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
  have hPivot (s : Segment) : α (p, ((s : ℝ) : ℂ), z) z e ≠ 0 := by
    change (k5AlphaCLM z + θ ((s : ℝ) : ℂ) • γ p z) e ≠ 0
    rw [hγ0]
    simp [k5AlphaCLM, e, pmfBasis]
  have hα (s : Segment) : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => α q q.2.2)
      (p, ((s : ℝ) : ℂ), z) := by
    have hSpace : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.2) (p, ((s : ℝ) : ℂ), z) :=
      analyticAt_snd.comp analyticAt_snd
    have hTime : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.1) (p, ((s : ℝ) : ℂ), z) :=
      analyticAt_fst.comp analyticAt_snd
    have hΘ : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => θ q.2.1) (p, ((s : ℝ) : ℂ), z) :=
      (hθ ((s : ℝ) : ℂ)).comp (f := fun q : U × ℂ × P9Pt => q.2.1) (x := (p, ((s : ℝ) : ℂ), z)) hTime
    exact ((analyticAt_generationFlatModelForm z).comp hSpace).fun_add
      (hΘ.fun_smul
        (hγ.comp (f := cut) (x := (p, ((s : ℝ) : ℂ), z)) (hCut _)))
  have hRead (s : Segment) : AnalyticAt ℂ read (p, ((s : ℝ) : ℂ), z) := by
    let split := fun q : U × ℂ × P9Pt => ((q.1, q.2.1), q.2.2)
    let merge := fun q : (U × ℂ) × P9Pt => (q.1.1, q.1.2, q.2)
    let untime := fun q : (U × ℂ) × P9Pt => (q.1.1, q.2)
    have hsplit : AnalyticAt ℂ split (p, ((s : ℝ) : ℂ), z) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
    have hmerge : AnalyticAt ℂ merge ((p, ((s : ℝ) : ℂ)), z) :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    have huntime : AnalyticAt ℂ untime ((p, ((s : ℝ) : ℂ)), z) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hH := analyticAt_contactMoserRate
      (fun (q : U × ℂ) => γ q.1) (fun q => θ q.2) ν
      (fun q w => Y (q.1, q.2, w)) ((p, ((s : ℝ) : ℂ)), z)
      (hγ.comp (f := untime) (x := ((p, ((s : ℝ) : ℂ)), z)) huntime)
      ((hθ ((s : ℝ) : ℂ)).comp (f := Prod.snd) (x := (p, ((s : ℝ) : ℂ))) analyticAt_snd)
      ((hY s).comp (f := merge) (x := ((p, ((s : ℝ) : ℂ)), z)) hmerge) (hPivot s)
    exact hH.comp (f := split) (x := (p, ((s : ℝ) : ℂ), z)) hsplit
  obtain ⟨r, hr, hR⟩ := analyticMoserRate_along_path lift read p z Φ hΦ hΦ0 hRead
  let P := VolterraPrimitive.primitiveCLM (F := ℂ)
  let I : C(Segment, ℂ) →L[ℂ] ℂ :=
    ((ContinuousMap.evalCLM ℂ endpoint).comp P) - ((ContinuousMap.evalCLM ℂ initial).comp P)
  let m := fun q => Complex.exp (I (r q))
  have hIntegrate : AnalyticAt ℂ (fun q => I (r q)) (p, z) := by
    have hEval : AnalyticAt ℂ (fun w : C(Segment, ℂ) => I w) (r (p, z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, ℂ)) (F := ℂ) I _
    exact hEval.comp (f := r) (x := (p, z)) hr
  have hm : AnalyticAt ℂ m (p, z) := hIntegrate.cexp
  let points := {q : U × ℂ × P9Pt | AnalyticAt ℂ G (cut q) ∧ AnalyticAt ℂ Y q ∧
      α q q.2.2 e ≠ 0 ∧ α q q.2.2 (Y q) = 0 ∧
        ∀ v, α q q.2.2 v = 0 → formDeriv (α q) q.2.2 (Y q) v = -(ν * γ q.1 q.2.2 v)}
  have ho (s : Segment) : (p, ((s : ℝ) : ℂ), z) ∈ interior points := by
    have hc : ContinuousAt cut (p, ((s : ℝ) : ℂ), z) := (hCut _).continuousAt
    have hCenter : ∀ᶠ q in 𝓝 (p, ((s : ℝ) : ℂ), z), AnalyticAt ℂ G (cut q) :=
      hc.tendsto.eventually hγ.eventually_analyticAt
    have hDen : AnalyticAt ℂ (fun q => α q q.2.2 e) (p, ((s : ℝ) : ℂ), z) :=
      ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp (hα s)
    exact mem_interior_iff_mem_nhds.mpr
      (hCenter.and ((hY s).eventually_analyticAt.and
        ((hDen.continuousAt.eventually_ne (hPivot s)).and (hContact s))))
  have hPath := eventually_actualMoser_path_in_open p z Φ hΦ.continuousAt hΦ0 _ isOpen_interior ho
  refine ⟨Φ, m, hΦ, hΦ0, hJet, hIntegral, hm, ?_⟩
  filter_upwards [hΦ.eventually_analyticAt, hV.eventually_analyticAt, hEquation.eventually_nhds, hPath, hR]
    with q hqΦ hqV hqEq hqPath hqR
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let x := fun t => Φ q (clip t)
  let F := fun (t : ℝ) (w : P9Pt) => Y (q.1, (t : ℂ), w)
  let rate := fun t => r q (clip t)
  let J := fun t => fderiv ℂ (fun w => Φ (q.1, w) (clip t)) q.2
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (q.1, (t : ℂ), x t) ∈ interior points := by
    have h := hqPath (clip t)
    have hClip : (clip t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht))
    change (q.1, ((clip t : ℝ) : ℂ), x t) ∈ interior points at h
    rwa [hClip] at h
  have hDiff (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℂ (F t) (x t) :=
    ((interior_subset (hp t ht)).2.1.comp
      (f := fun w : P9Pt => (q.1, (t : ℂ), w)) (x := x t)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  have hSliceP : AnalyticAt ℂ (fun w => Φ (q.1, w)) q.2 :=
    hqΦ.comp (f := fun w : P9Pt => (q.1, w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hSliceV : AnalyticAt ℂ (fun w => V (q.1, w)) q.2 :=
    hqV.comp (f := fun w : P9Pt => (q.1, w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hSliceEq : ∀ᶠ w in 𝓝 q.2, Φ (q.1, w) =
      ContinuousMap.const Segment w + moserPrimitiveFrom initial (V (q.1, w)) ∧
        ∀ t : Segment, V (q.1, w) t = F (t : ℝ) (Φ (q.1, w) t) :=
    ((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun w : P9Pt => (q.1, w)) q.2).tendsto.eventually hqEq)
  obtain ⟨hStart, hStartD, hVar⟩ := analyticMoserTrajectory_variation
    (fun w => Φ (q.1, w)) (fun w => V (q.1, w)) F initial q.2
    hSliceP.differentiableAt hSliceV.differentiableAt hSliceEq hDiff
  have hCont : Continuous rate := (r q).continuous.comp continuous_projIcc
  have hMult : m q = contactMoserMultiplier (initial : ℝ) rate (endpoint : ℝ) := by
    change Complex.exp ((∫ t in (0 : ℝ)..(endpoint : ℝ), rate t) -
      (∫ t in (0 : ℝ)..(initial : ℝ), rate t)) = _
    rw [intervalIntegral.integral_interval_sub_left (hCont.intervalIntegrable _ _)
      (hCont.intervalIntegrable _ _)]
    rfl
  have hRate (t : ℝ) (ht : t ∈ Set.Icc (initial : ℝ) (endpoint : ℝ)) :
      rate t = contactMoserRate (γ q.1) (θ (t : ℂ)) ν (F t) (x t) := by
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have he := hqR (clip t)
    have hc : (clip t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht'))
    change rate t = contactMoserRate (γ q.1) (θ ((clip t : ℝ) : ℂ)) ν
      (F (clip t)) (x t) at he
    rwa [hc] at he
  have hExact : m q = contactMoserMultiplier (initial : ℝ)
      (fun t => contactMoserRate (γ q.1) (θ (t : ℂ)) ν (F t) (x t)) (endpoint : ℝ) := by
    rw [hMult]
    unfold contactMoserMultiplier
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact hRate
  refine ⟨hExact, Complex.exp_ne_zero _, ?_⟩
  intro v
  let β := fun (t : ℝ) => generationMoserPathForm (γ q.1) (θ (t : ℂ)) (x t) (J t v)
  have hβ (t : ℝ) (ht : t ∈ Set.Icc (initial : ℝ) (endpoint : ℝ)) :
      HasDerivAt β (rate t * β t) t := by
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have hInside := interior_subset (hp t ht')
    have hG : DifferentiableAt ℂ (γ q.1) (x t) :=
      (hInside.1.comp (f := fun w : P9Pt => (q.1, w)) (x := x t)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hLocal : ∀ᶠ u in 𝓝 (x t), generationMoserPathForm (γ q.1) (θ (t : ℂ)) u (F t u) = 0 := by
      have hc : ContinuousAt (fun w : P9Pt => (q.1, (t : ℂ), w)) (x t) :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      filter_upwards [hc.tendsto (isOpen_interior.mem_nhds (hp t ht'))] with w hw
      exact (interior_subset hw).2.2.2.1
    have h := contactMoserPullback_hasDerivAt (γ q.1) (fun s : ℝ => θ (s : ℂ)) ν F x J t v
      hG (hClock t) (hVar t ht').1 (hDiff t ht') ((hVar t ht').2 v)
      hLocal hInside.2.2.1 hInside.2.2.2.2
    rw [hRate t ht]
    exact h
  have hβ0 : β (initial : ℝ) = k5AlphaCLM q.2 v := by
    have hx : x (initial : ℝ) = q.2 := hStart
    have hJ : J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt := hStartD
    change generationMoserPathForm (γ q.1) (θ ((initial : ℝ) : ℂ)) (x (initial : ℝ)) (J (initial : ℝ) v) = _
    rw [hx, hJ, hθ0]
    simp [generationMoserPathForm]
  have ht : (endpoint : ℝ) ∈ Set.Icc (initial : ℝ) (endpoint : ℝ) := ⟨hab, le_rfl⟩
  have h := (contactMoserMultiplier_from_derivative hab rate β hCont hβ).2 (endpoint : ℝ) ht
  rw [hβ0, ← hMult] at h
  have hClip : clip (endpoint : ℝ) = endpoint := Set.projIcc_of_mem zero_le_one endpoint.2
  simpa only [β, x, J, hClip] using h

set_option maxHeartbeats 1100000 in
private theorem actualMoserContactMultiplier_from_markedMetric
    (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    let initial : Segment := ⟨(1 : ℝ) / 3, by norm_num, by norm_num⟩
    let endpoint : Segment := ⟨(2 : ℝ) / 3, by norm_num, by norm_num⟩
    ∃ (Φ : U × P9Pt → C(Segment, P9Pt)) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q endpoint)
      AnalyticAt ℂ Φ (p, z) ∧ AnalyticAt ℂ M (p, z) ∧ AnalyticAt ℂ m (p, z) ∧
      Φ (p, z) = ContinuousMap.const Segment z ∧
      HasFDerivAt (fun w => Φ (p, w) endpoint) (ContinuousLinearMap.id ℂ P9Pt) z ∧
      M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z ∧
      (∀ᶠ q in 𝓝 (p, z), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          let u := Set.projIcc (0 : ℝ) 1 zero_le_one s
          (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * ((u : ℝ) : ℂ) - 1, Φ q u))) ∧
      ∀ᶠ q in 𝓝 (p, z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (actualHilbertGap P (g q.1) (F q.1) i) (3 * (t : ℂ) - 1) 3
            (fun w => (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * (t : ℂ) - 1, w))
            (Φ q (Set.projIcc 0 1 zero_le_one t))) (endpoint : ℝ) ∧ m q ≠ 0 ∧
        ∀ v : P9Pt, generationHilbertFrameSign i *
          hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)
            (fderiv ℂ (fun w => M (q.1, w)) q.2 v) = m q * k5AlphaCLM q.2 v := by
  dsimp only
  let initial : Segment := ⟨(1 : ℝ) / 3, by norm_num, by norm_num⟩
  let endpoint : Segment := ⟨(2 : ℝ) / 3, by norm_num, by norm_num⟩
  let θ := fun s : ℂ => 3 * s - 1
  let ready := fun q : U × ℂ × P9Pt => (q.1, θ q.2.1, q.2.2)
  let field := actualGenerationMoserField P i g F
  let Y := fun q => (3 : ℂ) • field (ready q)
  let γ := fun u => actualHilbertGap P (g u) (F u) i
  have hPres := hP
  have hSky := hz
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hCharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hSky
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hχ := (hCharts i).1 z hTube
  have hBase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  have hγ : AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p, z) :=
    analyticAt_actualHilbertGap_joint P i g F (p, z) hχ
      (fun a b => by simpa only [hBase] using hG a b)
      (fun a b => by simpa only [hBase] using hF a b)
  have hγ0 : γ p z = 0 := (actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z hz).1
  have hθ (s : ℂ) : AnalyticAt ℂ θ s :=
    (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
  have hθ0 : θ ((initial : ℝ) : ℂ) = 0 := by norm_num [θ, initial]
  have hθ1 : θ ((endpoint : ℝ) : ℂ) = 1 := by norm_num [θ, endpoint]
  have hClock (s : ℝ) : HasDerivAt (fun t : ℝ => θ (t : ℂ)) (3 : ℂ) s := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
      exact Complex.ofRealCLM.hasDerivAt
    simpa only [θ, mul_one] using! (hc.const_mul (3 : ℂ)).sub_const 1
  have hData (t : ℂ) := actualGenerationMoserField_near_compactSky P hP i g F p t z hz
    hNormal hR hRadial hG hF
  have hReady (q : U × ℂ × P9Pt) : AnalyticAt ℂ ready q := by
    have ht : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hs : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.2) q := analyticAt_snd.comp analyticAt_snd
    have hTime : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => θ v.2.1) q :=
      (hθ q.2.1).comp (f := fun v : U × ℂ × P9Pt => v.2.1) (x := q) ht
    exact analyticAt_fst.prod (hTime.prod hs)
  have hY (t : Segment) : AnalyticAt ℂ Y (p, ((t : ℝ) : ℂ), z) :=
    ((hData (θ ((t : ℝ) : ℂ))).1.comp (f := ready) (x := (p, ((t : ℝ) : ℂ), z))
      (hReady (p, ((t : ℝ) : ℂ), z))).fun_const_smul (c := (3 : ℂ))
  have h0 (t : Segment) : Y (p, ((t : ℝ) : ℂ), z) = 0 := by
    change (3 : ℂ) • field (p, θ ((t : ℝ) : ℂ), z) = 0
    have hfield : field (p, θ ((t : ℝ) : ℂ), z) = 0 := (hData (θ ((t : ℝ) : ℂ))).2.2.1
    rw [hfield]
    simp
  have hYd (t : Segment) :
      HasFDerivAt (fun w => Y (p, ((t : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z := by
    have h := ((hData (θ ((t : ℝ) : ℂ))).2.2.2).fun_const_smul (c := (3 : ℂ))
    have he : (3 : ℂ) • (0 : P9Pt →L[ℂ] P9Pt) = 0 := by ext v j; simp
    rwa [he] at h
  have hContact (t : Segment) : ∀ᶠ q in 𝓝 (p, ((t : ℝ) : ℂ), z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧ ∀ w, α q.2.2 w = 0 →
        formDeriv α q.2.2 (Y q) w = -((3 : ℂ) * γ q.1 q.2.2 w) := by
    have hc : ContinuousAt ready (p, ((t : ℝ) : ℂ), z) := (hReady _).continuousAt
    filter_upwards [hc.tendsto.eventually ((hData (θ ((t : ℝ) : ℂ))).2.1)] with q hq
    let α := generationMoserPathForm (γ q.1) (θ q.2.1)
    let u := field (ready q)
    have hh : α q.2.2 u = 0 := hq.1
    refine ⟨?_, ?_⟩
    · change α q.2.2 ((3 : ℂ) • u) = 0
      simp [map_smul, hh]
    · intro w hw
      have ho : formDeriv α q.2.2 u w = -γ q.1 q.2.2 w := hq.2 w hw
      change formDeriv α q.2.2 ((3 : ℂ) • u) w = -((3 : ℂ) * γ q.1 q.2.2 w)
      simp only [formDeriv, map_smul, _root_.smul_apply, smul_eq_mul] at ho ⊢
      rw [← mul_sub, ho]
      ring
  obtain ⟨Φ, m, hΦ, hΦ0, hJet, hI, hm, hPull⟩ := analyticMoserTrajectory_contactMultiplier lift γ θ
    (3 : ℂ) Y p z initial endpoint (by norm_num [initial]) (by norm_num [endpoint])
    (by norm_num [initial, endpoint]) hθ0 hθ hClock hγ hγ0 hY h0 hYd hContact
  let read := fun q => Φ q endpoint
  let M := fun q => P.toPhysical i (read q)
  have hRead0 : read (p, z) = z :=
    congrArg (fun f : C(Segment, P9Pt) => f endpoint) hΦ0
  have hReadAnalytic : AnalyticAt ℂ read (p, z) := by
    have hEval : AnalyticAt ℂ (fun f : C(Segment, P9Pt) => f endpoint) (Φ (p, z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, P9Pt)) (F := P9Pt)
        (ContinuousMap.evalCLM ℂ endpoint) _
    exact hEval.comp (f := Φ) (x := (p, z)) hΦ
  have hMAnalytic : AnalyticAt ℂ M (p, z) := by
    have hA : AnalyticAt ℂ (P.toPhysical i) (read (p, z)) := hRead0.symm ▸ hχ
    exact hA.comp (f := read) (x := (p, z)) hReadAnalytic
  obtain ⟨hValue, hDeriv⟩ := physicalMoserEndpoint_firstJet hP i z hz
    (fun w => read (p, w)) hRead0 (hJet endpoint)
  refine ⟨Φ, m, hΦ, hMAnalytic, hm, hΦ0, hJet endpoint, hValue, hDeriv, hI, ?_⟩
  have hChartNear : ∀ᶠ q in 𝓝 (p, z), AnalyticAt ℂ (P.toPhysical i) (read q) := by
    have h := hReadAnalytic.continuousAt.tendsto
    rw [hRead0] at h
    exact h.eventually hχ.eventually_analyticAt
  filter_upwards [hPull, hChartNear, hReadAnalytic.eventually_analyticAt] with q hq hqχ hqA
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro v
  have hSlice : AnalyticAt ℂ (fun w => read (q.1, w)) q.2 :=
    hqA.comp (f := fun w : P9Pt => (q.1, w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hd := (hqχ.differentiableAt.hasFDerivAt.comp q.2 hSlice.differentiableAt.hasFDerivAt).fderiv
  have hdM : fderiv ℂ (fun w => M (q.1, w)) q.2 =
       (fderiv ℂ (P.toPhysical i) (read q)).comp
         (fderiv ℂ (fun w => read (q.1, w)) q.2) := hd
  have hSign : generationMoserPathForm (γ q.1) 1 (read q) =
      (generationHilbertFrameSign i • hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)).comp
        (fderiv ℂ (P.toPhysical i) (read q)) := by
    unfold generationMoserPathForm γ actualHilbertGap
    rw [one_smul]
    abel
  have hEq := hq.2.2 v
  change generationMoserPathForm (γ q.1) (θ ((endpoint : ℝ) : ℂ))
    (read q) (fderiv ℂ (fun w => read (q.1, w)) q.2 v) = _ at hEq
  rw [hθ1, hSign] at hEq
  rw [hdM]
  simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] using hEq

/-! ### Part 8: Trajectory uniqueness and path data (`MoserTrajectoryUniqueness`, `ActualMoserPathData`) -/

private def moserInitialTime : Segment := ⟨1 / 3, by norm_num, by norm_num⟩

private def moserFinalTime : Segment := ⟨2 / 3, by norm_num, by norm_num⟩

private def moserPathAt (f : MoserPath) (t : ℝ) : P9Pt :=
  f (Set.projIcc 0 1 zero_le_one t)

private theorem continuous_moserPathAt (f : MoserPath) : Continuous (moserPathAt f) :=
  f.continuous.comp continuous_projIcc

private def MoserPathSolves {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f : MoserPath) : Prop :=
  f moserInitialTime = q.2 ∧
    (∀ s : Segment, AnalyticAt ℂ Y (q.1, ((s : ℝ) : ℂ), f s)) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (moserPathAt f) (Y (q.1, (t : ℂ), moserPathAt f t)) t

private theorem moserPathSolves_of_integral
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f : MoserPath)
    (hA : ∀ s : Segment, AnalyticAt ℂ Y (q.1, ((s : ℝ) : ℂ), f s))
    (hI : ∀ s : Segment, f s = q.2 + (∫ t in (moserInitialTime : ℝ)..(s : ℝ),
      Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ), moserPathAt f t))) :
    MoserPathSolves Y q f := by
  refine ⟨by simpa only [intervalIntegral.integral_same, add_zero] using hI moserInitialTime,
    hA, ?_⟩
  let V := fun s : Segment => Y (q.1, ((s : ℝ) : ℂ), f s)
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun s =>
    (hA s).continuousAt.comp (f := fun u : Segment => (q.1, ((u : ℝ) : ℂ), f u))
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
  have he : v t = Y (q.1, (t : ℂ), moserPathAt f t) := by
    change Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ), moserPathAt f t) = _
    rw [hcl t ht]
  rw [← he]
  exact hd.congr_of_eventuallyEq heq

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
    (δ := 0) (by simp only [he, dist_self, le_refl])
  apply dist_le_zero.mp
  simpa only [zero_mul] using hd b ⟨hab, le_rfl⟩

private theorem moserTrajectories_eq_locallyOn
    (V : ℝ → P9Pt → P9Pt) (f g : ℝ → P9Pt) (B : Set P9Pt) (L : NNReal) (a : ℝ)
    (I : Set ℝ) (hI : OrdConnected I) (ha : a ∈ I)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hL : ∀ᶠ t in 𝓝 a, LipschitzOnWith L (V t) B)
    (hfD : ∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt f (V t (f t)) t ∧ f t ∈ B)
    (hgD : ∀ᶠ t in 𝓝 a, t ∈ I → HasDerivAt g (V t (g t)) t ∧ g t ∈ B)
    (he : f a = g a) : ∀ᶠ b in 𝓝 a, b ∈ I → f b = g b := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hL.and (hfD.and hgD))
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb
  intro hbI
  rw [Real.ball_eq_Ioo] at hb
  rcases le_total a b with hab | hba
  · have hh (t : ℝ) (ht : t ∈ Icc a b) := h (y := t) (by
      change t ∈ Metric.ball a r
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], ht.2.trans_lt hb.2⟩)
    have hsub : Icc a b ⊆ I := hI.out ha hbI
    exact trajectory_eq_forward V f g B L a b hab (hf.mono hsub) (hg.mono hsub)
      (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2.1 (hsub ht))
      (fun t ht => (hh t ht).2.2 (hsub ht)) he
  · have hh (t : ℝ) (ht : t ∈ Icc (-a) (-b)) := h (y := -t) (by
      change -t ∈ Metric.ball a r
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hb.1, ht.2], by linarith [ht.1]⟩)
    have hsub : MapsTo (fun t : ℝ => -t) (Icc (-a) (-b)) I := by
      intro t ht
      exact hI.out hbI ha ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hRevL (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        LipschitzOnWith L (fun x => -V (-t) x) B := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_neg_neg] using (hh t ht).1.dist_le_mul x hx y hy
    have hRevF (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        HasDerivAt (fun s => f (-s)) (-V (-t) (f (-t))) t ∧ f (-t) ∈ B := by
      have hfAt := (hh t ht).2.1 (hsub ht)
      refine ⟨?_, hfAt.2⟩
      simpa only [Function.comp_def, neg_one_smul] using
        (hfAt.1.scomp t (hasDerivAt_neg t))
    have hRevG (t : ℝ) (ht : t ∈ Icc (-a) (-b)) :
        HasDerivAt (fun s => g (-s)) (-V (-t) (g (-t))) t ∧ g (-t) ∈ B := by
      have hgAt := (hh t ht).2.2 (hsub ht)
      refine ⟨?_, hgAt.2⟩
      simpa only [Function.comp_def, neg_one_smul] using
        (hgAt.1.scomp t (hasDerivAt_neg t))
    have hh' := trajectory_eq_forward (fun t x => -V (-t) x) (fun t => f (-t))
      (fun t => g (-t)) B L (-a) (-b) (neg_le_neg hba)
      (hf.comp continuous_neg.continuousOn hsub) (hg.comp continuous_neg.continuousOn hsub)
      hRevL hRevF hRevG (by simpa only [neg_neg] using he)
    simpa only [neg_neg] using hh'

private theorem analyticMoserField_lipschitzNear
    (V : ℂ × P9Pt → P9Pt) (a : ℝ) (z : P9Pt) (hV : AnalyticAt ℂ V ((a : ℂ), z)) :
    ∃ (r : ℝ) (L : NNReal), 0 < r ∧
      ∀ᶠ t : ℝ in 𝓝 a, LipschitzOnWith L (fun x => V ((t : ℂ), x)) (Metric.ball z r) := by
  obtain ⟨L, N, hN, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨r, L, hr, ?_⟩
  have hNear : ∀ᶠ t : ℝ in 𝓝 a, (t : ℂ) ∈ Metric.ball (a : ℂ) r :=
    Complex.continuous_ofReal.continuousAt (Metric.ball_mem_nhds _ hr)
  filter_upwards [hNear] with t ht
  have hPair (x : P9Pt) (hx : x ∈ Metric.ball z r) : ((t : ℂ), x) ∈ N := by
    apply hball
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at ht hx ⊢
    exact ⟨ht, hx⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := hLip.dist_le_mul ((t : ℂ), x) (hPair x hx) ((t : ℂ), y) (hPair y hy)
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hd

set_option maxHeartbeats 650000 in
private theorem moserPathSolves_unique
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f g : MoserPath)
    (hf : MoserPathSolves Y q f) (hg : MoserPathSolves Y q g) : f = g := by
  let fR := moserPathAt f
  let gR := moserPathAt g
  let field := fun (t : ℝ) (x : P9Pt) => Y (q.1, (t : ℂ), x)
  let eqs := {t : ℝ | fR t = gR t}
  have hfc : Continuous fR := continuous_moserPathAt f
  have hgc : Continuous gR := continuous_moserPathAt g
  have hClosed : IsClosed eqs := isClosed_eq hfc hgc
  have hLocal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (he : t ∈ eqs) : t ∈ interior eqs := by
    let v := fun w : ℂ × P9Pt => Y (q.1, w)
    have he' : fR t = gR t := he
    have hx : (Set.projIcc 0 1 zero_le_one t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
    have hY := hf.2.1 (Set.projIcc 0 1 zero_le_one t)
    change AnalyticAt ℂ Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ), fR t) at hY
    rw [hx] at hY
    have hAn : AnalyticAt ℂ v ((t : ℂ), fR t) :=
      hY.comp (f := fun u : ℂ × P9Pt => (q.1, u)) (x := ((t : ℂ), fR t))
        (analyticAt_const.prod analyticAt_id)
    obtain ⟨r, L, hr, hL⟩ := analyticMoserField_lipschitzNear v t (fR t) hAn
    let B := Metric.ball (fR t) r
    have hB : B ∈ 𝓝 (fR t) := Metric.ball_mem_nhds _ hr
    have hB' : B ∈ 𝓝 (gR t) := he' ▸ hB
    have hF : ∀ᶠ u in 𝓝 t, HasDerivAt fR (field u (fR u)) u ∧ fR u ∈ B := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hfc.continuousAt hB] with u hu hfu
      exact ⟨hf.2.2 u hu, hfu⟩
    have hG : ∀ᶠ u in 𝓝 t, HasDerivAt gR (field u (gR u)) u ∧ gR u ∈ B := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hgc.continuousAt hB'] with u hu hgu
      exact ⟨hg.2.2 u hu, hgu⟩
    have hEq := moserTrajectories_eq_locallyOn field fR gR B L t Set.univ
      ordConnected_univ (Set.mem_univ t) hfc.continuousOn hgc.continuousOn hL
      (hF.mono fun _ h _ => h) (hG.mono fun _ h _ => h) he'
    exact mem_interior_iff_mem_nhds.mpr (hEq.mono fun u h => h (Set.mem_univ u))
  have hstart : (moserInitialTime : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [moserInitialTime]
  have hInit : (moserInitialTime : ℝ) ∈ eqs := by
    change f (Set.projIcc 0 1 zero_le_one (moserInitialTime : ℝ)) =
      g (Set.projIcc 0 1 zero_le_one (moserInitialTime : ℝ))
    rw [Set.projIcc_of_mem zero_le_one moserInitialTime.2, hf.1, hg.1]
  have hEqIoo : Ioo (0 : ℝ) 1 ⊆ interior eqs :=
    isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨(moserInitialTime : ℝ), hstart, hLocal _ hstart hInit⟩
      (fun t ht => hLocal t ht.2 (closure_minimal interior_subset hClosed ht.1))
  have hEqIcc : Icc (0 : ℝ) 1 ⊆ eqs := by
    have h := closure_minimal (hEqIoo.trans interior_subset) hClosed
    rwa [closure_Ioo zero_ne_one] at h
  apply ContinuousMap.ext
  intro s
  have hs : fR s = gR s := hEqIcc s.2
  change f (Set.projIcc 0 1 zero_le_one (s : ℝ)) =
    g (Set.projIcc 0 1 zero_le_one (s : ℝ)) at hs
  simpa only [Set.projIcc_of_mem zero_le_one s.2] using hs

private def actualMoserRescaledField {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (q : U × ℂ × P9Pt) : P9Pt :=
  (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * q.2.1 - 1, q.2.2)

private def actualMoserRealFlow (f : MoserPath) (t : ℝ) : P9Pt :=
  moserPathAt f ((t + 1) / 3)

private theorem actualMoserRealFlow_zero (f : MoserPath) :
    actualMoserRealFlow f 0 = f moserInitialTime := by
  have h : ((0 : ℝ) + 1) / 3 = (moserInitialTime : ℝ) := by norm_num [moserInitialTime]
  simp only [actualMoserRealFlow, h, moserPathAt, Set.projIcc_of_mem zero_le_one moserInitialTime.2]

private theorem actualMoserRealFlow_one (f : MoserPath) :
    actualMoserRealFlow f 1 = f moserFinalTime := by
  have h : ((1 : ℝ) + 1) / 3 = (moserFinalTime : ℝ) := by norm_num [moserFinalTime]
  simp only [actualMoserRealFlow, h, moserPathAt, Set.projIcc_of_mem zero_le_one moserFinalTime.2]

private theorem actualMoserRealFlow_hasDerivAt {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt) (f : MoserPath)
    (hf : MoserPathSolves (actualMoserRescaledField P i g F) q f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (actualMoserRealFlow f)
      (actualGenerationMoserField P i g F (q.1, (t : ℂ), actualMoserRealFlow f t)) t := by
  let clock := fun u : ℝ => (u + 1) / 3
  have hclock : HasDerivAt clock (1 / 3 : ℝ) t :=
    ((hasDerivAt_id t).add_const 1).div_const 3
  have hx : clock t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < (t + 1) / 3 ∧ (t + 1) / 3 < 1
    constructor <;> linarith [ht.1, ht.2]
  have h := (hf.2.2 _ hx).scomp t hclock
  have hθ : 3 * (clock t : ℂ) - 1 = (t : ℂ) := by
    push_cast [clock]
    ring
  let x := actualMoserRealFlow f t
  have he : (1 / 3 : ℝ) • ((3 : ℂ) • actualGenerationMoserField P i g F (q.1, (t : ℂ), x)) =
      actualGenerationMoserField P i g F (q.1, (t : ℂ), x) := by
    ext j
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    norm_num [← mul_assoc]
  change HasDerivAt (actualMoserRealFlow f)
    ((1 / 3 : ℝ) • ((3 : ℂ) • actualGenerationMoserField P i g F
      (q.1, 3 * (clock t : ℂ) - 1, x))) t at h
  rwa [hθ, he] at h

private def actualMoserPathMultiplier {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt)
    (f : MoserPath) : ℂ :=
  contactMoserMultiplier (moserInitialTime : ℝ)
    (fun t => contactMoserRate (actualHilbertGap P (g q.1) (F q.1) i) (3 * (t : ℂ) - 1) 3
      (fun w => actualMoserRescaledField P i g F (q.1, (t : ℂ), w)) (moserPathAt f t))
    (moserFinalTime : ℝ)

private def actualMoserFieldEquations {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (q : U × ℂ × P9Pt) : Prop :=
  actualMoserHorizontal P i g F q (actualGenerationMoserField P i g F q)

private def ActualMoserRegularAt {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × ℂ × P9Pt) : Prop :=
  AnalyticAt ℂ (actualGenerationMoserField P i g F) q ∧
    ∀ᶠ w in 𝓝 q, ∀ y, y = actualGenerationMoserField P i g F w ↔
      actualMoserHorizontal P i g F w y

private structure ActualMoserPathData {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt) (f : MoserPath) (m : ℂ) : Prop where
  solves : MoserPathSolves (actualMoserRescaledField P i g F) q f
  multiplier : m = actualMoserPathMultiplier P i g F q f
  unit : m ≠ 0
  equations : ∀ t ∈ Icc (0 : ℝ) 1,
    let u := actualMoserRealFlow f t
    P.fromPhysical i (P.toPhysical i u) = u ∧
      actualMoserFieldEquations P i g F (q.1, (t : ℂ), u)
  regular : ∀ t ∈ Icc (0 : ℝ) 1,
    ActualMoserRegularAt P i g F (q.1, (t : ℂ), actualMoserRealFlow f t)

private theorem ActualMoserPathData.eq {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {P : GenerationPresentation} {i : K5Chart} {g : U → MetricField}
    {F : U → Point → Matrix Index Index ℂ} {q : U × P9Pt} {f f' : MoserPath} {m m' : ℂ}
    (h : ActualMoserPathData P i g F q f m) (h' : ActualMoserPathData P i g F q f' m') :
    (f, m) = (f', m') := by
  have he := moserPathSolves_unique _ _ _ _ h.solves h'.solves
  subst f'
  exact Prod.ext rfl (h.multiplier.trans h'.multiplier.symm)

private def actualMoserPullback {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (M : U × P9Pt → P9Pt) (m : U × P9Pt → ℂ) (q : U × P9Pt) : Prop :=
  ∀ v : P9Pt, generationHilbertFrameSign i *
    hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)
      (fderiv ℂ (fun w => M (q.1, w)) q.2 v) = m q * k5AlphaCLM q.2 v

set_option maxHeartbeats 1100000 in
private theorem actualMoserPatch_from_markedMetric (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z) {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q moserFinalTime)
      AnalyticAt ℂ Φ (p, z) ∧ AnalyticAt ℂ M (p, z) ∧ AnalyticAt ℂ m (p, z) ∧
      Φ (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z ∧
      ∀ᶠ q in 𝓝 (p, z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        actualMoserPullback P i g F M m q := by
  obtain ⟨Φ, m, hΦ, hM, hm, hΦ0, _, hM0, hMd, hIntegral, hPull⟩ :=
    actualMoserContactMultiplier_from_markedMetric lift P hP i g F p z hz
      hNormal hR hRadial hG hF
  have hPres := hP
  obtain ⟨_, _, _, _, _, _, δ, D, hδ, hD, hCharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  let clock := fun s : ℂ => 3 * s - 1
  let source := fun v : U × ℂ × P9Pt => (v.1, clock v.2.1, v.2.2)
  let Y := actualMoserRescaledField P i g F
  let O := {v : U × ℂ × P9Pt | AnalyticAt ℂ Y v ∧ v.2.2 ∈ k5Tube δ D ∧
    ActualMoserRegularAt P i g F (source v)}
  have hSource (v : U × ℂ × P9Pt) : AnalyticAt ℂ source v := by
    have ht : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.1) v :=
      analyticAt_fst.comp analyticAt_snd
    have hx : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.2) v :=
      analyticAt_snd.comp analyticAt_snd
    exact analyticAt_fst.prod (((analyticAt_const.fun_mul ht).fun_sub analyticAt_const).prod hx)
  have hO (s : Segment) : (p, ((s : ℝ) : ℂ), z) ∈ interior O := by
    let v : U × ℂ × P9Pt := (p, ((s : ℝ) : ℂ), z)
    have h := actualGenerationMoserField_near_compactSky_with_uniqueness P hP i g F p
      (clock ((s : ℝ) : ℂ)) z ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ hNormal hR hRadial hG hF
    have hA : AnalyticAt ℂ Y v :=
      (h.1.1.comp (f := source) (x := v) (hSource v)).fun_const_smul (c := (3 : ℂ))
    have hTubeN : ∀ᶠ w : U × ℂ × P9Pt in 𝓝 v, w.2.2 ∈ k5Tube δ D :=
      (continuous_snd.comp continuous_snd).continuousAt ((isOpen_modelTube δ D).mem_nhds hTube)
    have hReg : ∀ᶠ w in 𝓝 (source v), ActualMoserRegularAt P i g F w :=
      h.1.1.eventually_analyticAt.and h.2.eventually_nhds
    exact mem_interior_iff_mem_nhds.mpr
      (hA.eventually_analyticAt.and
        (hTubeN.and ((hSource v).continuousAt.tendsto.eventually hReg)))
  have hTrack := eventually_actualMoser_path_in_open p z Φ hΦ.continuousAt hΦ0
    (interior O) isOpen_interior hO
  refine ⟨Φ, m, hΦ, hM, hm, hΦ0, hM0, hMd, ?_⟩
  filter_upwards [hIntegral, hPull, hTrack] with q hqI hqPull hqTrack
  have hAll (s : Segment) : (q.1, ((s : ℝ) : ℂ), Φ q s) ∈ O :=
    interior_subset (hqTrack s)
  have hAlong (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      let u := actualMoserRealFlow (Φ q) t
      P.fromPhysical i (P.toPhysical i u) = u ∧ ActualMoserRegularAt P i g F (q.1, (t : ℂ), u) := by
    let s := Set.projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 3)
    have htime : (s : ℝ) = (t + 1) / 3 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [ht.1, ht.2]))
    have hClock : clock ((s : ℝ) : ℂ) = (t : ℂ) := by
      rw [htime]
      push_cast [clock]
      ring
    have ha := (hAll s).2
    have he : P.fromPhysical i (P.toPhysical i (Φ q s)) = Φ q s :=
      ((hCharts i).2 _ ha.1).2.1
    refine ⟨he, ?_⟩
    have h := ha.2
    change ActualMoserRegularAt P i g F (q.1, clock ((s : ℝ) : ℂ), Φ q s) at h
    rwa [hClock] at h
  refine ⟨⟨moserPathSolves_of_integral Y q (Φ q) (fun s => (hAll s).1) hqI,
    hqPull.1, hqPull.2.1, ?_, fun t ht => (hAlong t ht).2⟩, hqPull.2.2⟩
  intro t ht
  have h := hAlong t ht
  exact ⟨h.1, (h.2.2.self_of_nhds _).mp rfl⟩

/-! ### Part 9: Gluing on compact families and continuation (`CompactMoserForward`, `MoserCenterContinuation`) -/

private def actualMoserForwardMap {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (Φ : U × P9Pt → MoserPath) (q : U × P9Pt) : P9Pt :=
  P.toPhysical i (Φ q moserFinalTime)

private structure ActualMoserForwardOn {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (O : Set (U × P9Pt))
    (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ) : Prop where
  path_analytic : AnalyticOnNhd ℂ Φ O
  forward_analytic : AnalyticOnNhd ℂ (actualMoserForwardMap P i Φ) O
  multiplier_analytic : AnalyticOnNhd ℂ m O
  data : ∀ q ∈ O, ActualMoserPathData P i g F q (Φ q) (m q)
  pullback : ∀ q ∈ O, actualMoserPullback P i g F (actualMoserForwardMap P i Φ) m q

private theorem ActualMoserForwardOn.mono {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {P : GenerationPresentation} {i : K5Chart} {g : U → MetricField}
    {F : U → Point → Matrix Index Index ℂ} {O V : Set (U × P9Pt)}
    {Φ : U × P9Pt → MoserPath} {m : U × P9Pt → ℂ}
    (h : ActualMoserForwardOn P i g F O Φ m) (hV : V ⊆ O) :
    ActualMoserForwardOn P i g F V Φ m :=
  ⟨h.path_analytic.mono hV, h.forward_analytic.mono hV, h.multiplier_analytic.mono hV,
    fun q hq => h.data q (hV hq), fun q hq => h.pullback q (hV hq)⟩

set_option maxHeartbeats 1400000 in
private theorem glue_actualMoser_chart (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (K : Set U) (Λ : U → ℂ) {ρ R : ℝ} (hR : 0 < R)
    (normal : ∀ p ∈ K, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) R (F p))
    (ag : ∀ p ∈ K, ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (aF : ∀ p ∈ K, ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (O : Set (U × P9Pt)) (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      IsOpen O ∧ K ×ˢ {z | CompactModelSky z} ⊆ O ∧ ActualMoserForwardOn P i g F O Φ m ∧
      ∀ p ∈ K, ∀ z, CompactModelSky z →
        let M := actualMoserForwardMap P i Φ
        Φ (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
        fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z := by
  classical
  let admissible := fun q (a : MoserPath × ℂ) => ActualMoserPathData P i g F q a.1 a.2
  let chooseData := fun q => if h : ∃ a, admissible q a then Classical.choose h else (0, 0)
  let Φ := fun q => (chooseData q).1
  let m := fun q => (chooseData q).2
  let M := actualMoserForwardMap P i Φ
  let laws := fun (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ) q =>
    ActualMoserPathData P i g F q (f q) (b q) ∧
      actualMoserPullback P i g F (actualMoserForwardMap P i f) b q
  let O := {q : U × P9Pt | ∃ (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ),
    AnalyticAt ℂ f q ∧ AnalyticAt ℂ (actualMoserForwardMap P i f) q ∧ AnalyticAt ℂ b q ∧
      ∀ᶠ w in 𝓝 q, laws f b w}
  have hChoose (q : U × P9Pt) (h : ∃ a, admissible q a) : admissible q (chooseData q) := by
    have he : chooseData q = Classical.choose h := dite_eq_left h
    rw [he]
    exact Classical.choose_spec h
  have hGlue (q : U × P9Pt) (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ)
      (h : ∀ᶠ w in 𝓝 q, laws f b w) :
      (fun w => (f w, b w)) =ᶠ[𝓝 q] chooseData := by
    filter_upwards [h] with w hw
    have he : ∃ a, admissible w a := ⟨(f w, b w), hw.1⟩
    exact hw.1.eq (hChoose w he)
  have hOpen : IsOpen O := isOpen_iff_mem_nhds.mpr fun q hq => by
    obtain ⟨f, b, hf, hMf, hb, hl⟩ := hq
    filter_upwards [hf.eventually_analyticAt, hMf.eventually_analyticAt,
      hb.eventually_analyticAt, hl.eventually_nhds] with w hwf hwM hwb hwl
    exact ⟨f, b, hwf, hwM, hwb, hwl⟩
  have hOdata (q : U × P9Pt) (hq : q ∈ O) :
      AnalyticAt ℂ Φ q ∧ AnalyticAt ℂ M q ∧ AnalyticAt ℂ m q ∧
        ActualMoserPathData P i g F q (Φ q) (m q) ∧ actualMoserPullback P i g F M m q := by
    obtain ⟨f, b, hf, hMf, hb, hl⟩ := hq
    let Mf := actualMoserForwardMap P i f
    have hPair := hGlue q f b hl
    have hΦ : f =ᶠ[𝓝 q] Φ := hPair.mono fun _ h => congrArg Prod.fst h
    have hm : b =ᶠ[𝓝 q] m := hPair.mono fun _ h => congrArg Prod.snd h
    have hM : Mf =ᶠ[𝓝 q] M :=
      hΦ.mono fun _ h => congrArg (fun c : MoserPath => P.toPhysical i (c moserFinalTime)) h
    have hsp : (fun w => Mf (q.1, w)) =ᶠ[𝓝 q.2] fun w => M (q.1, w) :=
      continuousAt_const.prodMk continuousAt_id |>.tendsto.eventually hM
    have hlq := hl.self_of_nhds
    refine ⟨hf.congr hΦ, hMf.congr hM, hb.congr hm, ?_, ?_⟩
    · exact hChoose q ⟨(f q, b q), hlq.1⟩
    · intro v
      rw [← hM.self_of_nhds, ← hsp.fderiv_eq, ← hm.self_of_nhds]
      exact hlq.2 v
  have hCore (q : U × P9Pt) (hq : q ∈ K ×ˢ {z | CompactModelSky z}) :
      q ∈ O ∧ Φ q = ContinuousMap.const Segment q.2 ∧ M q = generationFlatToPhysical q.2 ∧
        fderiv ℂ (fun w => M (q.1, w)) q.2 = fderiv ℂ generationFlatToPhysical q.2 := by
    obtain ⟨f, b, hf, hMf, hb, h0, hM0, hD, hl⟩ :=
      actualMoserPatch_from_markedMetric lift P hP i g F q.1 q.2 hq.2
        (normal q.1 hq.1).1 hR (normal q.1 hq.1).2 (ag q.1 hq.1) (aF q.1 hq.1)
    let Mf := actualMoserForwardMap P i f
    have hΦ : f =ᶠ[𝓝 q] Φ := (hGlue q f b hl).mono fun _ h => congrArg Prod.fst h
    have hM : Mf =ᶠ[𝓝 q] M :=
      hΦ.mono fun _ h => congrArg (fun c : MoserPath => P.toPhysical i (c moserFinalTime)) h
    have hsp : (fun w => Mf (q.1, w)) =ᶠ[𝓝 q.2] fun w => M (q.1, w) :=
      continuousAt_const.prodMk continuousAt_id |>.tendsto.eventually hM
    exact ⟨⟨f, b, hf, hMf, hb, hl⟩, hΦ.self_of_nhds.symm.trans h0,
      hM.self_of_nhds.symm.trans hM0, hsp.fderiv_eq.symm.trans hD⟩
  refine ⟨O, Φ, m, hOpen, fun q hq => (hCore q hq).1, ?_, ?_⟩
  · exact ⟨fun q hq => (hOdata q hq).1, fun q hq => (hOdata q hq).2.1,
      fun q hq => (hOdata q hq).2.2.1, fun q hq => (hOdata q hq).2.2.2.1,
      fun q hq => (hOdata q hq).2.2.2.2⟩
  · intro p hp z hz
    exact (hCore (p, z) ⟨hp, hz⟩).2

private theorem compactModelSky_buffer {V : Set P9Pt} (hV : IsOpen V)
    (hKV : {z | CompactModelSky z} ⊆ V) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 < D ∧ k5Tube δ D ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := compactModelSky_isCompact_local.exists_cthickening_subset_open hV hKV
  refine ⟨δ, 1 + δ, hδ, by linarith, ?_⟩
  intro z hz
  let c := (1 + δ)⁻¹
  have hd : 0 < 1 + δ := by linarith
  have hc : 0 < c := inv_pos.mpr hd
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hone : c * (1 + δ) = 1 := inv_mul_cancel₀ hd.ne'
  have hab (a : ℂ) (ha : ‖a‖ < 1 + δ) : ‖(c : ℂ) * a‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left ha.le hc.le).trans_eq hone
  have hab' (a : ℂ) (ha : ‖a‖ < 1 + δ) : ‖a - (c : ℂ) * a‖ ≤ δ := by
    rw [show a - (c : ℂ) * a = ((1 - c : ℝ) : ℂ) * a by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc1)]
    calc
      (1 - c) * ‖a‖ ≤ (1 - c) * (1 + δ) := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hc1)
      _ = δ := by rw [sub_mul, one_mul, hone]; ring
  obtain ⟨hz0, hz1, hz3, hz2, hz4⟩ := hz
  let w : P9Pt := ![0, 0, (c : ℂ) * z 2, 0, (c : ℂ) * z 4]
  have hw : CompactModelSky w := ⟨⟨rfl, rfl, rfl⟩, hab _ hz2, hab _ hz4⟩
  have hdist : dist z w ≤ δ := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro j
    fin_cases j
    · simpa [w] using hz0.le
    · simpa [w] using hz1.le
    · exact hab' _ hz2
    · simpa [w] using hz3.le
    · exact hab' _ hz4
  exact hsub (Metric.mem_cthickening_of_dist_le z w δ _ hw hdist)

set_option maxHeartbeats 900000 in
private theorem actualMoserForward_on_compact_family (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (K : Set U) (hK : IsCompact K) (A : Set U) (hA : IsOpen A) (hKA : K ⊆ A)
    (C : K5Chart → Set P9Pt) (hC : ∀ i, IsOpen (C i))
    (hKC : ∀ i, {z | CompactModelSky z} ⊆ C i)
    (Λ : U → ℂ) {ρ R : ℝ} (hR : 0 < R)
    (normal : ∀ p ∈ A, IsMarkedNormalEinsteinOn (Λ p) (g p) ρ ∧ IsRadialFrameOn (g p) R (F p))
    (ag : ∀ p ∈ A, ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (aF : ∀ p ∈ A, ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (Ω : Set U) (δ D : ℝ) (Φ : K5Chart → U × P9Pt → MoserPath)
      (m : K5Chart → U × P9Pt → ℂ),
      IsOpen Ω ∧ K ⊆ Ω ∧ Ω ⊆ A ∧ 0 < δ ∧ 1 < D ∧
      ∀ i,
        ActualMoserForwardOn P i g F (Ω ×ˢ k5Tube δ D) (Φ i) (m i) ∧
        (∀ q ∈ Ω ×ˢ k5Tube δ D, ∀ t : Segment, Φ i q t ∈ C i) ∧
        ∀ p ∈ Ω, ∀ z, CompactModelSky z →
          let M := actualMoserForwardMap P i (Φ i)
          Φ i (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z := by
  classical
  choose O Φ m hO hCore hFwd hMark using
    fun i => glue_actualMoser_chart lift P hP i g F A Λ hR normal ag aF
  let valid i := {q : U × P9Pt | q ∈ O i ∧ ∀ t : Segment, Φ i q t ∈ C i}
  have hOpen : IsOpen (⋂ i, interior (valid i)) := isOpen_iInter_of_finite fun _ => isOpen_interior
  have hAll : K ×ˢ {z | CompactModelSky z} ⊆ ⋂ i, interior (valid i) := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    apply mem_iInter.mpr
    intro i
    let T := {v : U × ℂ × P9Pt | v.2.2 ∈ C i}
    have hT : IsOpen T := (hC i).preimage (continuous_snd.comp continuous_snd)
    have hAt : (p, z) ∈ O i := hCore i ⟨hKA hp, hz⟩
    have hP0 : Φ i (p, z) = ContinuousMap.const Segment z := (hMark i p (hKA hp) z hz).1
    have hAlong := eventually_actualMoser_path_in_open p z (Φ i)
      ((hFwd i).path_analytic _ hAt).continuousAt hP0 T hT (fun _ => hKC i hz)
    have hNear : ∀ᶠ w in 𝓝 (p, z), w ∈ O i := (hO i).mem_nhds hAt
    exact mem_interior_iff_mem_nhds.mpr (hNear.and hAlong)
  obtain ⟨W, V, hW, hV, hKW, hKV, hprod⟩ :=
    generalized_tube_lemma hK compactModelSky_isCompact_local hOpen hAll
  obtain ⟨δ, D, hδ, hD, hbox⟩ := compactModelSky_buffer hV hKV
  refine ⟨W ∩ A, δ, D, Φ, m, hW.inter hA, subset_inter hKW hKA, inter_subset_right, hδ, hD, ?_⟩
  intro i
  have hv (q : U × P9Pt) (hq : q ∈ (W ∩ A) ×ˢ k5Tube δ D) : q ∈ valid i :=
    interior_subset (mem_iInter.mp (hprod ⟨hq.1.1, hbox hq.2⟩) i)
  exact ⟨(hFwd i).mono (fun q hq => (hv q hq).1), fun q hq => (hv q hq).2,
    fun p hp => hMark i p hp.2⟩

private theorem eqOn_modelSkyTube_of_compactSky
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {δ D : ℝ} (hδ : 0 < δ) (hD : 1 < D)
    {f g : P9Pt → V} (hf : AnalyticOnNhd ℂ f (k5Tube δ D))
    (hg : AnalyticOnNhd ℂ g (k5Tube δ D))
    (he : EqOn f g {z | CompactModelSky z}) :
    EqOn f g (k5Tube δ D ∩ k5Sky) := by
  let j := fun u : ℂ × ℂ => (![0, 0, u.1, 0, u.2] : P9Pt)
  have hj (u : ℂ × ℂ) : AnalyticAt ℂ j u := by
    apply AnalyticAt.pi
    intro l
    fin_cases l
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_fst
    · exact analyticAt_const
    · exact analyticAt_snd
  have bounds (u : ℂ × ℂ) {r : ℝ} (hu : u ∈ Metric.ball (0 : ℂ × ℂ) r) :
      ‖u.1‖ < r ∧ ‖u.2‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using hu
  have hjTube (u : ℂ × ℂ) (hu : u ∈ Metric.ball (0 : ℂ × ℂ) D) : j u ∈ k5Tube δ D := by
    obtain ⟨hu₁, hu₂⟩ := bounds u hu
    exact ⟨by simpa [j] using hδ, by simpa [j] using hδ, by simpa [j] using hδ, hu₁, hu₂⟩
  have hFa : AnalyticOnNhd ℂ (f ∘ j) (Metric.ball (0 : ℂ × ℂ) D) :=
    fun u hu => (hf (j u) (hjTube u hu)).comp (f := j) (x := u) (hj u)
  have hGa : AnalyticOnNhd ℂ (g ∘ j) (Metric.ball (0 : ℂ × ℂ) D) :=
    fun u hu => (hg (j u) (hjTube u hu)).comp (f := j) (x := u) (hj u)
  have hsame : f ∘ j =ᶠ[𝓝 (0 : ℂ × ℂ)] g ∘ j := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) zero_lt_one] with u hu
    obtain ⟨h₁, h₂⟩ := bounds u hu
    exact he (show CompactModelSky (j u) from ⟨⟨rfl, rfl, rfl⟩, h₁.le, h₂.le⟩)
  have hOn := hFa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self (zero_lt_one.trans hD)) hsame
  rintro z ⟨hz, ⟨h0, h1, h3⟩⟩
  have hz23 : (z 2, z 4) ∈ Metric.ball (0 : ℂ × ℂ) D := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hz.2.2.2.1, hz.2.2.2.2⟩
  have hjz : j (z 2, z 4) = z := by
    funext l
    fin_cases l <;> simp [j, h0, h1, h3]
  simpa only [Function.comp_apply, hjz] using hOn hz23

private theorem ActualMoserForwardOn.preserves_marked_tube
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {P : GenerationPresentation} (hP : IsGenerationPresentation P) {i : K5Chart}
    {g : U → MetricField} {F : U → Point → Matrix Index Index ℂ}
    {Ω : Set U} {Φ : U × P9Pt → C(Segment, P9Pt)} {m : U × P9Pt → ℂ}
    {δ D : ℝ} (hδ : 0 < δ) (hD : 1 < D)
    (h : ActualMoserForwardOn P i g F (Ω ×ˢ k5Tube δ D) Φ m)
    (p : U) (hp : p ∈ Ω)
    (hMark : ∀ z, CompactModelSky z →
      Φ (p, z) = ContinuousMap.const Segment z ∧
      fderiv ℂ (fun w => actualMoserForwardMap P i Φ (p, w)) z = fderiv ℂ generationFlatToPhysical z) :
    ∀ z ∈ k5Tube δ D ∩ k5Sky,
      Φ (p, z) = ContinuousMap.const Segment z ∧
      actualMoserForwardMap P i Φ (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => actualMoserForwardMap P i Φ (p, w)) z = fderiv ℂ generationFlatToPhysical z := by
  let read := fun z : P9Pt => (p, z)
  have hRead (z : P9Pt) : AnalyticAt ℂ read z := analyticAt_const.prod analyticAt_id
  have hPath : AnalyticOnNhd ℂ (fun z => Φ (p, z)) (k5Tube δ D) := fun z hz =>
    (h.path_analytic _ ⟨hp, hz⟩).comp (f := read) (x := z) (hRead z)
  have hM : AnalyticOnNhd ℂ (fun z => actualMoserForwardMap P i Φ (p, z)) (k5Tube δ D) :=
    fun z hz => (h.forward_analytic _ ⟨hp, hz⟩).comp (f := read) (x := z) (hRead z)
  have hConst : AnalyticOnNhd ℂ (fun z => ContinuousMap.const Segment z) (k5Tube δ D) :=
    fun z _ => constantMoserPath.analyticAt z
  have hDeriv : AnalyticOnNhd ℂ (fderiv ℂ (fun z => actualMoserForwardMap P i Φ (p, z))) (k5Tube δ D) :=
    fun z hz => (hM z hz).fderiv
  have hFlat : AnalyticOnNhd ℂ (fderiv ℂ generationFlatToPhysical) (k5Tube δ D) :=
    fun z _ => (flatForwardAnalytic z).fderiv
  have hC := eqOn_modelSkyTube_of_compactSky hδ hD hPath hConst (fun z hz => (hMark z hz).1)
  have hD' := eqOn_modelSkyTube_of_compactSky hδ hD hDeriv hFlat (fun z hz => (hMark z hz).2)
  intro z hz
  refine ⟨hC hz, ?_, hD' hz⟩
  have hFlatMap : P.toPhysical = fun _ => generationFlatToPhysical := hP.2.2.2.2.1
  simp only [actualMoserForwardMap, hC hz, hFlatMap, ContinuousMap.const_apply]

/-! ### Part 10: Original family Moser forward and specified flow (`OriginalMoserForward` .. `AN9MoserSupply`) -/

set_option maxHeartbeats 900000 in
private theorem originalPhysicalFamily_moserForward (lift : T_holo_segment_lift)
    (Wfn : ConstructedPhysicalFamily) {Tb Tin T : ℝ} (hWT : IsOriginalPhysicalFamily Wfn Tb Tin)
    (hT : T < Tin) (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (k : ℕ) (a : GenerationInput k) (ha : IsGenerationInput a) :
    let W := Wfn P k a ha
    let U := GenerationParam k × ℂ
    let g : U → MetricField := fun q => W.metric q.1 q.2
    let F : U → Point → Matrix Index Index ℂ := fun q => W.frame q.1 q.2
    ∃ (Ω : Set U) (δ D : ℝ) (Φ : K5Chart → U × P9Pt → C(Segment, P9Pt))
      (m : K5Chart → U × P9Pt → ℂ),
      IsOpen Ω ∧ (a.retained ×ˢ Metric.closedBall (0 : ℂ) T) ⊆ Ω ∧
      Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧ 0 < δ ∧ 1 < D ∧
      (∀ i, ActualMoserForwardOn P i g F (Ω ×ˢ k5Tube δ D) (Φ i) (m i) ∧
        (∀ q ∈ Ω ×ˢ k5Tube δ D, ∀ t : Segment,
          P.toPhysical i (Φ i q t) ∈ canonChart W.chartRadius (P.physicalChart i)) ∧
        ∀ p ∈ Ω, ∀ z ∈ k5Tube δ D ∩ k5Sky,
          let M := actualMoserForwardMap P i (Φ i)
          Φ i (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z) ∧
      ∀ q ∈ Ω,
        (W.ray q.1 q.2).1 = (fun i => canonChart W.chartRadius (P.physicalChart i)) ∧
        ∀ i, generationRayForms (W.ray q.1 q.2) i = hilbertForm (g q) (F q) P.physicalChart i := by
  dsimp only
  let W := Wfn P k a ha
  let U := GenerationParam k × ℂ
  let A : Set U := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  let K : Set U := a.retained ×ˢ Metric.closedBall (0 : ℂ) T
  let g : U → MetricField := fun q => W.metric q.1 q.2
  let F : U → Point → Matrix Index Index ℂ := fun q => W.frame q.1 q.2
  obtain ⟨hWb, hWin, hW, hWopen, _, _⟩ := hWT P k a ha
  have hTb : 1 < Tb := by simpa only [hWb] using hW.1
  have hTbTin : Tb < Tin := by simpa only [hWb, hWin] using hW.2.1
  have hR : 0 < W.radius := hW.2.2.1
  obtain ⟨p₀, hp₀⟩ := ha.2.2.1
  have hChartR : 0 < W.chartRadius := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb :=
      Metric.mem_closedBall_self (zero_le_one.trans hW.1.le)
    have d := hW.2.2.2.2.2 p₀ (ha.2.2.2.1 hp₀) 0 h0
    exact d.2.2.2.1.1
  have hKA : K ⊆ A := by
    intro q hq
    exact ⟨ha.2.2.2.1 hq.1, Metric.closedBall_subset_ball hT hq.2⟩
  have atAmplitude (q : U) (hq : q ∈ A) :
      let b := max Tb ‖q.2‖
      IsCartanGenerationWitness P a {W with Tb := b} ∧ q.2 ∈ Metric.closedBall (0 : ℂ) b := by
    have hsmall : ‖q.2‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using hq.2
    exact ⟨hWopen (max Tb ‖q.2‖) (hTb.trans_le (le_max_left _ _)) (max_lt hTbTin hsmall),
      by simp only [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _⟩
  have normal (q : U) (hq : q ∈ A) :
      IsMarkedNormalEinsteinOn (q.2 * a.label q.1) (g q) W.radius ∧
        IsRadialFrameOn (g q) W.radius (F q) := by
    have h := atAmplitude q hq
    have d := h.1.2.2.2.2.2 q.1 hq.1 q.2 h.2
    exact ⟨d.2.1, d.2.2.1⟩
  let reorder := fun v : U × Point => (v.1.1, v.1.2, v.2)
  have hreorder (q : U) : AnalyticAt ℂ reorder (q, 0) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hdomain (q : U) (hq : q ∈ A) :
      reorder (q, 0) ∈ a.base ×ˢ (Metric.ball (0 : ℂ) W.Tin ×ˢ Metric.ball (0 : Point) W.radius) :=
    ⟨hq.1, by rw [hWin]; exact hq.2, Metric.mem_ball_self hR⟩
  have ag (q : U) (hq : q ∈ A) (i j : Index) :
      AnalyticAt ℂ (fun v : U × Point => g v.1 v.2 i j) (q, 0) :=
    ((hW.2.2.2.1 i j) _ (hdomain q hq)).comp (f := reorder) (x := (q, 0)) (hreorder q)
  have af (q : U) (hq : q ∈ A) (i j : Index) :
      AnalyticAt ℂ (fun v : U × Point => F v.1 v.2 i j) (q, 0) :=
    ((hW.2.2.2.2.1 i j) _ (hdomain q hq)).comp (f := reorder) (x := (q, 0)) (hreorder q)
  let C := fun i : K5Chart => (P.toPhysical i) ⁻¹' canonChart W.chartRadius (P.physicalChart i)
  have hTo : P.toPhysical = fun _ => generationFlatToPhysical := hP.2.2.2.2.1
  have hC (i : K5Chart) : IsOpen (C i) := by
    have hb : Continuous (hitBase (P.physicalChart i)) := by
      apply continuous_pi
      intro j
      unfold hitBase
      split_ifs
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    have hc : IsOpen (canonChart W.chartRadius (P.physicalChart i)) := by
      unfold canonChart
      exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
    apply hc.preimage
    rw [hTo]
    exact continuous_iff_continuousAt.mpr (fun z => (flatForwardAnalytic z).continuousAt)
  have hCC (i : K5Chart) : {z | CompactModelSky z} ⊆ C i := by
    rintro z ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩
    change P.toPhysical i z ∈ canonChart W.chartRadius (P.physicalChart i)
    rw [hTo]
    have hb : hitBase (P.physicalChart i) (generationFlatToPhysical z) = 0 := by
      funext j
      unfold hitBase
      split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
    refine ⟨by simpa [hb] using hChartR, ?_, ?_⟩
    · simpa [generationFlatToPhysical] using hz2.trans_lt (by norm_num : (1 : ℝ) < 2)
    · simpa [generationFlatToPhysical] using hz4.trans_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨Ω, δ, D, Φ, m, hΩ, hKΩ, hΩA, hδ, hD, hw⟩ :=
    actualMoserForward_on_compact_family lift P hP g F K
      (ha.2.1.prod (isCompact_closedBall (0 : ℂ) T)) A
      (ha.1.prod Metric.isOpen_ball) hKA C hC hCC (fun q => q.2 * a.label q.1) hR normal ag af
  refine ⟨Ω, δ, D, Φ, m, hΩ, hKΩ, hΩA, hδ, hD, ?_, ?_⟩
  · intro i
    have hi := (hw i).1
    refine ⟨hi, (hw i).2.1, ?_⟩
    intro p hp
    exact hi.preserves_marked_tube hP hδ hD p hp fun z hz =>
      ⟨((hw i).2.2 p hp z hz).1, ((hw i).2.2 p hp z hz).2.2⟩
  · intro q hq
    have hqA := hΩA hq
    have h := atAmplitude q hqA
    have d := h.1.2.2.2.2.2 q.1 hqA.1 q.2 h.2
    have hRay : W.ray q.1 q.2 =
        generationRayTupleWithFrame P (q.2 * a.label q.1) (g q) (F q)
          (W.geodesic q.1 q.2) (W.parallelTractor q.1 q.2) W.chartRadius W.timeRadius :=
      d.2.2.2.2.2.2.1
    exact ⟨congrArg (fun R : RayTuple K5Chart => R.1) hRay,
      fun i => congrArg (fun R : RayTuple K5Chart => generationRayForms R i) hRay⟩

private def HasSpecifiedMoserFlowOn (P : GenerationPresentation)
    (α : K5Chart → P9Pt → Covector) (V : K5Chart → Set P9Pt)
    (M : K5Chart → P9Pt → P9Pt) (m : K5Chart → P9Pt → ℂ) : Prop :=
  ∃ (flow field : K5Chart → ℝ → P9Pt → P9Pt),
    ∀ i, ∀ z ∈ V i,
      flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = M i z ∧
      (∀ v : P9Pt, generationHilbertFrameSign i *
        α i (M i z) (fderiv ℂ (M i) z v) = m i z * k5AlphaCLM z v) ∧
      m i z ≠ 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let u := flow i t z
        let physicalForm := fun w =>
          (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
        let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
        P.fromPhysical i (P.toPhysical i u) = u ∧
        HasDerivAt (fun s => flow i s z) (field i t u) t ∧
        form u (field i t u) = 0 ∧
        ∀ v : P9Pt, form u v = 0 →
          formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v

private theorem actualPathSuppliesSpecifiedMoserFlow
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (p : U)
    (V : K5Chart → Set P9Pt)
    (α : K5Chart → P9Pt → Covector)
    (Φ : K5Chart → U × P9Pt → C(Segment, P9Pt))
    (m : K5Chart → U × P9Pt → ℂ)
    (forms : ∀ i, α i = hilbertForm (g p) (F p) P.physicalChart i)
    (actual : ∀ i z, z ∈ V i →
      ActualMoserPathData P i g F (p, z) (Φ i (p, z)) (m i (p, z)) ∧
      actualMoserPullback P i g F (fun q => P.toPhysical i (Φ i q moserFinalTime)) (m i) (p, z)) :
    HasSpecifiedMoserFlowOn P α V (fun i z => P.toPhysical i (Φ i (p, z) moserFinalTime))
      (fun i z => m i (p, z)) := by
  let flow := fun (i : K5Chart) (t : ℝ) (z : P9Pt) => actualMoserRealFlow (Φ i (p, z)) t
  let field := fun (i : K5Chart) (t : ℝ) (z : P9Pt) => actualGenerationMoserField P i g F (p, (t : ℂ), z)
  refine ⟨flow, field, ?_⟩
  intro i z hz
  obtain ⟨path, signedPullback⟩ := actual i z hz
  have initial : flow i 0 z = z := (actualMoserRealFlow_zero _).trans path.solves.1
  have terminal := congrArg (P.toPhysical i) (actualMoserRealFlow_one (Φ i (p, z)))
  refine ⟨initial, terminal, ?_, path.unit, ?_⟩
  · rw [forms i]
    exact signedPullback
  intro t ht
  obtain ⟨coordinates, horizontal⟩ := path.equations t ht
  have velocity := actualMoserRealFlow_hasDerivAt P i g F (p, z) (Φ i (p, z)) path.solves t ht
  have gap : actualHilbertGap P (g p) (F p) i = fun w =>
      (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp
        (fderiv ℂ (P.toPhysical i) w) - k5AlphaCLM w := by
    funext w
    unfold actualHilbertGap
    rw [forms i]
  unfold actualMoserFieldEquations actualMoserHorizontal at horizontal
  dsimp only at horizontal
  rw [gap] at horizontal
  exact ⟨coordinates, velocity, horizontal⟩

private theorem an9_moserSupply_local (lift : T_holo_segment_lift) {Tb Tin : ℝ} (hT : Tb < Tin) :
    AN9MoserSupply Tb Tin := by
  intro Wfn original P present k a ha
  obtain ⟨Ω, δ, D, Φ, m, openΩ, retained, within, hδ, hD, forward, forms⟩ :=
    originalPhysicalFamily_moserForward lift Wfn original (T := Tb) hT P present k a ha
  refine ⟨Ω, δ, D, fun i => actualMoserForwardMap P i (Φ i), m, openΩ, retained, within, hδ, hD,
    fun i => (forward i).1.forward_analytic, fun i => (forward i).1.multiplier_analytic,
    fun i p hp z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨_, h1, h2⟩ := (forward i).2.2 p hp z hz
    exact ⟨h1, h2⟩
  · let W := Wfn P k a ha
    let g : (GenerationParam k × ℂ) → MetricField := fun q => W.metric q.1 q.2
    let F : (GenerationParam k × ℂ) → Point → Matrix Index Index ℂ := fun q => W.frame q.1 q.2
    obtain ⟨flow, field, h⟩ :=
      actualPathSuppliesSpecifiedMoserFlow P g F p (fun _ => k5Tube δ D)
        (generationRayForms (W.ray p.1 p.2)) Φ m (forms p hp).2
        (fun i z hz => ⟨(forward i).1.data (p, z) ⟨hp, hz⟩, (forward i).1.pullback (p, z) ⟨hp, hz⟩⟩)
    exact ⟨flow, field, fun i z hz => h i z hz⟩

/-- Proof of `T_6_2_an9_moser_supply_v2` (`AN9MoserSupply 2 3`) from `T_holo_segment_lift`. -/
theorem S_6_2_an9_moser_supply_v2_v1 (lift : T_holo_segment_lift) : T_6_2_an9_moser_supply_v2 :=
  an9_moserSupply_local lift (by norm_num)

end ProjectiveTwistorEinsteinGerms.Cards
