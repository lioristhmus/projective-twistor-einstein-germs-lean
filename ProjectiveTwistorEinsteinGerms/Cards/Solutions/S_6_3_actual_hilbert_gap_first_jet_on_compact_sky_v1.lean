module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_hilbert_gap_first_jet_on_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_model_tube
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

/-- The marked, geodesic-normal metric and its radially parallel frame both
have zero first spatial derivative at the mark. -/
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

private theorem nullDir_analyticAt (c : Bool × Bool) (w : P9Pt) (p : Index) :
    AnalyticAt ℂ (fun v => nullDir c (hitDir v) p) w := by
  unfold nullDir hitDir p1Spinor
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const.fun_mul (modelCoordinate_analyticAt w 4)
  · exact (modelCoordinate_analyticAt w 3).fun_mul analyticAt_const
  · exact (modelCoordinate_analyticAt w 3).fun_mul (modelCoordinate_analyticAt w 4)

/-- The physical Hilbert form from the constructed frame has the flat first jet
at every hit point over the mark, for both full chart directions. -/
private theorem actualHilbertDifference_firstJet (hitBase_analyticAt : T_6_3_hit_base_analytic_at) {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    {Λ : ℂ} {g : MetricField} {ρ R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F)
    (w : P9Pt) (hw : hitBase (e i) w = 0) :
    let gap := fun v => hilbertForm g F e i v -
      hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) e i v
    gap w = 0 ∧ HasFDerivAt gap (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) w := by
  have ⟨hG, hE⟩ := actualMarkedNormalAndRadialFrame_firstDerivative hg hR hF
  have hbase := (hitBase_analyticAt (e i) w).differentiableAt.hasFDerivAt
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

/-- The actual Moser source vanishes to first order at every point of each
compact central sky chart. The derivative includes the angular directions. -/
private theorem actualHilbertGap_firstJet_on_compactSky (hitBase_analyticAt : T_6_3_hit_base_analytic_at) (isOpen_modelTube : T_6_3_is_open_model_tube) {P : GenerationPresentation}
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
  have ⟨hgp, hdgp⟩ := (actualHilbertDifference_firstJet hitBase_analyticAt) P.physicalChart i hg hR hF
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

/-- The card `T_6_3_actual_hilbert_gap_first_jet_on_compact_sky`. -/
theorem S_6_3_actual_hilbert_gap_first_jet_on_compact_sky_v1
    (card_h1 : T_6_3_hit_base_analytic_at)
    (card_h2 : T_6_3_is_open_model_tube) :
    T_6_3_actual_hilbert_gap_first_jet_on_compact_sky := by
  unfold T_6_3_actual_hilbert_gap_first_jet_on_compact_sky
  intro P hP Λ g ρ R F hg hR hF i z hz
  exact @actualHilbertGap_firstJet_on_compactSky card_h1 card_h2 P hP Λ g ρ R F hg hR hF i z hz

end ProjectiveTwistorEinsteinGerms.Cards
