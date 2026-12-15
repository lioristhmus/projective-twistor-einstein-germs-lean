module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_uniform_transcript_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology Classical

private theorem h5TrialPointMap_strictRebundle {N : ℕ} (trial : GenerationStage (N + 1))
    (R : SourceStageReadout) (ε : ℂ) (i j : K5Chart) :
    h5TrialPointMap (strictTrialRebundle trial R).lift ε i j =
      ft4PolyTransition trial.point ε i j := rfl

private theorem h5TrialMatrix_strictRebundle {N : ℕ} (trial : GenerationStage (N + 1))
    (R : SourceStageReadout) (ε : ℂ) (i j : K5Chart) (z : P9Pt) :
    finiteSourceOpticalMatrix (strictTrialRebundle trial R).lift ε i j z =
      !![1, 0; 0, strictContactMultiplier trial ε i j z] *
        R.lift.fundamental ε i (R.lift.hitTime ε i j z) z := rfl

private theorem h5TrialState_column (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt)
    (h : finiteSourceState L ε i z 0 ≠ 0) :
    p57Column (h5TrialState L ε i z) = finiteSourceState L ε i z := by
  funext q
  fin_cases q <;> simp [h5TrialState, p57Column, h]

/-- The exact raw defect of I.1 on the given finite optical lift. The moving target is
evaluated at `h5TrialPointMap L ε i j z`, and the two unit hypotheses are local to the pair. -/
private theorem h5TrialDefect_eq_I1 (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt)
    (hsrc : finiteSourceState L ε i z 0 ≠ 0)
    (htgt : finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0) :
    pI1TrialDefect (h5TrialPointMap L ε i j) (h5TrialState L ε j) (h5TrialState L ε i)
      (finiteSourceOpticalMatrix L ε i j) z = finiteSourceOpticalDefect L ε i j z := by
  unfold pI1TrialDefect
  rw [h5TrialState_column L ε j _ htgt, h5TrialState_column L ε i _ hsrc]
  unfold h5TrialPointMap finiteSourceOpticalDefect
  generalize L.raw ε = raw
  rcases raw with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

private theorem h5D9RawColumn_eq (hI1 : T_i_1_preadmission_reduction_v1)
    (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt)
    (hsrc : finiteSourceState L ε i z 0 ≠ 0)
    (htgt : finiteSourceState L ε j (h5TrialPointMap L ε i j z) 0 ≠ 0) :
    h5D9RawColumn L ε i j z = finiteSourceOpticalDefect L ε i j z := by
  let φ := h5TrialPointMap L ε i j
  let sj := h5TrialState L ε j
  let si := h5TrialState L ε i
  let B := finiteSourceOpticalMatrix L ε i j
  have h := hI1.1 ℂ P9Pt P9Pt φ sj si B z
  have hunit : IsUnit (p57Frame (sj (φ z))).det := h.1 ▸ isUnit_one
  change (p57Frame (sj (φ z))).mulVec
    ![1 - p57Adapt φ sj si B z 0 0, -(p57Adapt φ sj si B z 1 0)] = _
  rw [← h.2.2.2.1, pI1AdaptedDefect, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  exact h5TrialDefect_eq_I1 L ε i j z hsrc htgt

/-- Equality of the actual amplitude readouts at a spatial point, using equality of
the defects on an amplitude neighborhood of zero. -/
private theorem h5D9Scalar_eq_trial (hI1 : T_i_1_preadmission_reduction_v1)
    (N : ℕ) (R : SourceStageReadout) (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt)
    (hunit : H5TrialUnits R.lift (trialK5Chart t) (trialK5Chart s)
      (trialFlatSkyPoint t (p1p1Coord s t p) x)) :
    h5D9Scalar N R.lift s t p x = trialActualDefectScalar N R s t p x := by
  have hc (q : Fin 2) :
      let i := trialK5Chart t
      let j := trialK5Chart s
      let z := trialFlatSkyPoint t (p1p1Coord s t p) x
      ampTaylorCoeff (fun ε => h5D9RawColumn R.lift ε i j z q) (N + 1) =
        trialActualDefectAtOrder N R i j z q := by
    dsimp only
    let i := trialK5Chart t
    let j := trialK5Chart s
    let z := trialFlatSkyPoint t (p1p1Coord s t p) x
    have he : (fun ε => h5D9RawColumn R.lift ε i j z q) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => finiteSourceOpticalDefect R.lift ε i j z q) :=
      hunit.mono fun ε hu => congrFun (h5D9RawColumn_eq hI1 R.lift ε i j z hu.1 hu.2) q
    change ampTaylorCoeff (fun ε => h5D9RawColumn R.lift ε i j z q) (N + 1) =
      ampTaylorCoeff (fun ε => finiteSourceOpticalDefect R.lift ε i j z q) (N + 1)
    simp only [ampTaylorCoeff]
    rw [he.iteratedDeriv_eq]
  simpa only [h5D9Scalar, trialActualDefectScalar] using
    congrArg₂ (fun a b : ℂ => a + (ft2Sign (trialK5Chart s) * x (wPivot s)) * b) (hc 0) (hc 1)

private theorem h5SpatialHomogeneous_congr (m : ℕ) {f g : MPt → ℂ}
    (h : f =ᶠ[𝓝 (0 : MPt)] g) :
    trialSpatialHomogeneous m f = trialSpatialHomogeneous m g := by
  unfold trialSpatialHomogeneous
  by_cases hf : AnalyticAt ℂ f 0
  · have hg : AnalyticAt ℂ g 0 := hf.congr h
    rw [dite_eq_left hf, dite_eq_left hg, ActualSpinTaylor.taylor_germ_eq f g hf hg h]
  · have hg : ¬AnalyticAt ℂ g 0 := fun hg => hf (hg.congr h.symm)
    rw [dite_eq_right hf, dite_eq_right hg]

/-- The D.9 entries read from a single rebundled trial give the actual 5.5 cochain.
The unit hypotheses are needed on a spatial germ, with an amplitude germ at each point. -/
private theorem h5D9Cochain_eq_trial (hI1 : T_i_1_preadmission_reduction_v1)
    {N : ℕ} (trial : GenerationStage (N + 1)) (R : SourceStageReadout)
    (m : ℕ) (s t : P1P1Chart) (p : ℂ × ℂ)
    (hun : ∀ᶠ x in 𝓝 (0 : MPt), H5TrialUnits (strictTrialRebundle trial R).lift
      (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t (p1p1Coord s t p) x)) :
    trialSpatialHomogeneous m (h5D9Scalar N (strictTrialRebundle trial R).lift s t p) =
      trialActualDefectCochain N (strictTrialRebundle trial R) m s t p := by
  exact h5SpatialHomogeneous_congr m
    (hun.mono fun x hx => h5D9Scalar_eq_trial hI1 N (strictTrialRebundle trial R) s t p x hx)

private theorem h5TrialValue_ne {N : ℕ} {trial : GenerationStage (N + 1)}
    {R : SourceStageReadout} (han : IsAnalyticSourceReadout trial R)
    (j : K5Chart) (w : ℂ → P9Pt) (hw : ContinuousAt w 0)
    (hw0 : w 0 ∈ readoutRayBase trial R j)
    (hσ : R.lift.density 0 (R.lift.rayPoint 0 j (w 0) 0) = 1) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), finiteSourceState R.lift ε j (w ε) 0 ≠ 0 := by
  have ha := han.2.2.2.2.1 j (w 0) hw0
  have hpath : ContinuousAt (fun ε : ℂ => (ε, w ε, (0 : ℂ))) 0 :=
    continuousAt_id.prodMk (hw.prodMk continuousAt_const)
  have hRay : ContinuousAt (fun ε => R.lift.rayPoint ε j (w ε) 0) 0 :=
    continuousAt_pi.2 fun a => (ha.1 a).continuousAt.comp_of_eq hpath rfl
  change ∀ᶠ ε in 𝓝 (0 : ℂ), R.lift.density ε (R.lift.rayPoint ε j (w ε) 0) ≠ 0
  have hDen : ContinuousAt (fun ε => R.lift.density ε (R.lift.rayPoint ε j (w ε) 0)) 0 :=
    ha.2.continuousAt.comp_of_eq (continuousAt_id.prodMk hRay) rfl
  exact hDen.eventually_ne (by rw [hσ]; exact one_ne_zero)

/-- The canonical trial's two Cauchy values are units on a germ of the amplitude at every
retained source overlap. The target is read at the actual amplitude-dependent base map. -/
private theorem h5TrialUnits_of_canonical (hJC : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {trial : GenerationStage (N + 1)}
    {R : SourceStageReadout} {r_pt r_dir ρ₀ r : ℝ} {d : ℂ → MPt → ℂ}
    (h55 : HasSec5StageTrialTheorem55Hyp P trial R r_pt r_dir ρ₀ r d)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ trial.overlap i j) :
    H5TrialUnits (strictTrialRebundle trial R).lift i j z := by
  obtain ⟨hP, hGraph, -, -, hflat, hCan, -, -, -⟩ := h55
  have hraw := hCan.2.2.2.2.2.2.2.1
  have hStage := hCan.2.2.2.2.2.2.2.2.2.1
  have han := hCan.2.2.2.2.2.2.2.2.2.2.1
  have hρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  let φ : ℂ → P9Pt := fun ε => ft4PolyTransition trial.point ε i j z
  have hzChart : z ∈ trial.chart i := (hGraph.1.2.1 i j).2 hz
  have hzBase : z ∈ readoutRayBase trial R i := Or.inl (Or.inl hzChart)
  have hwBase : φ 0 ∈ readoutRayBase trial R j := by
    right
    rw [Set.mem_iUnion]
    refine ⟨i, z, hz, ?_⟩
    rw [hraw]
    rfl
  have hφ : ContinuousAt φ 0 := by
    apply continuousAt_pi.2
    intro q
    have h := (hStage.2.2.2.2 i j z hz q).1
    rw [hraw] at h
    exact h.continuousAt.comp_of_eq
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)) rfl
  have hres : (fun q => residue (N + 1) (trial.point i j z q)) = φ 0 :=
    funext fun q => (hJC.1.1 (N + 1) (trial.point i j z q)).symm
  have hwChart : φ 0 ∈ trial.chart j := by
    rw [← hres]
    exact (hGraph.1.2.1 j i).2 (hGraph.1.2.2.2.2.2.1 i j z hz).1
  have hroot (I : K5Chart) (u : P9Pt) (hu : u ∈ trial.chart I) :
      R.lift.density 0 (R.lift.rayPoint 0 I u 0) = 1 := by
    rw [hCan.2.2.2.2.1]
    exact hflat _ (hJC.2.2.2.2.2.2.2.2.1 trial d ft14LightConstBundle R
      hGraph hCan hu (mem_ball_self hρ₀)).2
  have hs := h5TrialValue_ne han i (fun _ => z) continuousAt_const hzBase (hroot i z hzChart)
  have ht := h5TrialValue_ne han j φ hφ hwBase (hroot j (φ 0) hwChart)
  exact hs.and ht

private theorem h5_fderiv_ft2FlatScalar (c : K5Chart) (x : MPt) (q : K5Dir) :
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 0 1) =
      x (p1Other c.2, p1Hat c.1) + q 1 * x (p1Other c.2, p1Other c.1) ∧
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 1 1) =
      x (p1Hat c.2, p1Other c.1) + q 0 * x (p1Other c.2, p1Other c.1) := by
  let x00 := x (p1Hat c.2, p1Hat c.1)
  let x10 := x (p1Other c.2, p1Hat c.1)
  let x01 := x (p1Hat c.2, p1Other c.1)
  let x11 := x (p1Other c.2, p1Other c.1)
  let p0 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  let p1 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
  have hp0 : HasFDerivAt (fun v : K5Dir => v 0) p0 q := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : K5Dir => v 1) p1 q := p1.hasFDerivAt
  have h1 : HasFDerivAt (fun v : K5Dir => x00 + v 0 * x10) (x10 • p0) q := by
    have h := (hp0.mul_const x10).const_add x00
    simpa only [smul_eq_mul, mul_comm] using h
  have h2 : HasFDerivAt (fun v : K5Dir => v 1 * x01) (x01 • p1) q := by
    have h := hp1.mul_const x01
    simpa only [smul_eq_mul, mul_comm] using h
  have h3 : HasFDerivAt (fun v : K5Dir => v 0 * v 1 * x11)
      (x11 • (q 0 • p1 + q 1 • p0)) q :=
    (hp0.mul hp1).mul_const x11
  have htot : HasFDerivAt (ft2FlatScalar c x)
      ((x10 • p0 + x01 • p1) + x11 • (q 0 • p1 + q 1 • p0)) q := by
    show HasFDerivAt (fun v : K5Dir => (x00 + v 0 * x10 + v 1 * x01) + v 0 * v 1 * x11) _ q
    exact (h1.add h2).add h3
  rw [htot.fderiv]
  constructor
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
    ring
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul]
    ring

private theorem h5_trialFlatSkyPoint_explicit (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    let j := trialK5Chart s
    trialFlatSkyPoint s p x =
      ![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
        x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
        -p.1,
        -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
        -p.2] := by
  intro j
  obtain ⟨hf0, hf1⟩ := h5_fderiv_ft2FlatScalar j x ![-p.1, -p.2]
  funext k
  fin_cases k
  · simp [trialFlatSkyPoint, k5Jet1, ft2FlatScalar, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1]
  · simp [trialFlatSkyPoint, k5Jet1, j, hf1]; ring
  · simp [trialFlatSkyPoint, k5Jet1]

private theorem h5_trialFlatSkyPoint_zero (s : P1P1Chart) (p : ℂ × ℂ) :
    trialFlatSkyPoint s p 0 = ![0, 0, -p.1, 0, -p.2] := by
  rw [h5_trialFlatSkyPoint_explicit]
  funext k; fin_cases k <;> simp

private theorem h5_trialFlatSkyPoint_continuous (s : P1P1Chart) (p : ℂ × ℂ) :
    Continuous (trialFlatSkyPoint s p) := by
  rw [continuous_pi_iff]
  intro k
  let j := trialK5Chart s
  have heq : (fun x : MPt => trialFlatSkyPoint s p x k) =
      fun x : MPt =>
        (![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
          x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
          -p.1,
          -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
          -p.2] : P9Pt) k := funext fun x => congrFun (h5_trialFlatSkyPoint_explicit s p x) k
  rw [heq]
  fin_cases k
  · exact (continuous_apply (p1Hat j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Hat j.2, p1Other j.1)))
  · exact (continuous_apply (p1Other j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))
  · exact continuous_const
  · exact ((continuous_apply (p1Hat j.2, p1Other j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))).neg
  · exact continuous_const

private theorem h5ZeroSky_in_overlap (hOv : T_5_weighted_overlap)
    {N : ℕ} {trial : GenerationStage (N + 1)} {R δ : ℝ}
    (hFin : IsFiniteContactStage trial) (hR : 1 < R) (hδ : 0 < δ)
    (htube : ∀ c : K5Chart, k5Tube δ R ⊆ trial.chart c)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) :
    trialFlatSkyPoint t (p1p1Coord s t p) 0 ∈ trial.overlap (trialK5Chart t) (trialK5Chart s) := by
  obtain ⟨hp_dom, hpt_dom, h1, h2, -⟩ := hOv R s t p hR hp
  let pt := p1p1Coord s t p
  let z := trialFlatSkyPoint t pt 0
  have hz : z = ![0, 0, -pt.1, 0, -pt.2] := h5_trialFlatSkyPoint_zero t pt
  have h_tube (q : ℂ × ℂ) (hq : q ∈ p1p1ChartDomain R) :
      (![0, 0, -q.1, 0, -q.2] : P9Pt) ∈ k5Tube δ R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hδ
    · simpa using hδ
    · simpa using hδ
    · simpa [norm_neg] using hq.1.1
    · simpa [norm_neg] using hq.2.1
  have hz_ov : z ∈ k5Overlap (trialK5Chart t) (trialK5Chart s) := by
    rw [hz]
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hs2 : s.2 ≠ t.2 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs2, h2 hs2]
    · have hs1 : s.1 ≠ t.1 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs1, h1 hs1]
  have htarget : k5Transition (trialK5Chart t) (trialK5Chart s) z =
      (![0, 0, -p.1, 0, -p.2] : P9Pt) := by
    rw [hz]
    rcases s with ⟨s₁, s₂⟩
    rcases t with ⟨t₁, t₂⟩
    cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
      funext k <;> fin_cases k <;>
      simp [pt, p1p1Coord, p1FactorCoord, trialK5Chart, k5Transition, k5FlipPi, k5FlipKappa]
  exact hFin.2.2.2.1 _ _ z (htube _ (hz ▸ h_tube pt hpt_dom))
    (by rw [hz]; exact ⟨rfl, rfl, rfl⟩) hz_ov (htube _ (htarget ▸ h_tube p hp_dom))

/-- Unit hypotheses for the complete spatial germ used by 5.5. The point belongs to
the trial overlap on a neighborhood of the original sky, using the trial's finite chart tubes. -/
private theorem h5TrialUnits_along_sky (hJC : T_5_ft14_step_jet_calculus_v1)
    (hOv : T_5_weighted_overlap)
    {N : ℕ} {P : GenerationPresentation} {trial : GenerationStage (N + 1)}
    {R : SourceStageReadout} {r_pt r_dir ρ₀ r : ℝ} {d : ℂ → MPt → ℂ}
    (h55 : HasSec5StageTrialTheorem55Hyp P trial R r_pt r_dir ρ₀ r d)
    (s t : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r s t) :
    ∀ᶠ x in 𝓝 (0 : MPt), H5TrialUnits (strictTrialRebundle trial R).lift
      (trialK5Chart t) (trialK5Chart s) (trialFlatSkyPoint t (p1p1Coord s t p) x) := by
  have hFin := h55.2.1.1
  have hR := h55.2.2.2.2.2.2.2.1
  obtain ⟨δ, hδ, htube⟩ := h55.2.2.2.2.2.2.2.2
  have hz := h5ZeroSky_in_overlap hOv hFin hR hδ htube s t hp
  have hz_near := ((h5_trialFlatSkyPoint_continuous t (p1p1Coord s t p)).continuousAt).eventually
    ((hFin.2.1 (trialK5Chart t) (trialK5Chart s)).1.mem_nhds hz)
  exact hz_near.mono fun x hx =>
    h5TrialUnits_of_canonical hJC h55 (trialK5Chart t) (trialK5Chart s) _ hx

private theorem h5D9Cochain_eq_finite (hI1 : T_i_1_preadmission_reduction_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1) (hOv : T_5_weighted_overlap)
    {N : ℕ} {P : GenerationPresentation} {trial : GenerationStage (N + 1)}
    {T_read : SourceStageReadout} {r_pt r_dir ρ₀ R : ℝ} {d : ℂ → MPt → ℂ}
    (h55 : HasSec5StageTrialTheorem55Hyp P trial T_read r_pt r_dir ρ₀ R d) (m : ℕ) :
    h5D9Cochain trial T_read R m =
      trialActualDefectCochain N (strictTrialRebundle trial T_read) m := by
  funext s t p
  by_cases hp : p ∈ p1p1Overlap R s t
  · simp only [h5D9Cochain, ite_eq_left hp]
    exact h5D9Cochain_eq_trial hI1 trial T_read m s t p
      (h5TrialUnits_along_sky hJC hOv h55 s t p hp)
  · simp [h5D9Cochain, hp]

private theorem h5D9ExecutedStage_of_nonCircular (hI1 : T_i_1_preadmission_reduction_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1) (hOv : T_5_weighted_overlap)
    (h55 : T_5_5_actual_defect_to_schouten_class_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {N : ℕ} {p : GenerationParam k} (h : HasNonCircularSec5TrialStageAt P a E N p) :
    HasH5D9ExecutedStage P a E N p := by
  obtain ⟨r_pt, r_dir, ρ₀, R, d, happ, -, hclass, hsum⟩ := h
  let trial := E.trial N p
  let T_read := E.trialReadout N p
  have hco : h5D9Cochain trial T_read R =
      trialActualDefectCochain N (strictTrialRebundle trial T_read) :=
    funext (h5D9Cochain_eq_finite hI1 hJC hOv happ)
  obtain ⟨hP, hGraph, hG, hD, hflat, hCan, hSch, hR, hTube⟩ := happ
  have han := h55.1 trial d T_read hP hGraph hG hD hflat hCan hSch hR hTube
  refine ⟨R, hR, congrFun hco, ?_, ?_⟩
  · change ∀ _, _
    rw [hco]
    intro n
    obtain ⟨-, hr, E_iso, hE, hConn, -, hDzero, hCorr, -⟩ := han.2 n
    obtain ⟨hr', hc⟩ := hclass n
    have hStored := (hc E_iso hE).1
    refine ⟨hr, E_iso, hE, hConn, hStored, hDzero, fun Z => ?_⟩
    exact ⟨(hCorr Z).1, (hCorr Z).2.1, (hCorr Z).2.2.1⟩
  · change H5D9CorrectionAt P a E N p R (h5D9Cochain trial T_read R)
    rw [hco]
    exact hsum

/-- On one fixed presentation, the finite execution of each original-input family
supplies the canonical trial, the D.9 cochain, and its actual 5.5 correction at all orders
on the retained parameter neighborhood. -/
private theorem h5D9ExecutedFamilies (hI1 : T_i_1_preadmission_reduction_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1) (hOv : T_5_weighted_overlap)
    (h55 : T_5_5_actual_defect_to_schouten_class_v1)
    (h59 : T_5_9_fixed_rule_uniform_transcript_v2) :
    ∃ P : GenerationPresentation, IsP59RepairPresentation P ∧
      ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
        ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
          a.retained ⊆ U ∧ HasFamilyUniformSec5TranscriptV2 P a E ∧
          ∀ p ∈ U, ∀ N, HasH5D9ExecutedStage P a E N p := by
  obtain ⟨P, hP, hex⟩ := h59
  refine ⟨P, hP, ?_⟩
  intro k a ha
  obtain ⟨E, U, -, hret, -, -, htrans, -, -, -, htrial⟩ := hex a ha
  exact ⟨E, U, hret, htrans, fun p hp N =>
    h5D9ExecutedStage_of_nonCircular hI1 hJC hOv h55 (htrial p hp N)⟩

/-- The finite same-trial part of H.5, using the canonical trial of the §5 execution. -/
theorem S_h_5_d9_executed_finite_trial_v1_v1
    (hI1 : T_i_1_preadmission_reduction_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1) (hOv : T_5_weighted_overlap)
    (h55 : T_5_5_actual_defect_to_schouten_class_v1)
    (h59 : T_5_9_fixed_rule_uniform_transcript_v2) :
    T_h_5_d9_executed_finite_trial_v1 := by
  refine ⟨?_, h5TrialDefect_eq_I1, ?_,
    h5D9ExecutedStage_of_nonCircular hI1 hJC hOv h55, ?_⟩
  · intro N trial T_read ε i j z
    exact ⟨h5TrialPointMap_strictRebundle trial T_read ε i j,
      h5TrialMatrix_strictRebundle trial T_read ε i j z⟩
  · intro N P trial T_read r_pt r_dir ρ₀ R d h m
    exact h5D9Cochain_eq_finite hI1 hJC hOv h m
  · obtain ⟨P, hP, hFam⟩ := h5D9ExecutedFamilies hI1 hJC hOv h55 h59
    refine ⟨P, hP, hFam, ?_⟩
    intro Λ a ha
    have hinput : IsGenerationInput (singleGenerationInput Λ a) :=
      ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
        fun _ _ => ha, Or.inl rfl⟩
    obtain ⟨E, U, hret, htrans, htrial⟩ := hFam _ hinput
    exact ⟨E, htrans, htrial 0 (hret (Set.mem_singleton 0))⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
