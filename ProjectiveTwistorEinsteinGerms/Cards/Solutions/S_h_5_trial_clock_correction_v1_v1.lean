module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_provisional_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_joint_fundamental_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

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

private theorem h5SpatialHomogeneous_congr (m : ℕ) {f g : MPt → ℂ}
    (h : f =ᶠ[𝓝 (0 : MPt)] g) :
    trialSpatialHomogeneous m f = trialSpatialHomogeneous m g := by
  unfold trialSpatialHomogeneous
  by_cases hf : AnalyticAt ℂ f 0
  · have hg : AnalyticAt ℂ g 0 := hf.congr h
    rw [dite_eq_left hf, dite_eq_left hg, ActualSpinTaylor.taylor_germ_eq f g hf hg h]
  · have hg : ¬AnalyticAt ℂ g 0 := fun hg => hf (hg.congr h.symm)
    rw [dite_eq_right hf, dite_eq_right hg]

private theorem slice_state
    (hJC : T_5_ft14_step_jet_calculus_v1) {k : ℕ} {C : GenerationStage k}
    {R : SourceStageReadout} {i : K5Chart} {w : ℂ → P9Pt}
    (hAn : IsAnalyticSourceReadout C R) (hw : AnalyticAt ℂ w 0)
    (hb : w 0 ∈ readoutRayBase C R i)
    (hbase : R.lift.rayPoint 0 i (w 0) 0 ∈ ball (0 : MPt) R.pointRadius)
    (hflat : ∀ y ∈ ball (0 : MPt) R.pointRadius, R.lift.density 0 y = 1) :
    (∀ b : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState R.lift ε i (w ε) b) 0) ∧
    finiteSourceState R.lift 0 i (w 0) = ![1,0] := by
  let X := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i (w v.1) v.2
  let D := fun v : ℂ × ℂ => R.lift.density v.1 (X v)
  obtain ⟨hXA,hDA⟩ := hAn.2.2.2.2.1 i (w 0) hb
  have hwFst : AnalyticAt ℂ (fun v : ℂ × ℂ => w v.1) (0,0) :=
    AnalyticAt.comp (g := w) (f := fun v : ℂ × ℂ => v.1) (x := (0,0)) hw analyticAt_fst
  have hEmb : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1,w v.1,v.2)) (0,0) :=
    analyticAt_fst.prod (hwFst.prod analyticAt_snd)
  have hX : AnalyticAt ℂ X (0,0) := analyticAt_pi_iff.mpr fun b =>
    AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b)
      (f := fun v : ℂ × ℂ => (v.1,w v.1,v.2)) (x := (0,0)) (hXA b) hEmb
  have hD : AnalyticAt ℂ D (0,0) :=
    AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.density u.1 u.2)
      (f := fun v : ℂ × ℂ => (v.1,X v)) (x := (0,0)) hDA (analyticAt_fst.prod hX)
  have hDt := hJC.2.1.2.1 hD
  let incl := fun v : ℂ => (v,(0 : ℂ))
  have hincl : AnalyticAt ℂ incl 0 := analyticAt_id.prod analyticAt_const
  constructor
  · intro b
    fin_cases b
    · exact AnalyticAt.comp (g := D) (f := incl) (x := 0) hD hincl
    · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun t => D (v.1,t)) v.2)
        (f := incl) (x := 0) hDt hincl
  · have hPart : AnalyticAt ℂ (fun t => X (0,t)) 0 :=
      AnalyticAt.comp (g := X) (f := fun t : ℂ => ((0 : ℂ),t)) (x := 0) hX
        (analyticAt_const.prod analyticAt_id)
    have hDconst : (fun t : ℂ => D (0,t)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      (hPart.continuousAt.eventually_mem (isOpen_ball.mem_nhds hbase)).mono fun _ ht => hflat _ ht
    funext b
    fin_cases b
    · exact hflat _ hbase
    · change deriv (fun t => D (0,t)) 0 = 0
      rw [hDconst.deriv_eq,deriv_const]

private theorem clock_hit_derivatives
    {D : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ}
    (hF : IsOpticalFundamentalOn D κ F) (G : P57Matrix ℂ)
    (h c : ℂ) (hh : h ∈ D) (hc : c ≠ 0)
    (τ : ℂ → ℂ)
    (hτ : ∀ t ∈ D, (F t * G) 0 0 ≠ 0 →
      HasDerivAt τ (((F t * G) 0 0)⁻¹ ^ 2) t)
    (hA0 : (F h * G) 0 0 ≠ 0) :
    let A := fun t => F t * G
    let τ' := fun s => c⁻¹ * (τ (h + c*s) - τ h)
    deriv τ' 0 = ((A h) 0 0)⁻¹ ^ 2 ∧
    deriv (deriv τ') 0 = -2 * (c * (A h) 1 0) * ((A h) 0 0)⁻¹ ^ 3 := by
  intro A τ'
  let t := fun s : ℂ => h + c*s
  have ht (s : ℂ) : HasDerivAt t c s := by
    simpa [t] using ((hasDerivAt_id s).const_mul c).const_add h
  have ht0 : t 0 = h := by simp [t]
  have hArow (v : ℂ) (hv : v ∈ D) : HasDerivAt (fun t => A t 0 0) (A v 1 0) v := by
    simpa only [A,Matrix.mul_apply,Fin.sum_univ_two] using
      (((hF.2.2.2 v hv 0).1.mul_const (G 0 0)).fun_add
        ((hF.2.2.2 v hv 1).1.mul_const (G 1 0)))
  have hg (s : ℂ) (hs : t s ∈ D) (hn : A (t s) 0 0 ≠ 0) :
      HasDerivAt τ' ((A (t s) 0 0)⁻¹ ^ 2) s := by
    have hh := (((hτ (t s) hs hn).comp s (ht s)).sub_const (τ h)).const_mul c⁻¹
    change HasDerivAt τ' (c⁻¹ * (((A (t s) 0 0)⁻¹ ^ 2) * c)) s at hh
    convert hh using 1
    rw [mul_left_comm,inv_mul_cancel₀ hc,mul_one]
  have hAn : HasDerivAt (fun s => A (t s) 0 0) ((A h) 1 0 * c) 0 := by
    have hdh : HasDerivAt (fun t => A t 0 0) ((A h) 1 0) (t 0) := by
      rw [ht0]
      exact hArow h hh
    exact hdh.comp 0 (ht 0)
  have hNear := (ht 0).continuousAt.eventually_mem (hF.1.mem_nhds (by rwa [ht0]))
  have hNZ : A (t 0) 0 0 ≠ 0 := by rwa [ht0]
  have hEq : deriv τ' =ᶠ[𝓝 (0 : ℂ)] (fun s => (A (t s) 0 0)⁻¹ ^ 2) := by
    filter_upwards [hNear,hAn.continuousAt.eventually_ne hNZ] with s hs hn
    exact (hg s hs hn).deriv
  refine ⟨by simpa only [ht0] using hEq.eq_of_nhds,?_⟩
  have hdd : deriv (fun s => (A (t s) 0 0)⁻¹ ^ 2) 0 = _ := ((hAn.fun_inv hNZ).pow 2).deriv
  rw [hEq.deriv_eq, hdd, ht0]
  field_simp [hA0]
  ring

private theorem coeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  simp only [ampTaylorCoeff, smul_eq_mul, iteratedDeriv_const_mul_field]
  ring

private theorem coeff_mul_high (hJC : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : jetTrunc N g = 0) :
    ampTaylorCoeff (fun ε => f ε * g ε) (N + 1) = f 0 * ampTaylorCoeff g (N + 1) := by
  have he : (fun ε => f ε * g ε) = fun ε => (f ε - f 0) * g ε + f 0 * g ε := funext fun ε => by ring
  have h0 : jetTrunc (N + 1) (fun ε => (f ε - f 0) * g ε) = 0 :=
    hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 N (hf.fun_sub analyticAt_const) hg (sub_self (f 0)) hg0
  have htr : jetTrunc (N + 1) (fun ε => f ε * g ε) = jetTrunc (N + 1) (fun ε => f 0 * g ε) := by
    rw [he, hJC.1.2.2.2.2.2.1 (N + 1) ((hf.fun_sub analyticAt_const).fun_mul hg)
      (analyticAt_const.fun_mul hg), h0, zero_add]
  have hc := (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 htr (N + 1) le_rfl
  exact hc.trans (coeff_const_mul (f 0) g (N + 1))

private theorem mismatch_coefficients
    (hJC : T_5_ft14_step_jet_calculus_v1) (N : ℕ) (D : ℂ → Fin 2 → ℂ)
    {S J A V : ℂ → ℂ}
    (hS : AnalyticAt ℂ S 0) (hJ : AnalyticAt ℂ J 0)
    (hA : AnalyticAt ℂ A 0) (hV : AnalyticAt ℂ V 0)
    (hS0 : S 0 = 1) (hA0 : A 0 = 1) (hJ0 : J 0 = 0)
    (hD : ∀ᶠ ε in 𝓝 (0 : ℂ),
      D ε = ![(S ε)⁻¹ ^ 2 - (A ε)⁻¹ ^ 2, -2 * J ε * (S ε)⁻¹ ^ 3 + 2 * V ε * (A ε)⁻¹ ^ 3])
    (hR0 : jetTrunc N (fun ε => S ε - A ε) = 0)
    (hR1 : jetTrunc N (fun ε => J ε - V ε) = 0) :
    ∀ b : Fin 2, jetTrunc N (fun ε => D ε b) = 0 ∧
      (-1/2 : ℂ) * ampTaylorCoeff (fun ε => D ε b) (N+1) =
        ampTaylorCoeff (fun ε => (![S ε - A ε,J ε - V ε] : Fin 2 → ℂ) b) (N+1) := by
  let r0 := fun ε => S ε - A ε
  let r1 := fun ε => J ε - V ε
  let f0 := fun ε => -(A ε + S ε) * (S ε)⁻¹ ^ 2 * (A ε)⁻¹ ^ 2
  let f1 := fun ε => -2 * (A ε)⁻¹ ^ 3
  let f2 := fun ε => 2 * J ε * (A ε ^ 2 + A ε * S ε + S ε ^ 2) * (S ε)⁻¹ ^ 3 * (A ε)⁻¹ ^ 3
  have hSn : S 0 ≠ 0 := by rw [hS0]; exact one_ne_zero
  have hAn : A 0 ≠ 0 := by rw [hA0]; exact one_ne_zero
  have hiS := hS.fun_inv hSn
  have hiA := hA.fun_inv hAn
  have hr0 : AnalyticAt ℂ r0 0 := hS.fun_sub hA
  have hr1 : AnalyticAt ℂ r1 0 := hJ.fun_sub hV
  have hf0 : AnalyticAt ℂ f0 0 := (((hA.fun_add hS).neg).fun_mul (hiS.pow 2)).fun_mul (hiA.pow 2)
  have hf1 : AnalyticAt ℂ f1 0 := analyticAt_const.fun_mul (hiA.pow 3)
  have hf2 : AnalyticAt ℂ f2 0 :=
    (((analyticAt_const.fun_mul hJ).fun_mul (((hA.pow 2).fun_add (hA.fun_mul hS)).fun_add (hS.pow 2))).fun_mul
      (hiS.pow 3)).fun_mul (hiA.pow 3)
  have h0 : (fun ε => D ε 0) =ᶠ[𝓝 (0 : ℂ)] (fun ε => f0 ε * r0 ε) := by
    filter_upwards [hD,hS.continuousAt.eventually_ne hSn,hA.continuousAt.eventually_ne hAn] with ε h hs ha
    rw [h]
    change (S ε)⁻¹ ^ 2 - (A ε)⁻¹ ^ 2 = f0 ε * r0 ε
    dsimp only [f0,r0]
    field_simp [hs,ha]
    ring
  have h1 : (fun ε => D ε 1) =ᶠ[𝓝 (0 : ℂ)] (fun ε => f1 ε * r1 ε + f2 ε * r0 ε) := by
    filter_upwards [hD,hS.continuousAt.eventually_ne hSn,hA.continuousAt.eventually_ne hAn] with ε h hs ha
    rw [h]
    change -2 * J ε * (S ε)⁻¹ ^ 3 + 2 * V ε * (A ε)⁻¹ ^ 3 = f1 ε * r1 ε + f2 ε * r0 ε
    dsimp only [f1,f2,r0,r1]
    field_simp [hs,ha]
    ring
  have hMul := hJC.1.2.2.2.2.2.2.1
  have hAdd := hJC.1.2.2.2.2.2.1
  have hCong := hJC.1.2.1
  have hf00 : f0 0 = -2 := by norm_num [f0,hS0,hA0]
  have hf10 : f1 0 = -2 := by norm_num [f1,hA0]
  have hf20 : f2 0 = 0 := by simp [f2,hJ0]
  have hfCoeff0 := coeff_mul_high hJC N hf0 hr0 hR0
  have hfCoeff1 := coeff_mul_high hJC N hf1 hr1 hR1
  have hfCoeff2 := coeff_mul_high hJC N hf2 hr0 hR0
  intro b
  fin_cases b
  · refine ⟨?_,?_⟩
    · change jetTrunc N (fun ε => D ε 0) = 0
      rw [hCong N h0, hMul N hf0 hr0, hR0,mul_zero]
    · change (-1/2 : ℂ) * ampTaylorCoeff (fun ε => D ε 0) (N+1) = ampTaylorCoeff r0 (N+1)
      have he : ampTaylorCoeff (fun ε => D ε 0) (N+1) =
          ampTaylorCoeff (fun ε => f0 ε * r0 ε) (N+1) := by
        unfold ampTaylorCoeff
        rw [h0.iteratedDeriv_eq]
      rw [he,hfCoeff0,hf00]
      ring
  · refine ⟨?_,?_⟩
    · change jetTrunc N (fun ε => D ε 1) = 0
      rw [hCong N h1,hAdd N (hf1.fun_mul hr1) (hf2.fun_mul hr0),
        hMul N hf1 hr1,hMul N hf2 hr0,hR0,hR1,mul_zero,mul_zero,zero_add]
    · change (-1/2 : ℂ) * ampTaylorCoeff (fun ε => D ε 1) (N+1) = ampTaylorCoeff r1 (N+1)
      have he : ampTaylorCoeff (fun ε => D ε 1) (N+1) =
          ampTaylorCoeff (fun ε => f1 ε * r1 ε) (N+1) +
          ampTaylorCoeff (fun ε => f2 ε * r0 ε) (N+1) := by
        simp only [ampTaylorCoeff,h1.iteratedDeriv_eq,
          iteratedDeriv_fun_add (hf1.fun_mul hr1).contDiffAt (hf2.fun_mul hr0).contDiffAt,smul_add]
      rw [he,hfCoeff1,hfCoeff2,hf10,hf20]
      ring

private theorem raw_defect (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt) :
    finiteSourceOpticalDefect L ε i j z =
      finiteSourceState L ε j (h5TrialPointMap L ε i j z) -
        (finiteSourceOpticalMatrix L ε i j z).mulVec (finiteSourceState L ε i z) := by
  unfold finiteSourceOpticalDefect h5TrialPointMap
  rcases L.raw ε with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rfl

private theorem first_column (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ)
    (hn : finiteSourceState L ε i z 0 ≠ 0) (b : Fin 2) :
    h5TrialClockColumns L ε i z t b 0 =
      (L.fundamental ε i t z).mulVec (finiteSourceState L ε i z) b := by
  simp [h5TrialClockColumns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    p57Frame, h5TrialState, dite_eq_left hn, Units.val_mk0]

private theorem coeff_eventual {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    ampTaylorCoeff f n = ampTaylorCoeff g n := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq]

private theorem target_poly_initial
    (hJC : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} (R : SourceStageReadout) (j : K5Chart) (z : P9Pt) (ε : ℂ)
    {D : Set ℂ} (hD : 0 ∈ D)
    (hRaw : ∀ᶠ e in 𝓝 (0 : ℂ), IsOpticalFundamentalOn D
      (ft14LightStageOptPot R.lift e j z) (fun t => R.lift.fundamental e j t z))
    (hAn : ∀ t ∈ D, ∀ b d : Fin 2,
      AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 j v.2 z b d) (0,t)) :
    let F := fun s => h5TrialFundamentalPolynomial N R j ε s z
    F 0 = 1 ∧
    (∀ t ∈ D, ∀ b : Fin 2, HasDerivAt (fun s => F s 0 b) (F t 1 b) t) ∧
    (∀ b : Fin 2, AnalyticAt ℂ (fun s => F s 1 b) 0) ∧
    HasDerivAt (fun s => F s 1 1) 0 0 := by
  intro F
  have hCoeffC (x : ℂ) (n : ℕ) :
      ampTaylorCoeff (fun _ => x) n = if n = 0 then x else 0 := by
    cases n <;> simp [ampTaylorCoeff,iteratedDeriv_const]
  have hInitial : F 0 = 1 := by
    funext b d
    change (∑ n ∈ Finset.range (N+2),
      ampTaylorCoeff (fun e => R.lift.fundamental e j 0 z b d) n * ε^n) =
      (1 : P57Matrix ℂ) b d
    have he : (fun e => R.lift.fundamental e j 0 z b d) =ᶠ[𝓝 (0 : ℂ)]
        (fun _ => (1 : P57Matrix ℂ) b d) :=
      hRaw.mono fun e h => congrArg (fun F : P57Matrix ℂ => F b d) h.2.2.1
    simp [coeff_eventual he,hCoeffC,ite_mul,Finset.sum_ite_eq']
  have hSwap {f : ℂ × ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f (0,t)) (n : ℕ) :
      AnalyticAt ℂ (fun s => ampTaylorCoeff (fun ε => f (ε,s)) n) t ∧
      deriv (fun s => ampTaylorCoeff (fun ε => f (ε,s)) n) t =
        ampTaylorCoeff (fun ε => deriv (fun s => f (ε,s)) t) n :=
    hJC.2.1.2.2.1 hf n
  have hRow (t : ℂ) (ht : t ∈ D) (b : Fin 2) :
      HasDerivAt (fun s => F s 0 b) (F t 1 b) t := by
    change HasDerivAt (fun s => ∑ n ∈ Finset.range (N+2),
      ampTaylorCoeff (fun e => R.lift.fundamental e j s z 0 b) n * ε^n)
      (∑ n ∈ Finset.range (N+2), ampTaylorCoeff (fun e => R.lift.fundamental e j t z 1 b) n * ε^n) t
    refine HasDerivAt.fun_sum fun n _ => ?_
    have hS := hSwap (hAn t ht 0 b) n
    have he : (fun e => deriv (fun s => R.lift.fundamental e j s z 0 b) t) =ᶠ[𝓝 (0 : ℂ)]
        (fun e => R.lift.fundamental e j t z 1 b) :=
      hRaw.mono fun e h => ((h.2.2.2 t ht b).1).deriv
    have h := hS.1.differentiableAt.hasDerivAt
    rw [hS.2,coeff_eventual he] at h
    exact h.mul_const _
  have hLower (b : Fin 2) : AnalyticAt ℂ (fun s => F s 1 b) 0 := by
    change AnalyticAt ℂ (fun s => ∑ n ∈ Finset.range (N+2),
      ampTaylorCoeff (fun e => R.lift.fundamental e j s z 1 b) n * ε^n) 0
    exact Finset.analyticAt_fun_sum _ fun n _ => ((hSwap (hAn 0 hD 1 b) n).1).fun_mul analyticAt_const
  refine ⟨hInitial,hRow,hLower,?_⟩
  change HasDerivAt (fun s => ∑ n ∈ Finset.range (N+2),
      ampTaylorCoeff (fun e => R.lift.fundamental e j s z 1 1) n * ε^n) 0 0
  have he : (fun e => deriv (fun s => R.lift.fundamental e j s z 1 1) 0) =ᶠ[𝓝 (0 : ℂ)]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [hRaw] with e he
    rw [((he.2.2.2 0 hD 1).2).deriv,he.2.2.1]
    simp
  have hterm (n : ℕ) : HasDerivAt
      (fun s => ampTaylorCoeff (fun e => R.lift.fundamental e j s z 1 1) n * ε^n) 0 0 := by
    have hS := hSwap (hAn 0 hD 1 1) n
    have h := hS.1.differentiableAt.hasDerivAt
    rw [hS.2,coeff_eventual he,hCoeffC,ite_self] at h
    simpa using h.mul_const (ε^n)
  simpa only [Finset.sum_const_zero] using
    (HasDerivAt.fun_sum (u := Finset.range (N+2)) fun n _ => hterm n)

private theorem target_ratio_derivatives
    {D : Set ℂ} (ho : IsOpen D) (hD : 0 ∈ D) {F : ℂ → P57Matrix ℂ}
    (hI : F 0 = 1)
    (hRow : ∀ t ∈ D, ∀ b : Fin 2, HasDerivAt (fun s => F s 0 b) (F t 1 b) t)
    (hL : ∀ b : Fin 2, AnalyticAt ℂ (fun s => F s 1 b) 0)
    (hZ : HasDerivAt (fun s => F s 1 1) 0 0) (u : P57State ℂ) :
    let A := fun t => F t * p57Frame u
    let τ := fun t => A t 0 1 / A t 0 0
    let σ := (u.1 : ℂ)
    let η := u.2
    deriv τ 0 = σ⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * η * σ⁻¹ ^ 3 := by
  intro A τ σ η
  let a := fun t => A t 0 0
  let b := fun t => A t 0 1
  let q := fun t => A t 1 0
  let p := fun t => A t 1 1
  have hA0 : A 0 = p57Frame u := by dsimp [A]; rw [hI,one_mul]
  have ha0 : a 0 = σ := by simp [a,hA0,p57Frame,σ]
  have hb0 : b 0 = 0 := by simp [b,hA0,p57Frame]
  have hq0 : q 0 = η := by simp [q,hA0,p57Frame,η]
  have hp0 : p 0 = σ⁻¹ := by simp [p,hA0,p57Frame,σ,Units.val_inv_eq_inv_val]
  have haNZ : a 0 ≠ 0 := by rw [ha0]; exact u.1.ne_zero
  have hRows (t : ℂ) (ht : t ∈ D) (j : Fin 2) :
      HasDerivAt (fun s => A s 0 j) (A t 1 j) t := by
    simpa only [A,Matrix.mul_apply,Fin.sum_univ_two] using
      (((hRow t ht 0).mul_const (p57Frame u 0 j)).fun_add ((hRow t ht 1).mul_const (p57Frame u 1 j)))
  have ha := hRows 0 hD 0
  have hb := hRows 0 hD 1
  have hp' : HasDerivAt p 0 0 := by
    simpa [p,A,Matrix.mul_apply,Fin.sum_univ_two,p57Frame] using hZ.mul_const (↑(u.1⁻¹) : ℂ)
  have hqA : AnalyticAt ℂ q 0 := by
    simp only [q,A,Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hL 0).fun_mul analyticAt_const).fun_add ((hL 1).fun_mul analyticAt_const)
  have hq' := hqA.differentiableAt.hasDerivAt
  let di := fun t => -(q t) / (a t)^2
  have hEq : deriv τ =ᶠ[𝓝 (0 : ℂ)] (fun t => p t * (a t)⁻¹ + b t * di t) := by
    filter_upwards [ho.mem_nhds hD,ha.continuousAt.eventually_ne haNZ] with t ht hnt
    have htInv := (hRows t ht 0).fun_inv hnt
    have htB := hRows t ht 1
    have hProd := (htB.fun_mul htInv).deriv
    change deriv (fun s => b s * (a s)⁻¹) t = _ at hProd
    have htEq : τ = (fun s => b s * (a s)⁻¹) := funext fun s => div_eq_mul_inv _ _
    rw [htEq,hProd]
  refine ⟨?_,?_⟩
  · rw [hEq.eq_of_nhds, hp0,ha0,hb0,zero_mul,add_zero,pow_two]
  · have hd : DifferentiableAt ℂ di 0 :=
      (hq'.differentiableAt.neg).div (ha.differentiableAt.pow 2) (pow_ne_zero _ haNZ)
    have hda : HasDerivAt a (q 0) 0 := ha
    have hdb : HasDerivAt b (p 0) 0 := hb
    have hDer : deriv (fun t => p t * (a t)⁻¹ + b t * di t) 0 =
        0 * (a 0)⁻¹ + p 0 * (-(q 0) / (a 0)^2) + (p 0 * di 0 + b 0 * deriv di 0) :=
      ((hp'.fun_mul (hda.fun_inv haNZ)).fun_add (hdb.fun_mul hd.hasDerivAt)).deriv
    have hdi : di 0 = -η / σ^2 := by dsimp only [di]; rw [ha0,hq0]
    rw [hEq.deriv_eq,hDer,ha0,hb0,hq0,hp0,hdi]
    have hσ : σ ≠ 0 := u.1.ne_zero
    field_simp [hσ]
    ring

private theorem edge_clock
    (hProv : T_h_5_trial_provisional_clock_v1) (hFund : T_h_5_trial_joint_fundamental_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1)
    (hMult : T_5_7_strict_contact_multiplier_v1) (hJC : T_5_ft14_step_jet_calculus_v1)
    (hRes : T_6_jet_trunc_residue) (hFlat : T_5_ft13_flat_normal_v1)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k)
    (hTrial : HasNonCircularSec5TrialStageAt P a E N p) :
    let C := E.trial N p
    let R := E.trialReadout N p
    let R' := strictTrialRebundle C R
    let L := R'.lift
    ∀ i j, ∀ z ∈ C.overlap i j,
      let w := fun ε => ft4PolyTransition C.point ε i j z
      let h := fun ε => L.hitTime ε i j z
      let c := fun ε => strictContactMultiplier C ε i j z
      (∀ b : Index,
        jetTrunc (N+1) (fun ε => L.rayPoint ε i z (h ε) b) =
          jetTrunc (N+1) (fun ε => L.rayPoint ε j (w ε) 0 b) ∧
        jetTrunc (N+1) (fun ε => c ε * deriv (L.rayPoint ε i z) (h ε) b) =
          jetTrunc (N+1) (fun ε => deriv (L.rayPoint ε j (w ε)) 0 b)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), c ε ≠ 0 ∧ h ε ∈ R'.rayDomain i z ∧
        finiteSourceState L ε j (w ε) 0 ≠ 0 ∧ (h5TrialClockColumns L ε i z (h ε)) 0 0 ≠ 0) ∧
      (∀ y ∈ C.chart j, ∀ t ∈ R.rayDomain j y, ∀ b d : Fin 2,
        AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) =>
          h5TrialFundamentalPolynomial N R j v.1 v.2.2 v.2.1 b d) (0,y,t) ∧
        jetTrunc (N+1) (fun ε => h5TrialFundamentalPolynomial N R j ε t y b d) =
          jetTrunc (N+1) (fun ε => L.fundamental ε j t y b d)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        let u := finiteSourceState L ε j (w ε)
        let τ := h5TrialTargetClock C R ε i j z
        deriv τ 0 = (u 0)⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * u 1 * (u 0)⁻¹ ^ 3) ∧
      ∀ b : Fin 2,
        jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
        (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
          trialActualDefectAtOrder N R' i j z b := by
  intro C R R' L i j z hz w h c
  have hTrial' := hTrial
  obtain ⟨rpt,rdir,ρ,r,d,hHyp,hClass,_,_⟩ := hTrial'
  obtain ⟨hP,hGraph,hCubic,_,hd0,hCan,_,_,_⟩ := hHyp
  have hStage := hCan.2.2.2.2.2.2.2.2.2.1
  have hInc := hStage.2.2.1.2.2.2.2.2 i j z hz
  have hRaw := hCan.2.2.2.2.2.2.2.1
  have hAn := hCan.2.2.2.2.2.2.2.2.2.2.1
  have hDom := hCan.2.2.1
  have hRho := hGraph.2.2.2.2.2.2.2.2.2.1
  have hzChart := (hGraph.1.2.1 i j).2 hz
  have hτ0 : h 0 ∈ R.rayDomain i z := hInc.1
  have hτA : AnalyticAt ℂ h 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hcData := hClass.1.1.1 i j z hz
  have hcA : AnalyticAt ℂ c 0 :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => strictContactMultiplier C v.1 i j v.2)
      (f := fun ε : ℂ => (ε,z)) (x := 0) hcData.1 (analyticAt_id.prod analyticAt_const)
  have hcn : c 0 ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hNonzero,_⟩ := hFlat
    have hEq : c 0 = k5Multiplier i j z := hcData.2
    rw [hEq]
    exact hNonzero (hClass.1.2.1 i j hz)
  have hwA : AnalyticAt ℂ w 0 := by
    apply analyticAt_pi_iff.mpr
    intro q
    have hAnp := (hStage.2.2.2.2 i j z hz q).1
    rw [hRaw] at hAnp
    exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => ft4PolyTransition C.point v.1 i j v.2 q)
      (f := fun ε : ℂ => (ε,z)) (x := 0) hAnp (analyticAt_id.prod analyticAt_const)
  have hLanding : ∀ b : Index, jetTrunc (N+1) (fun ε => L.rayPoint ε i z (h ε) b) =
      jetTrunc (N+1) (fun ε => L.rayPoint ε j (w ε) 0 b) := by
    intro b
    have he := hInc.2.2.2.2.1 b
    rw [hRaw] at he
    exact he
  have hCden : ({ C with density := C.density } : GenerationStage (N+1)) = C := by
    cases C
    rfl
  have hCan' : FT14CanonicalReadoutData {C with density := C.density} rpt rdir ρ d ft14LightConstBundle R :=
    hCden.symm ▸ hCan
  have hVel := hMult.2.2.2.1 C C.density d hP hGraph hCubic R hCan' hz
  have hwChart : w 0 ∈ C.chart j := by
    have hw0 : w 0 = fun q => residue (N+1) (C.point i j z q) :=
      funext fun q => hJC.1.1 _ _
    rw [hw0]
    exact (hGraph.1.2.1 j i).2 (hGraph.1.2.2.2.2.2.1 i j z hz).1
  have hzIn : R.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) R.pointRadius := by
    rw [hCan.1]
    exact (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan
      hzChart (mem_ball_self hRho)).2
  have hwIn : R.lift.rayPoint 0 j (w 0) 0 ∈ ball (0 : MPt) R.pointRadius := by
    rw [hCan.1]
    exact (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan
      hwChart (mem_ball_self hRho)).2
  have hd0' : ∀ x ∈ ball (0 : MPt) R.pointRadius, R.lift.density 0 x = 1 := by
    rw [hCan.1,hCan.2.2.2.2.1]
    exact hd0
  obtain ⟨hSi,hSi0⟩ := slice_state hJC hAn (i := i) (w := fun _ => z)
    analyticAt_const (Or.inl (Or.inl hzChart)) hzIn hd0'
  obtain ⟨hSj,hSj0⟩ := slice_state hJC hAn (i := j) (w := w)
    hwA (Or.inl (Or.inl hwChart)) hwIn hd0'
  have hzFlat : ft2RayBase i z ∈ ball (0 : MPt) R.pointRadius := by
    rw [← hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i z hzChart]
    exact hzIn
  have hEvClock := (hProv P a E N p hTrial i z hzChart hzFlat).2.2.1
  have hEvFund := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hzChart
  let A := fun ε => h5TrialClockColumns L ε i z (h ε)
  let S := fun ε => finiteSourceState L ε j (w ε) 0
  let J := fun ε => finiteSourceState L ε j (w ε) 1
  let B₀ := fun ε => A ε 0 0
  let V := fun ε => c ε * A ε 1 0
  let r := fun ε => (![S ε - B₀ ε,J ε - V ε] : Fin 2 → ℂ)
  have hS0 : S 0 = 1 := congrFun hSj0 0
  have hJ0 : J 0 = 0 := congrFun hSj0 1
  have hSi00 : finiteSourceState L 0 i z 0 = 1 := congrFun hSi0 0
  have hSi0n : finiteSourceState L 0 i z 0 ≠ 0 := by rw [hSi00]; exact one_ne_zero
  have hSi0A : AnalyticAt ℂ (fun ε => finiteSourceState L ε i z 0) 0 := hSi 0
  have hEvS := hSi0A.continuousAt.eventually_ne hSi0n
  have hFAn := (hAn.2.2.2.1 i z (Or.inl hzChart) (h 0) hτ0).2.2.1
  have hFhit (b q : Fin 2) : AnalyticAt ℂ (fun ε => L.fundamental ε i (h ε) z b q) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 z b q)
      (f := fun ε => (ε,h ε)) (x := 0) (hFAn b q) (analyticAt_id.prod hτA)
  have hAcol (b : Fin 2) : AnalyticAt ℂ (fun ε => A ε b 0) 0 := by
    apply AnalyticAt.congr (f := fun ε => (L.fundamental ε i (h ε) z).mulVec (finiteSourceState L ε i z) b)
    · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      exact ((hFhit b 0).fun_mul (hSi 0)).fun_add ((hFhit b 1).fun_mul (hSi 1))
    · exact hEvS.mono fun ε hn => (first_column L ε i z (h ε) hn b).symm
  have hB0A : AnalyticAt ℂ B₀ 0 := hAcol 0
  have hVA : AnalyticAt ℂ V 0 := hcA.fun_mul (hAcol 1)
  have hcheck := hClass.2.1 i j z hz
  have hRawRel : (fun ε => finiteSourceOpticalDefect L ε i j z) =ᶠ[𝓝 (0 : ℂ)] r := by
    filter_upwards [hEvS] with ε hn
    rw [raw_defect, (hD9.1 C R ε i j z).1, (hD9.1 C R ε i j z).2]
    rw [← Matrix.mulVec_mulVec]
    have he : (R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState L ε i z) = fun b => A ε b 0 :=
      funext fun b => (first_column L ε i z (h ε) hn b).symm
    rw [he]
    have hdiag : (!![1,0;0,c ε] : P57Matrix ℂ).mulVec (fun b => A ε b 0) =
        ![B₀ ε,V ε] := by
      funext b
      fin_cases b <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,B₀,V]
    change finiteSourceState L ε j (w ε) - (!![1,0;0,c ε] : P57Matrix ℂ).mulVec
      (fun b => A ε b 0) = r ε
    rw [hdiag]
    funext b
    fin_cases b <;> rfl
  have hRawSlot (b : Fin 2) : (fun ε => finiteSourceOpticalDefect L ε i j z b) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => r ε b) := hRawRel.mono fun ε hε => congrFun hε b
  have hLo (b : Fin 2) : jetTrunc N (fun ε => r ε b) = 0 :=
    (hJC.1.2.1 N (hRawSlot b)).symm.trans (hcheck b)
  have hB00 : B₀ 0 = 1 := by
    have he := congrArg (residue N) (hLo 0)
    rw [hRes] at he
    have hEq : S 0 - B₀ 0 = 0 := by simpa [r] using he
    exact (sub_eq_zero.mp hEq).symm.trans hS0
  have hDomO : IsOpen (R.rayDomain i z) := by rw [hDom]; exact isOpen_ball
  have hTg : ∀ᶠ ε in 𝓝 (0 : ℂ), h ε ∈ R.rayDomain i z :=
    hτA.continuousAt.eventually_mem (hDomO.mem_nhds hτ0)
  have hEv : ∀ᶠ ε in 𝓝 (0 : ℂ), c ε ≠ 0 ∧ h ε ∈ R'.rayDomain i z ∧
      S ε ≠ 0 ∧ B₀ ε ≠ 0 := by
    have hSn : S 0 ≠ 0 := by rw [hS0]; exact one_ne_zero
    have hBn : B₀ 0 ≠ 0 := by rw [hB00]; exact one_ne_zero
    have hSa : AnalyticAt ℂ S 0 := hSj 0
    filter_upwards [hcA.continuousAt.eventually_ne hcn,hTg,hSa.continuousAt.eventually_ne hSn,
      hB0A.continuousAt.eventually_ne hBn] with ε he ht hs hb
    exact ⟨he,ht,hs,hb⟩
  have hOpenJ : IsOpen (C.chart j) := by
    rw [← (hGraph.1.2.2.1 j).1]
    exact (hGraph.1.2.1 j j).1
  have hTarget : ∀ᶠ ε in 𝓝 (0 : ℂ),
      let u := finiteSourceState L ε j (w ε)
      let τ := h5TrialTargetClock C R ε i j z
      deriv τ 0 = (u 0)⁻¹ ^ 2 ∧ deriv (deriv τ) 0 = -2 * u 1 * (u 0)⁻¹ ^ 3 := by
    filter_upwards [hEv,hwA.continuousAt.eventually_mem (hOpenJ.mem_nhds hwChart)] with ε he hw
    -- The eventual ODE at each fixed label is used to obtain its coefficients.
    -- The resulting polynomial identities can then be evaluated at w ε.
    have hRawFixed := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j (w ε) hw
    have hFixedAn (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ) (b d : Fin 2) :
        AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 j v.2 (w ε) b d) (0,t) :=
      ((hAn.2.2.2.1 j (w ε) (Or.inl hw) t (by rwa [hDom])).2.2.1 b d)
    obtain ⟨hI,hRows,hL,hZ⟩ := target_poly_initial hJC R j (w ε) ε
      (mem_ball_self hRho) hRawFixed hFixedAn
    have hτ := target_ratio_derivatives isOpen_ball (mem_ball_self hRho) hI hRows hL hZ
      (h5TrialState L ε j (w ε))
    have hUnit : ((h5TrialState L ε j (w ε)).1 : ℂ) = finiteSourceState L ε j (w ε) 0 := by
      have hn : finiteSourceState L ε j (w ε) 0 ≠ 0 := he.2.2.1
      simp only [h5TrialState, dite_eq_left hn, Units.val_mk0]
    have hTime1 : deriv (h5TrialTargetClock C R ε i j z) 0 =
        ((h5TrialState L ε j (w ε)).1 : ℂ)⁻¹ ^ 2 := hτ.1
    have hTime2 : deriv (deriv (h5TrialTargetClock C R ε i j z)) 0 =
        -2 * (h5TrialState L ε j (w ε)).2 * ((h5TrialState L ε j (w ε)).1 : ℂ)⁻¹ ^ 3 := hτ.2
    rw [hUnit] at hTime1 hTime2
    exact ⟨hTime1,hTime2⟩
  have hMismatch : ∀ᶠ ε in 𝓝 (0 : ℂ),
      h5TrialClockMismatch C R ε i j z =
        ![(S ε)⁻¹ ^ 2 - (B₀ ε)⁻¹ ^ 2, -2 * J ε * (S ε)⁻¹ ^ 3 + 2 * V ε * (B₀ ε)⁻¹ ^ 3] := by
    filter_upwards [hEv,hEvClock,hEvFund,hTarget] with ε hv he hf htar
    obtain ⟨hcn',ht,_,hb⟩ := hv
    have ht' : h ε ∈ ball (0 : ℂ) ρ := by
      change h ε ∈ R.rayDomain i z at ht
      rwa [hDom] at ht
    have hτd (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ) (hn : h5TrialClockColumns L ε i z t 0 0 ≠ 0) :
        HasDerivAt (h5TrialProvisionalClock L ε i z)
          (((h5TrialClockColumns L ε i z t) 0 0)⁻¹ ^ 2) t := by
      apply he.2.2.2.2 t _ hn
      change t ∈ R.rayDomain i z
      rwa [hDom]
    have heq := clock_hit_derivatives hf (p57Frame (h5TrialState L ε i z))
      (h ε) (c ε) ht' hcn' (h5TrialProvisionalClock L ε i z) hτd hb
    have hd1 : deriv (h5TrialClockAtHit C R ε i j z) 0 = (B₀ ε)⁻¹ ^ 2 := heq.1
    have hd2 : deriv (deriv (h5TrialClockAtHit C R ε i j z)) 0 =
        -2 * V ε * (B₀ ε)⁻¹ ^ 3 := heq.2
    change ![deriv (h5TrialTargetClock C R ε i j z) 0 - deriv (h5TrialClockAtHit C R ε i j z) 0,
      deriv (deriv (h5TrialTargetClock C R ε i j z)) 0 -
        deriv (deriv (h5TrialClockAtHit C R ε i j z)) 0] = _
    have hdj1 : deriv (h5TrialTargetClock C R ε i j z) 0 = (S ε)⁻¹ ^ 2 := htar.1
    have hdj2 : deriv (deriv (h5TrialTargetClock C R ε i j z)) 0 = -2 * J ε * (S ε)⁻¹ ^ 3 := htar.2
    rw [hd1,hd2,hdj1,hdj2]
    funext b
    fin_cases b <;> simp
  refine ⟨fun b => ⟨hLanding b,(hVel b).symm⟩,hEv,?_,hTarget,?_⟩
  · intro y hy t ht b d
    exact ((hFund hTrial j y hy t ht).2.2.2 b d).2
  intro b
  obtain ⟨hLow,hHigh⟩ := mismatch_coefficients hJC N (fun ε => h5TrialClockMismatch C R ε i j z)
    (hSj 0) (hSj 1) hB0A hVA hS0 hB00 hJ0 hMismatch (hLo 0) (hLo 1) b
  refine ⟨hLow,hHigh.trans ?_⟩
  unfold trialActualDefectAtOrder ampTaylorCoeff
  rw [(hRawSlot b).iteratedDeriv_eq]
  rfl

theorem S_h_5_trial_clock_correction_v1_v1
    (hProv : T_h_5_trial_provisional_clock_v1) (hFund : T_h_5_trial_joint_fundamental_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1)
    (hMult : T_5_7_strict_contact_multiplier_v1) (hJC : T_5_ft14_step_jet_calculus_v1)
    (hRes : T_6_jet_trunc_residue) (hOv : T_5_weighted_overlap)
    (hFlat : T_5_ft13_flat_normal_v1) :
    T_h_5_trial_clock_correction_v1 := by
  intro k P a E N p hTrial C R R' L
  have hEdge := edge_clock hProv hFund hD9 hMult hJC hRes hFlat P a E N p hTrial
  refine ⟨hEdge,?_⟩
  obtain ⟨rpt,rdir,ρ,r,d,hH,_,_,hCorrection⟩ := hTrial
  have hFin := hH.2.1.1
  have hr := hH.2.2.2.2.2.2.2.1
  obtain ⟨δ,hδ,hTube⟩ := hH.2.2.2.2.2.2.2.2
  have hEq (m : ℕ) : h5TrialClockCochain C R r m = trialActualDefectCochain N R' m := by
    funext s t q
    by_cases hq : q ∈ p1p1Overlap r s t
    · simp only [h5TrialClockCochain,ite_eq_left hq]
      apply h5SpatialHomogeneous_congr
      have hz := h5ZeroSky_in_overlap hOv hFin hr hδ hTube s t hq
      have hNear := (h5_trialFlatSkyPoint_continuous t (p1p1Coord s t q)).continuousAt.eventually_mem
        ((hFin.2.1 (trialK5Chart t) (trialK5Chart s)).1.mem_nhds hz)
      filter_upwards [hNear] with x hx
      let i := trialK5Chart t
      let j := trialK5Chart s
      let z := trialFlatSkyPoint t (p1p1Coord s t q) x
      have he := (hEdge i j z hx).2.2.2.2
      change (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z 0) (N+1) +
          (ft2Sign j * x (wPivot s)) *
            ((-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z 1) (N+1)) =
        trialActualDefectAtOrder N R' i j z 0 +
          (ft2Sign j * x (wPivot s)) * trialActualDefectAtOrder N R' i j z 1
      rw [(he 0).2,(he 1).2]
    · simp only [h5TrialClockCochain,ite_eq_right hq]
      rfl
  have hD9eq : ∀ m, h5D9Cochain C R r m = trialActualDefectCochain N R' m := hD9.2.2.1 hH
  refine ⟨r,hr,fun m => ⟨hEq m,(hEq m).trans (hD9eq m).symm⟩,?_⟩
  have hFun : h5TrialClockCochain C R r = trialActualDefectCochain N R' :=
    funext hEq
  rw [hFun]
  exact hCorrection

end ProjectiveTwistorEinsteinGerms.Cards
end
