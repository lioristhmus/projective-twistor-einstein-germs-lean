module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_axis_change_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_axis_scale (q : H3ModQ) (t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q 1).1, t • (h1ChosenStraighteningAxisV1 q 1).2) =
      h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [h1ChosenStraighteningAxisV1]

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private theorem chosen_axis_analytic (q : H3ModQ) :
    AnalyticAt ℂ (fun z => h1ChosenStraighteningAxisV1 z 1) q := by
  change AnalyticAt ℂ (fun z : H3ModQ => (![0, z 0, z 1], ![(1 : ℂ), 0, 0])) q
  refine AnalyticAt.prod ?_ analyticAt_const
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q

private lemma unshifted_root_square (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    let χ : H3ModQ → H3ModQ := fun w =>
      let p := p1p1Coord σ τ (w 0, w 1)
      ![p.1, p.2]
    (h4P1RootTrans σ τ (q 0, q 1)) ^ 2 =
      fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
      fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0] := by
  intro χ
  have h1d : ∀ (a b : Bool) (z : ℂ), (a ≠ b → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) ^ 2 =
      if a = b then 1 else -(z ^ 2)⁻¹ := by
    intro a b z hab
    cases a <;> cases b <;> simp [h4P1Phase]
    · rw [mul_pow, Complex.I_sq]; ring
    · field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hd0 : HasFDerivAt (fun w : H3ModQ => χ w 0)
      ((if σ.1 = τ.1 then (1 : ℂ) else -(q 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) q := by
    by_cases h : σ.1 = τ.1
    · have heq : (fun w : H3ModQ => χ w 0) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 0) = fun w => (w 0)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h1 h)).comp_hasFDerivAt q
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun w : H3ModQ => χ w 1)
      ((if σ.2 = τ.2 then (1 : ℂ) else -(q 1 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
    by_cases h : σ.2 = τ.2
    · have heq : (fun w : H3ModQ => χ w 1) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte, one_smul]; exact ContinuousLinearMap.hasFDerivAt _
    · have heq : (fun w : H3ModQ => χ w 1) = fun w => (w 1)⁻¹ :=
        funext fun w => by simp [χ, p1p1Coord, p1FactorCoord, h]
      rw [heq]; simp only [h, ↓reduceIte]
      exact (hasDerivAt_inv (h2 h)).comp_hasFDerivAt q
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt
  rw [hd0.fderiv, hd1.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    mul_one, mul_zero, sub_zero, h4P1RootTrans, mul_pow, h1d σ.1 τ.1 (q 0) h1, h1d σ.2 τ.2 (q 1) h2]


private theorem angular_analytic (β σ : P1P1Chart) (q : H3ModQ)
    (h₁ : β.1 ≠ σ.1 → q 0 ≠ 0) (h₂ : β.2 ≠ σ.2 → q 1 ≠ 0) :
    AnalyticAt ℂ (fun z : H3ModQ => let w := p1p1Coord β σ (z 0,z 1); (![w.1,w.2] : H3ModQ)) q := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · have H : AnalyticAt ℂ (fun z : H3ModQ => z 0) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q
    change AnalyticAt ℂ (fun z : H3ModQ => if β.1 = σ.1 then z 0 else (z 0)⁻¹) q
    by_cases h : β.1 = σ.1
    · simpa only [h,↓reduceIte] using H
    · have Hi : AnalyticAt ℂ (fun z : H3ModQ => (z 0)⁻¹) q := H.inv (h₁ h)
      simpa only [h,↓reduceIte] using Hi
  · have H : AnalyticAt ℂ (fun z : H3ModQ => z 1) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q
    change AnalyticAt ℂ (fun z : H3ModQ => if β.2 = σ.2 then z 1 else (z 1)⁻¹) q
    by_cases h : β.2 = σ.2
    · simpa only [h,↓reduceIte] using H
    · have Hi : AnalyticAt ℂ (fun z : H3ModQ => (z 1)⁻¹) q := H.inv (h₂ h)
      simpa only [h,↓reduceIte] using Hi

private theorem angular_other_nonzero (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    (σ.1 ≠ β.1 → (p1p1Coord β σ z).1 ≠ 0) ∧
    (σ.2 ≠ β.2 → (p1p1Coord β σ z).2 ≠ 0) :=
  ⟨fun h => by simpa only [p1p1Coord,p1FactorCoord,Ne.symm h,↓reduceIte] using inv_ne_zero (h₁ h.symm),
   fun h => by simpa only [p1p1Coord,p1FactorCoord,Ne.symm h,↓reduceIte] using inv_ne_zero (h₂ h.symm)⟩

private theorem angular_inv (β σ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ β (p1p1Coord β σ z) = z := by
  refine Prod.ext ?_ ?_
  · by_cases h : β.1 = σ.1 <;> simp [p1p1Coord,p1FactorCoord,h,eq_comm]
  · by_cases h : β.2 = σ.2 <;> simp [p1p1Coord,p1FactorCoord,h,eq_comm]

private theorem root_analytic (β σ : P1P1Chart) (q : H3ModQ)
    (h₁ : β.1 ≠ σ.1 → q 0 ≠ 0) (h₂ : β.2 ≠ σ.2 → q 1 ≠ 0) :
    AnalyticAt ℂ (fun z : H3ModQ => h4P1RootTrans β σ (z 0,z 1)) q := by
  have hF (i : Fin 2) (s t : Bool) (h : s ≠ t → q i ≠ 0) :
      AnalyticAt ℂ (fun z : H3ModQ => if s = t then 1 else (h4P1Phase s / h4P1Phase t) * (z i)⁻¹) q := by
    by_cases he : s = t
    · simpa only [he,↓reduceIte] using (analyticAt_const (v := (1 : ℂ)) (x := q))
    · have Hz : AnalyticAt ℂ (fun z : H3ModQ => z i) q :=
        (ContinuousLinearMap.proj (R := ℂ) i : H3ModQ →L[ℂ] ℂ).analyticAt q
      have Hzi : AnalyticAt ℂ (fun z : H3ModQ => (z i)⁻¹) q := Hz.inv (h he)
      have Hp : AnalyticAt ℂ (fun z : H3ModQ => (h4P1Phase s / h4P1Phase t) * (z i)⁻¹) q :=
        analyticAt_const.mul Hzi
      simpa only [he,↓reduceIte] using Hp
  exact (hF 0 β.1 σ.1 h₁).mul (hF 1 β.2 σ.2 h₂)

private theorem root_nonzero (β σ : P1P1Chart) (q : H3ModQ)
    (h₁ : β.1 ≠ σ.1 → q 0 ≠ 0) (h₂ : β.2 ≠ σ.2 → q 1 ≠ 0) :
    h4P1RootTrans β σ (q 0,q 1) ≠ 0 := by
  have hPhase (b : Bool) : h4P1Phase b ≠ 0 := by cases b <;> simp [h4P1Phase,Complex.I_ne_zero]
  have hF (i : Fin 2) (s t : Bool) (h : s ≠ t → q i ≠ 0) :
      (if s = t then 1 else (h4P1Phase s / h4P1Phase t) * (q i)⁻¹) ≠ 0 := by
    by_cases he : s = t
    · simp [he]
    · simpa only [he,↓reduceIte] using mul_ne_zero (div_ne_zero (hPhase s) (hPhase t)) (inv_ne_zero (h he))
  exact mul_ne_zero (hF 0 β.1 σ.1 h₁) (hF 1 β.2 σ.2 h₂)

private theorem atlas_same_read {ι : Type} {U : ι → Set P9Pt} {OY : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U OY φ)
    {p p' : ι × P9Pt} {i : ι} (hs : AtlasSame OY φ p p') (hp : AtlasInChart OY p i) :
    atlasCoord φ p i = atlasCoord φ p' i := by
  have hBack : φ p'.1 p.1 p'.2 = p.2 := by
    rw [← hs.2]
    exact hAt.2.2.2.2.2.1 p.1 p'.1 p.2 hs.1
  have hOpp : p'.2 ∈ OY p'.1 p.1 := hs.2 ▸ hAt.2.2.2.2.1 p.1 p'.1 hs.1
  have he := hAt.2.2.2.2.2.2.1 p'.1 p.1 i p'.2 hOpp
    (hBack.symm ▸ (show p.2 ∈ OY p.1 i from hp))
  change φ p.1 i p.2 = φ p'.1 i p'.2
  simpa only [hBack] using he.2

private theorem same_chart_parameters (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    P1P1Same β.1 β.2 z σ.1 σ.2 (p1p1Coord β σ z) := by
  refine ⟨?_,?_⟩
  · by_cases h : β.1 = σ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₁ h,by simp [p1p1Coord,p1FactorCoord,h]⟩
  · by_cases h : β.2 = σ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₂ h,by simp [p1p1Coord,p1FactorCoord,h]⟩

private theorem central_lift_axis (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (q : H3ModQ) (t : ℂ) (_ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (h1ChosenStraighteningAxisV1 q t) =
      f1ContactToPhase (h2ToP9Pt (J (0,q,0))) ((d (0,q,0))⁻¹*t) := by
  have hContact :
      p9ToH2Pt (f1PhaseToContact (h1ChosenStraighteningAxisV1 q t)) = (0,q,0) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [h1ChosenStraighteningAxisV1,p9ToH2Pt,f1PhaseToContact]
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,hContact]
  rfl

set_option maxHeartbeats 1200000 in
theorem S_h_4c2c_initial_actual_sky_axis_change_v1_point_v4_v1
    (hInvert : T_h_4c2b_invert_chosen_straight_v1) :
    T_h_4c2c_initial_actual_sky_axis_change_v1_point_v4 := by
  intro ι Lam O hO x₀ hLocal β u₀ i G U X Q hU hUc hCenter hn₁ hn₂ σ q₀ χ χInv j J
    V rZ rTh s straight iso isoInv hChosen
  obtain ⟨W₀,hW₀,_,_,hAt⟩ := hLocal
  obtain ⟨hSky,_,hStd,_⟩ := hAt x₀ (mem_of_mem_nhds hW₀)
  obtain ⟨_,_,_,_,hSec,_,_,_,_,_,_,_,hCal⟩ := hO
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  obtain ⟨V',ρZ,ρTh,Y,sInv,straightInv,hV'V,hρZ,hρTh,hV',hPre,hq₀,hZ,hΘ,hDom,hY,hYc,hYO,
    _,hsA,hsIA,hsY,hsIT,hsL,hsR,hsScale,hsIScale,_,hsAxis,hsOp,hsIOp,hsOL,hsOR,_⟩ :=
    hInvert (fun i => (hSec i).1) hStd i q₀ V rZ rTh s straight iso isoInv hChosen
  let P_s : H1ChosenStraighteningPhaseInverseV1 V' ρZ ρTh s :=
    ⟨Y,sInv,hY,hYc,hsIA,hsY,hsIT,hsL,hsR,hsIScale⟩
  let K_s : H1ChosenStraighteningOperatorInverseV1 P_s straight :=
    ⟨straightInv,hsOp,hsIOp,hsOL,hsOR⟩
  let ell := fun w => (s (h1ChosenStraighteningAxisV1 w 1)).2 0
  let omega := fun q => (G.d (0,q,0) * ell (χ q))⁻¹
  let yS := fun w : H3ModQ => atlasCoord O.phiY (O.Q x₀ σ.1 σ.2 (w 0,w 1)) i
  have hsAll (w : H3ModQ) (hw : w ∈ V') (t : ℂ) (ht : t ≠ 0) :
      s (h1ChosenStraighteningAxisV1 w t) = f1ContactToPhase (yS w) (t * ell w) ∧ ell w ≠ 0 := by
    have h1 := chosen_axis_mem hw hZ hΘ one_ne_zero
    obtain ⟨v,hv,h1eq⟩ := hsAxis _ h1
    change s (h1ChosenStraighteningAxisV1 w 1) = f1ContactToPhase (yS w) v at h1eq
    have hEll : ell w = v := congrArg (fun pt : F1PhasePt => pt.2 0) h1eq
    refine ⟨?_,hEll.symm ▸ hv⟩
    rw [← chosen_axis_scale,hsScale _ h1.1 t ht,h1eq,chosen_contact_scale,hEll]
  have hEllA : AnalyticOnNhd ℂ ell V' := by
    intro w hw
    let pr : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    exact AnalyticAt.comp (f := fun z : H3ModQ => s (h1ChosenStraighteningAxisV1 z 1))
      (g := pr) (pr.analyticAt _) (AnalyticAt.comp (f := fun z : H3ModQ => h1ChosenStraighteningAxisV1 z 1)
        (g := s) (hsA _ (chosen_axis_mem hw hZ hΘ one_ne_zero).1) (chosen_axis_analytic w))
  let Adm := {q : H3ModQ | (β.1 ≠ σ.1 → (q+u₀) 0 ≠ 0) ∧ (β.2 ≠ σ.2 → (q+u₀) 1 ≠ 0)}
  have hAdm : IsOpen Adm := by
    let A := fun k : Fin 2 => {q : H3ModQ | (q+u₀) k ≠ 0}
    have hA (k : Fin 2) : IsOpen (A k) :=
      isOpen_ne.preimage ((continuous_apply k).comp (continuous_id.add continuous_const))
    classical
    have hAc (v w : Bool) (k : Fin 2) : IsOpen {q : H3ModQ | v ≠ w → (q+u₀) k ≠ 0} := by
      by_cases hw : v = w
      · have he : {q : H3ModQ | v ≠ w → (q+u₀) k ≠ 0} = univ := by simp [hw]
        rw [he]; exact isOpen_univ
      · have he : {q : H3ModQ | v ≠ w → (q+u₀) k ≠ 0} = A k := by
          ext q; exact ⟨fun hh => hh hw,fun hh _ => hh⟩
        rw [he]; exact hA k
    exact (hAc β.1 σ.1 0).inter (hAc β.2 σ.2 1)
  have hAdm₀ : (0 : H3ModQ) ∈ Adm := by
    change (β.1 ≠ σ.1 → (0+u₀) 0 ≠ 0) ∧ (β.2 ≠ σ.2 → (0+u₀) 1 ≠ 0)
    rw [zero_add]
    exact ⟨hn₁,hn₂⟩
  have hχA : AnalyticOnNhd ℂ χ Adm := by
    intro q hq
    exact AnalyticAt.comp (f := fun z : H3ModQ => z+u₀)
      (angular_analytic β σ (q+u₀) hq.1 hq.2) (analyticAt_id.add analyticAt_const)
  have hχ₀ : χ 0 = ![q₀.1,q₀.2] := by simp [χ,q₀]
  have hV'pre : IsOpen (Adm ∩ χ ⁻¹' V') :=
    hχA.continuousOn.isOpen_inter_preimage hAdm hV'
  have hV'0 : (0 : H3ModQ) ∈ Adm ∩ χ ⁻¹' V' := ⟨hAdm₀,by change χ 0 ∈ V'; rwa [hχ₀]⟩
  let Ax := (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) ⁻¹' U
  have hAxo : IsOpen Ax := hU.preimage (continuous_iff_continuousAt.mpr fun q => (chosen_axis_analytic q).continuousAt)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp
    (((hV'pre.inter G.open_new).inter hAxo).mem_nhds ⟨⟨hV'0,G.center_new⟩,hCenter⟩)
  let V_c := ball (0 : H3ModQ) r
  have hχV : MapsTo χ V_c V' := fun _ hq => (hrsub hq).1.1.2
  have hVAdm : V_c ⊆ Adm := fun _ hq => (hrsub hq).1.1.1
  have hVcG : V_c ⊆ G.VNew := fun _ hq => (hrsub hq).1.2
  have hInvA : AnalyticOnNhd ℂ χInv (χ '' V_c) := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := hw
    have hN := angular_other_nonzero β σ ((q+u₀) 0,(q+u₀) 1) (hVAdm hq).1 (hVAdm hq).2
    have H := angular_analytic σ β (χ q) hN.1 hN.2
    exact H.sub analyticAt_const
  have hG0 (q : H3ModQ) (hq : q ∈ V_c) :
      (0,q,0) ∈ G.CNew ∧
        G.J (0,q,0) = p9ToH2Pt (atlasCoord O.phiY (O.Q x₀ β.1 β.2 ((q+u₀) 0,(q+u₀) 1)) i) := by
    have hEq : (fun w : H3ModQ => G.f (x₀,w)) =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (G.open_new.mem_nhds (hVcG hq)) fun w hw => (G.flat w hw).1
    have hD0 : fderiv ℂ (fun w : H3ModQ => G.f (x₀,w)) q = 0 := by
      rw [hEq.fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    have hG := (G.graph x₀ G.center_W q (hVcG hq)).2.2
    rw [(G.flat q (hVcG hq)).1,hD0,(G.flat q (hVcG hq)).2] at hG
    have hZero : (fun k : Fin 2 => -((0 : H3ModQ →L[ℂ] ℂ) (Pi.single k 1))) = (0 : H3ModQ) := by
      funext k; simp
    rw [hZero] at hG
    exact ⟨hG.1,hG.2.2⟩
  have hJact (q : H3ModQ) (hq : q ∈ V_c) : h2ToP9Pt (G.J (0,q,0)) = yS (χ q) := by
    rw [(hG0 q hq).2]
    have hh (z : P9Pt) : h2ToP9Pt (p9ToH2Pt z) = z := by
      funext i; fin_cases i <;> rfl
    rw [hh]
    have hv := (G.visible x₀ G.center_W (G.U (x₀,q)) (G.graph x₀ G.center_W q (hVcG hq)).1).1
    rw [(G.flat q (hVcG hq)).2] at hv
    have hEq := hSky.1 β.1 β.2 ((q+u₀) 0,(q+u₀) 1) σ.1 σ.2 _
      (same_chart_parameters β σ ((q+u₀) 0,(q+u₀) 1) (hVAdm hq).1 (hVAdm hq).2)
    exact atlas_same_read hAtlas hEq hv
  have hΩA : AnalyticOnNhd ℂ omega V_c := by
    intro q hq
    have hD := AnalyticAt.comp (f := fun z : H3ModQ => ((0 : ℂ),z,(0 : H3ModQ)))
      (G.d_analytic _ (hG0 q hq).1) (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    have hE : AnalyticAt ℂ (fun z => ell (χ z)) q := AnalyticAt.comp (f := χ) (g := ell)
      (hEllA _ (hχV hq)) (hχA _ (hVAdm hq))
    exact (hD.mul hE).inv (mul_ne_zero (G.contact _ (hG0 q hq).1).1 (hsAll _ (hχV hq) 1 one_ne_zero).2)
  have hJA : AnalyticOnNhd ℂ J V_c := by
    intro q hq
    exact AnalyticAt.comp (f := fun w : H3ModQ => w+u₀)
      (root_analytic β σ (q+u₀) (hVAdm hq).1 (hVAdm hq).2) (analyticAt_id.add analyticAt_const)
  have hsquare (q : H3ModQ) (hq : q ∈ V_c) :
      J q ^ 2 =
        (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
         fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0]) := by
    let c := fun z : H3ModQ => let p := p1p1Coord β σ (z 0,z 1); (![p.1,p.2] : H3ModQ)
    have han := angular_analytic β σ (q+u₀) (hVAdm hq).1 (hVAdm hq).2
    have hp (k : Fin 2) : DifferentiableAt ℂ (fun z => c z k) (q+u₀) := by
      let pr : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj k
      exact pr.differentiableAt.comp (q+u₀) han.differentiableAt
    have hcomp (k : Fin 2) : fderiv ℂ (fun w => χ w k) q = fderiv ℂ (fun z => c z k) (q+u₀) := by
      have hd : HasFDerivAt (fun w => χ w k) (fderiv ℂ (fun z => c z k) (q+u₀)) q := by
        have hShift : HasFDerivAt (fun z : H3ModQ => z + u₀) (ContinuousLinearMap.id ℂ H3ModQ) q :=
          (hasFDerivAt_id (𝕜 := ℂ) q).add_const u₀
        have he := (hp k).hasFDerivAt.comp q hShift
        rw [ContinuousLinearMap.comp_id] at he
        exact he
      exact hd.fderiv
    rw [hcomp 0,hcomp 1]
    exact unshifted_root_square β σ (q+u₀) (hVAdm hq).1 (hVAdm hq).2
  refine ⟨V',ρZ,ρTh,P_s,K_s,r,hV',hPre,hV'V,hρZ,hρTh,hZ,hΘ,hr,hq₀,hYO,hDom,
    hχV,hχA.mono hVAdm,hInvA,hEllA,fun w hw => (hsAll w hw 1 one_ne_zero).2,hΩA,hJA,?_,?_⟩
  · intro q hq
    have hN := (hG0 q hq).1
    have hE := (hsAll _ (hχV hq) 1 one_ne_zero).2
    have hD := (G.contact _ hN).1
    refine ⟨hN,?_,inv_ne_zero (mul_ne_zero hD hE),root_nonzero β σ (q+u₀) (hVAdm hq).1 (hVAdm hq).2,hsquare q hq⟩
    change (![ (p1p1Coord σ β (p1p1Coord β σ ((q+u₀) 0,(q+u₀) 1))).1,
      (p1p1Coord σ β (p1p1Coord β σ ((q+u₀) 0,(q+u₀) 1))).2] : H3ModQ) - u₀ = q
    rw [angular_inv]
    have hQ : (![ (q+u₀) 0,(q+u₀) 1] : H3ModQ) = q+u₀ := by funext j; fin_cases j <;> rfl
    rw [hQ,add_sub_cancel_right]
  · intro q hq t ht
    let a := h1ChosenStraighteningAxisV1 q t
    let b := h1ChosenStraighteningAxisV1 (χ q) (omega q*t)
    have hD := (G.contact _ (hG0 q hq).1).1
    have hE := (hsAll _ (hχV hq) 1 one_ne_zero).2
    have hω : omega q ≠ 0 := inv_ne_zero (mul_ne_zero hD hE)
    have ha : a ∈ U := by
      have h := hUc _ (hrsub hq).2 t ht
      rwa [chosen_axis_scale] at h
    have hb : b ∈ h3Tube V' ρZ ρTh := (chosen_axis_mem (hχV hq) hZ hΘ (mul_ne_zero hω ht)).1
    have hsB : s b = j a := by
      change s (h1ChosenStraighteningAxisV1 (χ q) (omega q*t)) =
        h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 q t)
      rw [(hsAll _ (hχV hq) _ (mul_ne_zero hω ht)).1,central_lift_axis G.J G.d q t ht,hJact q hq]
      unfold omega
      congr 1
      field_simp [hD,hE]
    have hjY : j a ∈ P_s.U := by rw [← hsB]; exact hsY hb
    refine ⟨ha,hb,⟨Q.forward_maps ha,hjY⟩,hsB,?_,?_⟩
    · rw [← hsB]; exact hsL _ hb
    · rw [hsB]; exact Q.left_phase ha

end ProjectiveTwistorEinsteinGerms.Cards
