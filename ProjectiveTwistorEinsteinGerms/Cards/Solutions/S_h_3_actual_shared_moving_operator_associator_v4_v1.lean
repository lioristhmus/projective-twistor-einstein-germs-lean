module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_shared_moving_operator_associator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
  ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology BigOperators Matrix

private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private abbrev contactScale (y : H2ContactPt) (t : ℂ) : F1PhasePt :=
  f1ContactToPhase (h2ToP9Pt y) t

private def phaseWindow (D : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ contactProjection ⁻¹' D

private def contactFoot (U : Set F1PhasePt) : Set H2ContactPt :=
  (fun y => contactScale y 1) ⁻¹' U

private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext k; fin_cases k <;> rfl)

private theorem p9_contact_inverse (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem contact_phase_inverse (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem phase_reconstruct (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    contactScale (contactProjection q) (q.2 0) = q := by
  simp only [contactScale, contactProjection, p9_contact_inverse]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> rfl
  · have ht : q.2 0 ≠ 0 := hq
    fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ht]

private theorem continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private theorem continuous_p9_h2 : Continuous p9ToH2Pt :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun k => by fin_cases k <;> exact continuous_apply _).prodMk
      (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _))

private theorem continuous_contact_scale (t : ℂ) : Continuous (fun y => contactScale y t) := by
  have h (k : Fin 5) : Continuous (fun y => h2ToP9Pt y k) :=
    (continuous_apply k).comp continuous_h2_p9
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    fin_cases k
    · exact h 0
    · exact h 1
    · exact h 4
  · exact continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact continuous_const.mul (h 2)
      · exact continuous_const.mul (h 3)

private theorem projection_continuous {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ContinuousAt contactProjection q := by
  have hy (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.1 k) q :=
    ((continuous_apply k).comp continuous_fst).continuousAt
  have hp (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.2 k) q :=
    ((continuous_apply k).comp continuous_snd).continuousAt
  have h : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hq
    · exact (hp 2).div (hp 0) hq
    · exact hy 2
  exact continuous_p9_h2.continuousAt.comp h

private theorem phase_window_spec {D : Set H2ContactPt} (hD : IsOpen D) :
    IsOpen (phaseWindow D) ∧ f1IsConic (phaseWindow D) ∧ phaseWindow D ⊆ f1ConicSector := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn contactProjection f1ConicSector := fun _ hq =>
    (projection_continuous hq).continuousWithinAt
  exact ⟨hπ.isOpen_inter_preimage hs hD, by
      intro q hq c hc
      refine ⟨mul_ne_zero hc hq.1,?_⟩
      have he : f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
        funext k
        fin_cases k <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
      change p9ToH2Pt (f1PhaseToContact (q.1,c • q.2)) ∈ D
      rw [he]
      exact hq.2, fun _ hq => hq.1⟩

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

private theorem lift_eval (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (contactScale y t) = contactScale (J y) ((d y)⁻¹*t) := by
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,
    contact_phase_inverse _ ht,contact_contact_inverse]
  rfl

private theorem lift_left {A : Set H2ContactPt} {J Inv : H2ContactPt → H2ContactPt}
    {d e : H2ContactPt → ℂ} (hI : LeftInvOn Inv J A) (hd : ∀ y ∈ A, d y ≠ 0)
    (hm : ∀ y ∈ A, e (J y) * d y = 1) :
    LeftInvOn (h4CentralContactLiftV1 Inv e) (h4CentralContactLiftV1 J d) (phaseWindow A) := by
  intro p hp
  have hp' := phase_reconstruct p hp.1
  have hdn := hd _ hp.2
  have hs := mul_ne_zero (inv_ne_zero hdn) (show p.2 0 ≠ 0 from hp.1)
  have he : e (J (contactProjection p)) ≠ 0 := by
    intro hzero
    have h := hm (contactProjection p) hp.2
    rw [hzero,zero_mul] at h
    exact zero_ne_one h
  have h := hm (contactProjection p) hp.2
  have hmul : (e (J (contactProjection p)))⁻¹ * ((d (contactProjection p))⁻¹*p.2 0) = p.2 0 := by
    field_simp [he,hdn]
    rw [h,one_mul]
  calc
    _ = h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d (contactScale (contactProjection p) (p.2 0))) :=
      congrArg (fun z => h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d z)) hp'.symm
    _ = _ := by rw [lift_eval J d _ hp.1,lift_eval Inv e _ hs,hI hp.2,hmul,hp']

private theorem lift_preimage {A : Set H2ContactPt} {B : Set F1PhasePt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hcB : f1IsConic B)
    (hJ : ContinuousOn J A) (hd : ContinuousOn d A) (hn : ∀ y ∈ A, d y ≠ 0) :
    IsOpen (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) ∧
      f1IsConic (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) := by
  have hWindow := phase_window_spec hA
  have hCont : ContinuousOn (h4CentralContactLiftV1 J d) (phaseWindow A) := by
    intro p hp
    have hJn : ContinuousAt J (contactProjection p) :=
      (hJ _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have hdn : ContinuousAt d (contactProjection p) :=
      (hd _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have h := (continuous_h2_p9.continuousAt.comp (hJn.comp (projection_continuous hp.1)))
    have ht : ContinuousAt (fun w : F1PhasePt => ((d (contactProjection w))⁻¹ * w.2 0)) p :=
      ((hdn.comp (projection_continuous hp.1)).inv₀ (hn _ hp.2)).mul
        (((continuous_apply 0).comp continuous_snd).continuousAt)
    have hy (k : Fin 5) : ContinuousAt (fun w : F1PhasePt => h2ToP9Pt (J (contactProjection w)) k) p :=
      ((continuous_apply k).continuousAt.comp h)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro k
      fin_cases k
      · exact hy 0
      · exact hy 1
      · exact hy 4
    · exact continuousAt_pi.mpr fun k => by
        fin_cases k
        · exact ht
        · exact ht.mul (hy 2)
        · exact ht.mul (hy 3)
  refine ⟨hCont.isOpen_inter_preimage hWindow.1 hB,?_⟩
  intro p hp c hc
  have hs : f1PhaseToContact (p.1,c • p.2) = f1PhaseToContact p := by
    funext k
    fin_cases k <;> simp [f1PhaseToContact,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]
  have he : h4CentralContactLiftV1 J d (p.1,c • p.2) =
      ((h4CentralContactLiftV1 J d p).1,c • (h4CentralContactLiftV1 J d p).2) := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [h4CentralContactLiftV1,f1ContactSymplect,hs]
      rfl
    · fin_cases k <;>
        simp [h4CentralContactLiftV1,f1ContactSymplect,hs,f1ContactToPhase,Pi.smul_apply,smul_eq_mul] <;> ring
  refine ⟨hWindow.2.1 _ hp.1 c hc,?_⟩
  change h4CentralContactLiftV1 J d (p.1,c • p.2) ∈ B
  rw [he]
  exact hcB _ hp.2 c hc

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_edge_properties {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    let w := contactFoot (O.OOp i j)
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let b := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let e := O.cY j i ∘ h2ToP9Pt
    IsOpen w ∧ ContinuousOn g w ∧ ContinuousOn c w ∧ LeftInvOn b g w ∧
      ∀ y ∈ w, c y ≠ 0 ∧ e (g y) * c y = 1 := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  let w := contactFoot (O.OOp i j)
  have hW : IsOpen w := footprint_open (hO.1.2.1 i j).1
  have hMap : MapsTo h2ToP9Pt w (O.OY i j) := by
    intro y hy
    have hm := (hO.2.2.2.2.2.1 i j).1 hy
    rwa [contact_phase_inverse _ one_ne_zero] at hm
  have hC1 : ContinuousOn (O.phiY i j) (O.OY i j) := (hAt.2.2.2.1 i j).continuousOn
  have hC2 : ContinuousOn (O.cY i j) (O.OY i j) := (hC.1.1 i j).continuousOn
  refine ⟨hW,continuous_p9_h2.continuousOn.comp (hC1.comp continuous_h2_p9.continuousOn hMap)
    (mapsTo_univ _ _),hC2.comp continuous_h2_p9.continuousOn hMap,?_,?_⟩
  · intro y hy
    have h := hAt.2.2.2.2.2.1 i j _ (hMap hy)
    simp only [p9_contact_inverse,h,contact_contact_inverse]
  · intro y hy
    have h := hC.1.2.2 i j i _ (hMap hy) (hAt.2.2.2.2.1 i j (hMap hy))
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 (hMap hy))] at h
    refine ⟨?_,by simpa only [Function.comp_apply,p9_contact_inverse] using h⟩
    intro hn
    change O.cY i j (h2ToP9Pt y) = 0 at hn
    rw [hn,mul_zero] at h
    exact zero_ne_one h

private theorem actual_edge_lift {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) :
    h4CentralContactLiftV1 (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) (O.cY i j ∘ h2ToP9Pt) =
      f1ContactSymplect (O.phiY i j) (O.cY i j) := by
  funext p
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,p9_contact_inverse]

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

private theorem conic_inter {A B : Set F1PhasePt} (ha : f1IsConic A) (hb : f1IsConic B) :
    f1IsConic (A ∩ B) := fun p hp c hc => ⟨ha p hp.1 c hc,hb p hp.2 c hc⟩

private theorem restrict_pair_shape {A E B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hE : E ⊆ A) (ho : IsOpen E) (hc : f1IsConic E)
    (h : IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B)) :
    IsOpen (E ∩ f ⁻¹' B) ∧ f1IsConic (E ∩ f ⁻¹' B) := by
  have he : E ∩ f ⁻¹' B = E ∩ (A ∩ f ⁻¹' B) := by
    ext p
    exact ⟨fun hp => ⟨hp.1,hE hp.1,hp.2⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩
  rw [he]
  exact ⟨ho.inter h.1,conic_inter hc h.2⟩

private theorem footprint_contains {E : Set F1PhasePt}
    (hE : f1IsConic E) (hS : E ⊆ f1ConicSector) : E ⊆ phaseWindow (contactFoot E) := by
  intro p hp
  have hn := hS hp
  have hr := phase_reconstruct p hn
  have h := hE p hp (p.2 0)⁻¹ (inv_ne_zero hn)
  have he (y : H2ContactPt) (t c : ℂ) :
      ((contactScale y t).1, c • (contactScale y t).2) = contactScale y (c*t) := by
    refine Prod.ext rfl (funext ?_)
    intro k
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hscale : (p.1,(p.2 0)⁻¹ • p.2) = contactScale (contactProjection p) 1 := by
    calc
      _ = ((contactScale (contactProjection p) (p.2 0)).1,
          (p.2 0)⁻¹ • (contactScale (contactProjection p) (p.2 0)).2) :=
        congrArg (fun q : F1PhasePt => (q.1,(p.2 0)⁻¹ • q.2)) hr.symm
      _ = contactScale (contactProjection p) ((p.2 0)⁻¹ * p.2 0) := he _ _ _
      _ = _ := congrArg (contactScale (contactProjection p)) (inv_mul_cancel₀ hn)
  rw [hscale] at h
  exact ⟨hn,h⟩

private theorem actual_edge_window {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    let g := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let e := f1ContactSymplect (O.phiY j i) (O.cY j i)
    LeftInvOn e g (O.OOp i j) ∧
    ∀ (D B : Set F1PhasePt), D ⊆ O.OOp i j → IsOpen D → f1IsConic D →
      IsOpen B → f1IsConic B → IsOpen (D ∩ g ⁻¹' B) ∧ f1IsConic (D ∩ g ⁻¹' B) := by
  have hSect : O.OOp i j ⊆ f1ConicSector := (hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1
  have hFoot := footprint_contains (hO.1.2.1 i j).2.1 hSect
  obtain ⟨ho,hg,hc,hinv,hm⟩ := actual_edge_properties hO i j
  have hl := lift_left hinv (fun y hy => (hm y hy).1) (fun y hy => (hm y hy).2)
  rw [actual_edge_lift O i j,actual_edge_lift O j i] at hl
  refine ⟨fun p hp => hl (hFoot hp),?_⟩
  intro D B hD hoD hcD hoB hcB
  have h := lift_preimage ho hoB hcB hg hc (fun y hy => (hm y hy).1)
  rw [actual_edge_lift O i j] at h
  exact restrict_pair_shape (hD.trans hFoot) hoD hcD h

private theorem old_center_hits_other_ray {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j)
    {D : Set F1PhasePt} (hDc : f1IsConic D)
    (hD : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) ∈ D) :
    f1ContactSymplect (O.phiY i j) (O.cY i j)
      (h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1)) ∈ D := by
  let p := O.Q x b₁ b₂ (u 0,u 1)
  let yi := atlasCoord O.phiY p i
  let yj := atlasCoord O.phiY p j
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  obtain ⟨hyi,hyij⟩ := overlap_coords hAt
    (G.visible x G.center_W u G.center_old).1 (K.visible x K.center_W u K.center_old).1
  have hCne : O.cY i j yi ≠ 0 := by
    have hh := hC.1.2.2 i j i yi hyi (hAt.2.2.2.2.1 i j hyi)
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 hyi)] at hh
    intro hzero
    rw [hzero,mul_zero] at hh
    exact zero_ne_one hh
  have hGne := (G.contact _ G.contact_center_new).1
  have hKne := (K.contact _ K.contact_center_new).1
  have hGJ : h2ToP9Pt (G.J (0 : H2ContactPt)) = yi := by rw [G.at_center,p9_contact_inverse]
  have hKJ : h2ToP9Pt (K.J (0 : H2ContactPt)) = yj := by rw [K.at_center,p9_contact_inverse]
  have hi : h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yi ((G.d 0)⁻¹) := by
    have h := central_lift_axis G.J G.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (G.J (0 : H2ContactPt))) ((G.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hGJ] using h
  have hj : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yj ((K.d 0)⁻¹) := by
    have h := central_lift_axis K.J K.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (K.J (0 : H2ContactPt))) ((K.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hKJ] using h
  let t := (O.cY i j yi)⁻¹ * (G.d 0)⁻¹
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hCne) (inv_ne_zero hGne)
  rw [hi]
  have hE : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase yi ((G.d 0)⁻¹)) =
      f1ContactToPhase yj t := by
    simp only [f1ContactSymplect,contact_phase_inverse _ (inv_ne_zero hGne)]
    change f1ContactToPhase (O.phiY i j yi) ((O.cY i j yi)⁻¹ * (G.d 0)⁻¹) = f1ContactToPhase yj t
    have hh : O.phiY i j yi = yj := hyij
    rw [hh]
  rw [hE]
  have hh := hDc _ hD (t * K.d 0) (mul_ne_zero ht hKne)
  rw [hj] at hh
  have hs : ((f1ContactToPhase yj ((K.d 0)⁻¹)).1,
      (t * K.d 0) • (f1ContactToPhase yj ((K.d 0)⁻¹)).2) =
      f1ContactToPhase yj t := by
    refine Prod.ext rfl (funext ?_)
    intro k
    have hscalar : (t * K.d 0) * (K.d 0)⁻¹ = t := by rw [mul_assoc,mul_inv_cancel₀ hKne,mul_one]
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,← mul_assoc,hscalar]
  rwa [hs] at hh

private theorem center_in_original_overlap {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι}
    (hLocal : h4HasLocalSkyModuleDataV1 O x)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j) :
    h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1) ∈ O.OOp i j := by
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  have hCover := (hAt x (mem_of_mem_nhds hW)).2.1
  have hd := (G.contact _ G.contact_center_new).1
  have hi := (G.visible x G.center_W u G.center_old).1
  have hj := (K.visible x K.center_W u K.center_old).1
  have h := (hCover b₁ b₂ (u 0,u 1) (G.d 0)⁻¹ (inv_ne_zero hd)).2.1 i j hi hj
  have he : h2ToP9Pt (G.J (0 : H2ContactPt)) =
      atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i := by
    rw [G.at_center,p9_contact_inverse]
  have hAxis := central_lift_axis G.J G.d 0 1 one_ne_zero
  change _ = f1ContactToPhase (h2ToP9Pt (G.J (0 : H2ContactPt))) ((G.d 0)⁻¹ * 1) at hAxis
  rw [hAxis,mul_one,he]
  exact h

private theorem scale_phase_lift (g : P9Pt → P9Pt) (c : P9Pt → ℂ) (p : F1PhasePt)
    (s : ℂ) (hs : s ≠ 0) :
    f1ContactSymplect g c (p.1,s • p.2) =
      ((f1ContactSymplect g c p).1,s • (f1ContactSymplect g c p).2) := by
  have h : f1PhaseToContact (p.1,s • p.2) = f1PhaseToContact p := by
    funext k
    fin_cases k <;> simp [f1PhaseToContact,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hs]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [f1ContactSymplect,h]
    rfl
  · fin_cases k <;>
      simp [f1ContactSymplect,h,f1ContactToPhase,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem chart_preimage_shape {A B : Set F1PhasePt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A ∧ f1IsConic A) (hB : IsOpen B ∧ f1IsConic B)
    (hΦ : ContinuousOn (h4CentralContactLiftV1 J d) A) :
    IsOpen (A ∩ h4CentralContactLiftV1 J d ⁻¹' B) ∧ f1IsConic (A ∩ h4CentralContactLiftV1 J d ⁻¹' B) := by
  refine ⟨hΦ.isOpen_inter_preimage hA.1 hB.1,?_⟩
  intro p hp s hs
  refine ⟨hA.2 p hp.1 s hs,?_⟩
  change h4CentralContactLiftV1 J d (p.1,s • p.2) ∈ B
  unfold h4CentralContactLiftV1
  rw [scale_phase_lift _ _ _ _ hs]
  exact hB.2 _ hp.2 s hs

private theorem local_compose {S M T : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
    {f g : F1ZSym → F1ZSym} (hMap : MapsTo Ψ T M)
    (hf : f1IsLocalOpMap S M f (fun a q => a (Φ q)))
    (hg : f1IsLocalOpMap M T g (fun a q => a (Ψ q))) :
    f1IsLocalOpMap S T (g ∘ f) (fun a q => a (Φ (Ψ q))) := by
  refine ⟨fun P Q hPQ => hg.1 _ _ (hf.1 P Q hPQ),
    fun d q hq => (hg.1 _ _ hf.2.1 d q hq).trans (hg.2.1 d q hq),
    fun P Q d q hq => (hg.1 _ _ (hf.2.2.1 P Q) d q hq).trans (hg.2.2.1 _ _ d q hq),
    fun c P d q hq => (hg.1 _ _ (hf.2.2.2.1 c P) d q hq).trans (hg.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(hg.2.2.2.2.1 m _ (hf.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((hg.2.2.2.2.1 m _ (hf.2.2.2.2.1 m P hP).1).2 q hq).trans
        ((hf.2.2.2.2.1 m P hP).2 (Ψ q) (hMap hq))⟩,
    fun m n P Q hP hQ d q hq =>
      (hg.1 _ _ (hf.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (hg.2.2.2.2.2.1 m n _ _ (hf.2.2.2.2.1 m P hP).1 (hf.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (hg.1 _ _ (hf.2.2.2.2.2.2 m P hP) d q hq).trans
        (hg.2.2.2.2.2.2 m _ (hf.2.2.2.2.1 m P hP).1 d q hq)⟩

private theorem chart_image_data
    {J JInv : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    {U X S : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 J JInv d U X)
    (hX : IsOpen X ∧ f1IsConic X) (hS : IsOpen S ∧ f1IsConic S) (hSU : S ⊆ U)
    (hInv : ContinuousOn (h4CentralContactLiftV1 JInv (fun y => (d (JInv y))⁻¹)) X) :
    let ai := h4CentralContactLiftV1 J d
    let aiInv := h4CentralContactLiftV1 JInv (fun y => (d (JInv y))⁻¹)
    let Y := X ∩ aiInv ⁻¹' S
    IsOpen Y ∧ f1IsConic Y ∧ Y ⊆ X ∧ MapsTo ai S Y ∧ MapsTo aiInv Y S := by
  intro ai aiInv Y
  have h := chart_preimage_shape hX hS hInv
  refine ⟨h.1,h.2,inter_subset_left,?_,fun _ hp => hp.2⟩
  intro p hp
  refine ⟨Q.forward_maps (hSU hp),?_⟩
  have he : aiInv (ai p) = p := Q.left_phase (hSU hp)
  change aiInv (ai p) ∈ S
  rwa [he]

private theorem restrict_analytic_symbol {m : ℤ} {X Y : Set F1PhasePt} {P : F1ZSym}
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYX : Y ⊆ X)
    (hP : f1ZIsAnalytic m X P) : f1ZIsAnalytic m Y P := by
  refine ⟨fun d hd p hp => hP.1 d hd p (hYX hp),hY,hYc,?_,?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hYX,fun p hp c hc => (hP.2.2.2.1 r).2 p (hYX hp) c hc⟩
  · exact fun K hK hKY => hP.2.2.2.2 K hK (hKY.trans hYX)

private theorem carry_buffered_inverse
    {S Y Xlarge Xsmall : Set F1PhasePt} {k kInv L K : F1ZSym → F1ZSym}
    {E E' : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hSmall : IsOpen Xsmall ∧ f1IsConic Xsmall) (hSub : Xsmall ⊆ Xlarge)
    (hFwd : f1IsLocalOpMap Xlarge S k E) (hBack : f1IsLocalOpMap Y Xsmall kInv E')
    (hClock : ∀ m P, f1ZIsAnalytic m S P → f1ZEqOn Y (K (L P)) P)
    (hChart : ∀ m P, f1ZIsAnalytic m Xsmall P → f1ZEqOn Xsmall (kInv (k P)) P) :
    ∀ m P, f1ZIsAnalytic m Xlarge P → f1ZEqOn Xsmall (kInv (K (L (k P)))) P := by
  intro m P hP d q hq
  have hMid := hClock m (k P) (hFwd.2.2.2.2.1 m P hP).1
  have hQ := hChart m P (restrict_analytic_symbol hSmall.1 hSmall.2 hSub hP)
  exact (hBack.1 _ _ hMid d q hq).trans (hQ d q hq)

private theorem one_chart_in_triple_window
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLocal : h4HasLocalSkyModuleDataV1 O x)
    (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)) :
    h4CentralContactLiftV1 (G 0).J (G 0).d (h1ChosenStraighteningAxisV1 0 1) ∈
      O.O3Op (I 0) (I 1) (I 2) := by
  obtain ⟨V,hV,_,_,hAt⟩ := hLocal
  have hCov := (hAt x (mem_of_mem_nhds hV)).2.1
  let sky := O.Q x β.1 β.2 (u 0,u 1)
  have hVis (a : Fin 3) : AtlasInChart O.OY sky (I a) :=
    ((G a).visible x (G a).center_W u (G a).center_old).1
  have hJ0 : h2ToP9Pt ((G 0).J 0) = atlasCoord O.phiY sky (I 0) := by
    rw [(G 0).at_center,p9_contact_inverse]
  rw [central_lift_axis _ _ _ _ one_ne_zero]
  change f1ContactToPhase (h2ToP9Pt ((G 0).J 0)) (((G 0).d 0)⁻¹ * 1) ∈ _
  rw [hJ0,mul_one]
  exact (hCov β.1 β.2 (u 0,u 1) ((G 0).d 0)⁻¹
    (inv_ne_zero ((G 0).contact _ (G 0).contact_center_new).1)).2.2.1 _ _ _ (hVis 0) (hVis 1) (hVis 2)



private def BufferedOperatorAssociator : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι},
    IsIndependentOperatorObjectV2 Lam O →
    ∀ (I : Fin 3 → ι) (X U : Fin 3 → Set F1PhasePt) (Y₁ : Set F1PhasePt)
      (L K : Fin 3 → F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt),
      (∀ a, IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a)) →
      (∀ a, IsOpen (U a) ∧ f1IsConic (U a)) →
      X 0 ⊆ O.O3Op (I 0) (I 1) (I 2) →
      IsOpen Y₁ → f1IsConic Y₁ → Y₁ ⊆ O.OOp (I 1) (I 2) → X 1 ⊆ Y₁ →
      MapsTo (f1ContactSymplect (O.phiY (I 0) (I 1)) (O.cY (I 0) (I 1))) (X 0) (X 1) →
      MapsTo (f1ContactSymplect (O.phiY (I 0) (I 2)) (O.cY (I 0) (I 2))) (X 0) (X 2) →
      MapsTo (f1ContactSymplect (O.phiY (I 1) (I 2)) (O.cY (I 1) (I 2))) Y₁ (X 2) →
      MapsTo Φ (U 0) (X 0) →
      f1IsLocalOpMap (X 0) (U 0) (L 0) (fun f p => f (Φ p)) →
      (∀ m P, f1ZIsAnalytic m (U 2) P → f1ZIsAnalytic m (X 2) (K 2 P)) →
      (∀ m P, f1ZIsAnalytic m Y₁ P → f1ZEqOn (X 1) (K 1 (L 1 P)) P) →
      let C := L 0 (O.COp (I 0) (I 1) (I 2))
      let ψ := fun (a b : Fin 3) => L a ∘ O.phiOp (I a) (I b) ∘ K b
      f1ZIsAnalytic 0 (U 0) C ∧ f1FirstUnitClass (U 0) C ∧
      f1ZEqOn (U 0) (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
      f1ZEqOn (U 0) (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne ∧
      ∀ m P, f1ZIsAnalytic m (U 2) P →
        f1ZEqOn (U 0) (ψ 0 1 (ψ 1 2 P))
          (f1ZProd m 0 (f1ZProd 0 m C (ψ 0 2 P)) (f1ZAdjoint 0 C))

private lemma sym_analytic_restrict {V U : Set F1PhasePt} {C : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hC : f1ZIsAnalytic 0 U C) : f1ZIsAnalytic 0 V C := by
  refine ⟨fun d hd q hq => hC.1 d hd q (hVU hq),hVo,hVc,?_,?_⟩
  · intro r
    exact ⟨(hC.2.2.2.1 r).1.mono hVU,fun q hq c hc => (hC.2.2.2.1 r).2 q (hVU hq) c hc⟩
  · exact fun K hK hKV => hC.2.2.2.2 K hK (hKV.trans hVU)

private lemma sym_congr_trans {W : Set F1PhasePt} {P Q R : F1ZSym}
    (hPQ : f1ZEqOn W P Q) (hQR : f1ZEqOn W Q R) : f1ZEqOn W P R :=
  fun d p hp => (hPQ d p hp).trans (hQR d p hp)

private lemma transport_prod_eq {X U : Set F1PhasePt} {L : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hF : T_f_1_local_model_v1) (hU : IsOpen U) (hL : f1IsLocalOpMap X U L E)
    {m n : ℤ} {P Q P' Q' : F1ZSym}
    (hP : f1ZIsAnalytic m X P) (hQ : f1ZIsAnalytic n X Q)
    (hP' : f1ZEqOn U (L P) P') (hQ' : f1ZEqOn U (L Q) Q') :
    f1ZEqOn U (L (f1ZProd m n P Q)) (f1ZProd m n P' Q') := by
  have hProdCong := hF.2.2.2.2.2.2.2.2.2.2.2.1
  exact sym_congr_trans (hL.2.2.2.2.2.1 m n P Q hP hQ)
    (hProdCong U hU m n _ _ _ _ hP' hQ')

private theorem buffered_operator_associator
    (hF : T_f_1_local_model_v1) : BufferedOperatorAssociator := by
  intro ι Lam O hO I X U Y₁ L K Φ hX hU h3 hYo hYc h12 _hXY hMap01 hMap02 hMap12 hΦ hL hK2 hK1
  have hOp := hO.1
  let Cold := O.COp (I 0) (I 1) (I 2)
  let C := L 0 Cold
  have hZ := hOp.2.2.2.2.2.2.2.1 (I 0) (I 1) (I 2)
  have hOld : f1ZIsAnalytic 0 (X 0) Cold := sym_analytic_restrict (hX 0).1 (hX 0).2.1 h3 hZ.1
  have hZero := hL.2.2.2.2.1 0 Cold hOld
  have hProd := (hF.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1
  have hAdj := (hF.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.1
  have hOldStar := hAdj (X 0) 0 Cold hOld
  have hCstar := hL.2.2.2.2.2.2 0 Cold hOld
  have hLeft : f1ZEqOn (U 0) (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne := by
    have h₁ := transport_prod_eq hF (hU 0).1 hL hOldStar hOld hCstar (fun _ _ _ => rfl)
    have h₂ := hL.1 _ f1ZOne (fun d p hp => hZ.2.2.1 d p (h3 hp))
    exact sym_congr_trans (fun d p hp => (h₁ d p hp).symm)
      (sym_congr_trans h₂ hL.2.1)
  have hRight : f1ZEqOn (U 0) (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne := by
    have h₁ := transport_prod_eq hF (hU 0).1 hL hOld hOldStar (fun _ _ _ => rfl) hCstar
    have h₂ := hL.1 _ f1ZOne (fun d p hp => hZ.2.2.2 d p (h3 hp))
    exact sym_congr_trans (fun d p hp => (h₁ d p hp).symm)
      (sym_congr_trans h₂ hL.2.1)
  refine ⟨hZero.1,⟨hZero.1.1,?_⟩,hLeft,hRight,?_⟩
  · exact fun p hp => (hZero.2 p hp).trans (hZ.2.1.2 _ (h3 (hΦ hp)))
  · intro m P hP
    let Pold := K 2 P
    let B := O.phiOp (I 1) (I 2) Pold
    let A := O.phiOp (I 0) (I 2) Pold
    have hPold : f1ZIsAnalytic m (X 2) Pold := hK2 m P hP
    have h01 : f1IsLocalOpMap (X 1) (X 0) (O.phiOp (I 0) (I 1)) _ :=
      hO.2.1 (I 0) (I 1) (X 1) (X 0) (hX 1).1 (hX 1).2.1 (hX 1).2.2
        (hX 0).1 (hX 0).2.1 (h3.trans (hOp.2.2.1 (I 0) (I 1) (I 2)).2.2.1)
        hMap01
    have h12local := hO.2.1 (I 1) (I 2) (X 2) Y₁ (hX 2).1 (hX 2).2.1 (hX 2).2.2
      hYo hYc h12 hMap12
    have h02local := hO.2.1 (I 0) (I 2) (X 2) (X 0) (hX 2).1 (hX 2).2.1 (hX 2).2.2
      (hX 0).1 (hX 0).2.1 (h3.trans (hOp.2.2.1 (I 0) (I 1) (I 2)).2.2.2)
      hMap02
    have hB : f1ZIsAnalytic m Y₁ B := (h12local.2.2.2.2.1 m Pold hPold).1
    have hA : f1ZIsAnalytic m (X 0) A := (h02local.2.2.2.2.1 m Pold hPold).1
    have hMid := h01.1 (K 1 (L 1 B)) B (hK1 m B hB)
    have hCoc := hO.2.2.1 (I 0) (I 1) (I 2) (X 2) (X 0)
      (hX 2).1 (hX 2).2.1 (hX 2).2.2 (hX 0).1 (hX 0).2.1 h3 hMap02
      m Pold hPold
    have hCa : f1ZIsAnalytic m (X 0) (f1ZProd 0 m Cold A) := by
      simpa only [zero_add] using hProd (X 0) 0 m Cold A hOld hA
    have hCa' := hL.2.2.2.2.2.1 0 m Cold A hOld hA
    exact sym_congr_trans (hL.1 _ _ (sym_congr_trans hMid hCoc))
      (transport_prod_eq hF (hU 0).1 hL hCa hOldStar hCa' hCstar)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem phase_scale (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E)
    (pt : F1PhasePt) (c : ℂ) :
    h4ContractionPhaseV1 f s a μ (pt.1, c • pt.2) =
      ((h4ContractionPhaseV1 f s a μ pt).1, c • (h4ContractionPhaseV1 f s a μ pt).2) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp [h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem graph_axis_line {F : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × H3ModQ}
    (h : AnalyticAt ℂ F x) (i : Fin 2) :
    HasDerivAt (fun t : ℂ => F (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (h4ContractionAngularV1 F i x) 0 := by
  have hline : HasDerivAt (fun t : ℂ => (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (0, 0, Pi.single i 1) 0 := by
    have hd := (hasDerivAt_affine_line x.2.2 (Pi.single i (1 : ℂ))).hasFDerivAt
    have he := (hasFDerivAt_const x.1 (0 : ℂ)).prodMk
      ((hasFDerivAt_const x.2.1 (0 : ℂ)).prodMk hd)
    simpa only [ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using he.hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem phase_fixed_core {f : ℂ × E × H3ModQ → ℂ} {a : ℂ} {μ : E}
    {V : Set H3ModQ} {pt : F1PhasePt} (s : ℂ)
    (hV : IsOpen V) (hq : h3BaseQ pt ∈ V)
    (h : AnalyticAt ℂ f (a, μ, h3BaseQ pt)) (h0 : AnalyticAt ℂ f (0, μ, h3BaseQ pt))
    (hf : ∀ q ∈ V, f (a, μ, q) = f (0, μ, q)) :
    h4ContractionPhaseV1 f s a μ pt = pt := by
  have hd (i : Fin 2) : h4ContractionAngularV1 f i (a, μ, h3BaseQ pt) =
      h4ContractionAngularV1 f i (0, μ, h3BaseQ pt) := by
    have hNear : ∀ᶠ t : ℂ in 𝓝 0, h3BaseQ pt + t • Pi.single i 1 ∈ V := by
      have hc := (hasDerivAt_affine_line (h3BaseQ pt) (Pi.single i 1)).continuousAt
      exact hc.eventually (by simpa using hV.mem_nhds hq)
    exact (graph_axis_line h i).unique
      ((graph_axis_line h0 i).congr_of_eventuallyEq (hNear.mono fun _ ht => hf _ ht))
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [h4ContractionPhaseV1,
    h4ContractionDisplacementV1, hf _ hq, hd]

private def rayShift (c : ℂ) (pt : F1PhasePt) : F1PhasePt := (pt.1, c • pt.2)

private def raySat (W : Set F1PhasePt) : Set F1PhasePt :=
  ⋃ c : {a : ℂ // a ≠ 0}, rayShift c.val ⁻¹' W

private theorem raySat_open {W : Set F1PhasePt} (hW : IsOpen W) : IsOpen (raySat W) := by
  apply isOpen_iUnion
  intro c
  have h : Continuous (rayShift c.val) :=
    continuous_fst.prodMk ((continuous_const (y := c.val)).smul continuous_snd)
  exact hW.preimage h

private theorem raySat_contains {W : Set F1PhasePt} : W ⊆ raySat W := by
  intro pt hpt
  refine mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, ?_⟩
  simpa [rayShift] using hpt

private theorem raySat_conic (W : Set F1PhasePt) : f1IsConic (raySat W) := by
  intro pt hpt b hb
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  refine mem_iUnion.mpr ⟨⟨c.val * b⁻¹, mul_ne_zero c.property (inv_ne_zero hb)⟩, ?_⟩
  change rayShift (c.val * b⁻¹) (pt.1, b • pt.2) ∈ W
  simpa [rayShift, smul_smul, mul_assoc, hb] using hc

private theorem raySat_sub {W U : Set F1PhasePt} (hW : W ⊆ U) (hU : f1IsConic U) :
    raySat W ⊆ U := by
  intro pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hh := hU _ (hW hc) c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hh

omit [NormedSpace ℂ E] in
private theorem phase_shrink
    {D C : Set ℂ} {Ω : Set E} {U W : Set F1PhasePt} {μ₀ : E} {pt₀ : F1PhasePt}
    {F : ℂ → E → F1PhasePt → F1PhasePt}
    (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D) (hΩ : IsOpen Ω) (hμ : μ₀ ∈ Ω)
    (hU : IsOpen U) (hUc : f1IsConic U) (hp : pt₀ ∈ U) (hW : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) (D ×ˢ Ω ×ˢ U))
    (hScale : ∀ a μ pt c, F a μ (rayShift c pt) = rayShift c (F a μ pt))
    (hSeed : ∀ a ∈ C, F a μ₀ pt₀ ∈ W) :
    ∃ Ω' U', IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen U' ∧ f1IsConic U' ∧ pt₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ C, ∀ μ ∈ Ω', Set.MapsTo (F a μ) U' W := by
  let G := (D ×ˢ Ω ×ˢ U) ∩ (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) ⁻¹' W
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hD.prod (hΩ.prod hU)) hW
  have hCG : C ×ˢ ({(μ₀, pt₀)} : Set (E × F1PhasePt)) ⊆ G := by
    rintro ⟨a, μ, pt⟩ ⟨ha, hmp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmp)
    exact ⟨⟨hCD ha, hμ, hp⟩, hSeed a ha⟩
  obtain ⟨Dc, N, _, hN, hDc, hN₀, hProd⟩ :=
    generalized_tube_lemma hC isCompact_singleton hG hCG
  obtain ⟨Ns, W', hNs, hW', hNs₀, hW₀, hNW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := μ₀)) (isCompact_singleton (x := pt₀)) hN
    (by
      rintro ⟨a, pt⟩ ⟨ha, hpt⟩
      have ha' : a = μ₀ := Set.mem_singleton_iff.mp ha
      have hp' : pt = pt₀ := Set.mem_singleton_iff.mp hpt
      subst a
      subst pt
      exact hN₀ (Set.mem_singleton (μ₀, pt₀)))
  refine ⟨Ns ∩ Ω, raySat (W' ∩ U), hNs.inter hΩ, ⟨hNs₀ (by simp), hμ⟩, inter_subset_right,
    raySat_open (hW'.inter hU), raySat_conic _, raySat_contains ⟨hW₀ (by simp), hp⟩,
    raySat_sub inter_subset_right hUc, ?_⟩
  intro a ha μ hm pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hpair : (μ, rayShift c.val pt) ∈ Ns ×ˢ W' :=
    ⟨hm.1, (show rayShift c.val pt ∈ W' ∩ U from hc).1⟩
  have hmapped : (a, μ, rayShift c.val pt) ∈ G :=
    hProd (show (a, μ, rayShift c.val pt) ∈ Dc ×ˢ N from ⟨hDc ha, hNW hpair⟩)
  have hout : F a μ (rayShift c.val pt) ∈ W := hmapped.2
  rw [hScale] at hout
  have hw := hWc _ hout c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hw


end

set_option maxHeartbeats 1600000 in
theorem S_h_3_actual_shared_moving_operator_associator_v4_v1
    (hFlow : T_h_3_actual_chart_clock_v1) (hF : T_f_1_local_model_v1) :
    T_h_3_actual_shared_moving_operator_associator_v4 := by
  classical
  intro ι Lam O x hO hLocal β u I G U X Q p₀ ai aiInv hShape R hR
  let A := ball (0 : ℂ) R
  let g := fun a b : Fin 3 => f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
  let old := fun (a : Fin 3) (S : Set F1PhasePt) => X a ∩ aiInv a ⁻¹' S
  let new := fun (a : Fin 3) (D : Set F1PhasePt) => U a ∩ ai a ⁻¹' D
  have hU (a) : IsOpen (U a) ∧ f1IsConic (U a) := ⟨(hShape a).1,(hShape a).2.1⟩
  have hX (a) : IsOpen (X a) ∧ f1IsConic (X a) := ⟨(hShape a).2.2.2.2.1,(hShape a).2.2.2.2.2.1⟩
  have hUsub (a) : U a ⊆ f1ConicSector := (hShape a).2.2.1
  have hXsub (a) : X a ⊆ O.UOp (I a) := (hShape a).2.2.2.2.2.2.1
  have hpU (a) : p₀ ∈ U a := (hShape a).2.2.2.1
  have hAi (a) : ContinuousOn (ai a) (U a) := (hShape a).2.2.2.2.2.2.2.1
  have hAiI (a) : ContinuousOn (aiInv a) (X a) := (hShape a).2.2.2.2.2.2.2.2
  have hpX (a) : ai a p₀ ∈ X a := (Q a).forward_maps (hpU a)
  have hAxis : p₀ = h1ChosenStraighteningAxisV1 0 1 := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [p₀,h1ChosenStraighteningAxisV1,h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]
  have hMarkOv (a b) : ai a p₀ ∈ O.OOp (I a) (I b) := by
    rw [hAxis]
    exact center_in_original_overlap hLocal (G a) (G b)
  have hMark3 : ai 0 p₀ ∈ O.O3Op (I 0) (I 1) (I 2) := by
    rw [hAxis]
    exact one_chart_in_triple_window hLocal β u I G
  have hMarkMap (a b) {D : Set F1PhasePt} (hD : f1IsConic D) (hp : ai b p₀ ∈ D) :
      g a b (ai a p₀) ∈ D := by
    rw [hAxis] at hp ⊢
    exact old_center_hits_other_ray hO (G a) (G b) hD hp
  have hOld (a) (S : Set F1PhasePt) (hS : IsOpen S ∧ f1IsConic S) (hSub : S ⊆ U a) :
      IsOpen (old a S) ∧ f1IsConic (old a S) ∧ old a S ⊆ X a ∧
        MapsTo (ai a) S (old a S) ∧ MapsTo (aiInv a) (old a S) S :=
    chart_image_data (Q a) (hX a) hS hSub (hAiI a)
  have hOldAllowed (a) {D S : Set F1PhasePt} (hS : S ⊆ new a D) : old a S ⊆ D := by
    intro p hp
    have h := (hS hp.2).2
    change ai a (aiInv a p) ∈ D at h
    have he : ai a (aiInv a p) = p := (Q a).right_phase hp.1
    exact he ▸ h
  let J₂ := Classical.choice (hFlow (G 2) R (U 2) hR (hU 2).1 (hU 2).2 (hUsub 2) (hpU 2))
  obtain ⟨_,_,_,hW₂,hI₂R,hR₂T,hT₂S,hS₂B,hB₂U,_,_,_,_,_,_,_,_,_,_,_,_,hΩ₂,hΩ₂0,hΩ₂Ω,hM₂o,hM₂c,hM₂0,hM₂R,hZ₂o,hZ₂c,hZ₂0,hZ₂I,hY₂o,hY₂c,hY₂0,hY₂M,_,_⟩ := J₂.cert
  let Y₂ := J₂.Eval
  let I₂ := J₂.Inv
  have hY₂ := And.intro hY₂o (And.intro hY₂c hY₂0)
  have hI₂ := hW₂ I₂ (by simp [I₂])
  have hY₂R : Y₂ ⊆ J₂.Rev := hY₂M.trans hM₂R
  have hY₂U : Y₂ ⊆ U 2 := hY₂R.trans (hR₂T.trans (hT₂S.trans (hS₂B.trans hB₂U)))
  let D₂ := old 2 Y₂
  have hD₂ := hOld 2 Y₂ ⟨hY₂.1,hY₂.2.1⟩ hY₂U
  have hpD₂ : ai 2 p₀ ∈ D₂ := hD₂.2.2.2.1 hY₂.2.2
  let P₁ := X 1 ∩ O.OOp (I 1) (I 2)
  let Zold₁ := P₁ ∩ g 1 2 ⁻¹' D₂
  let U₁ := new 1 Zold₁
  have ho12 := hO.1.2.1 (I 1) (I 2)
  have hZold₁ := (actual_edge_window hO (I 1) (I 2)).2 P₁ D₂ inter_subset_right
    ((hX 1).1.inter ho12.1) (conic_inter (hX 1).2 ho12.2.1) hD₂.1 hD₂.2.1
  have hU₁ := chart_preimage_shape (hU 1) hZold₁ (hAi 1)
  have hp₁ : p₀ ∈ U₁ := ⟨hpU 1,⟨⟨hpX 1,hMarkOv 1 2⟩,hMarkMap 1 2 hD₂.2.1 hpD₂⟩⟩
  let J₁ := Classical.choice (hFlow (G 1) R U₁ hR hU₁.1 hU₁.2 (inter_subset_left.trans (hUsub 1)) hp₁)
  obtain ⟨_,_,_,hW₁,hI₁R,hR₁T,hT₁S,hS₁B,hB₁U,_,_,_,_,_,_,_,_,_,_,_,_,hΩ₁,hΩ₁0,hΩ₁Ω,hM₁o,hM₁c,hM₁0,hM₁R,hZ₁o,hZ₁c,hZ₁0,hZ₁I,hY₁o,hY₁c,hY₁0,hY₁M,_,_⟩ := J₁.cert
  let S₁ := J₁.Src
  let Y₁ := J₁.Eval
  let Z₁ := J₁.Test
  have hS₁ := hW₁ S₁ (by simp [S₁])
  have hY₁ := And.intro hY₁o (And.intro hY₁c hY₁0)
  have hZ₁ := And.intro hZ₁o (And.intro hZ₁c hZ₁0)
  have hY₁R : Y₁ ⊆ J₁.Rev := hY₁M.trans hM₁R
  have hY₁S : Y₁ ⊆ S₁ := hY₁R.trans (hR₁T.trans hT₁S)
  have hS₁U₁ : S₁ ⊆ U₁ := hS₁B.trans hB₁U
  have hY₁U₁ : Y₁ ⊆ U₁ := hY₁S.trans hS₁U₁
  let E₁ := old 1 S₁
  let D₁ := old 1 Y₁
  have hE₁ := hOld 1 S₁ ⟨hS₁.1,hS₁.2.1⟩ (hS₁U₁.trans inter_subset_left)
  have hD₁ := hOld 1 Y₁ ⟨hY₁.1,hY₁.2.1⟩ (hY₁U₁.trans inter_subset_left)
  have hD₁E₁ : D₁ ⊆ E₁ := fun _ hp => ⟨hp.1,hY₁S hp.2⟩
  have hpD₁ : ai 1 p₀ ∈ D₁ := hD₁.2.2.2.1 hY₁.2.2
  have hE₁Z : E₁ ⊆ Zold₁ := hOldAllowed 1 hS₁U₁
  let P₀ := X 0 ∩ O.O3Op (I 0) (I 1) (I 2)
  let P'₀ := P₀ ∩ g 0 1 ⁻¹' D₁
  let Zold₀ := P'₀ ∩ g 0 2 ⁻¹' D₂
  let U₀ := new 0 Zold₀
  have ho3 := hO.1.2.2.1 (I 0) (I 1) (I 2)
  have hP'₀ := (actual_edge_window hO (I 0) (I 1)).2 P₀ D₁
    (inter_subset_right.trans ho3.2.2.1) ((hX 0).1.inter ho3.1)
    (conic_inter (hX 0).2 ho3.2.1) hD₁.1 hD₁.2.1
  have hZold₀ := (actual_edge_window hO (I 0) (I 2)).2 P'₀ D₂
    (inter_subset_left.trans (inter_subset_right.trans ho3.2.2.2))
    hP'₀.1 hP'₀.2 hD₂.1 hD₂.2.1
  have hU₀ := chart_preimage_shape (hU 0) hZold₀ (hAi 0)
  have hp₀ : p₀ ∈ U₀ := ⟨hpU 0,⟨⟨⟨hpX 0,hMark3⟩,hMarkMap 0 1 hD₁.2.1 hpD₁⟩,
    hMarkMap 0 2 hD₂.2.1 hpD₂⟩⟩
  let J₀ := Classical.choice (hFlow (G 0) R U₀ hR hU₀.1 hU₀.2 (inter_subset_left.trans (hUsub 0)) hp₀)
  obtain ⟨_,_,_,hW₀,hI₀R,hR₀T,hT₀S,hS₀B,hB₀U,_,_,_,_,_,_,_,_,_,_,_,_,hΩ₀,hΩ₀0,hΩ₀Ω,hM₀o,hM₀c,hM₀0,hM₀R,hZ₀o,hZ₀c,hZ₀0,hZ₀I,hY₀o,hY₀c,hY₀0,hY₀M,_,_⟩ := J₀.cert
  let S₀ := J₀.Src
  let T₀ := J₀.Tgt
  have hT₀ := hW₀ T₀ (by simp [T₀])
  have hS₀ := hW₀ S₀ (by simp [S₀])
  have hY₀ := And.intro hY₀o (And.intro hY₀c hY₀0)
  have hS₀U₀ : S₀ ⊆ U₀ := hS₀B.trans hB₀U
  let D₀ := old 0 S₀
  have hD₀ := hOld 0 S₀ ⟨hS₀.1,hS₀.2.1⟩ (hS₀U₀.trans inter_subset_left)
  have hD₀Z : D₀ ⊆ Zold₀ := hOldAllowed 0 hS₀U₀
  let E₀ := old 0 J₀.Eval
  have hE₀S : J₀.Eval ⊆ S₀ := hY₀M.trans (hM₀R.trans (hR₀T.trans hT₀S))
  have hE₀ := hOld 0 J₀.Eval ⟨hY₀.1,hY₀.2.1⟩
    (hE₀S.trans (hS₀U₀.trans inter_subset_left))
  let E₂ := old 2 J₂.Src
  have hS₂ := hW₂ J₂.Src (by simp)
  have hE₂ := hOld 2 J₂.Src ⟨hS₂.1,hS₂.2.1⟩ (hS₂B.trans hB₂U)
  let Ω := J₀.Ωclose ∩ J₁.Ωclose ∩ J₂.Ωclose
  let Parent : Fin 3 → Set F1PhasePt := ![U₀,U₁,U 2]
  let CTypes := fun a : Fin 3 => H3ActualChartClockV1 (G a) R (Parent a)
  let clock : ∀ a, CTypes a :=
    Fin.cases (motive := CTypes) J₀
      (Fin.cases (motive := fun b : Fin 2 => CTypes b.succ) J₁
        (Fin.cases (motive := fun c : Fin 1 => CTypes c.succ.succ) J₂ (fun q => False.elim (Nat.not_lt_zero _ q.isLt))))
  let L := fun a => (clock a).L
  let K := fun a => (clock a).K
  let Xsrc : Fin 3 → Set F1PhasePt := ![D₀,E₁,E₂]
  let Xeval : Fin 3 → Set F1PhasePt := ![E₀,D₁,D₂]
  have hClock (a) : Ω ⊆ (clock a).Ωclose ∧ Parent a ⊆ U a := by
    fin_cases a
    · exact ⟨inter_subset_left.trans inter_subset_left,inter_subset_left⟩
    · exact ⟨inter_subset_left.trans inter_subset_right,inter_subset_left⟩
    · exact ⟨inter_subset_right,Subset.rfl⟩
  have hWindows (a) : IsOpen (Xsrc a) ∧ f1IsConic (Xsrc a) ∧ Xsrc a ⊆ X a ∧
      IsOpen (Xeval a) ∧ f1IsConic (Xeval a) ∧ Xeval a ⊆ X a ∧
      MapsTo (ai a) (clock a).Src (Xsrc a) ∧ MapsTo (aiInv a) (Xsrc a) (clock a).Src ∧
      MapsTo (ai a) (clock a).Eval (Xeval a) ∧ MapsTo (aiInv a) (Xeval a) (clock a).Eval := by
    fin_cases a
    · exact ⟨hD₀.1,hD₀.2.1,hD₀.2.2.1,hE₀.1,hE₀.2.1,hE₀.2.2.1,
        hD₀.2.2.2.1,hD₀.2.2.2.2,hE₀.2.2.2.1,hE₀.2.2.2.2⟩
    · exact ⟨hE₁.1,hE₁.2.1,hE₁.2.2.1,hD₁.1,hD₁.2.1,hD₁.2.2.1,
        hE₁.2.2.2.1,hE₁.2.2.2.2,hD₁.2.2.2.1,hD₁.2.2.2.2⟩
    · exact ⟨hE₂.1,hE₂.2.1,hE₂.2.2.1,hD₂.1,hD₂.2.1,hD₂.2.2.1,
        hE₂.2.2.2.1,hE₂.2.2.2.2,hD₂.2.2.2.1,hD₂.2.2.2.2⟩
  have hOldMaps (a b) (hab : a < b) : Xsrc a ⊆ O.OOp (I a) (I b) ∧
      MapsTo (g a b) (Xsrc a) (Xeval b) := by
    have he : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 := by omega
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(fun _ hp => ho3.2.2.1 ((hD₀Z hp).1.1.2)),(fun _ hp => (hD₀Z hp).1.2)⟩
    · exact ⟨(fun _ hp => ho3.2.2.2 ((hD₀Z hp).1.1.2)),(fun _ hp => (hD₀Z hp).2)⟩
    · exact ⟨(fun _ hp => (hE₁Z hp).1.2),(fun _ hp => (hE₁Z hp).2)⟩
  let P := fun a b => aiInv b ∘ g a b ∘ ai a
  let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
  have hSm (a) := (clock a).cert.2.2.2.1
  have hSrc (a) := hSm a (clock a).Src (by simp)
  have hCore (a) : (clock a).Src ⊆ U a := by
    have hh := (clock a).cert
    obtain ⟨_,_,_,_,_,_,_,hSB,hBU,_⟩ := hh
    exact hSB.trans (hBU.trans (hClock a).2)
  have hEval (a) : IsOpen (clock a).Eval ∧ f1IsConic (clock a).Eval ∧ (clock a).Eval ⊆ U a := by
    have hh := (clock a).cert
    obtain ⟨_,_,_,_,_,hRT,hTS,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hMR,_,_,_,_,hEo,hEc,_,hEM,_,_⟩ := hh
    exact ⟨hEo,hEc,hEM.trans (hMR.trans (hRT.trans (hTS.trans (hCore a))))⟩
  have hPair (a b) (hab : a < b) :
      MapsTo (P a b) (clock a).Src (clock b).Eval ∧
      f1IsLocalOpMap (clock b).Eval (clock a).Src (φ a b) (fun f p => f (P a b p)) := by
    obtain ⟨hDa,hDac,hDaX,hYa,hYac,hYaX,hSai,_,_,hYai⟩ := hWindows a
    obtain ⟨hDb,hDbc,hDbX,hYb,hYbc,hYbX,_,_,_,hYbi⟩ := hWindows b
    obtain ⟨hDab,hMap⟩ := hOldMaps a b hab
    have hBack := (Q b).inverse (clock b).Eval (Xeval b) (hEval b).1 (hEval b).2.1 (hEval b).2.2
      hYb hYbc hYbX hYbi
    have hMid := hO.2.1 (I a) (I b) (Xeval b) (Xsrc a) hYb hYbc (hYbX.trans (hXsub b)) hDa hDac hDab hMap
    have hFwd := (Q a).forward (Xsrc a) (clock a).Src hDa hDac hDaX
      (hSrc a).1 (hSrc a).2.1 (hCore a) hSai
    refine ⟨hYbi.comp (hMap.comp hSai),?_⟩
    have hComp := local_compose hMap hBack hMid
    have hTotal := local_compose hSai hComp hFwd
    exact hTotal
  refine ⟨Ω,Parent,Xsrc,Xeval,clock,(hΩ₀.inter hΩ₁).inter hΩ₂,⟨⟨hΩ₀0,hΩ₁0⟩,hΩ₂0⟩,
    (fun a => ⟨(hClock a).1,(hClock a).2,hWindows a⟩),
    (fun a b hab => ⟨(hOldMaps a b hab).1,(hOldMaps a b hab).2,hPair a b hab⟩),?_,?_⟩
  · intro t ht μ hμ
    have hEach (a b) (hab : a < b) :
        f1IsLocalOpMap (clock b).Inv (clock a).Tgt (L a t μ ∘ φ a b ∘ K b t μ)
          (fun f p => f (h4ContractionPhaseV1 (G b).contracted (-1) t μ
            (P a b (h4ContractionPhaseV1 (G a).contracted 1 t μ p)))) := by
      obtain ⟨_,_,_,hSa,_,_,hTSa,hSBa,_,hMa,_,_,_,_,hOa,_,_,_,_,_,_,_,_,hCloseA,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := (clock a).cert
      obtain ⟨_,_,_,hSb,_,hRT,_,_,_,_,_,_,_,_,hOb,_,_,_,_,_,_,_,_,hCloseB,_,_,_,hMR,_,_,_,hTI,hEo,hEc,_,hEM,hMb,_⟩ := (clock b).cert
      have hμa := hCloseA ((hClock a).1 hμ)
      have hμb := hCloseB ((hClock b).1 hμ)
      have hΦ := (hMa t ht μ hμa).1
      have hΨ : MapsTo (h4ContractionPhaseV1 (G b).contracted (-1) t μ) (clock b).Eval (clock b).Inv :=
        fun _ hp => hTI ((hMb t ht μ ((hClock b).1 hμ)).2.2 hp)
      obtain ⟨hSao,hSac,_⟩ := hSa (clock a).Src (by simp)
      obtain ⟨hTao,hTac,_⟩ := hSa (clock a).Tgt (by simp)
      obtain ⟨hIbo,hIbc,_⟩ := hSb (clock b).Inv (by simp)
      have tra := (hOa t ht μ hμa).1 (clock a).Src (clock a).Tgt hSao hSac Subset.rfl
        hTao hTac (hTSa.trans hSBa) hΦ
      have trb := (hOb t ht μ hμb).2 (clock b).Inv (clock b).Eval hIbo hIbc Subset.rfl
        hEo hEc (hEM.trans (hMR.trans hRT)) hΨ
      let phia := h4ContractionPhaseV1 (G a).contracted 1 t μ
      let psib := h4ContractionPhaseV1 (G b).contracted (-1) t μ
      have hMid := local_compose (Φ := psib) (Ψ := P a b) (hPair a b hab).1 trb (hPair a b hab).2
      exact local_compose (Φ := psib ∘ P a b) (Ψ := phia) hΦ hMid tra
    refine ⟨hEach,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hM₀,_,_,_,_,hOp₀,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := J₀.cert
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hInv₁,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hM₁,_⟩ := J₁.cert
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hOp₂,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hM₂,_⟩ := J₂.cert
    have hMap₀ := (hM₀ t ht μ (hΩ₀Ω hμ.1.1)).1
    have hForward₀ := (hOp₀ t ht μ (hΩ₀Ω hμ.1.1)).1
    have hBackward₂ := (hOp₂ t ht μ (hΩ₂Ω hμ.2)).2
    have hMap₂ : MapsTo (h4ContractionPhaseV1 (G 2).contracted (-1) t μ) Y₂ I₂ :=
      fun _ hp => hZ₂I ((hM₂ t ht μ hμ.2).2.2 hp)
    have hMap₁ := (hM₁ t ht μ hμ.1.2).1
    have hZMap₁ := (hM₁ t ht μ hμ.1.2).2.1
    let Φ₀ := h4ContractionPhaseV1 (G 0).contracted 1 t μ
    let Ψ₂ := h4ContractionPhaseV1 (G 2).contracted (-1) t μ
    let LF := fun a => L a t μ ∘ (Q a).k
    let LB := fun a => (Q a).kInv ∘ K a t μ
    have hQF₀ := (Q 0).forward D₀ S₀ hD₀.1 hD₀.2.1 hD₀.2.2.1 hS₀.1 hS₀.2.1
      (hS₀U₀.trans inter_subset_left) hD₀.2.2.2.1
    have hQ₀ := hForward₀ S₀ T₀ hS₀.1 hS₀.2.1 Subset.rfl hT₀.1 hT₀.2.1
      (hT₀S.trans hS₀B) hMap₀
    have hLF₀ : f1IsLocalOpMap D₀ T₀ (LF 0) (fun f p => f (ai 0 (Φ₀ p))) :=
      local_compose hMap₀ hQF₀ hQ₀
    have hQF₁ := (Q 1).forward E₁ S₁ hE₁.1 hE₁.2.1 hE₁.2.2.1 hS₁.1 hS₁.2.1
      (hS₁U₁.trans inter_subset_left) hE₁.2.2.2.1
    have hQB₁ := (Q 1).inverse Y₁ D₁ hY₁.1 hY₁.2.1 (hY₁U₁.trans inter_subset_left)
      hD₁.1 hD₁.2.1 hD₁.2.2.1 hD₁.2.2.2.2
    have hQInv₁ := (Q 1).right_op Y₁ D₁ hY₁.1 hY₁.2.1 (hY₁U₁.trans inter_subset_left)
      hD₁.1 hD₁.2.1 hD₁.2.2.1 hD₁.2.2.2.1 hD₁.2.2.2.2
    have hLB₁ : ∀ m P, f1ZIsAnalytic m E₁ P → f1ZEqOn D₁ (LB 1 (LF 1 P)) P :=
      carry_buffered_inverse (k := (Q 1).k) (kInv := (Q 1).kInv) (L := J₁.L t μ) (K := J₁.K t μ)
        ⟨hD₁.1,hD₁.2.1⟩ hD₁E₁ hQF₁ hQB₁
        (fun m P hP d q hq => (hInv₁ t ht μ (hΩ₁Ω hμ.1.2) J₁.Mid Z₁ hM₁o hM₁c hM₁R
          hZ₁.1 hZ₁.2.1 hZ₁I hMap₁ hZMap₁).1 m P hP d q (hY₁M hq)) hQInv₁
    have hQB₂ := (Q 2).inverse Y₂ D₂ hY₂.1 hY₂.2.1 hY₂U
      hD₂.1 hD₂.2.1 hD₂.2.2.1 hD₂.2.2.2.2
    have hK₂ := hBackward₂ I₂ Y₂ hI₂.1 hI₂.2.1 Subset.rfl hY₂.1 hY₂.2.1 (hY₂R.trans hR₂T) hMap₂
    have hLB₂ : ∀ m P, f1ZIsAnalytic m I₂ P → f1ZIsAnalytic m D₂ (LB 2 P) :=
      fun m P hP => (hQB₂.2.2.2.2.1 m _ (hK₂.2.2.2.2.1 m P hP).1).1
    let D : Fin 3 → Set F1PhasePt := ![D₀,D₁,D₂]
    let N : Fin 3 → Set F1PhasePt := ![T₀,Z₁,I₂]
    have hD (a : Fin 3) : IsOpen (D a) ∧ f1IsConic (D a) ∧ D a ⊆ O.UOp (I a) := by
      fin_cases a
      · exact ⟨hD₀.1,hD₀.2.1,hD₀.2.2.1.trans (hXsub 0)⟩
      · exact ⟨hD₁.1,hD₁.2.1,hD₁.2.2.1.trans (hXsub 1)⟩
      · exact ⟨hD₂.1,hD₂.2.1,hD₂.2.2.1.trans (hXsub 2)⟩
    have hN (a : Fin 3) : IsOpen (N a) ∧ f1IsConic (N a) := by
      fin_cases a
      · exact ⟨hT₀.1,hT₀.2.1⟩
      · exact ⟨hZ₁.1,hZ₁.2.1⟩
      · exact ⟨hI₂.1,hI₂.2.1⟩
    have hAd := buffered_operator_associator hF hO I D N E₁ LF LB (ai 0 ∘ Φ₀)
      hD hN (fun _ hp => (hD₀Z hp).1.1.2) hE₁.1 hE₁.2.1 (fun _ hp => (hE₁Z hp).1.2)
      hD₁E₁ (fun _ hp => (hD₀Z hp).1.2) (fun _ hp => (hD₀Z hp).2) (fun _ hp => (hE₁Z hp).2)
      (hD₀.2.2.2.1.comp hMap₀) hLF₀ hLB₂ hLB₁
    exact hAd

  · intro Vin Vout hVino hVinc hpVin hVinI hVouto hVoutc hpVout r hr hrR
    obtain ⟨Ω₂n,_,_,Y₂n,hΩ₂no,hΩ₂n₀,hΩ₂nΩ,_,_,_,hM₂nR,_,_,_,_,hZ₂nV,
      hY₂no,hY₂nc,hY₂n₀,hY₂nM,hMaps₂n,_,_⟩ := J₂.local_cert Vin hVino hVinc hpVin hVinI
    have hY₂nR := hY₂nM.trans hM₂nR
    have hY₂nU := hY₂nR.trans (hR₂T.trans (hT₂S.trans (hCore 2)))
    let D₂n := old 2 Y₂n
    have hD₂n := hOld 2 Y₂n ⟨hY₂no,hY₂nc⟩ hY₂nU
    have hpD₂n := hD₂n.2.2.2.1 hY₂n₀
    let B₁n := E₁ ∩ g 1 2 ⁻¹' D₂n
    have hE₁Ov : E₁ ⊆ O.OOp (I 1) (I 2) := fun _ hp => (hE₁Z hp).1.2
    have hB₁n := (actual_edge_window hO (I 1) (I 2)).2 E₁ D₂n hE₁Ov
      hE₁.1 hE₁.2.1 hD₂n.1 hD₂n.2.1
    have hpE₁ := hE₁.2.2.2.1 hS₁.2.2
    have hpB₁n : ai 1 p₀ ∈ B₁n := ⟨hpE₁,hMarkMap 1 2 hD₂n.2.1 hpD₂n⟩
    let N₁ := J₁.Inv ∩ ai 1 ⁻¹' B₁n
    have hI₁ := hW₁ J₁.Inv (by simp)
    have hI₁U : J₁.Inv ⊆ U 1 := hI₁R.trans (hR₁T.trans (hT₁S.trans (hCore 1)))
    have hN₁ := chart_preimage_shape ⟨hI₁.1,hI₁.2.1⟩ hB₁n ((hAi 1).mono hI₁U)
    have hpN₁ : p₀ ∈ N₁ := ⟨hI₁.2.2,hpB₁n⟩
    have hN₁U : N₁ ⊆ U 1 := inter_subset_left.trans hI₁U
    let E₁n := old 1 N₁
    have hE₁n := hOld 1 N₁ hN₁ hN₁U
    have hE₁nB : E₁n ⊆ B₁n := hOldAllowed 1 (fun _ hp => ⟨hN₁U hp,hp.2⟩)
    obtain ⟨Ω₁n,_,_,Y₁n,hΩ₁no,hΩ₁n₀,_,_,_,_,_,hM₁nN,_,_,_,_,
      hY₁no,hY₁nc,hY₁n₀,hY₁nM,_,hInv₁n,_⟩ :=
        J₁.local_cert N₁ hN₁.1 hN₁.2 hpN₁ inter_subset_left
    have hY₁nN := hY₁nM.trans hM₁nN
    have hY₁nU := hY₁nN.trans hN₁U
    let D₁n := old 1 Y₁n
    have hD₁n := hOld 1 Y₁n ⟨hY₁no,hY₁nc⟩ hY₁nU
    have hD₁nE : D₁n ⊆ E₁n := fun _ hp => ⟨hp.1,hY₁nN hp.2⟩
    have hpD₁n := hD₁n.2.2.2.1 hY₁n₀
    let D₀a := D₀ ∩ g 0 1 ⁻¹' D₁n
    let D₀n := D₀a ∩ g 0 2 ⁻¹' D₂n
    have hD₀3 : D₀ ⊆ O.O3Op (I 0) (I 1) (I 2) := fun _ hp => (hD₀Z hp).1.1.2
    have hD₀a := (actual_edge_window hO (I 0) (I 1)).2 D₀ D₁n
      (hD₀3.trans ho3.2.2.1) hD₀.1 hD₀.2.1 hD₁n.1 hD₁n.2.1
    have hD₀n : IsOpen D₀n ∧ f1IsConic D₀n :=
      (actual_edge_window hO (I 0) (I 2)).2 D₀a D₂n
        (inter_subset_left.trans (hD₀3.trans ho3.2.2.2)) hD₀a.1 hD₀a.2 hD₂n.1 hD₂n.2.1
    have hpD₀ := hD₀.2.2.2.1 hS₀.2.2
    have hpD₀n : ai 0 p₀ ∈ D₀n :=
      ⟨⟨hpD₀,hMarkMap 0 1 hD₁n.2.1 hpD₁n⟩,hMarkMap 0 2 hD₂n.2.1 hpD₂n⟩
    have hD₀nD : D₀n ⊆ D₀ := inter_subset_left.trans inter_subset_left
    have hD₀nX := hD₀nD.trans hD₀.2.2.1
    let S₀n := S₀ ∩ ai 0 ⁻¹' D₀n
    have hS₀U := hS₀U₀.trans inter_subset_left
    have hS₀n : IsOpen S₀n ∧ f1IsConic S₀n :=
      chart_preimage_shape ⟨hS₀.1,hS₀.2.1⟩ hD₀n ((hAi 0).mono hS₀U)
    have hpS₀n : p₀ ∈ S₀n := ⟨hS₀.2.2,hpD₀n⟩
    have hS₀nU : S₀n ⊆ U 0 := inter_subset_left.trans hS₀U
    have hAi₀n : MapsTo (ai 0) S₀n D₀n := fun _ hp => hp.2
    let Ωn := Ω ∩ Ω₁n ∩ Ω₂n
    have hΩno : IsOpen Ωn := (((hΩ₀.inter hΩ₁).inter hΩ₂).inter hΩ₁no).inter hΩ₂no
    have hΩn₀ : (0 : MPt) ∈ Ωn := ⟨⟨⟨⟨hΩ₀0,hΩ₁0⟩,hΩ₂0⟩,hΩ₁n₀⟩,hΩ₂n₀⟩
    have hΩnΩ : Ωn ⊆ Ω := inter_subset_left.trans inter_subset_left
    have hΩn₀c : Ωn ⊆ J₀.Ω := hΩnΩ.trans ((hClock 0).1.trans hΩ₀Ω)
    have hSmallA : closedBall (0 : ℂ) r ⊆ A := closedBall_subset_ball hrR
    let Wseed := T₀ ∩ Vout
    have hWseed := hT₀.1.inter hVouto
    have hWseedc := conic_inter hT₀.2.1 hVoutc
    have hpWseed : p₀ ∈ Wseed := ⟨hT₀.2.2,hpVout⟩
    obtain ⟨_,_,hPath₀,_,_,_,_,_,_,_,hFlow₀,_,_,_,hOp₀,_,_,_,_,_,_,_⟩ := J₀.cert
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hPhiAna,_,_,_,_,_,_,_,_⟩ := hFlow₀
    have hCont : ContinuousOn (fun w : ℂ × MPt × F1PhasePt =>
          h4ContractionPhaseV1 (G 0).contracted 1 w.1 w.2.1 w.2.2) (A ×ˢ Ωn ×ˢ Wseed) :=
      hPhiAna.continuousOn.mono (prod_mono Subset.rfl
        (prod_mono hΩn₀c (inter_subset_left.trans (hT₀S.trans hS₀B))))
    have hCoreAt (t : ℂ) (ht : t ∈ A) :
        AnalyticAt ℂ (G 0).contracted (t, 0, h3BaseQ p₀) := by
      have hAffine : AnalyticAt ℂ (fun z : ℂ × MPt × H3ModQ => (x + z.1 • z.2.1,z.2.2))
          (t,0,h3BaseQ p₀) :=
        (analyticAt_const.add (analyticAt_fst.smul (analyticAt_fst.comp analyticAt_snd))).prod
          (analyticAt_snd.comp analyticAt_snd)
      have hq₀ : h3BaseQ p₀ = 0 := by funext i; fin_cases i <;> rfl
      exact ((G 0).f_analytic _ ⟨hPath₀ t ht 0 (hΩn₀c hΩn₀),hq₀.symm ▸ (G 0).center_new⟩).comp hAffine
    have ht₀ : (0 : ℂ) ∈ A := mem_ball_self (zero_lt_one.trans hR)
    have hSeed (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) :
        h4ContractionPhaseV1 (G 0).contracted 1 t 0 p₀ ∈ S₀n := by
      have hq₀ : h3BaseQ p₀ = 0 := by funext i; fin_cases i <;> rfl
      rw [phase_fixed_core 1 (G 0).open_new (hq₀.symm ▸ (G 0).center_new)
        (hCoreAt t (hSmallA ht)) (hCoreAt 0 ht₀)
        (fun q _ => by simp [H4CentralLabelledSkyGraphV1.contracted])]
      exact hpS₀n
    obtain ⟨Θ,W,hΘo,hΘ₀,hΘn,hWo,hWc,hWp,hWs,hMap₀⟩ :=
      phase_shrink isOpen_ball (isCompact_closedBall _ _) hSmallA hΩno hΩn₀
        hWseed hWseedc hpWseed hS₀n.1 hS₀n.2 hCont (phase_scale (G 0).contracted 1) hSeed
    refine ⟨Θ,W,hΘo,hΘ₀,hΘn.trans hΩnΩ,hWo,hWc,hWp,hWs.trans inter_subset_right,
      hWs.trans inter_subset_left,?_⟩
    intro t ht μ hμ
    have htA : t ∈ A := hSmallA (ball_subset_closedBall ht)
    have hμ₀ : μ ∈ J₀.Ω := hΩn₀c (hΘn hμ)
    have hμ₁ : μ ∈ Ω₁n := (hΘn hμ).1.2
    have hμ₂ : μ ∈ Ω₂n := (hΘn hμ).2
    let Φ₀ := h4ContractionPhaseV1 (G 0).contracted 1 t μ
    let Ψ₂ := h4ContractionPhaseV1 (G 2).contracted (-1) t μ
    let LF := fun a => L a t μ ∘ (Q a).k
    let LB := fun a => (Q a).kInv ∘ K a t μ
    have hφ₀ : MapsTo Φ₀ W S₀n := hMap₀ t (ball_subset_closedBall ht) μ hμ
    have hQF₀ := (Q 0).forward D₀n S₀n hD₀n.1 hD₀n.2 hD₀nX
      hS₀n.1 hS₀n.2 hS₀nU hAi₀n
    have hL₀ := (hOp₀ t htA μ hμ₀).1 S₀n W hS₀n.1 hS₀n.2 inter_subset_left hWo hWc
      (hWs.trans (inter_subset_left.trans (hT₀S.trans hS₀B))) hφ₀
    have hLF₀ : f1IsLocalOpMap D₀n W (LF 0) (fun f p => f (ai 0 (Φ₀ p))) :=
      local_compose hφ₀ hQF₀ hL₀
    have hQF₁ := (Q 1).forward E₁n N₁ hE₁n.1 hE₁n.2.1 hE₁n.2.2.1 hN₁.1 hN₁.2
      hN₁U hE₁n.2.2.2.1
    have hQB₁ := (Q 1).inverse Y₁n D₁n hY₁no hY₁nc hY₁nU
      hD₁n.1 hD₁n.2.1 hD₁n.2.2.1 hD₁n.2.2.2.2
    have hQInv₁ := (Q 1).right_op Y₁n D₁n hY₁no hY₁nc hY₁nU
      hD₁n.1 hD₁n.2.1 hD₁n.2.2.1 hD₁n.2.2.2.1 hD₁n.2.2.2.2
    have hLB₁ : ∀ m P, f1ZIsAnalytic m E₁n P → f1ZEqOn D₁n (LB 1 (LF 1 P)) P :=
      carry_buffered_inverse (k := (Q 1).k) (kInv := (Q 1).kInv) (L := J₁.L t μ) (K := J₁.K t μ)
        ⟨hD₁n.1,hD₁n.2.1⟩ hD₁nE hQF₁ hQB₁ (fun m P hP => (hInv₁n t htA μ hμ₁ m P hP).1) hQInv₁
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hOp₂,_,_,_,_,_,_,_⟩ := J₂.cert
    have hΨ₂ : MapsTo Ψ₂ Y₂n Vin := fun _ hp => hZ₂nV ((hMaps₂n t htA μ hμ₂).2.2 hp)
    have hK₂ := (hOp₂ t htA μ (hΩ₂nΩ hμ₂)).2 Vin Y₂n hVino hVinc hVinI
      hY₂no hY₂nc (hY₂nR.trans hR₂T) hΨ₂
    have hQB₂ := (Q 2).inverse Y₂n D₂n hY₂no hY₂nc hY₂nU
      hD₂n.1 hD₂n.2.1 hD₂n.2.2.1 hD₂n.2.2.2.2
    have hLB₂ : ∀ m P, f1ZIsAnalytic m Vin P → f1ZIsAnalytic m D₂n (LB 2 P) :=
      fun m P hP => (hQB₂.2.2.2.2.1 m _ (hK₂.2.2.2.2.1 m P hP).1).1
    let Dn : Fin 3 → Set F1PhasePt := ![D₀n,D₁n,D₂n]
    let Un : Fin 3 → Set F1PhasePt := ![W,N₁,Vin]
    have hDn (a : Fin 3) : IsOpen (Dn a) ∧ f1IsConic (Dn a) ∧ Dn a ⊆ O.UOp (I a) := by
      fin_cases a
      · exact ⟨hD₀n.1,hD₀n.2,hD₀nX.trans (hXsub 0)⟩
      · exact ⟨hD₁n.1,hD₁n.2.1,hD₁n.2.2.1.trans (hXsub 1)⟩
      · exact ⟨hD₂n.1,hD₂n.2.1,hD₂n.2.2.1.trans (hXsub 2)⟩
    have hUn (a : Fin 3) : IsOpen (Un a) ∧ f1IsConic (Un a) := by
      fin_cases a
      · exact ⟨hWo,hWc⟩
      · exact hN₁
      · exact ⟨hVino,hVinc⟩
    have hAd := buffered_operator_associator hF hO I Dn Un E₁n LF LB (ai 0 ∘ Φ₀)
      hDn hUn (hD₀nD.trans hD₀3) hE₁n.1 hE₁n.2.1
      (fun _ hp => hE₁Ov (hE₁nB hp).1) hD₁nE
      (fun _ hp => hp.1.2) (fun _ hp => hp.2) (fun _ hp => (hE₁nB hp).2)
      (hAi₀n.comp hφ₀) hLF₀ hLB₂ hLB₁
    exact hAd.2.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards

