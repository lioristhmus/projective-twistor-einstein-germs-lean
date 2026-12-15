module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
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

private theorem phase_project (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    contactProjection (contactScale y t) = y := by
  change p9ToH2Pt (f1PhaseToContact (contactScale y t)) = y
  rw [show f1PhaseToContact (contactScale y t) = h2ToP9Pt y from contact_phase_inverse _ ht,
    contact_contact_inverse]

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

private theorem phase_window_center {D : Set H2ContactPt} {y : H2ContactPt}
    (hy : y ∈ D) {t : ℂ} (ht : t ≠ 0) : contactScale y t ∈ phaseWindow D :=
  ⟨ht,by change contactProjection (contactScale y t) ∈ D; rw [phase_project y ht]; exact hy⟩

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

private theorem lift_eval (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (contactScale y t) = contactScale (J y) ((d y)⁻¹*t) := by
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,
    contact_phase_inverse _ ht,contact_contact_inverse]
  rfl

private theorem lift_maps {A B : Set H2ContactPt} {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (h : MapsTo J A B) (hd : ∀ y ∈ A, d y ≠ 0) :
    MapsTo (h4CentralContactLiftV1 J d) (phaseWindow A) (phaseWindow B) := by
  intro p hp
  have hp' := phase_reconstruct p hp.1
  rw [← hp',lift_eval J d _ hp.1]
  exact phase_window_center (h hp.2) (mul_ne_zero (inv_ne_zero (hd _ hp.2)) hp.1)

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
    (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
    let w := contactFoot (O.OOp i j)
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let b := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let e := O.cY j i ∘ h2ToP9Pt
    IsOpen w ∧ ContinuousOn g w ∧ ContinuousOn c w ∧ LeftInvOn b g w ∧
      ∀ y ∈ w, c y ≠ 0 ∧ e (g y) * c y = 1 := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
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

private theorem chart_inverse_preimages {ι : Type} {O : IndependentOperatorTuple ι}
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) {X : Set H2ContactPt}
    (hX : IsOpen X) (hXC : X ⊆ G.COld) :
    ∀ (D : Set F1PhasePt), IsOpen D → f1IsConic D →
      let H := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
      IsOpen (phaseWindow X ∩ H ⁻¹' D) ∧ f1IsConic (phaseWindow X ∩ H ⁻¹' D) := by
  intro D hD hDc
  have hcn (y : H2ContactPt) (hy : y ∈ X) : G.d (G.JInv y) ≠ 0 :=
    (G.contact _ (G.JInv_maps (hXC hy))).1
  have hI := G.JInv_analytic.continuousOn.mono hXC
  exact lift_preimage hX hD hDc hI
    (((G.d_analytic.continuousOn.comp hI) (fun _ hy => G.JInv_maps (hXC hy))).inv₀ hcn)
    (fun _ hy => inv_ne_zero (hcn _ hy))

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

private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem vector_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z :=
  funext fun k => by fin_cases k <;> rfl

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
    (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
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

private theorem centered_lift_pair {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {b₁ b₂ : Bool} {u : H3ModQ} {i : ι} (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    {U X P T : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (hX : IsOpen X) (hXc : f1IsConic X) (hP : IsOpen P) (hPc : f1IsConic P)
    (hT : IsOpen T) (hTc : f1IsConic T) (hTU : T ⊆ U)
    (h0 : h1ChosenStraighteningAxisV1 0 1 ∈ T)
    (hJT : MapsTo (h4CentralContactLiftV1 G.J G.d) T (X ∩ P)) :
    let j := h4CentralContactLiftV1 G.J G.d
    let jInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    ∃ D₀ : Set F1PhasePt, IsOpen D₀ ∧ f1IsConic D₀ ∧ D₀ ⊆ P ∩ X ∧
      j (h1ChosenStraighteningAxisV1 0 1) ∈ D₀ ∧
      ∀ D ⊆ D₀, IsOpen D → f1IsConic D →
        ∃ C : Set F1PhasePt, IsOpen C ∧ f1IsConic C ∧ C ⊆ T ∧
          MapsTo j C D ∧ MapsTo jInv D C ∧
          (j (h1ChosenStraighteningAxisV1 0 1) ∈ D → h1ChosenStraighteningAxisV1 0 1 ∈ C) := by
  intro j jInv
  let T' := T ∩ phaseWindow G.CNew
  have hWinT := phase_window_spec G.contact_open_new
  have hTo : IsOpen T' := hT.inter hWinT.1
  have hT'c : f1IsConic T' := conic_inter hTc hWinT.2.1
  have hStart : h1ChosenStraighteningAxisV1 0 1 ∈ phaseWindow G.CNew := by
    have he : h1ChosenStraighteningAxisV1 0 1 = contactScale 0 1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> rfl
      · fin_cases k <;> simp [h1ChosenStraighteningAxisV1,f1ContactToPhase,h2ToP9Pt]
    rw [he]
    exact phase_window_center G.contact_center_new one_ne_zero
  let Dpart := phaseWindow G.COld ∩ jInv ⁻¹' T'
  have hPart : IsOpen Dpart ∧ f1IsConic Dpart :=
    chart_inverse_preimages G G.contact_open_old Subset.rfl T' hTo hT'c
  let D₀ := (P ∩ X) ∩ Dpart
  have hCent : j (h1ChosenStraighteningAxisV1 0 1) ∈ D₀ := by
    obtain ⟨hx,hp⟩ := hJT h0
    refine ⟨⟨hp,hx⟩,lift_maps G.J_maps (fun y hy => (G.contact y hy).1) hStart,?_⟩
    change jInv (j (h1ChosenStraighteningAxisV1 0 1)) ∈ T'
    have hh : jInv (j (h1ChosenStraighteningAxisV1 0 1)) = h1ChosenStraighteningAxisV1 0 1 :=
      Q.left_phase (hTU h0)
    rw [hh]
    exact ⟨h0,hStart⟩
  refine ⟨D₀,(hP.inter hX).inter hPart.1,conic_inter (conic_inter hPc hXc) hPart.2,
    inter_subset_left,hCent,?_⟩
  intro D hD ho hc
  let C := T' ∩ j ⁻¹' D
  have hc' := lift_preimage G.contact_open_new ho hc G.J_analytic.continuousOn
    G.d_analytic.continuousOn (fun y hy => (G.contact y hy).1)
  have hC : IsOpen C ∧ f1IsConic C :=
    restrict_pair_shape (inter_subset_right : T' ⊆ phaseWindow G.CNew) hTo hT'c hc'
  refine ⟨C,hC.1,hC.2,fun _ hp => hp.1.1,fun _ hp => hp.2,?_,fun h => ⟨⟨h0,hStart⟩,h⟩⟩
  intro p hp
  have hpD := hD hp
  refine ⟨hpD.2.2,?_⟩
  change j (jInv p) ∈ D
  have hh : j (jInv p) = p := Q.right_phase hpD.1.2
  rwa [hh]

private theorem old_center_hits_other_ray {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι} (hO : IsH3PointAlgebroidV4 Lam O)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j)
    {D : Set F1PhasePt} (hDc : f1IsConic D)
    (hD : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) ∈ D) :
    f1ContactSymplect (O.phiY i j) (O.cY i j)
      (h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1)) ∈ D := by
  let p := O.Q x b₁ b₂ (u 0,u 1)
  let yi := atlasCoord O.phiY p i
  let yj := atlasCoord O.phiY p j
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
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

private def goodAngle (β σ : P1P1Chart) (u : H3ModQ) : Set H3ModQ :=
  {q | (β.1 ≠ σ.1 → (q+u) 0 ≠ 0) ∧ (β.2 ≠ σ.2 → (q+u) 1 ≠ 0)}

private def changedAngle (β σ : P1P1Chart) (u q : H3ModQ) : H3ModQ :=
  let w := p1p1Coord β σ ((q+u) 0,(q+u) 1)
  ![w.1,w.2]

private def unchangedAngle (β σ : P1P1Chart) (u w : H3ModQ) : H3ModQ :=
  let q := p1p1Coord σ β (w 0,w 1)
  (![q.1,q.2] : H3ModQ) - u

private theorem good_angle_open (β σ : P1P1Chart) (u : H3ModQ) : IsOpen (goodAngle β σ u) := by
  have H (v w : Bool) (k : Fin 2) : IsOpen {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} := by
    by_cases he : v = w
    · have hh : {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} = univ := by
        ext q
        simp [he]
      rw [hh]; exact isOpen_univ
    · have hh : {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} =
          {q : H3ModQ | (q+u) k ≠ 0} := by
        ext q; exact ⟨fun h => h he,fun h _ => h⟩
      rw [hh]
      exact isOpen_ne.preimage ((continuous_apply k).comp (continuous_id.add continuous_const))
  exact (H β.1 σ.1 0).inter (H β.2 σ.2 1)

private theorem change_inv (β σ : P1P1Chart) (u : H3ModQ) :
    Function.LeftInverse (unchangedAngle β σ u) (changedAngle β σ u) := by
  intro q
  change (![ (p1p1Coord σ β (p1p1Coord β σ ((q+u) 0,(q+u) 1))).1,
    (p1p1Coord σ β (p1p1Coord β σ ((q+u) 0,(q+u) 1))).2] : H3ModQ) - u = q
  rw [angular_inv,vector_eta,add_sub_cancel_right]

private theorem inv_change (β σ : P1P1Chart) (u : H3ModQ) :
    Function.LeftInverse (changedAngle β σ u) (unchangedAngle β σ u) := by
  intro q
  unfold changedAngle unchangedAngle
  simp only [sub_add_cancel]
  change (![ (p1p1Coord β σ (p1p1Coord σ β (q 0,q 1))).1,
    (p1p1Coord β σ (p1p1Coord σ β (q 0,q 1))).2] : H3ModQ) = q
  rw [angular_inv,vector_eta]

private theorem changed_angle_open (β σ : P1P1Chart) (u : H3ModQ) {A : Set H3ModQ}
    (hA : IsOpen A) (hAdm : A ⊆ goodAngle β σ u) :
    IsOpen (changedAngle β σ u '' A) := by
  let Adm := goodAngle σ β (0 : H3ModQ)
  have hAdmOpen : IsOpen Adm := good_angle_open σ β 0
  have hAn : AnalyticOnNhd ℂ (unchangedAngle β σ u) Adm := by
    intro w hw
    have h1 : σ.1 ≠ β.1 → w 0 ≠ 0 := by
      intro h; simpa only [add_zero] using hw.1 h
    have h2 : σ.2 ≠ β.2 → w 1 ≠ 0 := by
      intro h; simpa only [add_zero] using hw.2 h
    exact (angular_analytic σ β w h1 h2).sub analyticAt_const
  have he : changedAngle β σ u '' A = Adm ∩ unchangedAngle β σ u ⁻¹' A := by
    ext w
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hd := angular_other_nonzero β σ ((q+u) 0,(q+u) 1) (hAdm hq).1 (hAdm hq).2
      refine ⟨?_,?_⟩
      · change (σ.1 ≠ β.1 → (changedAngle β σ u q+0) 0 ≠ 0) ∧
          (σ.2 ≠ β.2 → (changedAngle β σ u q+0) 1 ≠ 0)
        rw [add_zero]
        exact hd
      · change unchangedAngle β σ u (changedAngle β σ u q) ∈ A
        rwa [change_inv β σ u q]
    · intro hw
      exact ⟨unchangedAngle β σ u w,hw.2,inv_change β σ u w⟩
  rw [he]
  exact hAn.continuousOn.isOpen_inter_preimage hAdmOpen hA

private theorem axis_one_continuous : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
  refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const
  fin_cases k
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1

private theorem scale_contact (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1,c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c*t) := by
  refine Prod.ext rfl (funext ?_)
  intro k
  fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem lifts_of_axis {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q₀ : ℂ × ℂ} {V : Set H3ModQ} {z θ : ℝ}
    {s : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {I IInv : OpModSec → OpModSec}
    (hS : H1ChosenStraighteningV1 O x i q₀ V z θ s st I IInv)
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    {B : Set H3ModQ} {D : Set F1PhasePt} (hB : IsOpen B) (hBV : B ⊆ V)
    (hDo : IsOpen D) (hDc : f1IsConic D) (hDU : D ⊆ O.UOp i)
    (hAxis : ∀ q ∈ B, ∃ t : ℂ, t ≠ 0 ∧ s (h1ChosenStraighteningAxisV1 q t) ∈ D) :
    OpModDomLiftsInto O x i D (h1SymbolCone B) := by
  obtain ⟨_,_,_,hz,hθ,hDom,_,_,_,_,hRead,_,_⟩ := hS
  have hd : h1SymbolCone B ⊆ O.modDom x i := by
    rintro ⟨⟨a,b⟩,t⟩ hp
    exact hDom _ (hBV hp.1) _ hp.2
  refine ⟨hDo,hDc,hDU,h4c2_isOpen_opCone hB,initial_cone_hom B,hd,?_⟩
  rintro ⟨⟨a,b⟩,t⟩ hp
  obtain ⟨γ,hγ,hSg⟩ := hAxis ![a,b] hp.1
  obtain ⟨v,hv,he⟩ := hRead _ (chosen_axis_mem (hBV hp.1) hz hθ hγ)
  let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (a,b)) i
  have he' : s (h1ChosenStraighteningAxisV1 (![a,b] : H3ModQ) γ) = f1ContactToPhase y v := he
  rw [he'] at hSg
  have H := hDc _ hSg (t/v) (div_ne_zero hp.2 hv)
  rw [scale_contact,div_mul_cancel₀ _ hv] at H
  exact ⟨((hStd.2.1 i (a,b) t).mp (hd hp)).2,H⟩

private theorem angle_coherent (β σ τ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ τ (p1p1Coord β σ z) = p1p1Coord β τ z := by
  have h (b s t : Bool) (c : ℂ) : p1FactorCoord s t (p1FactorCoord b s c) = p1FactorCoord b t c := by
    cases b <;> cases s <;> cases t <;> simp [p1FactorCoord]
  exact Prod.ext (h β.1 σ.1 τ.1 z.1) (h β.2 σ.2 τ.2 z.2)

private theorem overlap_angle_nonzero (β σ τ : P1P1Chart) (u q : H3ModQ)
    (hi : q ∈ goodAngle β σ u) (hj : q ∈ goodAngle β τ u) :
    (σ.1 ≠ τ.1 → changedAngle β σ u q 0 ≠ 0) ∧
    (σ.2 ≠ τ.2 → changedAngle β σ u q 1 ≠ 0) := by
  constructor
  · intro h
    change p1FactorCoord β.1 σ.1 ((q+u) 0) ≠ 0
    by_cases he : β.1 = σ.1
    · have hn : β.1 ≠ τ.1 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.1 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.1 he)
  · intro h
    change p1FactorCoord β.2 σ.2 ((q+u) 1) ≠ 0
    by_cases he : β.2 = σ.2
    · have hn : β.2 ≠ τ.2 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.2 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.2 he)

private theorem old_angular_pair {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} (hO : IsH3PointAlgebroidV4 Lam O) (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (i j : ι) (β : P1P1Chart) (u : H3ModQ) {A : Set H3ModQ} {Di Dj : Set F1PhasePt}
    (hAi : A ⊆ goodAngle β (O.modPatch i) u) (hAj : A ⊆ goodAngle β (O.modPatch j) u)
    (hDi : Di ⊆ O.OOp i j) (hDj : Dj ⊆ O.OOp j i)
    (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)))
    (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))) :
    OpModOvPair O x i j (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))
      (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let χi := changedAngle β σ u
  let χj := changedAngle β τ u
  let Wi := h1SymbolCone (χi '' A)
  let Wj := h1SymbolCone (χj '' A)
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := (hO.2.2.2.2.2.2.2.2.2.2.2.2).1.1
  have oneSide (i j : ι) (Di Dj : Set F1PhasePt)
      (hAi : A ⊆ goodAngle β (O.modPatch i) u) (hAj : A ⊆ goodAngle β (O.modPatch j) u)
      (hDi : Di ⊆ O.OOp i j)
      (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)))
      (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))) :
      ∀ p ∈ h1SymbolCone (changedAngle β (O.modPatch i) u '' A),
        p ∈ opModDomOv O x i j ∧ (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,p.2) ∈
          h1SymbolCone (changedAngle β (O.modPatch j) u '' A) := by
    intro p hp
    obtain ⟨q,hqa,hqp⟩ := hp.1
    let σ := O.modPatch i
    let τ := O.modPatch j
    let z := ((q+u) 0,(q+u) 1)
    have hw : p1p1Coord β σ z = p.1 := by
      exact Prod.ext (congrFun hqp 0) (congrFun hqp 1)
    have he : p1p1Coord σ τ p.1 = p1p1Coord β τ z := by
      rw [← hw,angle_coherent]
    have hNext : (p1p1Coord σ τ p.1,p.2) ∈ h1SymbolCone (changedAngle β τ u '' A) := by
      refine ⟨⟨q,hqa,?_⟩,hp.2⟩
      change (![ (p1p1Coord β τ z).1,(p1p1Coord β τ z).2] : H3ModQ) =
        ![(p1p1Coord σ τ p.1).1,(p1p1Coord σ τ p.1).2]
      rw [he]
    obtain ⟨hc1,hc2⟩ := overlap_angle_nonzero β σ τ u q (hAi hqa) (hAj hqa)
    have hp1 : σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by
      intro hh
      have h : changedAngle β σ u q 0 = p.1.1 := congrFun hqp 0
      rw [← h]
      exact hc1 hh
    have hp2 : σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by
      intro hh
      have h : changedAngle β σ u q 1 = p.1.2 := congrFun hqp 1
      rw [← h]
      exact hc2 hh
    have hpSame := hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 _ (same_chart_parameters σ τ p.1 hp1 hp2)
    have hHere := hLi.2.2.2.2.2.2 p hp
    have hThere := (hLj.2.2.2.2.2.2 _ hNext).1
    let a := O.Q x σ.1 σ.2 p.1
    let b := O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)
    have hSame : AtlasSame O.OY O.phiY a b := hpSame
    have hb : b.2 ∈ O.OY b.1 j := hThere
    have htr := hAt.2.2.2.2.2.2.1 a.1 b.1 j a.2 hSame.1 (by rw [hSame.2]; exact hb)
    exact ⟨⟨hLi.2.2.2.2.2.1 hp,hp1,hp2,hHere.1,htr.1,hDi hHere.2,hLj.2.2.2.2.2.1 hNext⟩,hNext⟩
  have hwi := oneSide i j Di Dj hAi hAj hDi hLi hLj
  have hwj := oneSide j i Dj Di hAj hAi hDj hLj hLi
  exact ⟨hLj.2.2.2.1, hLj.2.2.2.2.1, fun p hp => (hwj p hp).1,
    hLi.2.2.2.1,hLi.2.2.2.2.1, fun p hp => (hwi p hp).1,fun p hp => (hwi p hp).2⟩

private theorem center_in_original_overlap {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι}
    (hLocal : h3PointSkyDataV4 O x)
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

set_option maxHeartbeats 1500000 in
private theorem eqMod_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn W a b) (h' : opModEqOn W b c) : opModEqOn W a c :=
  fun n p hp => (h n p hp).trans (h' n p hp)

private theorem congr_triple_inverse
    {A B C D : Set ((ℂ × ℂ) × ℂ)}
    {F FInv G GInv H HInv : OpModSec → OpModSec}
    (hF : ∀ d u, opModIsAnalytic d A u → opModIsAnalytic d B (F u))
    (hG : ∀ d u, opModIsAnalytic d B u → opModIsAnalytic d C (G u))
    (hH : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d D (H u))
    (hHi : ∀ d u, opModIsAnalytic d D u → opModIsAnalytic d C (HInv u))
    (hGi : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d B (GInv u))
    (hGcon : ∀ d u v, opModIsAnalytic d C u → opModIsAnalytic d C v →
      opModEqOn C u v → opModEqOn B (GInv u) (GInv v))
    (hFcon : ∀ d u v, opModIsAnalytic d B u → opModIsAnalytic d B v →
      opModEqOn B u v → opModEqOn A (FInv u) (FInv v))
    (hFL : ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (F u)) u)
    (hGL : ∀ d u, opModIsAnalytic d B u → opModEqOn B (GInv (G u)) u)
    (hHL : ∀ d u, opModIsAnalytic d C u → opModEqOn C (HInv (H u)) u) :
    ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (GInv (HInv (H (G (F u)))))) u := by
  intro d u hu
  have hfu := hF d u hu
  have hgfu := hG d (F u) hfu
  have hhgfu := hH d (G (F u)) hgfu
  have hret := hGcon d _ _ (hHi d _ hhgfu) hgfu (hHL d _ hgfu)
  have hlast := hFcon d _ _ (hGi d _ (hHi d _ hhgfu)) hfu (eqMod_trans hret (hGL d _ hfu))
  exact eqMod_trans hlast (hFL d _ hu)

private theorem restrict_lifts {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {D : Set F1PhasePt} {S T : Set H3ModQ}
    (h : OpModDomLiftsInto O x i D (h1SymbolCone S)) (hT : IsOpen T) (hTS : T ⊆ S) :
    OpModDomLiftsInto O x i D (h1SymbolCone T) :=
  ⟨h.1,h.2.1,h.2.2.1,h4c2_isOpen_opCone hT,initial_cone_hom T,
    fun _ hp => h.2.2.2.2.2.1 ⟨hTS hp.1,hp.2⟩,
    fun _ hp => h.2.2.2.2.2.2 _ ⟨hTS hp.1,hp.2⟩⟩

theorem S_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4_v1
    (hChart : T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4)
    (hDescent : T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4) :
    T_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4 := by
  intro ι O Lam x hO hLocal β u i j G K Ui Uj Xi Xj Qi Qj hOpen h0 hi₁ hi₂ hj₁ hj₂
    g gInv χ z₀ Vi Vj zi θi zj θj si sj sti stj isoi isoiInv isoj isojInv hSi hSj
  have hUio := hOpen Ui (by simp)
  have hUjo := hOpen Uj (by simp)
  have hXio := hOpen Xi (by simp)
  have hXjo := hOpen Xj (by simp)
  obtain ⟨ViOld,riOld,tiOld,Pi,Ki,Vsi,Vai,rsi,tsi,rai,tai,τi,τiInv,hVsi,hVai,hVsiVi,_,h0i,
    _,_,_,_,hrai,htai,_,hTiUi,hPiU,_,hJiMap,hΦi,_,_,_,_,hAxisI,_,_,_,_,_,hLawsI⟩ :=
    hChart ι Lam O hO x hLocal β u i G Ui Xi Qi hUio.1 hUio.2 hXio.1 hXio.2 h0.1 hi₁ hi₂
      Vi zi θi si sti isoi isoiInv hSi
  obtain ⟨VjOld,rjOld,tjOld,Pj,Kj,Vsj,Vaj,rsj,tsj,raj,taj,τj,τjInv,hVsj,hVaj,hVsjVj,_,h0j,
    _,_,_,_,hraj,htaj,_,hTjUj,hPjU,_,hJjMap,hΦj,_,_,_,_,hAxisJ,_,_,_,_,_,hLawsJ⟩ :=
    hChart ι Lam O hO x hLocal β u j K Uj Xj Qj hUjo.1 hUjo.2 hXjo.1 hXjo.2 h0.2 hj₁ hj₂
      Vj zj θj sj stj isoj isojInv hSj
  let ai := h4CentralContactLiftV1 G.J G.d
  let aj := h4CentralContactLiftV1 K.J K.d
  let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
  let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
  let a₀ := h1ChosenStraighteningAxisV1 (0 : H3ModQ) 1
  let Ti := h3Tube Vai rai tai
  let Tj := h3Tube Vaj raj taj
  have haTi : a₀ ∈ Ti := (chosen_axis_mem h0i hrai htai one_ne_zero).1
  have haTj : a₀ ∈ Tj := (chosen_axis_mem h0j hraj htaj one_ne_zero).1
  obtain ⟨Bi,hBio,hBic,hBiX,hiBi,hCi⟩ :=
    centered_lift_pair G Qi hXio.1 hXio.2 Pi.open_U Pi.conic_U
      (chosen_isOpen_h3Tube hVai _ _) (chosen_isConic_h3Tube _ _ _) hTiUi haTi hJiMap
  obtain ⟨Bj,hBjo,hBjc,hBjX,hjBj,hCj⟩ :=
    centered_lift_pair K Qj hXjo.1 hXjo.2 Pj.open_U Pj.conic_U
      (chosen_isOpen_h3Tube hVaj _ _) (chosen_isConic_h3Tube _ _ _) hTjUj haTj hJjMap
  let Bi' := Bi ∩ O.OOp i j
  let Bj' := Bj ∩ O.OOp j i
  have hBic' : f1IsConic Bi' := conic_inter hBic (hO.1.2.1 i j).2.1
  have hBjc' : f1IsConic Bj' := conic_inter hBjc (hO.1.2.1 j i).2.1
  have hBio' : IsOpen Bi' := hBio.inter (hO.1.2.1 i j).1
  have hBjo' : IsOpen Bj' := hBjo.inter (hO.1.2.1 j i).1
  have hiBi' : ai a₀ ∈ Bi' := ⟨hiBi,center_in_original_overlap hLocal G K⟩
  have hjBj' : aj a₀ ∈ Bj' := ⟨hjBj,center_in_original_overlap hLocal K G⟩
  let Di := Bi' ∩ g ⁻¹' Bj'
  let Dj := Bj' ∩ gInv ⁻¹' Bi' 
  obtain ⟨hgo,hwinI⟩ := actual_edge_window hO i j
  obtain ⟨hgio,hwinJ⟩ := actual_edge_window hO j i
  obtain ⟨hDio,hDic⟩ := hwinI Bi' Bj' inter_subset_right hBio' hBic' hBjo' hBjc'
  obtain ⟨hDjo,hDjc⟩ := hwinJ Bj' Bi' inter_subset_right hBjo' hBjc' hBio' hBic'
  have hgD : MapsTo g Di Dj := by
    intro p hp
    refine ⟨hp.2,?_⟩
    change gInv (g p) ∈ Bi' 
    have hh : gInv (g p) = p := hgo hp.1.2
    rw [hh]
    exact hp.1
  have hgiD : MapsTo gInv Dj Di := by
    intro p hp
    refine ⟨hp.2,?_⟩
    change g (gInv p) ∈ Bj' 
    have hh : g (gInv p) = p := hgio hp.1.2
    rw [hh]
    exact hp.1
  have hiDi : ai a₀ ∈ Di := ⟨hiBi',old_center_hits_other_ray hO G K hBjc' hjBj'⟩
  have hjDj : aj a₀ ∈ Dj := ⟨hjBj',old_center_hits_other_ray hO K G hBic' hiBi'⟩
  obtain ⟨Ci,hCio,hCic,hCiT,hai,hii,haCi⟩ := hCi Di (fun _ h => h.1.1) hDio hDic
  obtain ⟨Cj,hCjo,hCjc,hCjT,haj,hji,haCj⟩ := hCj Dj (fun _ h => h.1.1) hDjo hDjc
  let A := (((Vai ∩ Vaj) ∩ goodAngle β (O.modPatch i) u) ∩ goodAngle β (O.modPatch j) u) ∩
    (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) ⁻¹' (Ci ∩ Cj)
  have hAo : IsOpen A := (((hVai.inter hVaj).inter (good_angle_open β (O.modPatch i) u)).inter
    (good_angle_open β (O.modPatch j) u)).inter ((hCio.inter hCjo).preimage axis_one_continuous)
  have hAdmI0 : (0 : H3ModQ) ∈ goodAngle β (O.modPatch i) u := by
    change (β.1 ≠ (O.modPatch i).1 → (0+u) 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch i).2 → (0+u) 1 ≠ 0)
    rw [zero_add]
    exact ⟨hi₁,hi₂⟩
  have hAdmJ0 : (0 : H3ModQ) ∈ goodAngle β (O.modPatch j) u := by
    change (β.1 ≠ (O.modPatch j).1 → (0+u) 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch j).2 → (0+u) 1 ≠ 0)
    rw [zero_add]
    exact ⟨hj₁,hj₂⟩
  have h0A : (0 : H3ModQ) ∈ A := ⟨⟨⟨⟨h0i,h0j⟩,hAdmI0⟩,hAdmJ0⟩,haCi hiDi,haCj hjDj⟩
  have hAi : A ⊆ Vai := fun _ hp => hp.1.1.1.1
  have hAj : A ⊆ Vaj := fun _ hp => hp.1.1.1.2
  have hAgI : A ⊆ goodAngle β (O.modPatch i) u := fun _ hp => hp.1.1.2
  have hAgJ : A ⊆ goodAngle β (O.modPatch j) u := fun _ hp => hp.1.2
  have hAxes (q : H3ModQ) (hq : q ∈ A) (t : ℂ) (ht : t ≠ 0) :
      h1ChosenStraighteningAxisV1 q t ∈ Ci ∩ Cj := by
    rw [← chosen_axis_scale]
    exact conic_inter hCic hCjc _ hq.2 t ht
  let Si := χ i '' A
  let Sj := χ j '' A
  have hSio : IsOpen Si := changed_angle_open β (O.modPatch i) u hAo hAgI
  have hSjo : IsOpen Sj := changed_angle_open β (O.modPatch j) u hAo hAgJ
  have hSiVsi : Si ⊆ Vsi := by
    rintro _ ⟨q,hq,rfl⟩
    have h := hΦi (chosen_axis_mem (hAi hq) hrai htai one_ne_zero).1
    let ω := ((G.d (0,q,0)) * (si (h1ChosenStraighteningAxisV1 (χ i q) 1)).2 0)⁻¹
    change (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsi rsi tsi at h
    have hEq : (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ i q) (ω * 1) := (hAxisI q (hAi hq) 1 one_ne_zero).2.1
    rw [hEq] at h
    have hh : (![χ i q 0,χ i q 1] : H3ModQ) ∈ Vsi := h.2.1
    rwa [vector_eta] at hh
  have hSjVsj : Sj ⊆ Vsj := by
    rintro _ ⟨q,hq,rfl⟩
    have h := hΦj (chosen_axis_mem (hAj hq) hraj htaj one_ne_zero).1
    let ω := ((K.d (0,q,0)) * (sj (h1ChosenStraighteningAxisV1 (χ j q) 1)).2 0)⁻¹
    change (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsj rsj tsj at h
    have hEq : (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ j q) (ω * 1) := (hAxisJ q (hAj hq) 1 one_ne_zero).2.1
    rw [hEq] at h
    have hh : (![χ j q 0,χ j q 1] : H3ModQ) ∈ Vsj := h.2.1
    rwa [vector_eta] at hh
  obtain ⟨W₀,hW₀,_,_,hLocalAt⟩ := hLocal
  obtain ⟨hSky,_,hStd,_⟩ := hLocalAt x (mem_of_mem_nhds hW₀)
  have hDiPX : Di ⊆ Pi.U ∩ Xi := fun _ hp => hBiX hp.1.1
  have hDjPX : Dj ⊆ Pj.U ∩ Xj := fun _ hp => hBjX hp.1.1
  have hLi : OpModDomLiftsInto O x i Di (h1SymbolCone Si) := by
    apply lifts_of_axis hSi hStd hSio (hSiVsi.trans hVsiVi) hDio hDic
      (fun _ hp => hPiU (hDiPX hp).1)
    rintro _ ⟨q,hq,rfl⟩
    let ω := ((G.d (0,q,0)) * (si (h1ChosenStraighteningAxisV1 (χ i q) 1)).2 0)⁻¹
    have hEq : (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ i q) (ω * 1) := (hAxisI q (hAi hq) 1 one_ne_zero).2.1
    have hA := hΦi (chosen_axis_mem (hAi hq) hrai htai one_ne_zero).1
    change (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsi rsi tsi at hA
    rw [hEq] at hA
    have hF : si (h1ChosenStraighteningAxisV1 (χ i q) (ω * 1)) =
        ai (h1ChosenStraighteningAxisV1 q 1) := (hAxisI q (hAi hq) 1 one_ne_zero).1
    exact ⟨ω * 1,hA.1,hF.symm ▸ hai (hAxes q hq 1 one_ne_zero).1⟩
  have hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone Sj) := by
    apply lifts_of_axis hSj hStd hSjo (hSjVsj.trans hVsjVj) hDjo hDjc
      (fun _ hp => hPjU (hDjPX hp).1)
    rintro _ ⟨q,hq,rfl⟩
    let ω := ((K.d (0,q,0)) * (sj (h1ChosenStraighteningAxisV1 (χ j q) 1)).2 0)⁻¹
    have hEq : (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ j q) (ω * 1) := (hAxisJ q (hAj hq) 1 one_ne_zero).2.1
    have hA := hΦj (chosen_axis_mem (hAj hq) hraj htaj one_ne_zero).1
    change (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsj rsj tsj at hA
    rw [hEq] at hA
    have hF : sj (h1ChosenStraighteningAxisV1 (χ j q) (ω * 1)) =
        aj (h1ChosenStraighteningAxisV1 q 1) := (hAxisJ q (hAj hq) 1 one_ne_zero).1
    exact ⟨ω * 1,hA.1,hF.symm ▸ haj (hAxes q hq 1 one_ne_zero).2⟩
  have hDiO : Di ⊆ O.OOp i j := fun _ hp => hp.1.2
  have hDjO : Dj ⊆ O.OOp j i := fun _ hp => hp.1.2
  have hOvI := old_angular_pair hO hSky i j β u hAgI hAgJ hDiO hDjO hLi hLj
  have hOvJ := old_angular_pair hO hSky j i β u hAgJ hAgI hDjO hDiO hLj hLi
  have hχSi : MapsTo (χ i) A Si := fun q hq => ⟨q,hq,rfl⟩
  have hχSj : MapsTo (χ j) A Sj := fun q hq => ⟨q,hq,rfl⟩
  have hχIi : MapsTo (unchangedAngle β (O.modPatch i) u) Si A := by
    rintro _ ⟨q,hq,rfl⟩
    change unchangedAngle β (O.modPatch i) u (changedAngle β (O.modPatch i) u q) ∈ A
    rwa [change_inv β (O.modPatch i) u q]
  have hχIj : MapsTo (unchangedAngle β (O.modPatch j) u) Sj A := by
    rintro _ ⟨q,hq,rfl⟩
    change unchangedAngle β (O.modPatch j) u (changedAngle β (O.modPatch j) u q) ∈ A
    rwa [change_inv β (O.modPatch j) u q]
  obtain ⟨hFi,hFiInv,hFiL,hFiR,_,_⟩ :=
    hLawsI Si A hSio hSiVsi hAo hAi hχSi hχIi Di Ci hDio hDic hDiPX hCio hCic hCiT hai hii
      (fun q hq t ht => (hAxes q hq t ht).1) hLi
  obtain ⟨hFj,hFjInv,hFjL,hFjR,_,_⟩ :=
    hLawsJ Sj A hSjo hSjVsj hAo hAj hχSj hχIj Dj Cj hDjo hDjc hDjPX hCjo hCjc hCjT haj hji
      (fun q hq t ht => (hAxes q hq t ht).2) hLj
  have hDiXi : Di ⊆ Xi := hDiPX.trans inter_subset_right
  have hDjXj : Dj ⊆ Xj := hDjPX.trans inter_subset_right
  obtain ⟨hM,_,hRoot⟩ :=
    hDescent hO hStd i j G.J K.J G.JInv K.JInv G.d K.d Ui Uj Xi Xj Qi Qj Ci Cj Di Dj
      A A Si Sj (τi ∘ isoi) (isoiInv ∘ τiInv) (τj ∘ isoj) (isojInv ∘ τjInv)
      hCio hCic (hCiT.trans hTiUi) hCjo hCjc (hCjT.trans hTjUj) hDiXi hDjXj hDiO hai hgD hji hAo hAo
      (fun p hp => (hAxes _ hp.1 p.2 hp.2).1) (fun p hp => (hAxes _ hp.1 p.2 hp.2).2)
      hOvI hOvJ hLi hLj hFi hFiInv hFj hFjInv hFiL hFiR hFjL hFjR

  have hStdFull := hStd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTau,hTauInv,_,_⟩ := hStd
  obtain ⟨inv,hinv⟩ := hTauInv i j
  let Fi := τi ∘ isoi
  let Fj := τj ∘ isoj
  let FiInv := isoiInv ∘ τiInv
  let FjInv := isojInv ∘ τjInv
  let M := Fi ∘ O.tauMod x i j ∘ FjInv
  let MInv := Fj ∘ inv ∘ FiInv
  have hLocalM (A' : Set H3ModQ) (hA'o : IsOpen A') (hAAA : A' ⊆ A) :
      let W' := h1SymbolCone A'
      (∀ d v, opModIsAnalytic d W' v →
        opModIsAnalytic d W' (M v) ∧ opModIsAnalytic d W' (MInv v) ∧
        opModEqOn W' (MInv (M v)) v ∧ opModEqOn W' (M (MInv v)) v) ∧
      (∀ d v w, opModIsAnalytic d W' v → opModIsAnalytic d W' w → opModEqOn W' v w →
        opModEqOn W' (M v) (M w) ∧ opModEqOn W' (MInv v) (MInv w)) := by
    let Si' := χ i '' A'
    let Sj' := χ j '' A'
    have hSi's : Si' ⊆ Si := image_mono hAAA
    have hSj's : Sj' ⊆ Sj := image_mono hAAA
    have hAgI' := hAAA.trans hAgI
    have hAgJ' := hAAA.trans hAgJ
    have hSi'o := changed_angle_open β (O.modPatch i) u hA'o hAgI'
    have hSj'o := changed_angle_open β (O.modPatch j) u hA'o hAgJ'
    have hLi' := restrict_lifts hLi hSi'o hSi's
    have hLj' := restrict_lifts hLj hSj'o hSj's
    have hOvI' := old_angular_pair hO hSky i j β u hAgI' hAgJ' hDiO hDjO hLi' hLj'
    have hOvJ' := old_angular_pair hO hSky j i β u hAgJ' hAgI' hDjO hDiO hLj' hLi'
    have hFiMap : MapsTo (χ i) A' Si' := fun q hq => ⟨q,hq,rfl⟩
    have hFjMap : MapsTo (χ j) A' Sj' := fun q hq => ⟨q,hq,rfl⟩
    have hFiInvMap : MapsTo (unchangedAngle β (O.modPatch i) u) Si' A' := by
      rintro _ ⟨q,hq,rfl⟩
      change unchangedAngle β (O.modPatch i) u (changedAngle β (O.modPatch i) u q) ∈ A'
      rwa [change_inv β (O.modPatch i) u q]
    have hFjInvMap : MapsTo (unchangedAngle β (O.modPatch j) u) Sj' A' := by
      rintro _ ⟨q,hq,rfl⟩
      change unchangedAngle β (O.modPatch j) u (changedAngle β (O.modPatch j) u q) ∈ A'
      rwa [change_inv β (O.modPatch j) u q]
    obtain ⟨hFi',hFiInv',hFiL',hFiR',_,_⟩ :=
      hLawsI Si' A' hSi'o (hSi's.trans hSiVsi) hA'o (hAAA.trans hAi)
        hFiMap hFiInvMap Di Ci hDio hDic hDiPX hCio hCic hCiT hai hii
        (fun q hq t ht => (hAxes q (hAAA hq) t ht).1) hLi'
    obtain ⟨hFj',hFjInv',hFjL',hFjR',_,_⟩ :=
      hLawsJ Sj' A' hSj'o (hSj's.trans hSjVsj) hA'o (hAAA.trans hAj)
        hFjMap hFjInvMap Dj Cj hDjo hDjc hDjPX hCjo hCjc hCjT haj hji
        (fun q hq t ht => (hAxes q (hAAA hq) t ht).2) hLj'
    obtain ⟨hOldCong,_,_,hOldAn⟩ := hTau i j _ _ hOvI'
    obtain ⟨hInvCong,_,_,hInvAn,hInvL,hInvR⟩ := hinv _ _ hOvI' hOvJ'
    have hMAn d v hv := hFi'.2.2.2.1 d _ (hOldAn d _ (hFjInv'.2.2.2.1 d v hv))
    have hMInvAn d v hv := hFj'.2.2.2.1 d _ (hInvAn d _ (hFiInv'.2.2.2.1 d v hv))
    have hMLeft := congr_triple_inverse (F := FjInv) (FInv := Fj) (G := O.tauMod x i j)
      (GInv := inv) (H := Fi) (HInv := FiInv) hFjInv'.2.2.2.1 hOldAn hFi'.2.2.2.1
      hFiInv'.2.2.2.1 hInvAn hInvCong hFj'.1 hFjR' hInvL hFiL'
    have hMRight := congr_triple_inverse (F := FiInv) (FInv := Fi) (G := inv)
      (GInv := O.tauMod x i j) (H := Fj) (HInv := FjInv) hFiInv'.2.2.2.1 hInvAn hFj'.2.2.2.1
      hFjInv'.2.2.2.1 hOldAn hOldCong hFi'.1 hFiR' hInvR hFjL'
    refine ⟨fun d v hv => ⟨hMAn d v hv,hMInvAn d v hv,hMLeft d v hv,hMRight d v hv⟩,?_⟩
    intro d v w hv hw he
    have hJv := hFjInv'.2.2.2.1 d v hv
    have hJw := hFjInv'.2.2.2.1 d w hw
    have hIv := hFiInv'.2.2.2.1 d v hv
    have hIw := hFiInv'.2.2.2.1 d w hw
    exact ⟨hFi'.1 d _ _ (hOldAn d _ hJv) (hOldAn d _ hJw)
      (hOldCong d _ _ hJv hJw (hFjInv'.1 d v w hv hw he)),
      hFj'.1 d _ _ (hInvAn d _ hIv) (hInvAn d _ hIw)
        (hInvCong d _ _ hIv hIw (hFiInv'.1 d v w hv hw he))⟩
  have hA := (hLocalM A hAo Subset.rfl).1
  have hMinv d v hv := (hA d v hv).2.1
  have hML d v hv := (hA d v hv).2.2.1
  have hMR d v hv := (hA d v hv).2.2.2
  have hMarks (t : ℂ) (ht : t ≠ 0) :
      ((χ i 0 0,χ i 0 1),t) ∈ h1SymbolCone Si ∧ ((χ j 0 0,χ j 0 1),t) ∈ h1SymbolCone Sj := by
    constructor
    · refine ⟨?_,ht⟩
      rw [vector_eta]
      exact hχSi h0A
    · refine ⟨?_,ht⟩
      rw [vector_eta]
      exact hχSj h0A
  refine ⟨A,Si,Sj,Ci,Cj,Di,Dj,τi,τiInv,τj,τjInv,inv,hAo,h0A,hSio,hSjo,rfl,rfl,?_,
    hCiT.trans hTiUi,hCjT.trans hTjUj,(fun _ h => ⟨hDiXi h,hDiO h⟩),
    (fun _ h => ⟨hDjXj h,hDjO h⟩),hai,hii,haj,hji,hgD,hgiD,hAxes,hMarks,hOvI,hOvJ,
    hLi,hLj,hFi,hFiInv,hFj,hFjInv,hM,hMinv,hML,hMR,hLocalM,hRoot,?_⟩
  · intro D hD
    simp only [mem_insert_iff,mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact ⟨hCio,hCic⟩
    · exact ⟨hCjo,hCjc⟩
    · exact ⟨hDio,hDic⟩
    · exact ⟨hDjo,hDjc⟩
  · intro N hNo hNc haN
    let BjN := Bj' ∩ (phaseWindow K.COld ∩ ajInv ⁻¹' N)
    have hBjGuard := chart_inverse_preimages K K.contact_open_old Subset.rfl N hNo hNc
    have hBjNo : IsOpen BjN := hBjo'.inter hBjGuard.1
    have hBjNc : f1IsConic BjN := conic_inter hBjc' hBjGuard.2
    have hPc : a₀ ∈ phaseWindow K.CNew := by
      have he : a₀ = contactScale 0 1 := by
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · fin_cases k <;> rfl
        · fin_cases k <;> simp [a₀,h1ChosenStraighteningAxisV1,f1ContactToPhase,h2ToP9Pt]
      rw [he]
      exact phase_window_center K.contact_center_new one_ne_zero
    have haKold : aj a₀ ∈ phaseWindow K.COld :=
      lift_maps K.J_maps (fun y hy => (K.contact y hy).1) hPc
    have hKback : ajInv (aj a₀) = a₀ := Qj.left_phase (hTjUj haTj)
    have hjBjN : aj a₀ ∈ BjN := by
      refine ⟨hjBj',haKold,?_⟩
      change ajInv (aj a₀) ∈ N
      rwa [hKback]
    let DiN := Bi' ∩ g ⁻¹' BjN
    let DjN := BjN ∩ gInv ⁻¹' Bi'
    obtain ⟨hDiNo,hDiNc⟩ := hwinI Bi' BjN inter_subset_right hBio' hBic' hBjNo hBjNc
    obtain ⟨hDjNo,hDjNc⟩ := hwinJ BjN Bi' (fun _ hp => hp.1.2) hBjNo hBjNc hBio' hBic'
    have hDiNs : DiN ⊆ Di := fun _ hp => ⟨hp.1,hp.2.1⟩
    have hDjNs : DjN ⊆ Dj := fun _ hp => ⟨hp.1.1,hp.2⟩
    have hGoN : MapsTo g DiN DjN := by
      intro p hp
      refine ⟨hp.2,?_⟩
      change gInv (g p) ∈ Bi'
      have hh : gInv (g p) = p := hgo hp.1.2
      rw [hh]
      exact hp.1
    have hiDiN : ai a₀ ∈ DiN := ⟨hiBi',old_center_hits_other_ray hO G K hBjNc hjBjN⟩
    have hjDjN : aj a₀ ∈ DjN := ⟨hjBjN,old_center_hits_other_ray hO K G hBic' hiBi'⟩
    obtain ⟨CiN,hCiNo,hCiNc,hCiNT,haiN,hiiN,h0CiN⟩ :=
      hCi DiN (fun _ hp => hp.1.1) hDiNo hDiNc
    obtain ⟨CjN,hCjNo,hCjNc,hCjNT,hajN,hjiN,h0CjN⟩ :=
      hCj DjN (fun _ hp => hp.1.1.1) hDjNo hDjNc
    have hCjNN : CjN ⊆ N := by
      intro p hp
      have he := (hajN hp).1.2.2
      change ajInv (aj p) ∈ N at he
      have hh : ajInv (aj p) = p := Qj.left_phase (hTjUj (hCjNT hp))
      rw [hh] at he
      exact he
    let A' := A ∩ (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) ⁻¹' (CiN ∩ CjN)
    have hA'o : IsOpen A' := hAo.inter ((hCiNo.inter hCjNo).preimage axis_one_continuous)
    refine ⟨A',hA'o,⟨h0A,h0CiN hiDiN,h0CjN hjDjN⟩,inter_subset_left,?_⟩
    intro B hBo hBA'
    have hBA : B ⊆ A := hBA'.trans inter_subset_left
    have hAxesN (q : H3ModQ) (hq : q ∈ B) (t : ℂ) (ht : t ≠ 0) :
        h1ChosenStraighteningAxisV1 q t ∈ CiN ∩ CjN := by
      rw [← chosen_axis_scale]
      exact conic_inter hCiNc hCjNc _ (hBA' hq).2 t ht
    let SiN := χ i '' B
    let SjN := χ j '' B
    have hSiNs : SiN ⊆ Si := image_mono hBA
    have hSjNs : SjN ⊆ Sj := image_mono hBA
    have hSiNo := changed_angle_open β (O.modPatch i) u hBo (hBA.trans hAgI)
    have hSjNo := changed_angle_open β (O.modPatch j) u hBo (hBA.trans hAgJ)
    have hLiN : OpModDomLiftsInto O x i DiN (h1SymbolCone SiN) := by
      apply lifts_of_axis hSi hStdFull hSiNo (hSiNs.trans (hSiVsi.trans hVsiVi)) hDiNo hDiNc
        (fun _ hp => hPiU (hDiPX (hDiNs hp)).1)
      rintro _ ⟨q,hq,rfl⟩
      let ω := ((G.d (0,q,0)) * (si (h1ChosenStraighteningAxisV1 (χ i q) 1)).2 0)⁻¹
      have hE : (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) =
          h1ChosenStraighteningAxisV1 (χ i q) (ω * 1) := (hAxisI q (hAi (hBA hq)) 1 one_ne_zero).2.1
      have hA' := hΦi (chosen_axis_mem (hAi (hBA hq)) hrai htai one_ne_zero).1
      change (Pi.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsi rsi tsi at hA'
      rw [hE] at hA'
      have hF : si (h1ChosenStraighteningAxisV1 (χ i q) (ω * 1)) =
          ai (h1ChosenStraighteningAxisV1 q 1) := (hAxisI q (hAi (hBA hq)) 1 one_ne_zero).1
      exact ⟨ω * 1,hA'.1,hF.symm ▸ haiN (hAxesN q hq 1 one_ne_zero).1⟩
    have hLjN : OpModDomLiftsInto O x j DjN (h1SymbolCone SjN) := by
      apply lifts_of_axis hSj hStdFull hSjNo (hSjNs.trans (hSjVsj.trans hVsjVj)) hDjNo hDjNc
        (fun _ hp => hPjU (hDjPX (hDjNs hp)).1)
      rintro _ ⟨q,hq,rfl⟩
      let ω := ((K.d (0,q,0)) * (sj (h1ChosenStraighteningAxisV1 (χ j q) 1)).2 0)⁻¹
      have hE : (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) =
          h1ChosenStraighteningAxisV1 (χ j q) (ω * 1) := (hAxisJ q (hAj (hBA hq)) 1 one_ne_zero).2.1
      have hA' := hΦj (chosen_axis_mem (hAj (hBA hq)) hraj htaj one_ne_zero).1
      change (Pj.inv ∘ aj) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vsj rsj tsj at hA'
      rw [hE] at hA'
      have hF : sj (h1ChosenStraighteningAxisV1 (χ j q) (ω * 1)) =
          aj (h1ChosenStraighteningAxisV1 q 1) := (hAxisJ q (hAj (hBA hq)) 1 one_ne_zero).1
      exact ⟨ω * 1,hA'.1,hF.symm ▸ hajN (hAxesN q hq 1 one_ne_zero).2⟩
    have hOvIN := old_angular_pair hO hSky i j β u (hBA.trans hAgI) (hBA.trans hAgJ)
      (hDiNs.trans hDiO) (hDjNs.trans hDjO) hLiN hLjN
    have hOvJN := old_angular_pair hO hSky j i β u (hBA.trans hAgJ) (hBA.trans hAgI)
      (hDjNs.trans hDjO) (hDiNs.trans hDiO) hLjN hLiN
    have hMapI : MapsTo (χ i) B SiN := fun q hq => ⟨q,hq,rfl⟩
    have hMapJ : MapsTo (χ j) B SjN := fun q hq => ⟨q,hq,rfl⟩
    have hMapII : MapsTo (unchangedAngle β (O.modPatch i) u) SiN B := by
      rintro _ ⟨q,hq,rfl⟩
      change unchangedAngle β (O.modPatch i) u (changedAngle β (O.modPatch i) u q) ∈ B
      rwa [change_inv β (O.modPatch i) u q]
    have hMapJI : MapsTo (unchangedAngle β (O.modPatch j) u) SjN B := by
      rintro _ ⟨q,hq,rfl⟩
      change unchangedAngle β (O.modPatch j) u (changedAngle β (O.modPatch j) u q) ∈ B
      rwa [change_inv β (O.modPatch j) u q]
    obtain ⟨hFIN,hFIIN,hFIL,hFIR,_,_⟩ := hLawsI SiN B hSiNo (hSiNs.trans hSiVsi)
      hBo (hBA.trans hAi) hMapI hMapII DiN CiN hDiNo hDiNc (hDiNs.trans hDiPX)
      hCiNo hCiNc hCiNT haiN hiiN (fun q hq t ht => (hAxesN q hq t ht).1) hLiN
    obtain ⟨hFJN,hFJIN,hFJL,hFJR,_,_⟩ := hLawsJ SjN B hSjNo (hSjNs.trans hSjVsj)
      hBo (hBA.trans hAj) hMapJ hMapJI DjN CjN hDjNo hDjNc (hDjNs.trans hDjPX)
      hCjNo hCjNc hCjNT hajN hjiN (fun q hq t ht => (hAxesN q hq t ht).2) hLjN
    have hSemi := (hDescent hO hStdFull i j G.J K.J G.JInv K.JInv G.d K.d Ui Uj Xi Xj Qi Qj
      CiN CjN DiN DjN B B SiN SjN Fi FiInv Fj FjInv hCiNo hCiNc (hCiNT.trans hTiUi)
      hCjNo hCjNc (hCjNT.trans hTjUj) (hDiNs.trans hDiXi) (hDjNs.trans hDjXj) (hDiNs.trans hDiO)
      haiN hGoN hjiN hBo hBo (fun p hp => (hAxesN _ hp.1 p.2 hp.2).1)
      (fun p hp => (hAxesN _ hp.1 p.2 hp.2).2) hOvIN hOvJN hLiN hLjN
      hFIN hFIIN hFJN hFJIN hFIL hFIR hFJL hFJR).1
    refine ⟨hSemi.1,hSemi.2.1,hSemi.2.2.1,hSemi.2.2.2.1,?_⟩
    intro m d P v hP hv
    have hP' : f1ZIsAnalytic m CjN P :=
      ⟨fun k hk p hp => hP.1 k hk p (hCjNN hp),hCjNo,hCjNc,
        fun l => ⟨(hP.2.2.2.1 l).1.mono hCjNN,
          fun p hp => (hP.2.2.2.1 l).2 p (hCjNN hp)⟩,
        fun K hK hsub => hP.2.2.2.2 K hK (hsub.trans hCjNN)⟩
    exact hSemi.2.2.2.2 m d P v hP' hv

end ProjectiveTwistorEinsteinGerms.Cards

end
