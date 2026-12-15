module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Topology Matrix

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

private theorem phase_window_ball (a : H2ContactPt) (r : ℝ) :
    phaseWindow (ball a r) = h2ConicTube a r := by
  ext q
  change (_ ∧ dist (contactProjection q) a < r) ↔ _
  rw [dist_eq_norm]
  rfl

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

private theorem footprint_in {U : Set F1PhasePt} (hU : f1IsConic U) :
    phaseWindow (contactFoot U) ⊆ U := by
  intro p hp
  have h := hU _ hp.2 (p.2 0) hp.1
  have he : ((contactScale (contactProjection p) 1).1,
      (p.2 0) • (contactScale (contactProjection p) 1).2) = contactScale (contactProjection p) (p.2 0) := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  rw [he,phase_reconstruct p hp.1] at h
  exact h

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

private theorem lift_comp_three {A : Set H2ContactPt}
    {J g Inv : H2ContactPt → H2ContactPt} {d c e : H2ContactPt → ℂ}
    (hd : ∀ x ∈ A, d x ≠ 0) (hc : ∀ x ∈ A, c (J x) ≠ 0)
    (he : ∀ x ∈ A, e (Inv (g (J x))) ≠ 0) :
    EqOn (h4CentralContactLiftV1 (Inv ∘ g ∘ J)
      (fun y => c (J y) * d y / e (Inv (g (J y)))))
      (h4CentralContactLiftV1 Inv (fun y => (e (Inv y))⁻¹) ∘
        h4CentralContactLiftV1 g c ∘ h4CentralContactLiftV1 J d) (phaseWindow A) := by
  intro p hp
  let x := contactProjection p
  have hdx := hd x hp.2
  have hcx := hc x hp.2
  have hex := he x hp.2
  have ht : p.2 0 ≠ 0 := hp.1
  have ht1 := mul_ne_zero (inv_ne_zero hdx) ht
  have ht2 := mul_ne_zero (inv_ne_zero hcx) ht1
  have hp' : contactScale x (p.2 0) = p := phase_reconstruct p hp.1
  have hCalc :
      (c (J x)*d x / e (Inv (g (J x))))⁻¹*p.2 0 =
        ((e (Inv (g (J x))))⁻¹)⁻¹*((c (J x))⁻¹*((d x)⁻¹*p.2 0)) := by
    field_simp [hdx,hcx,hex]
  change h4CentralContactLiftV1 (Inv ∘ g ∘ J)
    (fun y => c (J y)*d y / e (Inv (g (J y)))) p =
      h4CentralContactLiftV1 Inv (fun y => (e (Inv y))⁻¹)
        (h4CentralContactLiftV1 g c (h4CentralContactLiftV1 J d p))
  conv_lhs => rw [← hp', lift_eval _ _ _ ht]
  conv_rhs => rw [← hp', lift_eval J d _ ht, lift_eval g c _ ht1,
    lift_eval Inv (fun y => (e (Inv y))⁻¹) _ ht2]
  exact congrArg (contactScale (Inv (g (J x)))) hCalc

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

private theorem match_contact_windows
    {J Inv : H2ContactPt → H2ContactPt} {A B : Set H2ContactPt}
    (hA : IsOpen A) (hB : IsOpen B)
    (hJa : ContinuousOn J A) (hIa : ContinuousOn Inv B)
    (hL : LeftInvOn Inv J A) (hR : LeftInvOn J Inv B) :
    let A' := A ∩ J ⁻¹' B
    let B' := B ∩ Inv ⁻¹' A
    IsOpen A' ∧ IsOpen B' ∧ MapsTo J A' B' ∧ MapsTo Inv B' A' := by
  refine ⟨hJa.isOpen_inter_preimage hA hB,hIa.isOpen_inter_preimage hB hA,?_,?_⟩
  · intro x hx
    refine ⟨hx.2,?_⟩
    change Inv (J x) ∈ A
    rw [hL hx.1]
    exact hx.1
  · intro x hx
    refine ⟨hx.2,?_⟩
    change J (Inv x) ∈ B
    rw [hR hx.1]
    exact hx.1

private theorem choose_quantization (h4a : T_h_4a_sheaf_contact_quant_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) :
    ∃ (A B : Set H2ContactPt), IsOpen A ∧ IsOpen B ∧ 0 ∈ A ∧ G.J 0 ∈ B ∧
      A ⊆ G.CNew ∧ B ⊆ G.COld ∧
      ∀ (U X : Set H2ContactPt), IsOpen U → IsOpen X → U ⊆ A → X ⊆ B →
        MapsTo G.J U X → MapsTo G.JInv X U →
        Nonempty (H4CentralChartQuantizationV1 G.J G.JInv G.d (phaseWindow U) (phaseWindow X)) := by
  obtain ⟨r1,hr1,h1⟩ := isOpen_iff.mp G.contact_open_new 0 G.contact_center_new
  have hJ0 := G.J_maps G.contact_center_new
  obtain ⟨r2,hr2,h2⟩ := isOpen_iff.mp G.contact_open_old _ hJ0
  let r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hrA : ball (0 : H2ContactPt) r ⊆ G.CNew := (ball_subset_ball (min_le_left _ _)).trans h1
  have hrB : ball (G.J 0) r ⊆ G.COld := (ball_subset_ball (min_le_right _ _)).trans h2
  obtain ⟨Ω,rs,rt,rr,ri,k,l,_hΩ,hΩ0,_hΩs,hrr,hrrs,hrs,hri,hrit,hrt,
    _hfM,_hrM,_hiM,hf,hl,hRI,hLI,_hF,_hL⟩ := h4a.1 ℂ univ 0 r
      (fun _ => G.J) (fun _ => G.JInv) (fun _ => G.d) isOpen_univ (mem_univ _) hr
      (fun p hp => AnalyticAt.comp (f := Prod.snd) (g := G.J) (G.J_analytic p.2 (hrA hp.2)) analyticAt_snd)
      (fun p hp => AnalyticAt.comp (f := Prod.snd) (g := G.JInv) (G.JInv_analytic p.2 (hrB hp.2)) analyticAt_snd)
      (fun p hp => AnalyticAt.comp (f := Prod.snd) (g := G.d) (G.d_analytic p.2 (hrA hp.2)) analyticAt_snd)
      (G.contact _ G.contact_center_new).1
      (fun _ _ x hx v => (G.contact x (hrA hx)).2 v)
      (Filter.eventually_of_mem ((isOpen_univ.prod G.contact_open_new).mem_nhds
        (show ((0 : ℂ),(0 : H2ContactPt)) ∈ univ ×ˢ G.CNew from ⟨mem_univ _,G.contact_center_new⟩))
        (fun p hp => G.left_inv hp.2))
      (Filter.eventually_of_mem ((isOpen_univ.prod G.contact_open_old).mem_nhds
        (show ((0 : ℂ),G.J 0) ∈ univ ×ˢ G.COld from ⟨mem_univ _,hJ0⟩))
        (fun p hp => G.right_inv hp.2))
  let A := ball (0 : H2ContactPt) ri
  let B := ball (G.J 0) rr
  have hA0 : A ⊆ G.CNew := (ball_subset_ball (hrit.trans hrt)).trans hrA
  have hB0 : B ⊆ G.COld := (ball_subset_ball (hrrs.trans hrs)).trans hrB
  refine ⟨A,B,isOpen_ball,isOpen_ball,mem_ball_self hri,mem_ball_self hrr,hA0,hB0,?_⟩
  intro U X _hU _hX hUA hXB hJ hI
  have hAi : phaseWindow U ⊆ h2ConicTube 0 ri := by
    rw [← phase_window_ball]
    exact fun _ h => ⟨h.1,hUA h.2⟩
  have hAt : phaseWindow U ⊆ h2ConicTube 0 rt :=
    fun _ h => ⟨h.1,lt_of_lt_of_le (hAi h).2 hrit⟩
  have hBr : phaseWindow X ⊆ h2ConicTube (G.J 0) rr := by
    rw [← phase_window_ball]
    exact fun _ h => ⟨h.1,hXB h.2⟩
  have hBs : phaseWindow X ⊆ h2ConicTube (G.J 0) rs :=
    fun _ h => ⟨h.1,lt_of_lt_of_le (hBr h).2 hrrs⟩
  have hn (y : H2ContactPt) (hy : y ∈ U) : G.d y ≠ 0 := (G.contact _ (hA0 (hUA hy))).1
  have hForward := lift_maps hJ hn
  have hReverse := lift_maps (d := fun y => (G.d (G.JInv y))⁻¹) hI
    (fun _ hy => inv_ne_zero (hn _ (hI hy)))
  have hLeft : LeftInvOn G.JInv G.J U := fun _ hy => G.left_inv (hA0 (hUA hy))
  have hRight : LeftInvOn G.J G.JInv X := fun _ hy => G.right_inv (hB0 (hXB hy))
  have hPLeft := lift_left (e := fun y => (G.d (G.JInv y))⁻¹) hLeft hn
    (fun x hx => by rw [hLeft hx,inv_mul_cancel₀ (hn x hx)])
  have hPRight := lift_left (e := G.d) hRight (fun _ hx => inv_ne_zero (hn _ (hI hx)))
    (fun x hx => mul_inv_cancel₀ (hn (G.JInv x) (hI hx)))
  refine ⟨⟨k 0,l 0,hForward,hReverse,hPLeft,hPRight,?_,?_,?_,?_⟩⟩
  · intro X' U' hX' hXc hXs hU' hUc hUs hm
    exact hf 0 hΩ0 X' U' hX' hXc (hXs.trans hBs) hU' hUc (hUs.trans hAt) hm
  · intro U' X' hU' hUc hUs hX' hXc hXs hm
    exact hl 0 hΩ0 U' X' hU' hUc (hUs.trans hAt) hX' hXc (hXs.trans hBr) hm
  · intro U' X' hU' hUc hUs hX' hXc hXs hm hn
    exact hLI 0 hΩ0 _ _ _ hU' hUc (hUs.trans hAt) hX' hXc (hXs.trans hBr)
      hU' hUc (hUs.trans hAi) Subset.rfl hn hm
  · intro U' X' hU' hUc hUs hX' hXc hXs hm hn
    exact hRI 0 hΩ0 _ _ _ hX' hXc (hXs.trans hBs) hU' hUc (hUs.trans hAt)
      hX' hXc (hXs.trans hBr) Subset.rfl hm hn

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

private theorem compose_local {U V W : Set F1PhasePt} {Φ Ψ Θ : F1PhasePt → F1PhasePt}
    {g h : F1ZSym → F1ZSym} (hMap : MapsTo Ψ W V) (hPhase : EqOn (Φ ∘ Ψ) Θ W)
    (h1 : f1IsLocalOpMap U V g (fun f q => f (Φ q)))
    (h2 : f1IsLocalOpMap V W h (fun f q => f (Ψ q))) :
    f1IsLocalOpMap U W (fun P => h (g P)) (fun f q => f (Θ q)) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Ψ q) (hMap hq)).trans (congrArg _ (hPhase hq)))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private theorem compose_three_sheaf {U V X Y : Set F1PhasePt}
    {F G H Θ : F1PhasePt → F1PhasePt} {k l m : F1ZSym → F1ZSym}
    (hF : MapsTo F U X) (hG : MapsTo G X Y)
    (hpreG : ∀ D : Set F1PhasePt, IsOpen D → f1IsConic D →
      IsOpen (X ∩ G ⁻¹' D) ∧ f1IsConic (X ∩ G ⁻¹' D))
    (hpreH : ∀ D : Set F1PhasePt, IsOpen D → f1IsConic D →
      IsOpen (Y ∩ H ⁻¹' D) ∧ f1IsConic (Y ∩ H ⁻¹' D))
    (hk : f1IsSheafLocalOpMap X U k F) (hl : f1IsSheafLocalOpMap Y X l G)
    (hm : f1IsSheafLocalOpMap V Y m H) (hΘ : EqOn Θ (H ∘ G ∘ F) U) :
    f1IsSheafLocalOpMap V U (k ∘ l ∘ m) Θ := by
  intro V' U' hVo hVc hVV hUo hUc hUU hM
  let Y' := Y ∩ H ⁻¹' V'
  let X' := X ∩ G ⁻¹' Y'
  obtain ⟨hYo,hYc⟩ := hpreH V' hVo hVc
  obtain ⟨hXo,hXc⟩ := hpreG Y' hYo hYc
  have hFY : MapsTo F U' X' := by
    intro p hp
    have hX := hF (hUU hp)
    refine ⟨hX,hG hX,?_⟩
    change (H ∘ G ∘ F) p ∈ V'
    rw [← hΘ (hUU hp)]
    exact hM hp
  have hmid : f1IsLocalOpMap V' X' (l ∘ m) (fun f q => f ((H ∘ G) q)) :=
    compose_local (U := V') (V := Y') (W := X') (g := m) (h := l)
      (Φ := H) (Ψ := G) (Θ := H ∘ G) (fun _ h => h.2) (fun _ _ => rfl)
      (hm V' Y' hVo hVc hVV hYo hYc (fun _ h => h.1) (fun _ h => h.2))
      (hl Y' X' hYo hYc (fun _ h => h.1) hXo hXc (fun _ h => h.1) (fun _ h => h.2))
  have hEq : EqOn ((H ∘ G) ∘ F) Θ U' := fun p hp => (hΘ (hUU hp)).symm
  exact compose_local (U := V') (V := X') (W := U') (g := l ∘ m) (h := k)
    (Φ := H ∘ G) (Ψ := F) (Θ := Θ) hFY hEq hmid
    (hk X' U' hXo hXc (fun _ h => h.1) hUo hUc hUU hFY)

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

private theorem compose_phase_pairs {U V X Y : Set F1PhasePt}
    {F F' H H' g g' Φ Ψ : F1PhasePt → F1PhasePt}
    (hF : MapsTo F U X) (hF' : MapsTo F' X U)
    (hH : MapsTo H V Y) (hH' : MapsTo H' Y V)
    (hG : MapsTo g X Y) (hG' : MapsTo g' Y X)
    (hfl : LeftInvOn F' F U) (hfr : LeftInvOn F F' X)
    (hhl : LeftInvOn H' H V) (hhr : LeftInvOn H H' Y)
    (hgl : LeftInvOn g' g X) (hgr : LeftInvOn g g' Y)
    (hΦ : EqOn Φ (H' ∘ g ∘ F) U) (hΨ : EqOn Ψ (F' ∘ g' ∘ H) V) :
    MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧ LeftInvOn Φ Ψ V := by
  have hM : MapsTo Φ U V := fun p hp => (hΦ hp).symm ▸ hH' (hG (hF hp))
  have hN : MapsTo Ψ V U := fun p hp => (hΨ hp).symm ▸ hF' (hG' (hH hp))
  refine ⟨hM,hN,?_,?_⟩
  · intro p hp
    rw [hΨ (hM hp),hΦ hp]
    simp only [Function.comp_apply,hhr (hG (hF hp)),hgl (hF hp),hfl hp]
  · intro p hp
    rw [hΦ (hN hp),hΨ hp]
    simp only [Function.comp_apply,hfr (hG' (hH hp)),hgr (hH hp),hhl hp]

theorem S_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4_v1
    (h4a : T_h_4a_sheaf_contact_quant_v1) : T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4 := by
  intro ι Lam O hO
  obtain ⟨W_sky,hWn,hWo,hCoverage⟩ := hO.2.2.2.2.2.2.2.2.1
  refine ⟨W_sky,hWn,hWo,?_⟩
  intro x₀ hx₀ b₁ b₂ u₀ i j G K
  obtain ⟨A,B,hA,hB,hA0,hB0,hAG,hBG,hQi⟩ := choose_quantization h4a G
  obtain ⟨C,D,hC,hD,hC0,hD0,hCK,hDK,hQj⟩ := choose_quantization h4a K
  let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
  let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
  let c := O.cY i j ∘ h2ToP9Pt
  let e := O.cY j i ∘ h2ToP9Pt
  let Ci := contactFoot (O.OOp i j)
  let Cj := contactFoot (O.OOp j i)
  obtain ⟨hCi,hg,hc,hgL,hcL⟩ := actual_edge_properties hO i j
  obtain ⟨hCj,hgInv,he,hgR,hcR⟩ := actual_edge_properties hO j i
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hi := (G.visible x₀ G.center_W u₀ G.center_old).1
  have hj := (K.visible x₀ K.center_W u₀ K.center_old).1
  have hCi0 : G.J 0 ∈ Ci := by
    change f1ContactToPhase (h2ToP9Pt (G.J 0)) 1 ∈ O.OOp i j
    rw [G.at_center,p9_contact_inverse]
    exact (hCoverage x₀ hx₀ b₁ b₂ (u₀ 0,u₀ 1) 1 one_ne_zero).2.1 i j hi hj
  have hCj0 : K.J 0 ∈ Cj := by
    change f1ContactToPhase (h2ToP9Pt (K.J 0)) 1 ∈ O.OOp j i
    rw [K.at_center,p9_contact_inverse]
    exact (hCoverage x₀ hx₀ b₁ b₂ (u₀ 0,u₀ 1) 1 one_ne_zero).2.1 j i hj hi
  have hg0 : g (G.J 0) = K.J 0 := by
    rw [G.at_center,K.at_center]
    simpa only [g,p9_contact_inverse] using congrArg p9ToH2Pt (overlap_coords hAt hi hj).2
  have hgInv0 : gInv (K.J 0) = G.J 0 := by
    rw [K.at_center,G.at_center]
    simpa only [gInv,p9_contact_inverse] using congrArg p9ToH2Pt (overlap_coords hAt hj hi).2
  let Xi0 := (B ∩ Ci) ∩ G.JInv ⁻¹' A
  let Xj0 := (D ∩ Cj) ∩ K.JInv ⁻¹' C
  have hXicont : ContinuousOn G.JInv (B ∩ Ci) :=
    G.JInv_analytic.continuousOn.mono (fun _ h => hBG h.1)
  have hXjcont : ContinuousOn K.JInv (D ∩ Cj) :=
    K.JInv_analytic.continuousOn.mono (fun _ h => hDK h.1)
  have hXi0 : IsOpen Xi0 := hXicont.isOpen_inter_preimage (hB.inter hCi) hA
  have hXj0 : IsOpen Xj0 := hXjcont.isOpen_inter_preimage (hD.inter hCj) hC
  have hXi00 : G.J 0 ∈ Xi0 := ⟨⟨hB0,hCi0⟩,by
    change G.JInv (G.J 0) ∈ A
    rw [G.left_inv G.contact_center_new]
    exact hA0⟩
  have hXj00 : K.J 0 ∈ Xj0 := ⟨⟨hD0,hCj0⟩,by
    change K.JInv (K.J 0) ∈ C
    rw [K.left_inv K.contact_center_new]
    exact hC0⟩
  let Xi := Xi0 ∩ g ⁻¹' Xj0
  let Xj := Xj0 ∩ gInv ⁻¹' Xi0
  obtain ⟨hXi,hXj,hgXY,hgYX⟩ := match_contact_windows hXi0 hXj0
    (hg.mono (fun _ h => h.1.2)) (hgInv.mono (fun _ h => h.1.2))
    (fun _ h => hgL h.1.2) (fun _ h => hgR h.1.2)
  have hXiC : Xi ⊆ Ci := fun _ h => h.1.1.2
  have hXjC : Xj ⊆ Cj := fun _ h => h.1.1.2
  have hXiB : Xi ⊆ B := fun _ h => h.1.1.1
  have hXjD : Xj ⊆ D := fun _ h => h.1.1.1
  have hXi₀ : G.J 0 ∈ Xi := ⟨hXi00,show g (G.J 0) ∈ Xj0 by rw [hg0]; exact hXj00⟩
  have hXj₀ : K.J 0 ∈ Xj := ⟨hXj00,show gInv (K.J 0) ∈ Xi0 by rw [hgInv0]; exact hXi00⟩
  let Ui := A ∩ G.J ⁻¹' Xi
  let Uj := C ∩ K.J ⁻¹' Xj
  have hUi : IsOpen Ui := (G.J_analytic.continuousOn.mono hAG).isOpen_inter_preimage hA hXi
  have hUj : IsOpen Uj := (K.J_analytic.continuousOn.mono hCK).isOpen_inter_preimage hC hXj
  have hJi : MapsTo G.J Ui Xi := fun _ h => h.2
  have hJj : MapsTo K.J Uj Xj := fun _ h => h.2
  have hJInv : MapsTo G.JInv Xi Ui := by
    intro y hy
    refine ⟨hy.1.2,?_⟩
    change G.J (G.JInv y) ∈ Xi
    rwa [G.right_inv (hBG (hXiB hy))]
  have hKInv : MapsTo K.JInv Xj Uj := by
    intro y hy
    refine ⟨hy.1.2,?_⟩
    change K.J (K.JInv y) ∈ Xj
    rwa [K.right_inv (hDK (hXjD hy))]
  obtain ⟨Qi⟩ := hQi Ui Xi hUi hXi (fun _ h => h.1) hXiB hJi hJInv
  obtain ⟨Qj⟩ := hQj Uj Xj hUj hXj (fun _ h => h.1) hXjD hJj hKInv
  let U := phaseWindow Ui
  let V := phaseWindow Uj
  let X := phaseWindow Xi
  let Y := phaseWindow Xj
  have hFitX : X ⊆ O.OOp i j := fun _ hp => footprint_in (hO.1.2.1 i j).2.1 ⟨hp.1,hXiC hp.2⟩
  have hFitY : Y ⊆ O.OOp j i := fun _ hp => footprint_in (hO.1.2.1 j i).2.1 ⟨hp.1,hXjC hp.2⟩
  have hgP : MapsTo (h4CentralContactLiftV1 g c) X Y := lift_maps hgXY (fun _ h => (hcL _ (hXiC h)).1)
  have hgQ : MapsTo (h4CentralContactLiftV1 gInv e) Y X := lift_maps hgYX (fun _ h => (hcR _ (hXjC h)).1)
  have hgPL : LeftInvOn (h4CentralContactLiftV1 gInv e) (h4CentralContactLiftV1 g c) X :=
    lift_left (fun _ h => hgL (hXiC h)) (fun _ h => (hcL _ (hXiC h)).1)
      (fun _ h => (hcL _ (hXiC h)).2)
  have hgPR : LeftInvOn (h4CentralContactLiftV1 g c) (h4CentralContactLiftV1 gInv e) Y :=
    lift_left (fun _ h => hgR (hXjC h)) (fun _ h => (hcR _ (hXjC h)).1)
      (fun _ h => (hcR _ (hXjC h)).2)
  let Φ := h4CentralContactLiftV1 (K.JInv ∘ g ∘ G.J)
    (fun y => c (G.J y) * G.d y / K.d (K.JInv (g (G.J y))))
  let Ψ := h4CentralContactLiftV1 (G.JInv ∘ gInv ∘ K.J)
    (fun y => e (K.J y) * K.d y / G.d (G.JInv (gInv (K.J y))))
  have hΦ : EqOn Φ (h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹) ∘
      h4CentralContactLiftV1 g c ∘ h4CentralContactLiftV1 G.J G.d) U :=
    lift_comp_three (fun y hy => (G.contact y (hAG hy.1)).1)
      (fun _ hy => (hcL _ (hXiC (hJi hy))).1)
      (fun _ hy => (K.contact _ (hCK (hKInv (hgXY (hJi hy))).1)).1)
  have hΨ : EqOn Ψ (h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) ∘
      h4CentralContactLiftV1 gInv e ∘ h4CentralContactLiftV1 K.J K.d) V :=
    lift_comp_three (fun y hy => (K.contact y (hCK hy.1)).1)
      (fun _ hy => (hcR _ (hXjC (hJj hy))).1)
      (fun _ hy => (G.contact _ (hAG (hJInv (hgYX (hJj hy))).1)).1)
  have hPhase := compose_phase_pairs Qi.forward_maps Qi.inverse_maps Qj.forward_maps Qj.inverse_maps
    hgP hgQ Qi.left_phase Qi.right_phase Qj.left_phase Qj.right_phase hgPL hgPR hΦ hΨ
  have hOp (i j : ι) :
      f1IsSheafLocalOpMap (O.OOp j i) (O.OOp i j) (O.phiOp i j)
        (f1ContactSymplect (O.phiY i j) (O.cY i j)) := by
    intro V' U' hV' hVc hVs hU' hUc hUs hm
    exact hO.2.1 i j V' U' hV' hVc (hVs.trans (hO.1.2.1 j i).2.2) hU' hUc hUs hm
  have hOpij : f1IsSheafLocalOpMap Y X (O.phiOp i j) (h4CentralContactLiftV1 g c) := by
    rw [actual_edge_lift O i j]
    intro V' U' hV' hVc hVs hU' hUc hUs hm
    exact hOp i j V' U' hV' hVc (hVs.trans hFitY) hU' hUc (hUs.trans hFitX) hm
  have hOpji : f1IsSheafLocalOpMap X Y (O.phiOp j i) (h4CentralContactLiftV1 gInv e) := by
    rw [actual_edge_lift O j i]
    intro V' U' hV' hVc hVs hU' hUc hUs hm
    exact hOp j i V' U' hV' hVc (hVs.trans hFitX) hU' hUc (hUs.trans hFitY) hm
  have hF := compose_three_sheaf Qi.forward_maps hgP
    (fun D hD hDc => lift_preimage hXi hD hDc (hg.mono hXiC) (hc.mono hXiC)
      (fun _ h => (hcL _ (hXiC h)).1))
    (chart_inverse_preimages K hXj (hXjD.trans hDK)) Qi.forward hOpij Qj.inverse hΦ
  have hR := compose_three_sheaf Qj.forward_maps hgQ
    (fun D hD hDc => lift_preimage hXj hD hDc (hgInv.mono hXjC) (he.mono hXjC)
      (fun _ h => (hcR _ (hXjC h)).1))
    (chart_inverse_preimages G hXi (hXiB.trans hBG)) Qj.forward hOpji Qi.inverse hΨ
  refine ⟨U,V,X,Y,Qi,Qj,?_,?_,hFitX,hFitY,?_,?_,hPhase.1,hPhase.2.1,
    hPhase.2.2.1,hPhase.2.2.2,?_,?_,hF,hR⟩
  · intro W hW
    simp only [mem_insert_iff,mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl | rfl
    · exact phase_window_spec hUi
    · exact phase_window_spec hUj
    · exact phase_window_spec hXi
    · exact phase_window_spec hXj
  · intro t ht
    exact ⟨⟨phase_window_center (show 0 ∈ Ui from ⟨hA0,hXi₀⟩) ht,
      phase_window_center (show 0 ∈ Uj from ⟨hC0,hXj₀⟩) ht⟩,
      phase_window_center hXi₀ ht,phase_window_center hXj₀ ht⟩
  · rw [← actual_edge_lift O i j]
    exact hgP
  · rw [← actual_edge_lift O j i]
    exact hgQ
  · rw [← actual_edge_lift O i j]
    exact hΦ
  · rw [← actual_edge_lift O j i]
    exact hΨ

end ProjectiveTwistorEinsteinGerms.Cards
