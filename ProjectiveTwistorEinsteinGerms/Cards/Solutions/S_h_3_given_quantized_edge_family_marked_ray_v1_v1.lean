module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_quantized_edge_family_marked_ray_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_sky_graphs_tangent_generator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_fixed_contact_edge_fd_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section FixedEdgeFamily
open Set
private def T_h_3_given_graphs_fixed_edge_family_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (U V : Set F1PhasePt) (φ : F1ZSym → F1ZSym),
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    let Φ := h4CentralContactLiftV1 g' c'
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    IsIndependentOperatorObjectV2 Lam O →
    AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
    AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j →
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V →
    p₀ ∈ U → Φ p₀ ∈ V → f1IsSheafLocalOpMap V U φ Φ →
    ∃ (V' U' : Set F1PhasePt),
      IsOpen V' ∧ f1IsConic V' ∧ IsOpen U' ∧ f1IsConic U' ∧ V' ⊆ V ∧ U' ⊆ U ∧
      Φ p₀ ∈ V' ∧ p₀ ∈ U' ∧
      ∀ (Xj Xi : Set F1PhasePt), IsOpen Xj → f1IsConic Xj → Xj ⊆ V' →
        IsOpen Xi → f1IsConic Xi → Xi ⊆ U' → MapsTo Φ Xi Xj →
        ∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
          f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun x => φ (P x))
open Set Filter Metric
open scoped Topology Matrix

private theorem fef_continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

private theorem fef_contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext k; fin_cases k <;> rfl)

private theorem p9_fef_contact_contact_inverse (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma contact_linear_equiv :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := p9_fef_contact_contact_inverse
      right_inv := fef_contact_contact_inverse
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv,fun _ => rfl,fun _ => rfl⟩

private theorem fef_overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_contact_analytic (hOsgood : T_holo_osgood)
    {ι : Type} {O : IndependentOperatorTuple ι} (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (i j : ι) :
    AnalyticOnNhd ℂ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y)))
      (h2ToP9Pt ⁻¹' O.OY i j) := by
  have h (k : Fin 5) : AnalyticOnNhd ℂ (fun x => O.phiY i j x k) (O.OY i j) := by
    let proj : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have hd : DifferentiableOn ℂ proj univ := proj.differentiable.differentiableOn
    exact hOsgood P9Pt _ _ (hAt.2.1 i j).1
      (hd.comp (hAt.2.2.2.1 i j) (fun _ _ => mem_univ _))
  have hPhi : AnalyticOnNhd ℂ (O.phiY i j) (O.OY i j) := by
    intro x hx
    have he : O.phiY i j = fun y =>
        ![O.phiY i j y 0,O.phiY i j y 1,O.phiY i j y 2,O.phiY i j y 3,O.phiY i j y 4] := by
      funext y k
      fin_cases k <;> rfl
    rw [he]
    exact h4s_analyticAt_fin5 (h 0 x hx) (h 1 x hx) (h 2 x hx) (h 3 x hx) (h 4 x hx)
  obtain ⟨L,hL,hL'⟩ := contact_linear_equiv
  have he₁ : (L : P9Pt → H2ContactPt) = p9ToH2Pt := funext hL
  have he₂ : (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt := funext hL'
  rw [← he₁,← he₂]
  intro y hy
  exact ((L : P9Pt →L[ℂ] H2ContactPt).analyticAt _).comp
    ((hPhi _ hy).comp ((L.symm : H2ContactPt →L[ℂ] P9Pt).analyticAt y))

private theorem fixed_central_family
    (hFamily : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1) (hOsgood : T_holo_osgood)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (hi : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i)
    (hj : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j)
    (C : Set H2ContactPt) (U V : Set F1PhasePt) (φ : F1ZSym → F1ZSym) :
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    let Φ := h4CentralContactLiftV1 g' c'
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    IsOpen C → 0 ∈ C → C ⊆ G.CNew → MapsTo (h2ToP9Pt ∘ G.J) C (O.OY i j) →
    MapsTo (g ∘ G.J) C K.COld → g' 0 = 0 → AnalyticOnNhd ℂ g' C → AnalyticOnNhd ℂ c' C →
    (∀ y ∈ C, c' y ≠ 0 ∧ ∀ v, h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v) →
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V →
    p₀ ∈ U → Φ p₀ ∈ V → f1IsSheafLocalOpMap V U φ Φ →
    ∃ (V' U' : Set F1PhasePt),
      IsOpen V' ∧ f1IsConic V' ∧ IsOpen U' ∧ f1IsConic U' ∧ V' ⊆ V ∧ U' ⊆ U ∧
      Φ p₀ ∈ V' ∧ p₀ ∈ U' ∧
      ∀ (Xj Xi : Set F1PhasePt), IsOpen Xj → f1IsConic Xj → Xj ⊆ V' →
        IsOpen Xi → f1IsConic Xi → Xi ⊆ U' → MapsTo Φ Xi Xj →
        ∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
          f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun x => φ (P x)) := by
  intro g g' c' Φ p₀ hC hC0 hCG hOij hgJ h0 hg'a hc'a hlaw hU hUc hV hVc hp hΦp hOp
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
  let gInv' := G.JInv ∘ gInv ∘ K.J
  have hOldInv (s t : ι) (y : H2ContactPt) (hy : h2ToP9Pt y ∈ O.OY s t) :
      p9ToH2Pt (O.phiY t s (h2ToP9Pt (p9ToH2Pt (O.phiY s t (h2ToP9Pt y))))) = y := by
    rw [p9_fef_contact_contact_inverse,hAt.2.2.2.2.2.1 s t _ hy,fef_contact_contact_inverse]
  let C1 := K.CNew ∩ (h2ToP9Pt ∘ K.J) ⁻¹' O.OY j i
  let C2 := C1 ∩ (gInv ∘ K.J) ⁻¹' G.COld
  have hKcont : ContinuousOn (h2ToP9Pt ∘ K.J) K.CNew :=
    fef_continuous_h2_p9.continuousOn.comp K.J_analytic.continuousOn (fun _ _ => mem_univ _)
  have hC1 : IsOpen C1 := hKcont.isOpen_inter_preimage K.contact_open_new (hAt.2.1 j i).1
  have hInvJa : AnalyticOnNhd ℂ (gInv ∘ K.J) C1 := by
    intro y hy
    exact AnalyticAt.comp (f := K.J) (g := gInv) (actual_contact_analytic hOsgood hAt j i _ hy.2)
      (K.J_analytic _ hy.1)
  have hC2 : IsOpen C2 := hInvJa.continuousOn.isOpen_inter_preimage hC1 G.contact_open_old
  have hj0 : h2ToP9Pt (K.J 0) ∈ O.OY j i := by
    rw [K.at_center,p9_fef_contact_contact_inverse]
    exact (fef_overlap_coords hAt hj hi).1
  have hInv0 : gInv (K.J 0) = G.J 0 := by
    rw [K.at_center,G.at_center]
    simpa only [gInv,p9_fef_contact_contact_inverse] using congrArg p9ToH2Pt (fef_overlap_coords hAt hj hi).2
  have hC20 : (0 : H2ContactPt) ∈ C2 := ⟨⟨K.contact_center_new,hj0⟩,by
    change gInv (K.J 0) ∈ G.COld
    rw [hInv0]
    exact G.J_maps G.contact_center_new⟩
  have hInv'a : AnalyticOnNhd ℂ gInv' C2 := fun y hy =>
    (G.JInv_analytic _ hy.2).comp (hInvJa _ hy.1)
  have hl : LeftInvOn gInv' g' C := by
    intro y hy
    change G.JInv (gInv (K.J (K.JInv (g (G.J y))))) = y
    rw [show K.J (K.JInv (g (G.J y))) = g (G.J y) from K.right_inv (hgJ hy)]
    have he : gInv (g (G.J y)) = G.J y := hOldInv i j (G.J y) (hOij hy)
    rw [he,G.left_inv (hCG hy)]
  have hr : LeftInvOn g' gInv' C2 := by
    intro y hy
    change K.JInv (g (G.J (G.JInv (gInv (K.J y))))) = y
    rw [show G.J (G.JInv (gInv (K.J y))) = gInv (K.J y) from G.right_inv hy.2]
    have he : g (gInv (K.J y)) = K.J y := hOldInv j i (K.J y) hy.1.2
    rw [he,K.left_inv hy.1.1]
  obtain ⟨r1,h1,hC1r⟩ := Metric.isOpen_iff.mp hC 0 hC0
  obtain ⟨r2,h2,hC2r⟩ := Metric.isOpen_iff.mp hC2 0 hC20
  let r := min r1 r2
  have hCr : ball (0 : H2ContactPt) r ⊆ C := (ball_subset_ball (min_le_left _ _)).trans hC1r
  have hC2r' : ball (g' 0) r ⊆ C2 := by
    rw [h0]
    exact (ball_subset_ball (min_le_right _ _)).trans hC2r
  have hR0 : g' 0 ∈ C2 := h0.symm ▸ hC20
  obtain ⟨V',U',hV',hV'c,hU',hU'c,hV'V,hU'U,_,_,hV'0,hU'0,_,_,_,_,hFam⟩ :=
    hFamily (ℂ × MPt) g' gInv' c' r V U φ 1 (lt_min h1 h2) one_ne_zero
      (hg'a.mono hCr) (hInv'a.mono hC2r') (hc'a.mono hCr) (hlaw _ hC0).1
      (fun y hy => (hlaw _ (hCr hy)).2)
      (Filter.eventually_of_mem (hC.mem_nhds hC0) (fun _ hy => hl hy))
      (Filter.eventually_of_mem (hC2.mem_nhds hR0) (fun _ hy => hr hy))
      hV hVc hU hUc hp hΦp hOp
  exact ⟨V',U',hV',hV'c,hU',hU'c,hV'V,hU'U,hV'0,hU'0,hFam⟩


private theorem given_graphs_fixed_edge_family_v1
    (hGiven : T_h_3_given_sky_graphs_tangent_generator_v1)
    (hFam : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1)
    (hOsgood : T_holo_osgood) : T_h_3_given_graphs_fixed_edge_family_v1 := by
  intro ι Lam O x₀ b₁ b₂ u₀ i j G K U V φ g g' c' Φ p₀ hO hi hj hU hUc hV hVc hp hΦp hOp
  obtain ⟨D,Ω,Z,C,_,_,_,_,_,_,_,hCo,hC0,hCG,hCO,hCMap,_,hg0,hg'h,hcA,hLaw,_⟩ :=
    hGiven hO hi hj G K 1 zero_lt_one
  exact fixed_central_family hFam hOsgood hO G K hi hj C U V φ hCo hC0 hCG hCO hCMap hg0 hg'h hcA hLaw
    hU hUc hV hVc hp hΦp hOp
end FixedEdgeFamily

section QuantizedMarkedRay
open Set Filter Metric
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

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_edge_lift {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) :
    h4CentralContactLiftV1 (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) (O.cY i j ∘ h2ToP9Pt) =
      f1ContactSymplect (O.phiY i j) (O.cY i j) := by
  funext p
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,p9_contact_inverse]

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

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

private theorem lift_continuous {A : Set H2ContactPt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A) (hJ : ContinuousOn J A) (hd : ContinuousOn d A)
    (hn : ∀ y ∈ A, d y ≠ 0) :
    ContinuousOn (h4CentralContactLiftV1 J d) (phaseWindow A) := by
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

theorem S_h_3_given_quantized_edge_family_marked_ray_v1_v1
    (hGeom : T_h_3_given_sky_graphs_tangent_generator_v1)
    (hFam : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1)
    (hOsgood : T_holo_osgood) : T_h_3_given_quantized_edge_family_marked_ray_v1 := by
  have hFixed : T_h_3_given_graphs_fixed_edge_family_v1 :=
    given_graphs_fixed_edge_family_v1 hGeom hFam hOsgood
  intro ι Lam O x β u i j G K U V X Y T S Qi Qj p₀ ai aiInv ajInv Φold Φ φ
    hO hLocal hX hXc hY hYc hYsub hAiI hAjI hT hTc hTU hpT hAi hS hSc hSV hpS
  have hi := (G.visible x G.center_W u G.center_old).1
  have hj := (K.visible x K.center_W u K.center_old).1
  let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
  let g' := K.JInv ∘ g ∘ G.J
  let c := fun y => O.cY i j (h2ToP9Pt y)
  let c' := fun y => c (G.J y) * G.d y / K.d (g' y)
  let Φ' := h4CentralContactLiftV1 g' c'
  obtain ⟨_,_,_,C,_,_,_,_,_,_,_,hC,hC0,hCG,hCO,hCMap,hCK,hg0,hgA,hcA,hLaw,_⟩ :=
    hGeom hO hi hj G K 1 zero_lt_one
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hContact : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hCn {y : P9Pt} (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
    have he := hContact.1.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
    rw [hContact.1.2.1 i _ ((hAt.2.1 i j).2 hy)] at he
    intro hz
    rw [hz,mul_zero] at he
    exact zero_ne_one he
  have hEq : EqOn Φ' Φ (phaseWindow C) := by
    have he := lift_comp_three (J := G.J) (g := g) (Inv := K.JInv) (d := G.d) (c := c) (e := K.d)
      (fun y hy => (G.contact y (hCG hy)).1) (fun _ hy => hCn (hCO hy))
      (fun _ hy => (K.contact _ (hCK hy)).1)
    have hold : h4CentralContactLiftV1 g c = Φold := actual_edge_lift O i j
    rw [hold] at he
    exact he
  have hp₀ : p₀ = contactScale 0 1 := rfl
  have hpC : p₀ ∈ phaseWindow C := by
    rw [hp₀]
    refine ⟨one_ne_zero,?_⟩
    change p9ToH2Pt (f1PhaseToContact (contactScale 0 1)) ∈ C
    rw [show f1PhaseToContact (contactScale 0 1) = h2ToP9Pt 0 from contact_phase_inverse _ one_ne_zero,
      contact_contact_inverse]
    exact hC0
  have hΦp : Φ' p₀ ∈ S := by
    change h4CentralContactLiftV1 g' c' p₀ ∈ S
    have hg₀ : g' 0 = 0 := hg0
    rw [hp₀,lift_eval g' c' 0 one_ne_zero,hg₀,mul_one]
    have hsc := hSc p₀ hpS (c' 0)⁻¹ (inv_ne_zero (hLaw _ hC0).1)
    rw [hp₀] at hsc
    have he (s : ℂ) : ((contactScale 0 1).1,s • (contactScale 0 1).2) = contactScale 0 s := by
      refine Prod.ext rfl (funext fun k => ?_)
      fin_cases k <;> simp [contactScale,f1ContactToPhase,h2ToP9Pt,Pi.smul_apply,smul_eq_mul]
    rwa [he] at hsc
  let D₀ := O.OOp i j ∩ Φold ⁻¹' Y
  let T₀ := (T ∩ phaseWindow C) ∩ ai ⁻¹' D₀
  have hTC := phase_window_spec hC
  have hTO := (hO.1.2.1 i j)
  have hTCc : f1IsConic (T ∩ phaseWindow C) := fun p hp t ht =>
    ⟨hTc p hp.1 t ht,hTC.2.1 p hp.2 t ht⟩
  have hD₀ := (actual_edge_window hO i j).2 (O.OOp i j) Y Subset.rfl hTO.1 hTO.2.1 hY hYc
  have hT₀ := chart_preimage_shape ⟨hT.inter hTC.1,hTCc⟩ hD₀
    (hAi.mono inter_subset_left)
  have hAxis : p₀ = h1ChosenStraighteningAxisV1 0 1 := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [p₀,h1ChosenStraighteningAxisV1,h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]
  have hpOv : ai p₀ ∈ O.OOp i j := by
    rw [hAxis]
    exact center_in_original_overlap hLocal G K
  have hpY : Φold (ai p₀) ∈ Y := by
    have h := Qj.forward_maps (hSV hpS)
    rw [hAxis] at h ⊢
    exact old_center_hits_other_ray hO G K hYc h
  have hpT₀ : p₀ ∈ T₀ := ⟨⟨hpT,hpC⟩,⟨hpOv,hpY⟩⟩
  have hOp : f1IsSheafLocalOpMap S T₀ φ Φ' := by
    intro Vs Vt hVs hVsc hVsS hVt hVtc hVtT hMap
    let Ds := Y ∩ ajInv ⁻¹' Vs
    let Dt := X ∩ aiInv ⁻¹' Vt
    have hDs := chart_image_data Qj ⟨hY,hYc⟩ ⟨hVs,hVsc⟩ (hVsS.trans hSV) hAjI
    have hVtU : Vt ⊆ U := hVtT.trans (inter_subset_left.trans (inter_subset_left.trans hTU))
    have hDt := chart_image_data Qi ⟨hX,hXc⟩ ⟨hVt,hVtc⟩ hVtU hAiI
    have hDtD₀ : Dt ⊆ D₀ := by
      intro p hp
      have h := (hVtT hp.2).2
      change ai (aiInv p) ∈ D₀ at h
      have he : ai (aiInv p) = p := Qi.right_phase hp.1
      rw [he] at h
      exact h
    have hDm : MapsTo Φold Dt Ds := by
      intro p hp
      have hV := hMap hp.2
      have he : ai (aiInv p) = p := Qi.right_phase hp.1
      have hs := hEq (hVtT hp.2).1.2
      change Φ' (aiInv p) = ajInv (Φold (ai (aiInv p))) at hs
      rw [hs,he] at hV
      exact ⟨(hDtD₀ hp).2,hV⟩
    have hB := Qj.inverse Vs Ds hVs hVsc (hVsS.trans hSV) hDs.1 hDs.2.1 hDs.2.2.1 hDs.2.2.2.2
    have hOij := hO.2.1 i j Ds Dt hDs.1 hDs.2.1 (hDs.2.2.1.trans hYsub) hDt.1 hDt.2.1 (fun _ hp => (hDtD₀ hp).1) hDm
    have hF := Qi.forward Dt Vt hDt.1 hDt.2.1 hDt.2.2.1 hVt hVtc hVtU hDt.2.2.2.1
    have hMid := local_compose (Φ := ajInv) (Ψ := Φold) hDm hB hOij
    have hAll := local_compose (Φ := ajInv ∘ Φold) (Ψ := ai) hDt.2.2.2.1 hMid hF
    refine ⟨hAll.1,hAll.2.1,hAll.2.2.1,hAll.2.2.2.1,?_,hAll.2.2.2.2.2.1,hAll.2.2.2.2.2.2⟩
    intro m P hP
    obtain ⟨hAn,hPr⟩ := hAll.2.2.2.2.1 m P hP
    refine ⟨hAn,fun p hp => ?_⟩
    change f1Principal m (φ P) p = f1Principal m P (Φ' p)
    rw [hEq (hVtT hp).1.2]
    exact hPr p hp
  obtain ⟨S',T',hS'o,hS'c,hT'o,hT'c,hS'S,hT'T,hΦ',hp',hf⟩ :=
    hFixed G K T₀ S φ hO hi hj hT₀.1 hT₀.2 hS hSc hpT₀ hΦp hOp
  have hEq' : EqOn Φ' Φ T' := hEq.mono (hT'T.trans (inter_subset_left.trans inter_subset_right))
  refine ⟨T',S',hT'o,hT'c,hT'T.trans (inter_subset_left.trans inter_subset_left),hp',hS'o,hS'c,hS'S,
    (hEq' hp') ▸ hΦ',hEq',?_,?_,?_,?_⟩
  · refine ⟨(c' 0)⁻¹, inv_ne_zero (hLaw _ hC0).1, ?_⟩
    rw [← hEq' hp']
    change h4CentralContactLiftV1 g' c' p₀ = contactScale 0 (c' 0)⁻¹
    rw [hp₀,lift_eval g' c' 0 one_ne_zero,mul_one]
    exact congrArg (fun y => contactScale y (c' 0)⁻¹) (show g' 0 = 0 from hg0)
  · exact ((lift_continuous hC hgA.continuousOn hcA.continuousOn (fun y hy => (hLaw y hy).1)).mono
      (hT'T.trans (inter_subset_left.trans inter_subset_right))).congr (fun _ hp => (hEq' hp).symm)
  · intro Vs Vt hVs hVsc hVs' hVt hVtc hVt' hMap
    have hMap' : MapsTo Φ' Vt Vs := fun p hp => (hEq' (hVt' hp)).symm ▸ hMap hp
    have h := hOp Vs Vt hVs hVsc (hVs'.trans hS'S) hVt hVtc (hVt'.trans hT'T) hMap'
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    intro m P hP
    obtain ⟨hAn,hPr⟩ := h.2.2.2.2.1 m P hP
    refine ⟨hAn,fun p hp => ?_⟩
    change f1Principal m (φ P) p = f1Principal m P (Φ p)
    rw [← hEq' (hVt' hp)]
    exact hPr p hp
  · intro Xi Xj hXi hXic hXiT hXj hXjc hXjS hMap
    exact hf Xj Xi hXj hXjc hXjS hXi hXic hXiT
      (fun p hp => by
        change Φ' p ∈ Xj
        rw [hEq' (hXiT hp)]
        exact hMap hp)
end QuantizedMarkedRay

end ProjectiveTwistorEinsteinGerms.Cards
