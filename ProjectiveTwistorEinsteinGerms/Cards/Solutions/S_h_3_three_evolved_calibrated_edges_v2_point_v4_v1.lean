module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_three_evolved_calibrated_edges_v2_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_shared_central_three_edge_assembly_v6_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_shared_moving_operator_associator_v4_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_clock_inverse_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_shared_root_on_actual_angles_and_mark_v2_point_v4

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section GivenQuantizationAtMarkedParent
open Set
private def T_h_3_given_quantization_at_marked_parent_v1 : Prop :=
  ∀
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (U X B₀ : Set F1PhasePt)
    (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X),
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    (IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ p₀ ∈ U) →
    (IsOpen X ∧ f1IsConic X ∧ X ⊆ O.UOp i) →
    (IsOpen B₀ ∧ f1IsConic B₀ ∧ ai p₀ ∈ B₀) →
    ∃ (U' X' : Set F1PhasePt) (Q' : H4CentralChartQuantizationV1 G.J G.JInv G.d U' X'),
      Q'.k = Q.k ∧ Q'.kInv = Q.kInv ∧ U' ⊆ U ∧ X' ⊆ X ∧ X' ⊆ B₀ ∧
      (∀ p ∈ U', h3BaseQ p ∈ G.VNew) ∧
      IsOpen U' ∧ f1IsConic U' ∧ U' ⊆ f1ConicSector ∧ p₀ ∈ U' ∧
      IsOpen X' ∧ f1IsConic X' ∧ X' ⊆ O.UOp i ∧
      ContinuousOn ai U' ∧ ContinuousOn aiInv X'
open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators Matrix

private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private abbrev contactScale (y : H2ContactPt) (t : ℂ) : F1PhasePt :=
  f1ContactToPhase (h2ToP9Pt y) t

private def phaseWindow (D : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ contactProjection ⁻¹' D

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

private theorem continuous_p9_h2 : Continuous p9ToH2Pt :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun k => by fin_cases k <;> exact continuous_apply _).prodMk
      (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _))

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

private theorem conic_inter {A B : Set F1PhasePt} (ha : f1IsConic A) (hb : f1IsConic B) :
    f1IsConic (A ∩ B) := fun p hp c hc => ⟨ha p hp.1 c hc,hb p hp.2 c hc⟩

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

private theorem continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)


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

private def restrict_quantization {J JInv : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    {U X C D : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 J JInv d U X)
    (hC : C ⊆ U) (hD : D ⊆ X)
    (hL : MapsTo (h4CentralContactLiftV1 J d) C D)
    (hK : MapsTo (h4CentralContactLiftV1 JInv (fun y => (d (JInv y))⁻¹)) D C) :
    H4CentralChartQuantizationV1 J JInv d C D where
  k := Q.k
  kInv := Q.kInv
  forward_maps := hL
  inverse_maps := hK
  left_phase := fun _ hp => Q.left_phase (hC hp)
  right_phase := fun _ hp => Q.right_phase (hD hp)
  forward := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap =>
    Q.forward Vs Vt hVs hVsc (hs.trans hD) hVt hVtc (ht.trans hC) hMap
  inverse := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap =>
    Q.inverse Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap
  left_op := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap hMap' =>
    Q.left_op Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap hMap'
  right_op := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap hMap' =>
    Q.right_op Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap hMap'

private theorem given_quantization_at_marked_parent_v1 : T_h_3_given_quantization_at_marked_parent_v1 := by
  intro ι O x β u i G U X B₀ Q p₀ ai aiInv hU hX hB₀
  let A := (U ∩ phaseWindow G.CNew) ∩ h3BaseQ ⁻¹' G.VNew
  let B := (X ∩ phaseWindow G.COld) ∩ B₀
  have hBase : Continuous h3BaseQ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst
  have hAngle : f1IsConic (h3BaseQ ⁻¹' G.VNew) := by
    intro p hp _ _
    exact hp
  have hAc := phase_window_spec G.contact_open_new
  have hBc := phase_window_spec G.contact_open_old
  have hA : IsOpen A ∧ f1IsConic A := ⟨(hU.1.inter hAc.1).inter (G.open_new.preimage hBase),conic_inter (conic_inter hU.2.1 hAc.2.1) hAngle⟩
  have hB : IsOpen B ∧ f1IsConic B := ⟨(hX.1.inter hBc.1).inter hB₀.1,conic_inter (conic_inter hX.2.1 hBc.2.1) hB₀.2.1⟩
  have ha₀ : p₀ ∈ A := by
    refine ⟨⟨hU.2.2.2,phase_window_center G.contact_center_new one_ne_zero⟩,?_⟩
    change h3BaseQ p₀ ∈ G.VNew
    have he : h3BaseQ p₀ = 0 := by funext k; fin_cases k <;> rfl
    rw [he]
    exact G.center_new
  have hb₀ : ai p₀ ∈ B :=
    ⟨⟨Q.forward_maps ha₀.1.1,lift_maps G.J_maps (fun y hy => (G.contact y hy).1) ha₀.1.2⟩,hB₀.2.2⟩
  have hF : ContinuousOn ai A :=
    (lift_continuous G.contact_open_new G.J_analytic.continuousOn G.d_analytic.continuousOn
      (fun y hy => (G.contact y hy).1)).mono (inter_subset_left.trans inter_subset_right)
  have hD : ∀ y ∈ G.COld, G.d (G.JInv y) ≠ 0 := fun y hy => (G.contact _ (G.JInv_maps hy)).1
  have hInvD : ContinuousOn (fun y => (G.d (G.JInv y))⁻¹) G.COld :=
    (G.d_analytic.continuousOn.comp G.JInv_analytic.continuousOn G.JInv_maps).inv₀ hD
  have hI : ContinuousOn aiInv B :=
    (lift_continuous G.contact_open_old G.JInv_analytic.continuousOn hInvD
      (fun y hy => inv_ne_zero (hD y hy))).mono (inter_subset_left.trans inter_subset_right)
  let U' := A ∩ ai ⁻¹' B
  let X' := B ∩ aiInv ⁻¹' A
  have hU' := chart_preimage_shape hA hB hF
  have hX' := chart_preimage_shape hB hA hI
  have hSU : U' ⊆ U := fun _ hp => hp.1.1.1
  have hSX : X' ⊆ X := fun _ hp => hp.1.1.1
  have hF' : MapsTo ai U' X' := by
    intro p hp
    refine ⟨hp.2,?_⟩
    have he : aiInv (ai p) = p := Q.left_phase (hSU hp)
    change aiInv (ai p) ∈ A
    rw [he]
    exact hp.1
  have hI' : MapsTo aiInv X' U' := by
    intro p hp
    refine ⟨hp.2,?_⟩
    have he : ai (aiInv p) = p := Q.right_phase (hSX hp)
    change ai (aiInv p) ∈ B
    rw [he]
    exact hp.1
  exact ⟨U',X',restrict_quantization Q hSU hSX hF' hI',rfl,rfl,hSU,hSX,(fun _ hp => hp.1.2),(fun _ hp => hp.1.2),
    hU'.1,hU'.2,hSU.trans hU.2.2.1,⟨ha₀,hb₀⟩,hX'.1,hX'.2,hSX.trans hX.2.2,
    hF.mono inter_subset_left,hI.mono inter_subset_left⟩
end GivenQuantizationAtMarkedParent

section RetainedQuantizationsAndClocks
open Set

/-- Choose the three clocks from one given quantization per chart.
The new phase parents lie over the three given graph domains. The
restricted quantizations carry exactly the original operator maps. -/
private theorem retained_quantizations_and_clocks
    (hQ : T_h_3_given_quantization_at_marked_parent_v1)
    (hMoving : T_h_3_actual_shared_moving_operator_associator_v4_point_v4)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsH3PointAlgebroidV4 Lam O) (hLocal : h3PointSkyDataV4 O x)
    (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
    (U X B : Fin 3 → Set F1PhasePt)
    (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
    (R : ℝ) (hR : 1 < R) :
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
    let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
    (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a) →
    (∀ a, IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a)) →
    (∀ a, IsOpen (B a) ∧ f1IsConic (B a) ∧ ai a p₀ ∈ B a) →
    ∃ (U' X' Parent : Fin 3 → Set F1PhasePt)
      (Q' : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U' a) (X' a))
      (clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a)) (Ω : Set MPt),
      let A := Metric.ball (0 : ℂ) R
      let C := fun t μ => (clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
      let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
      let ψ := fun a b t μ => (clock a).L t μ ∘ φ a b ∘ (clock b).K t μ
      let Γ := fun a b t μ p => h4ContractionPhaseV1 (G b).contracted (-1) t μ
        (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
          (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
      let Out := (clock 0).Tgt
      let In := (clock 2).Inv
      IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      (∀ a, (Q' a).k = (Q a).k ∧ (Q' a).kInv = (Q a).kInv ∧
        U' a ⊆ U a ∧ X' a ⊆ X a ∧ X' a ⊆ B a ∧ Parent a ⊆ U' a ∧
        IsOpen (U' a) ∧ f1IsConic (U' a) ∧ U' a ⊆ f1ConicSector ∧ p₀ ∈ U' a ∧
        IsOpen (X' a) ∧ f1IsConic (X' a) ∧ X' a ⊆ O.UOp (I a) ∧
        ContinuousOn (ai a) (U' a) ∧ ContinuousOn (aiInv a) (X' a) ∧
        (∀ p ∈ (clock a).Inv, h3BaseQ p ∈ (G a).VNew) ∧ Ω ⊆ (clock a).Ωclose) ∧
      (∀ t ∈ A, ∀ μ ∈ Ω,
        (∀ a b, a < b → f1IsLocalOpMap (clock b).Inv (clock a).Tgt (ψ a b t μ)
          (fun f p => f (Γ a b t μ p))) ∧
        f1ZIsAnalytic 0 Out (C t μ) ∧ f1FirstUnitClass Out (C t μ) ∧
        f1ZEqOn Out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn Out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m In P →
          f1ZEqOn Out (ψ 0 1 t μ (ψ 1 2 t μ P))
            (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
      ∀ Vin Vout : Set F1PhasePt, IsOpen Vin → f1IsConic Vin → p₀ ∈ Vin → Vin ⊆ In →
        IsOpen Vout → f1IsConic Vout → p₀ ∈ Vout →
        ∀ r : ℝ, 1 < r → r < R →
        ∃ (Θ : Set MPt) (W : Set F1PhasePt),
          IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ Θ ⊆ Ω ∧
          IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ Vout ∧ W ⊆ Out ∧
          ∀ t ∈ Metric.ball (0 : ℂ) r, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m Vin P →
            f1ZEqOn W (ψ 0 1 t μ (ψ 1 2 t μ P))
              (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ))) := by
  classical
  intro p₀ ai aiInv hU hX hB
  choose U' X' Q' hK hKI hUU hXX hXB hAng hUo hUc hUs hpU hXo hXc hXOp hA hAI using
    fun a => hQ (G a) (U a) (X a) (B a) (Q a) (hU a) (hX a) (hB a)
  obtain ⟨Ω,Parent,D,Y,clock,hΩ,h0,hWin,_,hMain,hLocalMain⟩ :=
    hMoving hO hLocal β u I G U' X' Q'
      (fun a => ⟨hUo a,hUc a,hUs a,hpU a,hXo a,hXc a,hXOp a,hA a,hAI a⟩) R hR
  refine ⟨U',X',Parent,Q',clock,Ω,hΩ,h0,?_,?_,?_⟩
  · intro a
    obtain ⟨_,_,_,_,hIR,hRT,hTS,hSB,hBU,_⟩ := (clock a).cert
    have hInvU := hIR.trans (hRT.trans (hTS.trans (hSB.trans (hBU.trans (hWin a).2.1))))
    exact ⟨hK a,hKI a,hUU a,hXX a,hXB a,(hWin a).2.1,hUo a,hUc a,hUs a,hpU a,
      hXo a,hXc a,hXOp a,hA a,hAI a,fun p hp => hAng a p (hInvU hp),(hWin a).1⟩
  · simpa only [hK,hKI,Function.comp_apply] using hMain
  · simpa only [hK,hKI] using hLocalMain
end RetainedQuantizationsAndClocks

section EvolveGuardedOnPrescribedSource
open Set
open scoped Matrix

private theorem base_angle_continuous : Continuous h3BaseQ := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 1).comp continuous_fst
  · exact (continuous_apply 2).comp continuous_fst

private theorem base_angle_reference (q : G1Q) :
    h3BaseQ (h4ReferenceSkyPhaseV1 q 1) = q := by
  funext i
  fin_cases i <;> rfl

/-- Evolve exactly the given central module comparison on a prescribed
source phase window of the given chart clock. Keep the original evaluation
collar as an upper bound and choose the angular guard from the central
comparison on this same source window. -/
private theorem evolve_guarded_on_prescribed_source
    (hEvol : T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V X Y Uc Vc : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y)
    (F : H3ActualChartClockV1 G R Uc) (KClock : H3ActualChartClockV1 K R Vc)
    (Eval N : Set F1PhasePt) (Ω₀ : Set MPt) (M MI : OpModSec → OpModSec) :
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    1 < R → Uc ⊆ U → Vc ⊆ V → U ⊆ f1ConicSector → V ⊆ f1ConicSector →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn ai U → ContinuousOn aiInv X → ContinuousOn ajInv Y →
    (∀ p ∈ KClock.Inv, h3BaseQ p ∈ K.VNew) →
    IsOpen Ω₀ → (0 : MPt) ∈ Ω₀ →
    IsOpen Eval → f1IsConic Eval → p₀ ∈ Eval →
    IsOpen N → f1IsConic N → p₀ ∈ N → N ⊆ KClock.Inv →
    (∃ A₀ : Set G1Q, IsOpen A₀ ∧ (0 : G1Q) ∈ A₀ ∧
      ∀ A', IsOpen A' → A' ⊆ A₀ →
        let Z := h1SymbolCone A'
        h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct φ M ∧
        (∀ d v, opModIsAnalytic d Z v →
          opModIsAnalytic d Z (MI v) ∧ opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
        (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
          opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w))) →
    ∃ (E₀ : Set F1PhasePt) (A₀ : Set G1Q),
      E₀ ⊆ Eval ∧ IsOpen A₀ ∧ (0 : G1Q) ∈ A₀ ∧
      H3ActualInitialEdgeEvolutionAtV5AtPointV4 G K R U V X Y Uc Vc Qi Qj F KClock Ω₀ E₀ N A₀ M MI := by
  intro p₀ ai aiInv ajInv φ hO hLocal hR hUc hVc hU hV hXo hXc hYo hYc hY
    hAi hAiInv hAjInv hNew hΩ₀ hΩ₀0 hEo hEc hE0 hNo hNc hN0 hNI hCentral
  obtain ⟨A₀,hAo,hA0,hM⟩ := hCentral
  let E₀ := (Eval ∩ N) ∩ h3BaseQ ⁻¹' A₀
  have hE₀o : IsOpen E₀ := (hEo.inter hNo).inter (hAo.preimage base_angle_continuous)
  have hE₀c : f1IsConic E₀ := fun p hp c hc =>
    ⟨⟨hEc p hp.1.1 c hc,hNc p hp.1.2 c hc⟩,hp.2⟩
  have hpE₀ : p₀ ∈ E₀ := ⟨⟨hE0,hN0⟩,by
    change h3BaseQ (h4ReferenceSkyPhaseV1 0 1) ∈ A₀
    rwa [base_angle_reference]⟩
  have hAngle (q : G1Q) (hq : h4ReferenceSkyPhaseV1 q 1 ∈ E₀) : q ∈ A₀ := by
    have h : h3BaseQ (h4ReferenceSkyPhaseV1 q 1) ∈ A₀ := hq.2
    rwa [base_angle_reference] at h
  refine ⟨E₀,A₀,fun _ hp => hp.1.1,hAo,hA0,?_⟩
  exact hEvol G K R U V X Y Uc Vc Qi Qj F KClock Ω₀ E₀ N A₀ M MI
    hO hLocal hR hUc hVc hU hV hXo hXc hYo hYc hY hAi hAiInv hAjInv hNew hΩ₀ hΩ₀0
    hE₀o hE₀c hpE₀ hNo hNc hN0 hNI (fun _ hp => hp.1.2) hAngle
    (fun A' hA'o hA'A => by
      obtain ⟨hSemi,hInv,hEq⟩ := hM A' hA'o hA'A
      exact ⟨hSemi,fun d v hv => ⟨hSemi.2.2.2.1 d v hv,hInv d v hv⟩,hEq⟩)
end EvolveGuardedOnPrescribedSource

section ThreeEvolvedCalibratedEdgesMain
open Set Filter
open scoped Topology

private lemma central_axis_same :
    h4ReferenceSkyPhaseV1 0 1 = h1ChosenStraighteningAxisV1 0 1 := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · fin_cases a <;> rfl
  · fin_cases a <;> simp [h1ChosenStraighteningAxisV1,h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]

theorem S_h_3_three_evolved_calibrated_edges_v2_point_v4_v1
    (hCentral : T_h_3_actual_shared_central_three_edge_assembly_v6_point_v4)
    (hMoving : T_h_3_actual_shared_moving_operator_associator_v4_point_v4)
    (hEvol : T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4)
    (hInv : T_h_3_actual_clock_inverse_v1_point_v4)
    (hRoots : T_h_3_shared_root_on_actual_angles_and_mark_v2_point_v4) :
    T_h_3_three_evolved_calibrated_edges_v2_point_v4 := by
  classical
  intro ι Lam O hO
  obtain ⟨W₀,hW₀,hWo,hCent⟩ := hCentral O hO
  obtain ⟨Wroot,hWroot,hWro,hRoot⟩ := hRoots O hO
  refine ⟨W₀ ∩ Wroot,Filter.inter_mem hW₀ hWroot,hWo.inter hWro,?_⟩
  intro x hx hInit Rcal β u I hBase hDom hVis hGuard R hR
  obtain ⟨hLocal,hCent⟩ := hCent x hx.1 hInit
  obtain ⟨G,U,X,Q,V,rZ,rΘ,s,st,iso,isoInv,A,B,D,P,F,FInv,hShape,
    hAo,hA0,_,_,_,_,_,_,_,_,_,hB,hShrinkStd,_,hCentralInv,hPrescribed,_⟩ := hCent β u I hVis hGuard
  obtain ⟨U',X',Parent,Q',clock,Ω,hΩ,hΩ0,hWin,hOps,hAssoc⟩ :=
    retained_quantizations_and_clocks given_quantization_at_marked_parent_v1 hMoving hO hLocal β u I G U X B Q R hR
      (fun a => ⟨(hShape a).1,(hShape a).2.1,(hShape a).2.2.1,(hShape a).2.2.2.2.2.2.1⟩)
      (fun a => ⟨(hShape a).2.2.2.1,(hShape a).2.2.2.2.1,(hShape a).2.2.2.2.2.1⟩)
      (fun a => ⟨(hB a).1,(hB a).2.1,by simpa only [central_axis_same] using (hB a).2.2.2⟩)
  obtain ⟨Z,Vroot,Vnew,frame,hZo,hZx,hZR,hVro,hVru,hVnewo,hVnew0,hFrameCal,hRCoc,hRAn,hRSq,hRMark,hRWin⟩ :=
    hRoot x hx.2 Rcal β u I G hLocal hBase hGuard hDom
  have hCstdEx (a : Fin 3) :
      ∃ C' : Set F1PhasePt, IsOpen C' ∧ f1IsConic C' ∧ C' ⊆ U' a ∧
        h1ChosenStraighteningAxisV1 0 1 ∈ C' ∧
        ∀ A', IsOpen A' → A' ⊆ A →
          (∀ q ∈ A', ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C') →
          let χstd := fun q : H3ModQ =>
            let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
          let W' := h1SymbolCone (χstd '' A')
          let Z' := h1SymbolCone A'
          OpModDomLiftsInto O x (I a) (X' a) W' ∧
          h4IsOpModSemiOn (X' a) W' Z' (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
          h4IsOpModSemiOn C' Z' W' h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
          (∀ d v, opModIsAnalytic d W' v → opModEqOn W' (FInv a (F a v)) v) ∧
          ∀ d v, opModIsAnalytic d Z' v → opModEqOn Z' (F a (FInv a v)) v := by
    obtain ⟨_,_,_,_,hXB,_,_,_,_,hpU,hXo,hXc,_,_,_,_,_⟩ := hWin a
    obtain ⟨C',hC'o,hC'c,hC'U,hMapF,_,hCenter,hStd⟩ := hShrinkStd a (X' a) hXo hXc hXB
    refine ⟨C',hC'o,hC'c,?_,hCenter (central_axis_same ▸ (Q' a).forward_maps hpU),hStd⟩
    intro p hp
    have hEq := (Q a).left_phase (hC'U hp)
    rw [← hEq]
    exact (Q' a).inverse_maps (hMapF hp)
  choose Cstd hCstdO hCstdC hCstdU' hCstd0 hCstdBody using hCstdEx
  have hAxisCont : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
    · exact continuous_const
  let Astd : Set H3ModQ := A ∩ ⋂ a : Fin 3, (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) ⁻¹' (Cstd a)
  have hAstdO : IsOpen Astd :=
    hAo.inter (isOpen_iInter_of_finite fun a => (hCstdO a).preimage hAxisCont)
  have hAstd0 : (0 : H3ModQ) ∈ Astd := ⟨hA0, mem_iInter.mpr hCstd0⟩
  have hAstdAxis (a : Fin 3) (q : H3ModQ) (hq : q ∈ Astd) (t : ℂ) (ht : t ≠ 0) :
      h1ChosenStraighteningAxisV1 q t ∈ Cstd a := by
    have h1 : h1ChosenStraighteningAxisV1 q 1 ∈ Cstd a := mem_iInter.mp hq.2 a
    have hScale : ((h1ChosenStraighteningAxisV1 q 1).1, t • (h1ChosenStraighteningAxisV1 q 1).2) =
        h1ChosenStraighteningAxisV1 q t := by
      refine Prod.ext rfl (funext fun k => ?_)
      fin_cases k <;> simp [h1ChosenStraighteningAxisV1]
    rw [← hScale]
    exact hCstdC a _ h1 t ht
  refine ⟨G,U,X,U',X',Parent,Q,Q',F,FInv,clock,Ω,Z,Vroot,Vnew,frame,Astd,Cstd,X',hLocal,hΩ,hΩ0,
    hZo,hZx,hZR,hVro,hVru,hVnewo,hVnew0,hFrameCal,hRCoc,hRAn,hRSq,hRMark,hRWin,
    (fun a => by
      obtain ⟨hk,hkI,_,_,_,hPar,hUo,hUc,hSector,hpU,hXo,hXc,hXOp,_,_,_,_⟩ := hWin a
      exact ⟨hk,hkI,hUo,hUc,hSector,hpU,hXo,hXc,hXOp,hPar⟩),
    hAstdO,hAstd0,
    (fun a => by
      obtain ⟨hk,hkI,_,_,_,_,_,_,_,_,hXo,hXc,_,_,_,_,_⟩ := hWin a
      obtain ⟨hLift,hSemiF,hSemiFI,hInv1,hInv2⟩ :=
        hCstdBody a Astd hAstdO inter_subset_left (hAstdAxis a)
      exact ⟨hCstdO a,hCstdC a,hCstdU' a,hXo,hXc,Subset.rfl,hLift,
        by simpa only [hk] using hSemiF,by simpa only [hkI] using hSemiFI,hInv1,hInv2⟩),
    fun t ht μ hμ => ⟨(hOps t ht μ hμ).2.1,(hOps t ht μ hμ).2.2.1,
      (hOps t ht μ hμ).2.2.2.1,(hOps t ht μ hμ).2.2.2.2.1⟩,hAssoc,?_,?_⟩
  · intro a b _hab
    obtain ⟨_,_,_,_,_,_,hUoa,hUca,_,hpa,hXoa,hXca,_,hAa,hAia,_,_⟩ := hWin a
    obtain ⟨_,_,_,_,_,_,hUob,hUcb,_,hpb,hXob,hXcb,hXb,_,hAib,_,_⟩ := hWin b
    exact hInv (G a) (G b) R
      (U' a) (U' b) (X' a) (X' b) (Parent a) (Parent b) (Q' a) (Q' b) (clock a) (clock b)
      hO hLocal hXoa hXca hXob hXcb hXb hAia hAib hUoa hUca hpa hAa hUob hUcb hpb
  · intro a b hab
    obtain ⟨MI,hMI⟩ := hCentralInv a b hab
    refine ⟨MI,?_⟩
    intro Eval N hEo hEc hE0 hNo hNc hN0 hNI
    obtain ⟨hKa,hKIa,_,_,_,hPa,hUao,hUac,hUas,_,hXao,hXac,_,hAa,hAIa,_,_⟩ := hWin a
    obtain ⟨hKb,hKIb,_,_,_,hPb,hUbo,hUbc,hUbs,_,hXbo,hXbc,hXb,hAb,hAIb,hNew,_⟩ := hWin b
    obtain ⟨A₀,hA₀o,hA₀0,hA₀A,_,hMN⟩ := hPrescribed a b hab N hNo hNc (central_axis_same ▸ hN0)
    have hChosen : ∃ A₀' : Set G1Q, IsOpen A₀' ∧ (0 : G1Q) ∈ A₀' ∧
        ∀ A', IsOpen A' → A' ⊆ A₀' →
          let Z := h1SymbolCone A'
          h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct
            ((Q' a).k ∘ O.phiOp (I a) (I b) ∘ (Q' b).kInv) (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) ∧
          (∀ d v, opModIsAnalytic d Z v → opModIsAnalytic d Z (MI v) ∧
            opModEqOn Z (MI ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) v)) v ∧
            opModEqOn Z ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (MI v)) v) ∧
          (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
            opModEqOn Z ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) v)
              ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) w) ∧ opModEqOn Z (MI v) (MI w)) := by
      refine ⟨A₀,hA₀o,hA₀0,?_⟩
      intro A' hA'o hA'A
      obtain ⟨hSemi,_,_,_⟩ := hMN A' hA'o hA'A
      obtain ⟨_,hRound,hLoc,_⟩ := hMI A' hA'o (hA'A.trans hA₀A)
      exact ⟨by simpa only [hKa,hKIb] using hSemi,hRound,hLoc⟩
    obtain ⟨E₀,A₁,hE₀,hA₁o,hA₁0,hEv⟩ :=
      evolve_guarded_on_prescribed_source hEvol (G a) (G b) R
        (U' a) (U' b) (X' a) (X' b) (Parent a) (Parent b) (Q' a) (Q' b) (clock a) (clock b)
        Eval N Ω (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) MI
        hO hLocal hR hPa hPb hUas hUbs hXao hXac hXbo hXbc hXb hAa hAIa hAIb hNew
        hΩ hΩ0 hEo hEc hE0 hNo hNc hN0 hNI hChosen
    exact ⟨E₀,A₁,hE₀,hA₁o,hA₁0,hEv⟩

end ThreeEvolvedCalibratedEdgesMain

end ProjectiveTwistorEinsteinGerms.Cards
