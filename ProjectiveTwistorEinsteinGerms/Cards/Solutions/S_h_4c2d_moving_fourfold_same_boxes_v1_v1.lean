module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_moving_fourfold_same_boxes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_canonical_h2_formal_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter
open scoped Topology BigOperators Matrix


/- The fixed-centre computations below adapt the private arguments of
S_h_4c2d_one_original_mark_fourfold_same_six_boxes_v1_v1. The conic tubes
remain fixed. The native chart guard is imposed at the varying parameter,
and all marks use the very same inverse images of one reference window. -/

private theorem h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt


private theorem s3NativeCenterContact (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact,f1ContactToPhase,mul_div_cancel_left₀ _ ht]

private theorem s3NativeTranslateCenter (a x : H2ContactPt) (t : ℂ) :
    h2ContactTransPhase a (f1ContactToPhase (h2ToP9Pt x) t) =
      f1ContactToPhase (h2ToP9Pt (h2ContactTrans a x)) t := by
  apply Prod.ext <;> funext i
  · fin_cases i <;>
      simp [h2ContactTransPhase,h2ContactTransBase,f1ContactToPhase,h2ToP9Pt,h2ContactTrans]
  · fin_cases i <;>
      simp [h2ContactTransPhase,f1ContactToPhase,h2ToP9Pt,h2ContactTrans] <;> ring

private theorem s3NativeTubeCenter (x : P9Pt) (r : ℝ) (hr : 0 < r)
    (t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase x t ∈ h2ConicTube (p9ToH2Pt x) r := by
  refine ⟨?_,?_⟩
  · change (f1ContactToPhase x t).2 0 ≠ 0
    simpa only [f1ContactToPhase,Matrix.cons_val_zero] using ht
  · rwa [s3NativeCenterContact x ht,sub_self,norm_zero]

/-- Each endpoint mark of this very packet enters its own native
domain at its actual (arbitrary nonzero) height after uncentering. -/
private theorem s3UncenteredNativePacketOwnMarks
    (hContact : T_h_2_contact_factor_v1)
    (x y : P9Pt) (rSrc rCtr rRev : ℝ) (hrSrc : 0 < rSrc) (hrCtr : 0 < rCtr) (hrRev : 0 < rRev)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    let a := p9ToH2Pt x
    let aInv : H2ContactPt :=
      (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
    f1ContactToPhase y t ∈ h2ConicTube (p9ToH2Pt y) rSrc ∧
    f1ContactToPhase x s ∈ h2ContactTransPhase aInv ⁻¹' h2ConicTube (0 : H2ContactPt) rCtr ∧
    f1ContactToPhase y t ∈ h2ConicTube (p9ToH2Pt y) rRev := by
  intro a aInv
  refine ⟨s3NativeTubeCenter y rSrc hrSrc t ht,?_,s3NativeTubeCenter y rRev hrRev t ht⟩
  have hx : h2ToP9Pt a = x := by
    funext i
    fin_cases i <;> rfl
  have h0 : h2ContactTrans aInv a = (0 : H2ContactPt) :=
    (congrArg (h2ContactTrans aInv) (hContact.1 a).1.symm).trans
      ((hContact.1 a).2.1 (0 : H2ContactPt)).1
  change h2ContactTransPhase aInv (f1ContactToPhase x s) ∈ h2ConicTube (0 : H2ContactPt) rCtr
  rw [← hx,s3NativeTranslateCenter,h0]
  exact s3NativeTubeCenter (h2ToP9Pt (0 : H2ContactPt)) rCtr hrCtr s hs

private lemma s32a1_h2ContactTransPhase_homog (a : H2ContactPt) (q : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase a (q.1, c • q.2) = ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) :=
  Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [h2ContactTransPhase, Pi.smul_apply, smul_eq_mul] <;> ring)
private lemma s32a1_h2ContactTransPhase_cont (a : H2ContactPt) : Continuous (h2ContactTransPhase a) := by
  unfold h2ContactTransPhase h2ContactTransBase
  exact Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem s3TriTubeBasic (a : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a r) ∧ f1IsConic (h2ConicTube a r) := by
  have hsec : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hp : Continuous (fun z : P9Pt => p9ToH2Pt z) := by
    unfold p9ToH2Pt
    exact (continuous_apply _).prodMk
      ((continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
        (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _))
  have hctr : ContinuousOn (fun q => p9ToH2Pt (f1PhaseToContact q)) f1ConicSector :=
    hp.continuousOn.comp h4c2_continuousOn_f1PhaseToContact (fun _ _ => mem_univ _)
  have hn : ContinuousOn (fun q => ‖p9ToH2Pt (f1PhaseToContact q) - a‖) f1ConicSector :=
    (hctr.sub continuousOn_const).norm
  refine ⟨hn.isOpen_inter_preimage hsec isOpen_Iio,?_⟩
  intro q hq t ht
  refine ⟨mul_ne_zero ht hq.1,?_⟩
  simpa only [h4c2_f1PhaseToContact_smul q ht] using hq.2

private theorem s3TriPreimageTubeBasic (a : H2ContactPt) (r : ℝ) :
    IsOpen (h2ContactTransPhase a ⁻¹' h2ConicTube 0 r) ∧
      f1IsConic (h2ContactTransPhase a ⁻¹' h2ConicTube 0 r) := by
  refine ⟨(s3TriTubeBasic 0 r).1.preimage (s32a1_h2ContactTransPhase_cont a),?_⟩
  intro q hq t ht
  change h2ContactTransPhase a (q.1,t • q.2) ∈ h2ConicTube 0 r
  rw [s32a1_h2ContactTransPhase_homog]
  exact (s3TriTubeBasic 0 r).2 _ hq t ht


private def s3FixedOldNativePhaseGuard {P : Type}
    (U : Set (P × P9Pt)) (p : P) : Set F1PhasePt :=
  f1ConicSector ∩ (fun q => (p,f1PhaseToContact q)) ⁻¹' U

private theorem s3FixedOldNativePhaseGuardBasic {P : Type} [TopologicalSpace P]
    (U : Set (P × P9Pt)) (p : P) (hU : IsOpen U) :
    IsOpen (s3FixedOldNativePhaseGuard U p) ∧ f1IsConic (s3FixedOldNativePhaseGuard U p) := by
  have hSector : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hf : ContinuousOn (fun q : F1PhasePt => (p,f1PhaseToContact q)) f1ConicSector :=
    continuous_const.continuousOn.prodMk h4c2_continuousOn_f1PhaseToContact
  refine ⟨hf.isOpen_inter_preimage hSector hU,?_⟩
  intro q hq t ht
  refine ⟨mul_ne_zero ht hq.1,?_⟩
  change (p,f1PhaseToContact (q.1,t • q.2)) ∈ U
  rw [h4c2_f1PhaseToContact_smul q ht]
  exact hq.2

private theorem s3RightInverseGuardConicPreimage {D E : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hD : f1IsConic D) (hE : f1IsConic E)
    (hf : ∀ q ∈ D, ∀ t : ℂ, t ≠ 0 → f (q.1,t • q.2) = ((f q).1,t • (f q).2)) :
    f1IsConic (D ∩ f ⁻¹' E) :=
  fun q hq t ht => ⟨hD q hq.1 t ht,by
    change f (q.1,t • q.2) ∈ E
    rw [hf q hq.1 t ht]
    exact hE _ hq.2 t ht⟩


/-- Keep every incident old tube in the unique six-box table. At the
left endpoint use its exact rt and ri; at the right endpoint use its
exact rs and rr. There is no new radius or reverse selection. -/
private def s3R4SixBoxVertexTubeV1
    {k : ℕ} {Z I : Type} {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : I → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : I → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ i, H4S3OriginalReadOnRelativeOpenV1 G ref (V i) (native i))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (slot : Fin 4 → I)
    (box : ∀ i j : Fin 4, i < j → S3R4PickedEdgeWithCenteredCancellationV1
      (Q (slot i)) (Q (slot j)) Ω p ((Q (slot i)).fromRef p z₀) ((Q (slot j)).fromRef p z₀))
    (l : Fin 4) (ij : Fin 4 × Fin 4) : Set F1PhasePt :=
  if h : ij.1 < ij.2 then
    let e := box ij.1 ij.2 h
    let x := (Q (slot ij.1)).fromRef p z₀
    let y := (Q (slot ij.2)).fromRef p z₀
    if l = ij.1 then
      (h2ContactTransPhase (s3R4PickedCenterInverseV1 x) ⁻¹' h2ConicTube 0 e.rt) ∩
      (h2ContactTransPhase (s3R4PickedCenterInverseV1 x) ⁻¹' h2ConicTube 0 e.ri)
    else if l = ij.2 then
      h2ConicTube (p9ToH2Pt y) e.rs ∩ h2ConicTube (p9ToH2Pt y) e.rr
    else univ
  else univ

/-- All four fixed vertex guards are simultaneously open, conic and
contain the same old marked phases of this actual table. -/
private theorem s3R4SixBoxAllIncidentGuardedMarks
    (hContact : T_h_2_contact_factor_v1)
    {k : ℕ} {Z I : Type} {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : I → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : I → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ i, H4S3OriginalReadOnRelativeOpenV1 G ref (V i) (native i))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (slot : Fin 4 → I)
    (box : ∀ i j : Fin 4, i < j → S3R4PickedEdgeWithCenteredCancellationV1
      (Q (slot i)) (Q (slot j)) Ω p ((Q (slot i)).fromRef p z₀) ((Q (slot j)).fromRef p z₀))
    (h : Fin 4 → ℂ) (hnz : ∀ i, h i ≠ 0) :
    let x := fun l => (Q (slot l)).fromRef p z₀
    let q := fun l => f1ContactToPhase (x l) (h l)
    let D := fun l =>
      ⋂ ij : Fin 4 × Fin 4, s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box l ij
    ∀ l, IsOpen (D l) ∧ f1IsConic (D l) ∧ q l ∈ D l ∧
      ∀ ij : Fin 4 × Fin 4, D l ⊆ s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box l ij := by
  classical
  intro x q D l
  have hEvery (ij : Fin 4 × Fin 4) :
      IsOpen (s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box l ij) ∧
      f1IsConic (s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box l ij) ∧
      q l ∈ s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box l ij := by
    by_cases hij : ij.1 < ij.2
    · let e := box ij.1 ij.2 hij
      have hmRt := s3UncenteredNativePacketOwnMarks hContact (x ij.1) (x ij.2)
        e.rs e.rt e.rr e.rs_pos e.rt_pos e.rr_pos (h ij.1) (h ij.2) (hnz ij.1) (hnz ij.2)
      have hmRi := s3UncenteredNativePacketOwnMarks hContact (x ij.1) (x ij.2)
        e.rs e.ri e.rr e.rs_pos e.ri_pos e.rr_pos (h ij.1) (h ij.2) (hnz ij.1) (hnz ij.2)
      by_cases hl : l = ij.1
      · have hRt := s3TriPreimageTubeBasic (s3R4PickedCenterInverseV1 (x ij.1)) e.rt
        have hRi := s3TriPreimageTubeBasic (s3R4PickedCenterInverseV1 (x ij.1)) e.ri
        let Rt := h2ContactTransPhase (s3R4PickedCenterInverseV1 (x ij.1)) ⁻¹' h2ConicTube 0 e.rt
        let Ri := h2ContactTransPhase (s3R4PickedCenterInverseV1 (x ij.1)) ⁻¹' h2ConicTube 0 e.ri
        have hThis : IsOpen (Rt ∩ Ri) ∧ f1IsConic (Rt ∩ Ri) ∧ q ij.1 ∈ Rt ∩ Ri :=
          ⟨hRt.1.inter hRi.1,fun v hv t ht => ⟨hRt.2 v hv.1 t ht,hRi.2 v hv.2 t ht⟩,
            hmRt.2.1,hmRi.2.1⟩
        rw [s3R4SixBoxVertexTubeV1,dite_eq_left hij,ite_eq_left hl,hl]
        exact hThis
      · by_cases hr : l = ij.2
        · have hRs := s3TriTubeBasic (p9ToH2Pt (x ij.2)) e.rs
          have hRr := s3TriTubeBasic (p9ToH2Pt (x ij.2)) e.rr
          subst l
          rw [s3R4SixBoxVertexTubeV1,dite_eq_left hij,ite_eq_right (ne_of_gt hij),ite_eq_left rfl]
          exact
            (show IsOpen (h2ConicTube (p9ToH2Pt (x ij.2)) e.rs ∩ h2ConicTube (p9ToH2Pt (x ij.2)) e.rr) ∧
              f1IsConic (h2ConicTube (p9ToH2Pt (x ij.2)) e.rs ∩ h2ConicTube (p9ToH2Pt (x ij.2)) e.rr) ∧
              q ij.2 ∈ h2ConicTube (p9ToH2Pt (x ij.2)) e.rs ∩ h2ConicTube (p9ToH2Pt (x ij.2)) e.rr from
              ⟨hRs.1.inter hRr.1,fun v hv t ht => ⟨hRs.2 v hv.1 t ht,hRr.2 v hv.2 t ht⟩,
                hmRt.1,hmRi.2.2⟩)
        · rw [s3R4SixBoxVertexTubeV1,dite_eq_left hij,ite_eq_right hl,ite_eq_right hr]
          exact ⟨isOpen_univ,fun _ _ _ _ => mem_univ _,mem_univ _⟩
    · rw [s3R4SixBoxVertexTubeV1,dite_eq_right hij]
      exact ⟨isOpen_univ,fun _ _ _ _ => mem_univ _,mem_univ _⟩
  refine ⟨isOpen_iInter_of_finite (fun ij => (hEvery ij).1),?_,
    mem_iInter.mpr (fun ij => (hEvery ij).2.2),fun ij _ hw => mem_iInter.mp hw ij⟩
  intro w hw t ht
  exact mem_iInter.mpr fun ij => (hEvery ij).2.1 w (mem_iInter.mp hw ij) t ht

/-- All twelve maps use the same inverse images. Every lifted mark in
the input guards then belongs to these windows simultaneously. -/
private theorem s3R4SimultaneousFibrePreimagesOnSameReference
    (G : Set F1PhasePt) (D : Fin 4 → Set F1PhasePt)
    (toRef fromRef : Fin 4 → F1PhasePt → F1PhasePt)
    (phase : Fin 4 → Fin 4 → F1PhasePt → F1PhasePt)
    (hGo : IsOpen G) (hGc : f1IsConic G)
    (hD : ∀ i, IsOpen (D i) ∧ f1IsConic (D i))
    (htoC : ∀ i, ContinuousOn (toRef i) (D i))
    (hfromC : ∀ i, ContinuousOn (fromRef i) G)
    (htoScale : ∀ i v, v ∈ D i → ∀ t : ℂ, t ≠ 0 →
      toRef i (v.1,t • v.2) = (((toRef i v).1),t • (toRef i v).2))
    (hfromScale : ∀ i v, v ∈ G → ∀ t : ℂ, t ≠ 0 →
      fromRef i (v.1,t • v.2) = (((fromRef i v).1),t • (fromRef i v).2))
    (hLR : ∀ i v, v ∈ D i → fromRef i (toRef i v) = v)
    (hRL : ∀ i v, v ∈ G → toRef i (fromRef i v) = v)
    (hPhase : ∀ i j, EqOn (phase i j) (fun v => fromRef j (toRef i v)) (D i)) :
    let W := G ∩ ⋂ j : Fin 4, G ∩ (fromRef j) ⁻¹' D j
    let N := fun i => D i ∩ (toRef i) ⁻¹' W
    (∀ i, IsOpen (N i) ∧ f1IsConic (N i) ∧ N i ⊆ D i) ∧
      (∀ q ∈ G, (∀ j, fromRef j q ∈ D j) → ∀ i, fromRef i q ∈ N i) ∧
      (∀ i j, MapsTo (phase i j) (N i) (N j)) ∧
      (∀ i j l, EqOn (fun v => phase j l (phase i j v)) (phase i l) (N i)) ∧
      (∀ i j, EqOn (fun v => phase j i (phase i j v)) id (N i)) := by
  intro W N
  have hWo : IsOpen W := hGo.inter (isOpen_iInter_of_finite fun j =>
    (hfromC j).isOpen_inter_preimage hGo (hD j).1)
  have hWc : f1IsConic W := by
    intro v hv t ht
    refine ⟨hGc v hv.1 t ht,mem_iInter.mpr fun j => ?_⟩
    exact s3RightInverseGuardConicPreimage hGc (hD j).2
      (hfromScale j) v (mem_iInter.mp hv.2 j) t ht
  have hN (i : Fin 4) : IsOpen (N i) ∧ f1IsConic (N i) ∧ N i ⊆ D i :=
    ⟨(htoC i).isOpen_inter_preimage (hD i).1 hWo,
      s3RightInverseGuardConicPreimage (hD i).2 hWc (htoScale i),inter_subset_left⟩
  have hKeep (q : F1PhasePt) (hq : q ∈ G) (ht : ∀ j, fromRef j q ∈ D j) (i : Fin 4) :
      fromRef i q ∈ N i := by
    refine ⟨ht i,?_⟩
    change toRef i (fromRef i q) ∈ W
    rw [hRL i q hq]
    exact ⟨hq,mem_iInter.mpr fun j => ⟨hq,ht j⟩⟩
  have hM (i j : Fin 4) : MapsTo (phase i j) (N i) (N j) := by
    intro v hv
    rw [hPhase i j hv.1]
    refine ⟨(mem_iInter.mp (show toRef i v ∈ W from hv.2).2 j).2,?_⟩
    change toRef j (fromRef j (toRef i v)) ∈ W
    rw [hRL j _ (show toRef i v ∈ W from hv.2).1]
    exact hv.2
  have hWord (i j l : Fin 4) (v : F1PhasePt) (hv : v ∈ N i) :
      phase j l (phase i j v) = phase i l v := by
    rw [hPhase j l (show phase i j v ∈ N j from hM i j hv).1,
      hPhase i j hv.1,hPhase i l hv.1]
    change fromRef l (toRef j (fromRef j (toRef i v))) = fromRef l (toRef i v)
    rw [hRL j _ (show toRef i v ∈ W from hv.2).1]
  exact ⟨hN,hKeep,hM,hWord,
    fun i j v hv => (hWord i j i v hv).trans ((hPhase i i hv.1).trans (hLR i v hv.1))⟩


private lemma mix58_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma mix58_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  exact Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma s32a1_h2ContactTransPhase_symplect (a : H2ContactPt) {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    h2ContactTransPhase a q =
      f1ContactSymplect (fun y => h2ToP9Pt (h2ContactTrans a (p9ToH2Pt y))) (fun _ => 1) q :=
  Prod.ext (funext fun i => by
      fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase, f1ContactSymplect,
        f1ContactToPhase, h2ToP9Pt, h2ContactTrans, p9ToH2Pt, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;>
        simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt, h2ContactTrans,
          p9ToH2Pt, f1PhaseToContact] <;>
      · rw [mul_add, mul_div_cancel₀ _ hq]; ring)

private lemma s32a1_f1ContactSymplect_comp (Φ₁ Φ₂ : P9Pt → P9Pt) (c₁ c₂ : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q.2 0 ≠ 0) (hc₂ : c₂ (f1PhaseToContact q) ≠ 0) :
    f1ContactSymplect Φ₁ c₁ (f1ContactSymplect Φ₂ c₂ q) =
      f1ContactSymplect (fun y => Φ₁ (Φ₂ y)) (fun y => c₁ (Φ₂ y) * c₂ y) q := by
  have hne : (c₂ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc₂) hq
  unfold f1ContactSymplect; rw [s3NativeCenterContact _ hne]
  simp only [f1ContactToPhase, Matrix.cons_val_zero, mul_inv, mul_assoc]

/-- The uncentered literal phase of the already specified two native reads. -/
private def s3BoundPacketOriginalRefPhase
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U V : Set (P × P9Pt)} {ref src tgt : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt) (p : P) : F1PhasePt → F1PhasePt :=
  let Φ := fun x => T.fromRef p (S.toRef p x)
  f1ContactSymplect Φ (fun x => S.toFactor p x / T.toFactor p (Φ x))

private theorem s3R4LiteralBoxForwardPoint
    (hContact : T_h_2_contact_factor_v1)
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U V : Set (P × P9Pt)} {ref src tgt : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt)
    (y₀ : P9Pt) (μ : P) (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    s3R4PickedForwardPhaseV1 S T y₀ μ q = s3BoundPacketOriginalRefPhase S T μ q := by
  let a₀ : H2ContactPt := p9ToH2Pt y₀
  let aInv : H2ContactPt :=
    (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
  have hInv (x : H2ContactPt) :
      h2ContactTrans (p9ToH2Pt y₀) (h2ContactTrans aInv x) = x :=
    ((hContact.1 a₀).2.1 x).2
  have hNative (u : P9Pt) :
      h2ToP9Pt (h2ContactTrans (p9ToH2Pt y₀) (h2ContactTrans aInv (p9ToH2Pt u))) = u :=
    (congrArg h2ToP9Pt (hInv (p9ToH2Pt u))).trans (mix58_h2ToP9_p9ToH2 u)
  unfold s3R4PickedForwardPhaseV1 s3BoundPacketOriginalRefPhase
  dsimp only
  rw [s32a1_h2ContactTransPhase_symplect aInv hq,
    s32a1_f1ContactSymplect_comp _ _ _ _ hq one_ne_zero]
  simp only [mul_one,mix58_p9ToH2_h2ToP9,hNative,mix58_h2ToP9_p9ToH2]


/-- The original forward contact read lifted using its original multiplier. -/
private def s3R4LiteralToReferencePhase
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {ref src : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src) (μ : P) :
    F1PhasePt → F1PhasePt :=
  f1ContactSymplect (S.toRef μ) (S.toFactor μ)

/-- The literal inverse uses the reciprocal factor at the actual inverse read. -/
private def s3R4LiteralFromReferencePhase
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {ref src : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src) (μ : P) :
    F1PhasePt → F1PhasePt :=
  f1ContactSymplect (S.fromRef μ) (fun z => (S.toFactor μ (S.fromRef μ z))⁻¹)

private theorem s3R4TwoReadsFactorOnDeparture
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U V : Set (P × P9Pt)} {ref src tgt : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt)
    (μ : P) (q : F1PhasePt) (hq : q.2 0 ≠ 0)
    (hu : (μ,f1PhaseToContact q) ∈ U) :
    s3BoundPacketOriginalRefPhase S T μ q =
      s3R4LiteralFromReferencePhase T μ (s3R4LiteralToReferencePhase S μ q) := by
  have hS := (S.to_contact _ hu).1
  unfold s3R4LiteralFromReferencePhase s3R4LiteralToReferencePhase
  rw [s32a1_f1ContactSymplect_comp _ _ _ _ hq hS]
  unfold s3BoundPacketOriginalRefPhase f1ContactSymplect
  have hf : S.toFactor μ (f1PhaseToContact q) /
      T.toFactor μ (T.fromRef μ (S.toRef μ (f1PhaseToContact q))) =
      (T.toFactor μ (T.fromRef μ (S.toRef μ (f1PhaseToContact q))))⁻¹ *
        S.toFactor μ (f1PhaseToContact q) := by rw [div_eq_mul_inv, mul_comm]
  exact congrArg
    (fun z : ℂ =>
      f1ContactToPhase (T.fromRef μ (S.toRef μ (f1PhaseToContact q))) (z⁻¹ * q.2 0)) hf

private theorem s3R4LiteralBoxInversePoint
    (hContact : T_h_2_contact_factor_v1)
    {k : ℕ} {Z : Type} {G U V : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref src tgt : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt)
    (x₀ : P9Pt) (μ : H1PassiveParameterV1 k) (q : F1PhasePt)
    (hq : q.2 0 ≠ 0) (hv : (μ,f1PhaseToContact q) ∈ V) :
    s3R4PickedInversePhaseV1 R S x₀ μ q = s3BoundPacketOriginalRefPhase S R μ q := by
  let a := p9ToH2Pt x₀
  let aInv := s3R4PickedCenterInverseV1 x₀
  let y := f1PhaseToContact q
  let x := R.fromRef μ (S.toRef μ y)
  have hG := S.to_mem (μ,y) hv
  have hu : (μ,x) ∈ U := R.from_mem _ hG
  have hf : S.fromRef μ (R.toRef μ x) = y := by
    change S.fromRef μ (R.toRef μ (R.fromRef μ (S.toRef μ y))) = y
    rw [R.right_inv (μ,S.toRef μ y) hG]
    exact S.left_inv (μ,y) hv
  have hInv (d : H2ContactPt) : h2ContactTrans a (h2ContactTrans aInv d) = d :=
    ((hContact.1 a).2.1 d).2
  have hX : h2ToP9Pt (h2ContactTrans a (h2ContactTrans aInv (p9ToH2Pt x))) = x :=
    (congrArg h2ToP9Pt (hInv (p9ToH2Pt x))).trans (mix58_h2ToP9_p9ToH2 x)
  have hR0 := (R.to_contact _ hu).1
  have hS0 := (S.to_contact _ hv).1
  have hs : (R.toFactor μ x / S.toFactor μ y) * q.2 0 ≠ 0 :=
    mul_ne_zero (div_ne_zero hR0 hS0) hq
  let xx := h2ToP9Pt (h2ContactTrans a (p9ToH2Pt
    (h2ToP9Pt (h2ContactTrans aInv (p9ToH2Pt x)))))
  change h2ContactTransPhase a
    (f1ContactToPhase (h2ToP9Pt (h2ContactTrans aInv (p9ToH2Pt x)))
      (((R.toFactor μ xx / S.toFactor μ (S.fromRef μ (R.toRef μ xx)))⁻¹)⁻¹ * q.2 0)) =
      f1ContactToPhase x ((S.toFactor μ y / R.toFactor μ x)⁻¹ * q.2 0)
  simp only [xx, mix58_p9ToH2_h2ToP9, hX, hf, inv_inv]
  rw [s32a1_h2ContactTransPhase_symplect a
    (by simpa only [f1ContactToPhase, Matrix.cons_val_zero] using hs)]
  unfold f1ContactSymplect
  rw [s3NativeCenterContact _ hs]
  have hHeight :
      (f1ContactToPhase (h2ToP9Pt (h2ContactTrans aInv (p9ToH2Pt x)))
        ((R.toFactor μ x / S.toFactor μ y) * q.2 0)).2 0 =
      (R.toFactor μ x / S.toFactor μ y) * q.2 0 := rfl
  rw [hHeight]
  simp only [inv_one, one_mul, mix58_p9ToH2_h2ToP9,hX, inv_div]

/-- Both native phase representatives in the same box factor through the literal
old reference. This holds on any native subwindows of their old nonzero-height
departure guards; no comparison on overlaps is assumed. -/
private theorem s3R4LiteralBoxSharedReferencePhase
    (hContact : T_h_2_contact_factor_v1)
    {k : ℕ} {Z : Type} {G U V : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref src tgt : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt)
    (x₀ : P9Pt) (μ : H1PassiveParameterV1 k) (DU DV : Set F1PhasePt)
    (hDU : ∀ q ∈ DU, q.2 0 ≠ 0 ∧ (μ,f1PhaseToContact q) ∈ U)
    (hDV : ∀ q ∈ DV, q.2 0 ≠ 0 ∧ (μ,f1PhaseToContact q) ∈ V) :
    EqOn (s3R4PickedForwardPhaseV1 R S x₀ μ)
      (s3R4LiteralFromReferencePhase S μ ∘ s3R4LiteralToReferencePhase R μ) DU ∧
    EqOn (s3R4PickedInversePhaseV1 R S x₀ μ)
      (s3R4LiteralFromReferencePhase R μ ∘ s3R4LiteralToReferencePhase S μ) DV := by
  constructor
  · intro q hq
    obtain ⟨h0,hu⟩ := hDU q hq
    exact (s3R4LiteralBoxForwardPoint hContact R S x₀ μ q h0).trans
      (s3R4TwoReadsFactorOnDeparture R S μ q h0 hu)
  · intro q hq
    obtain ⟨h0,hv⟩ := hDV q hq
    exact (s3R4LiteralBoxInversePoint hContact R S x₀ μ q h0 hv).trans
      (s3R4TwoReadsFactorOnDeparture S R μ q h0 hv)


private theorem mix58_relative_fibreD_equal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × P9Pt → P9Pt) (u : E × P9Pt) (hf : DifferentiableAt ℂ f u) (e : P9Pt) :
    fderiv ℂ (fun y : P9Pt => f (u.1, y)) u.2 e = fderiv ℂ f u (0, e) := by
  let L : P9Pt →L[ℂ] E × P9Pt := (0 : P9Pt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ P9Pt)
  have hL : HasFDerivAt (fun y : P9Pt => (u.1, y)) L u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  exact congrArg (fun A : P9Pt →L[ℂ] P9Pt => A e) (hf.hasFDerivAt.comp u.2 hL).fderiv

private theorem mix58_relative_multiplier_analytic {P Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {refPoint point : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint U point) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun z : P × P9Pt => S.toFactor z.1 z.2) U := by
  let e : P9Pt := Pi.single 0 1
  let f := fun z : P × P9Pt => S.toRef z.1 z.2
  let J := fun z : P × P9Pt => fderiv ℂ f z (0,e)
  intro z hz
  have hf : AnalyticAt ℂ f z := S.to_an z hz
  have hJ : AnalyticAt ℂ J z :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : P),e)).analyticAt _).comp hf.fderiv
  have hφ (i : Fin 5) := ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hf
  have hJp (i : Fin 5) := ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hJ
  have hPoly : AnalyticAt ℂ (fun v => p81ContactForm (f v) (J v)) z :=
    ((hJp 0).add ((hφ 2).mul (hJp 1))).add ((hφ 3).mul (hJp 4))
  refine hPoly.congr ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  have hl := (S.to_contact w hw).2 e
  rw [mix58_relative_fibreD_equal f w (S.to_an w hw).differentiableAt e] at hl
  change p81ContactForm (f w) (J w) = S.toFactor w.1 w.2
  simpa [e,p81ContactForm] using hl


/-- The exact old contact read domain pulled back on the nonzero ray sector. -/
private def s3OldReadNativeGuard {E : Type} (UR : Set (E × P9Pt)) : Set (E × F1PhasePt) :=
  {z | z.2 ∈ f1ConicSector ∧ (z.1,f1PhaseToContact z.2) ∈ UR}

private theorem h4c2_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

/-- The literal inverse uses the reciprocal factor at the actual inverse read. -/
private theorem s3R4JointReferenceSymplectContinuousOn
    {P : Type} [TopologicalSpace P] {B : Set (P × P9Pt)}
    {φ : P → P9Pt → P9Pt} {c : P → P9Pt → ℂ}
    (hφ : ContinuousOn (fun z : P × P9Pt => φ z.1 z.2) B)
    (hc : ContinuousOn (fun z : P × P9Pt => c z.1 z.2) B)
    (hn : ∀ z ∈ B, c z.1 z.2 ≠ 0) :
    ContinuousOn (fun z : P × F1PhasePt => f1ContactSymplect (φ z.1) (c z.1) z.2)
      (s3OldReadNativeGuard B) := by
  let π : P × F1PhasePt → P × P9Pt := fun z => (z.1,f1PhaseToContact z.2)
  have hπ : ContinuousOn π (s3OldReadNativeGuard B) :=
    continuous_fst.continuousOn.prodMk
      (h4c2_continuousOn_f1PhaseToContact.comp continuous_snd.continuousOn (fun _ hz => hz.1))
  have hMap : Set.MapsTo π (s3OldReadNativeGuard B) B := fun _ hz => hz.2
  have hInv := (hc.comp hπ hMap).inv₀ (fun z hz => hn (π z) (hMap hz))
  have hHeight : Continuous (fun z : P × F1PhasePt => z.2.2 0) :=
    (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  exact h4c2_continuous_f1ContactToPhase.continuousOn.comp
    ((hφ.comp hπ hMap).prodMk (hInv.mul hHeight.continuousOn))
    (fun _ _ => Set.mem_univ _)

/-- These are the two literal lifts from the whole-guard box identity,
not lifts of an independently selected reference chart. -/
private theorem s3R4ExactJointReferenceLiftsContinuousOn
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {ref src : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src) (hU : IsOpen U) :
    ContinuousOn (fun z : P × F1PhasePt => s3R4LiteralToReferencePhase S z.1 z.2)
        (s3OldReadNativeGuard U) ∧
      ContinuousOn (fun z : P × F1PhasePt => s3R4LiteralFromReferencePhase S z.1 z.2)
        (s3OldReadNativeGuard G) := by
  have hFc := (mix58_relative_multiplier_analytic S hU).continuousOn
  have hφ := S.from_an.continuousOn
  have hPair : ContinuousOn (fun z : P × P9Pt => (z.1,S.fromRef z.1 z.2)) G :=
    continuous_fst.continuousOn.prodMk hφ
  have hi : ContinuousOn (fun z : P × P9Pt => (S.toFactor z.1 (S.fromRef z.1 z.2))⁻¹) G :=
    (hFc.comp hPair S.from_mem).inv₀ (fun z hz => (S.to_contact _ (S.from_mem z hz)).1)
  exact ⟨s3R4JointReferenceSymplectContinuousOn
      (φ := S.toRef) (c := S.toFactor) S.to_an.continuousOn hFc
      (fun z hz => (S.to_contact z hz).1),
    s3R4JointReferenceSymplectContinuousOn
      (φ := S.fromRef) (c := fun p z => (S.toFactor p (S.fromRef p z))⁻¹) hφ hi
      (fun z hz => inv_ne_zero ((S.to_contact _ (S.from_mem z hz)).1))⟩

/-- The exact caller shape for the continuity inputs of the fixed-fibre
finite preimages, with the same parameter μ and on the given subwindows. -/
private theorem s3R4ExactReferenceLiftsContinuousOnFibre
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {ref src : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src) (hU : IsOpen U)
    (μ : P) (D W : Set F1PhasePt)
    (hD : ∀ q ∈ D, (μ,q) ∈ s3OldReadNativeGuard U)
    (hW : ∀ q ∈ W, (μ,q) ∈ s3OldReadNativeGuard G) :
    ContinuousOn (s3R4LiteralToReferencePhase S μ) D ∧
      ContinuousOn (s3R4LiteralFromReferencePhase S μ) W := by
  have h := s3R4ExactJointReferenceLiftsContinuousOn S hU
  have hμ : Continuous (fun q : F1PhasePt => (μ,q)) := continuous_const.prodMk continuous_id
  exact ⟨h.1.comp hμ.continuousOn hD, h.2.comp hμ.continuousOn hW⟩

private lemma mix58_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem s3R4RestoreLiteralPhase (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase,f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq])

private theorem s3R4ExactReferenceLiftsReciprocal
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {ref src : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src) (μ : P) :
    (∀ q, (μ,q) ∈ s3OldReadNativeGuard U →
      s3R4LiteralFromReferencePhase S μ (s3R4LiteralToReferencePhase S μ q) = q) ∧
    (∀ q, (μ,q) ∈ s3OldReadNativeGuard G →
      s3R4LiteralToReferencePhase S μ (s3R4LiteralFromReferencePhase S μ q) = q) := by
  constructor
  · intro q hq
    let x := f1PhaseToContact q
    have hi : S.fromRef μ (S.toRef μ x) = x := S.left_inv (μ,x) hq.2
    have hn := (S.to_contact (μ,x) hq.2).1
    unfold s3R4LiteralToReferencePhase s3R4LiteralFromReferencePhase
    rw [s32a1_f1ContactSymplect_comp _ _ _ _ hq.1 hn]
    change f1ContactToPhase (S.fromRef μ (S.toRef μ x))
      (((S.toFactor μ (S.fromRef μ (S.toRef μ x)))⁻¹ * S.toFactor μ x)⁻¹ * q.2 0) = q
    rw [hi,inv_mul_cancel₀ hn,inv_one,one_mul]
    exact s3R4RestoreLiteralPhase q hq.1
  · intro q hq
    let y := f1PhaseToContact q
    have hi : S.toRef μ (S.fromRef μ y) = y := S.right_inv (μ,y) hq.2
    have hn := (S.to_contact _ (S.from_mem (μ,y) hq.2)).1
    unfold s3R4LiteralToReferencePhase s3R4LiteralFromReferencePhase
    rw [s32a1_f1ContactSymplect_comp _ _ _ _ hq.1 (inv_ne_zero hn)]
    change f1ContactToPhase (S.toRef μ (S.fromRef μ y))
      ((S.toFactor μ (S.fromRef μ y) * (S.toFactor μ (S.fromRef μ y))⁻¹)⁻¹ * q.2 0) = q
    rw [hi,mul_inv_cancel₀ hn,inv_one,one_mul]
    exact s3R4RestoreLiteralPhase q hq.1


private lemma s34u_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma h4s_sheaf_comp {U1 U2 U3 : Set F1PhasePt}
    {Φ1 Φ2 Φ3 : F1PhasePt → F1PhasePt} {g1 g2 : F1ZSym → F1ZSym}
    (hO2 : IsOpen U2) (hC2 : f1IsConic U2)
    (hMaps2 : Set.MapsTo Φ2 U3 U2)
    (hΦ1_cont : ContinuousOn Φ1 U2)
    (hΦ1_scale : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hEqΦ : ∀ q ∈ U3, Φ1 (Φ2 q) = Φ3 q)
    (hg1 : f1IsSheafLocalOpMap U1 U2 g1 Φ1)
    (hg2 : f1IsSheafLocalOpMap U2 U3 g2 Φ2) :
    f1IsSheafLocalOpMap U1 U3 (fun P => g2 (g1 P)) Φ3 := by
  intro V1 V3 hO1 hC1 hS1 hO3 hC3 hS3 hMaps13
  let V2 : Set F1PhasePt := U2 ∩ Φ1 ⁻¹' V1
  have hO2' : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hO2 hO1
  have hC2' : f1IsConic V2 := fun q hq c hc =>
    ⟨hC2 q hq.1 c hc, by show Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_scale q hq.1 c hc]; exact hC1 (Φ1 q) hq.2 c hc⟩
  have hMaps23 : Set.MapsTo Φ2 V3 V2 := fun q hq =>
    ⟨hMaps2 (hS3 hq), by show Φ1 (Φ2 q) ∈ V1; rw [hEqΦ q (hS3 hq)]; exact hMaps13 hq⟩
  have h1 := hg1 V1 V2 hO1 hC1 hS1 hO2' hC2' Set.inter_subset_left (fun _ h => h.2)
  have h2 := hg2 V2 V3 hO2' hC2' Set.inter_subset_left hO3 hC3 hS3 hMaps23
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Φ2 q) (hMaps23 hq)).trans (by dsimp only; rw [hEqΦ q (hS3 hq)]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩


private lemma s3EnrichedFamily_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hQ : h2FamilyIsAnalytic m Ω U Q) :
    h2FamilyIsAnalytic m Ω U (fun μ => f1ZSub (P μ) (Q μ)) := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      simp [f1ZSub, hP.1.2.2.2.1 μ hμ d hd q hq, hQ.1.2.2.2.1 μ hμ d hd q hq],
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).sub ((hQ.1.2.2.2.2 r).1 x hx),
      fun μ hμ q hq c hc => by
        have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
        have hq' := (hQ.1.2.2.2.2 r).2 μ hμ q hq c hc
        simp only [f1ZPiece, f1ZSub] at hp hq' ⊢
        rw [hp, hq']; ring⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2 S K hS hSΩ hK hKU
  obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2 S K hS hSΩ hK hKU
  let A : ℝ := max AP AQ
  have hApos : 0 < A := lt_of_lt_of_le hAP (le_max_left _ _)
  refine ⟨MP + MQ, A, add_nonneg hMP hMQ, hApos, fun μ hμ =>
    ⟨add_nonneg hMP hMQ, hApos, fun r q hq => ?_⟩⟩
  have hp := (hGP μ hμ).2.2 r q hq
  have hq' := (hGQ μ hμ).2.2 r q hq
  have hAp : AP ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAP) (le_max_left _ _) r
  have hAq : AQ ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAQ) (le_max_right _ _) r
  have hfac : 0 ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
  calc
    ‖f1ToDrop m (f1ZSub (P μ) (Q μ)) r q.1 q.2‖
      = ‖f1ToDrop m (P μ) r q.1 q.2 - f1ToDrop m (Q μ) r q.1 q.2‖ := rfl
    _ ≤ ‖f1ToDrop m (P μ) r q.1 q.2‖ + ‖f1ToDrop m (Q μ) r q.1 q.2‖ := norm_sub_le _ _
    _ ≤ MP * AP ^ r * (r.factorial : ℝ) + MQ * AQ ^ r * (r.factorial : ℝ) := add_le_add hp hq'
    _ ≤ MP * A ^ r * (r.factorial : ℝ) + MQ * A ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp hMP) hfac)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAq hMQ) hfac)
    _ = (MP + MQ) * A ^ r * (r.factorial : ℝ) := by ring

private lemma s3EnrichedFamily_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (P μ) (Q μ)) :
    h2FamilyIsAnalytic m Ω U Q := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      rw [← hEq μ hμ d q hq]; exact hP.1.2.2.2.1 μ hμ d hd q hq,
    fun r => ⟨fun x hx => ?_, fun μ hμ q hq c hc => ?_⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  · have hev : (fun y : E × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2) =ᶠ[𝓝 x]
        (fun y : E × F1PhasePt => Q y.1 (m - r) y.2.1 y.2.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω ×ˢ U, (hP.1.1.prod hP.1.2.1).mem_nhds hx, fun y hy => hEq y.1 hy.1 (m - r) y.2 hy.2⟩
    exact ((hP.1.2.2.2.2 r).1 x hx).congr hev
  · have hcq : (q.1, c • q.2) ∈ U := hP.1.2.2.1 q hq c hc
    have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
    simp only [f1ZPiece] at hp ⊢
    rw [← hEq μ hμ (m - r) (q.1, c • q.2) hcq, ← hEq μ hμ (m - r) q hq]; exact hp
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K hS hSΩ hK hKU
    exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => by
      dsimp only
      have : f1ToDrop m (Q μ) r q.1 q.2 = f1ToDrop m (P μ) r q.1 q.2 :=
        (hEq μ (hSΩ hμ) (m - r) q (hKU hq)).symm
      rw [this]; exact (hG μ hμ).2.2 r q hq⟩⟩

private lemma s3EnrichedAnalyticCoordY {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZCoordY, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | r
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q : F1PhasePt => q.1 i := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]
      intro q _
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]; exact analyticOnNhd_const
  · intro q _ c _
    rcases r with _ | r
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply i).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    rcases r with _ | r
    · simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hM q hq).trans (le_max_left M 0)
    · have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hne : ((0 : ℤ) - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
      positivity


/-- A single literal analytic symbol, regarded as constant on a zero-dimensional
index. This introduces no new original parameter or family of native actions. -/
private theorem s3QuadFibreAnalyticAsConstant
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m (univ : Set E) U (fun _ => P) := by
  refine ⟨⟨isOpen_univ,hP.2.1,hP.2.2.1,fun _ _ => hP.1,
    fun r => ⟨(hP.2.2.2.1 r).1.comp analyticOnNhd_snd (fun w hw => hw.2),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,?_⟩
  intro S K _ _ hK hKU
  obtain ⟨M,A,hM,hApos,hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M,A,hM,hApos,fun _ _ => ⟨hM,hApos,hG⟩⟩

/-- The same canonical Euler unit at a single actual parameter, on exactly
the three windows of the actual fixed-fibre loop. -/
private theorem s3SameQuadFibreTripleEulerOnActualWindows
    (hCanon : T_h_4c2d_canonical_h2_formal_lift_v1) (hStructured : T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (U V W : Set F1PhasePt) (a b c : F1ZSym → F1ZSym) (A B C : F1PhasePt → F1PhasePt)
    (hUo : IsOpen U) (hUc : f1IsConic U) (hUS : U ⊆ f1ConicSector)
    (hVo : IsOpen V) (hVc : f1IsConic V) (hWo : IsOpen W) (hWc : f1IsConic W)
    (hA : MapsTo A V U) (hB : MapsTo B W V) (hC : MapsTo C U W)
    (hAcont : ContinuousOn A V) (hBcont : ContinuousOn B W)
    (hAs : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → A (q.1,t • q.2) = ((A q).1,t • (A q).2))
    (hBs : ∀ q ∈ W, ∀ t : ℂ, t ≠ 0 → B (q.1,t • q.2) = ((B q).1,t • (B q).2))
    (hLoop : ∀ q ∈ U, A (B (C q)) = q)
    (ha : f1IsSheafLocalOpMap U V a A)
    (hb : f1IsSheafLocalOpMap V W b B)
    (hc : f1IsSheafLocalOpMap W U c C) :
    let ψ := fun X => h4CanonicalH2FormalLiftV1 c
      (h4CanonicalH2FormalLiftV1 b (h4CanonicalH2FormalLiftV1 a X))
    let P := f1EulerInnerUnit (f4CoordDiff (fun _ : Fin 0 → ℂ => ψ) 0)
    f1ZIsAnalytic 0 U P ∧ f1FirstUnitClass U P ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
      (∀ X, f1ZIsFormalAnalytic 0 U X →
        f1ZEqOn U (ψ X) (f1ZProd 0 0 (f1ZProd 0 0 P X) (f1ZAdjoint 0 P))) := by
  intro ψ P
  let E := Fin 0 → ℂ
  have hFibre (N : Set F1PhasePt) (hNU : N ⊆ U) (hNo : IsOpen N) (hNc : f1IsConic N) :
      f1IsStructuredLocalAuto N ψ := by
    let VN := V ∩ A ⁻¹' N
    let WN := W ∩ B ⁻¹' VN
    have hVNo : IsOpen VN := hAcont.isOpen_inter_preimage hVo hNo
    have hVNc : f1IsConic VN := s3RightInverseGuardConicPreimage hVc hNc hAs
    have hWNo : IsOpen WN := hBcont.isOpen_inter_preimage hWo hVNo
    have hWNc : f1IsConic WN := s3RightInverseGuardConicPreimage hWc hVNc hBs
    have hCM : MapsTo C N WN := by
      intro q hq
      have hqW := hC (hNU hq)
      have hqV := hB hqW
      exact ⟨hqW,hqV,by
        change A (B (C q)) ∈ N
        rwa [hLoop q (hNU hq)]⟩
    have hAM : MapsTo A VN N := fun _ h => h.2
    have hBM : MapsTo B WN VN := fun _ h => h.2
    exact hStructured N VN WN a b c A B C
      hNo hNc hVNo hVNc hWNo hWNc
      (ha N VN hNo hNc hNU hVNo hVNc inter_subset_left hAM)
      (hb VN WN hVNo hVNc inter_subset_left hWNo hWNc inter_subset_left hBM)
      (hc WN N hWNo hWNc inter_subset_left hNo hNc hNU hCM)
      hCM hBM (fun q hq => hLoop q (hNU hq))
  have hJoint (i : Fin 3) :
      f4FamilyIsAnalytic 0 (univ : Set E) U (fun u => f4CoordDiff (fun _ : E => ψ) u i) := by
    have hY := s3EnrichedAnalyticCoordY hUo hUc i
    have hla := ha U V hUo hUc Subset.rfl hVo hVc Subset.rfl hA
    have hlb := hb V W hVo hVc Subset.rfl hWo hWc Subset.rfl hB
    have hlc := hc W U hWo hWc Subset.rfl hUo hUc Subset.rfl hC
    have hFirst := (hla.2.2.2.2.1 0 _ hY).1
    have hSecond := (hlb.2.2.2.2.1 0 _ hFirst).1
    have hThird := (hlc.2.2.2.2.1 0 _ hSecond).1
    apply s3EnrichedFamily_congr
      (s3EnrichedFamily_sub (s3QuadFibreAnalyticAsConstant hThird) (s3QuadFibreAnalyticAsConstant hY))
    intro _ _ d q hq
    have haEq := hCanon.2.2.1 hla hY
    have hbEq := hCanon.2.2.1 hlb hFirst
    have hcEq := hCanon.2.2.1 hlc hSecond
    have h₁ := hCanon.2.2.2.2 hlc
      (hCanon.2.2.2.2 hlb haEq)
    have h₂ := hCanon.2.2.2.2 hlc hbEq
    have hEq := (h₁ d q hq).trans ((h₂ d q hq).trans (hcEq d q hq))
    change c (b (a (f1ZCoordY i))) d q.1 q.2 - f1ZCoordY i d q.1 q.2 =
      ψ (f1ZCoordY i) d q.1 q.2 - f1ZCoordY i d q.1 q.2
    exact congrArg (fun z : ℂ => z - f1ZCoordY i d q.1 q.2) hEq.symm
  have hUnit := hF8.2.2.2.1 E (univ : Set E) U
    (fun _ => ψ) isOpen_univ hUo hUc hUS (fun _ _ => hFibre) hJoint
  have h := hUnit.2.2.1 (0 : E) trivial
  refine ⟨?_,h.1,h.2.1,fun X hX => h.2.2.2.2.1 0 X hX⟩
  have hP := hUnit.1
  refine ⟨hP.1.2.2.2.1 (0 : E) trivial,hUo,hUc,fun r => ⟨?_,(hP.1.2.2.2.2 r).2 (0 : E) trivial⟩,?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => ((0 : E),x))
      ((hP.1.2.2.2.2 r).1 (0,q) ⟨trivial,hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · intro K hK hKU
    obtain ⟨M,A,hM,hA,hG⟩ := hP.2 ({0} : Set E) K isCompact_singleton (subset_univ _) hK hKU
    exact ⟨M,A,hG 0 rfl⟩

/-- Final fibre consumer after the six native boxes have been restricted
to the one simultaneous four-window selection. H and F are unchanged. -/
private theorem s3SamePointQuadFromExactNativeWindows
    (hCanon : T_h_4c2d_canonical_h2_formal_lift_v1) (hStructured : T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (N : Fin 4 → Set F1PhasePt)
    (H : Fin 4 → Fin 4 → F1ZSym → F1ZSym)
    (F : Fin 4 → Fin 4 → F1PhasePt → F1PhasePt)
    (hN : ∀ i, IsOpen (N i) ∧ f1IsConic (N i) ∧ N i ⊆ f1ConicSector)
    (hm : ∀ i j, MapsTo (F i j) (N i) (N j))
    (hc : ∀ i j, ContinuousOn (F i j) (N i))
    (hs : ∀ i j q, q ∈ N i → ∀ t : ℂ, t ≠ 0 →
      F i j (q.1,t • q.2) = ((F i j q).1,t • (F i j q).2))
    (hLoop : ∀ i j l q, q ∈ N i → F l i (F j l (F i j q)) = q)
    (hSL : ∀ i j, i ≠ j → f1IsSheafLocalOpMap (N j) (N i) (H i j) (F i j))
    (hWord : f1IsSheafLocalOpMap (N 0) (N 0)
      (fun X => H 0 1 (H 1 2 (H 2 3 (H 3 0 X)))) id)
    (hBackShort : ∀ i j : Fin 4, i < j → ∀ X, f1ZIsAnalytic 0 (N j) X →
      f1ZEqOn (N j) (H j i (H i j X)) X)
    (hReturn03 : ∀ X, f1ZIsAnalytic 0 (N 0) X →
      f1ZEqOn (N 0) (H 0 3 (H 3 0 X)) X) :
    S3FibreQuadOnLiteralWindows (N 0) (N 1) (N 2) (N 3) H F := by
  have hLocal (i j : Fin 4) (hij : i ≠ j) :
      f1IsLocalOpMap (N j) (N i) (H i j) (fun f q => f (F i j q)) :=
    hSL i j hij (N j) (N i) (hN j).1 (hN j).2.1 Subset.rfl
      (hN i).1 (hN i).2.1 Subset.rfl (hm i j)
  have hTri (i j l : Fin 4) (hij : i < j) (hjl : j < l) :
      S3QuadTripleEulerOnOldEdges (N i) (N j) (N l)
        (H i j) (H j l) (H i l) (H l i) (F i j) (F j l) (F i l) (F l i)
        (s3LiteralQuadEulerAtFibre H i j l) := by
    have hil := lt_trans hij hjl
    obtain ⟨han,hn,hu,had⟩ := s3SameQuadFibreTripleEulerOnActualWindows hCanon hStructured hF8
      (N i) (N l) (N j) (H l i) (H j l) (H i j) (F l i) (F j l) (F i j)
      (hN i).1 (hN i).2.1 (hN i).2.2 (hN l).1 (hN l).2.1 (hN j).1 (hN j).2.1
      (hm l i) (hm j l) (hm i j) (hc l i) (hc j l) (hs l i) (hs j l) (hLoop i j l)
      (hSL l i (ne_of_gt hil)) (hSL j l (ne_of_lt hjl)) (hSL i j (ne_of_lt hij))
    exact ⟨hLocal i j (ne_of_lt hij),hLocal j l (ne_of_lt hjl),hLocal i l (ne_of_lt hil),
      hLocal l i (ne_of_gt hil),hBackShort i l hil,han,hn,hu,had⟩
  exact
    ⟨(hN 0).1,(hN 0).2.1,(hN 0).2.2,hWord,hm 0 1,
      hTri 0 1 2 (by decide) (by decide),hTri 0 2 3 (by decide) (by decide),
      hTri 1 2 3 (by decide) (by decide),hTri 0 1 3 (by decide) (by decide),hReturn03⟩



/-- Both native cancellations of one actual chosen box on the same
simultaneous windows. The lower window is in that box's original ri tube;
there is no replacement inverse radius or operator. -/
private theorem s3SameBoxNativeCancellationsOnSimultaneousWindows
    (hContact : T_h_2_contact_factor_v1)
    {k : ℕ} {Z : Type} {G UR US : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref xr xs : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref UR xr)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref US xs)
    (Ω : Set (H1PassiveParameterV1 k)) (p μ : H1PassiveParameterV1 k)
    (x y : P9Pt) (e : S3R4PickedEdgeWithCenteredCancellationV1 R S Ω p x y)
    (hμ : μ ∈ e.par) (U V : Set F1PhasePt)
    (hUo : IsOpen U) (hUc : f1IsConic U) (hVo : IsOpen V) (hVc : f1IsConic V)
    (hUS : U ⊆ f1ConicSector)
    (hUr : U ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 x) ⁻¹'
      h2ConicTube (0 : H2ContactPt) e.ri)
    (hVs : V ⊆ h2ConicTube (p9ToH2Pt y) e.rs)
    (hVr : V ⊆ h2ConicTube (p9ToH2Pt y) e.rr)
    (hF_M : MapsTo (s3R4PickedForwardPhaseV1 R S x μ) U V)
    (hB_M : MapsTo (s3R4PickedInversePhaseV1 R S x μ) V U) :
    let F := fun X => h2ContactTransOpLift (s3R4PickedCenterInverseV1 x) (e.kF μ X)
    let B := fun X => e.kI μ (h2ContactTransOpLift (p9ToH2Pt x) X)
    (∀ m X, f1ZIsAnalytic m V X → f1ZEqOn V (B (F X)) X) ∧
      (∀ m X, f1ZIsAnalytic m U X → f1ZEqOn U (F (B X)) X) := by
  intro F B
  let a : H2ContactPt := p9ToH2Pt x
  let ai := s3R4PickedCenterInverseV1 x
  let Uc := h2ContactTransPhase a ⁻¹' U
  let f := fun z => S.fromRef μ (R.toRef μ z)
  let g := fun z => R.fromRef μ (S.toRef μ z)
  let c := fun z => R.toFactor μ z / S.toFactor μ (f z)
  let Φ := fun z => p9ToH2Pt (f (h2ToP9Pt (h2ContactTrans a z)))
  let Φi := fun z => h2ContactTrans ai (p9ToH2Pt (g (h2ToP9Pt z)))
  let cH := fun z => c (h2ToP9Pt (h2ContactTrans a z))
  let Fc := f1ContactSymplect (fun z => h2ToP9Pt (Φ (p9ToH2Pt z)))
    (fun z => cH (p9ToH2Pt z))
  let Bc := f1ContactSymplect (fun z => h2ToP9Pt (Φi (p9ToH2Pt z)))
    (fun z => (cH (Φi (p9ToH2Pt z)))⁻¹)
  have hCent := e.centered
  have hiL (q : F1PhasePt) : h2ContactTransPhase ai (h2ContactTransPhase a q) = q :=
    ((hContact.1 a).2.2.2.2.1 q).1
  have hiR (q : F1PhasePt) : h2ContactTransPhase a (h2ContactTransPhase ai q) = q :=
    ((hContact.1 a).2.2.2.2.1 q).2.1
  have hUco : IsOpen Uc := hUo.preimage (s32a1_h2ContactTransPhase_cont a)
  have hUcc : f1IsConic Uc := by
    intro q hq t ht
    change h2ContactTransPhase a (q.1,t • q.2) ∈ U
    rw [s32a1_h2ContactTransPhase_homog]
    exact hUc _ hq t ht
  have hUri : Uc ⊆ h2ConicTube (0 : H2ContactPt) e.ri := by
    intro q hq
    have hu := hUr hq
    change h2ContactTransPhase ai (h2ContactTransPhase a q) ∈ h2ConicTube (0 : H2ContactPt) e.ri at hu
    rwa [hiL q] at hu
  have hUrt : Uc ⊆ h2ConicTube (0 : H2ContactPt) e.rt :=
    fun _ hq => ⟨(hUri hq).1, lt_of_lt_of_le (hUri hq).2 e.ri_le_rt⟩
  have hmF : MapsTo Fc Uc V := by
    intro q hq
    have hm := hF_M hq
    change Fc (h2ContactTransPhase ai (h2ContactTransPhase a q)) ∈ V at hm
    rwa [hiL q] at hm
  have hmB : MapsTo Bc V Uc := by
    intro q hq
    change h2ContactTransPhase a (Bc q) ∈ U
    exact hB_M hq
  have hLocalI : f1IsLocalOpMap Uc V (e.kI μ) (fun f' q => f' (Bc q)) :=
    hCent.2.2.2.2.1 μ hμ Uc V hUco hUcc hUrt hVo hVc hVr hmB
  have hLeft := hCent.2.2.2.2.2.1 μ hμ V Uc V hVo hVc hVs hUco hUcc hUrt
      hVo hVc hVr Subset.rfl hmF hmB
  refine ⟨?_,?_⟩
  · intro m X hX
    have hlift :
        f1ZEqOn Uc (h2ContactTransOpLift a (h2ContactTransOpLift ai (e.kF μ X))) (e.kF μ X) :=
      fun _ q _ => by simp only [h2ContactTransOpLift,Prod.mk.eta,hiL q]
    have he := hLocalI.1 _ _ hlift
    exact fun d q hq => (he d q hq).trans (hLeft m X hX d q hq)
  · intro m X hX
    have hTrans :=
      ((hContact.1 a).2.2.2.2.2 U hUo hUc hUS).2.2.2.1
    have hXa : f1ZIsAnalytic m Uc (h2ContactTransOpLift a X) :=
      (hTrans.2.2.2.2.1 m X hX).1
    have hRight := hCent.2.2.2.2.2.2 μ hμ Uc V Uc hUco hUcc hUrt hVo hVc hVr
      hUco hUcc hUri Subset.rfl hmB hmF m _ hXa
    intro d q hq
    have hqa : h2ContactTransPhase ai q ∈ Uc := by
      change h2ContactTransPhase a (h2ContactTransPhase ai q) ∈ U
      rwa [hiR q]
    simpa only [F,B,h2ContactTransOpLift,Prod.mk.eta,hiR q] using
      hRight d (h2ContactTransPhase ai q) hqa

/-- At unit reference height, membership in a fixed native tube is open
in both variables. Multiplying by the reference height then recovers each
original ray in the same tube and in the chart at the moving parameter. -/
private theorem s3MovingRays
    {k : ℕ} {Z : Type} {G V : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref src : H1PassiveParameterV1 k → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref V src)
    (hG : IsOpen G) (hV : IsOpen V) (T : Set F1PhasePt) (hT : IsOpen T) (hc : f1IsConic T) :
    let M := fun w : H1PassiveParameterV1 k × P9Pt =>
      f1ContactToPhase (S.fromRef w.1 w.2) (S.toFactor w.1 (S.fromRef w.1 w.2))
    IsOpen (G ∩ M ⁻¹' T) ∧
      ∀ μ z, (μ,z) ∈ G ∩ M ⁻¹' T → ∀ t : ℂ, t ≠ 0 →
        let y := S.fromRef μ z
        let v := f1ContactToPhase y (S.toFactor μ y * t)
        s3R4LiteralFromReferencePhase S μ (f1ContactToPhase z t) = v ∧
        v ∈ s3FixedOldNativePhaseGuard V μ ∩ T := by
  intro M
  have hφ := S.from_an.continuousOn
  have hpair : ContinuousOn (fun w : H1PassiveParameterV1 k × P9Pt =>
      (w.1,S.fromRef w.1 w.2)) G := continuous_fst.continuousOn.prodMk hφ
  have hcM : ContinuousOn M G :=
    h4c2_continuous_f1ContactToPhase.continuousOn.comp
      (hφ.prodMk ((mix58_relative_multiplier_analytic S hV).continuousOn.comp hpair S.from_mem))
      (fun _ _ => mem_univ _)
  refine ⟨hcM.isOpen_inter_preimage hG hT,?_⟩
  intro μ z hz t ht y v
  have hmem : (μ,y) ∈ V := S.from_mem (μ,z) hz.1
  have hn := mul_ne_zero (S.to_contact (μ,y) hmem).1 ht
  refine ⟨?_,⟨hn,?_⟩,?_⟩
  · change f1ContactToPhase (S.fromRef μ (f1PhaseToContact (f1ContactToPhase z t)))
      (((S.toFactor μ (S.fromRef μ (f1PhaseToContact (f1ContactToPhase z t))))⁻¹)⁻¹ * t) = v
    rw [s3NativeCenterContact z ht, inv_inv]
  · change (μ,f1PhaseToContact (f1ContactToPhase y (S.toFactor μ y * t))) ∈ V
    rw [s3NativeCenterContact y hn]
    exact hmem
  · have hscale : v = ((M (μ,z)).1,t • (M (μ,z)).2) := by
      refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i <;> simp [v,M,y,f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hscale]
    exact hc _ hz.2 t ht

/-- Intersect the parameter parents and the unit-height inverse images
once. In each fibre the simultaneous reference pullback then supplies
one system of windows for all spatial marks and all nonzero heights. -/
theorem S_h_4c2d_moving_fourfold_same_boxes_v1_v1
    (hContact : T_h_2_contact_factor_v1)
    (hCanon : T_h_4c2d_canonical_h2_formal_lift_v1)
    (hStructured : T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hFixedQuad : T_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1)
    (hBoxes : T_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1) :
    T_h_4c2d_moving_fourfold_same_boxes_v1 := by
  intro k Z G V ref native Q Ω p z₀ hΩ hp hG hGo hV slot x Boxes
  classical
  refine ⟨hBoxes Q Ω p z₀ hΩ hp hG hV slot,?_⟩
  intro box
  let par := ⋂ e : {a : Fin 4 × Fin 4 // a.1 < a.2}, (box e.1.1 e.1.2 e.2).par
  have hpar : IsOpen par := isOpen_iInter_of_finite fun e => (box e.1.1 e.1.2 e.2).par_open
  have hpc : p ∈ par := mem_iInter.mpr fun e => (box e.1.1 e.1.2 e.2).mark
  let T := fun i => ⋂ ij : Fin 4 × Fin 4, s3R4SixBoxVertexTubeV1 Q Ω p z₀ slot box i ij
  let M := fun i (w : H1PassiveParameterV1 k × P9Pt) =>
    let y := (Q (slot i)).fromRef w.1 w.2
    f1ContactToPhase y ((Q (slot i)).toFactor w.1 y)
  have hT := s3R4SixBoxAllIncidentGuardedMarks hContact Q Ω p z₀ slot box
    (fun i => (Q (slot i)).toFactor p (x i))
    (fun i => ((Q (slot i)).to_contact _ ((Q (slot i)).from_mem _ hG)).1)
  have hR (i : Fin 4) := s3MovingRays (Q (slot i)) hGo (hV (slot i)) (T i)
    (hT i).1 (hT i).2.1
  let U := (Prod.fst ⁻¹' par ∩ G) ∩ ⋂ i, G ∩ M i ⁻¹' T i
  have hUo : IsOpen U := ((hpar.preimage continuous_fst).inter hGo).inter
    (isOpen_iInter_of_finite fun i => (hR i).1)
  have hUc : (p,z₀) ∈ U := ⟨⟨hpc,hG⟩,mem_iInter.mpr fun i => ⟨hG,(hT i).2.2.1⟩⟩
  refine ⟨U,hUo,hUc,fun _ hw => hw.1.2,?_⟩
  intro μ hμ
  have hm : μ ∈ par := by
    obtain ⟨w,hw,rfl⟩ := hμ
    exact hw.1.1
  have hparAll (i j : Fin 4) (hij : i < j) : μ ∈ (box i j hij).par :=
    mem_iInter.mp hm ⟨(i,j),hij⟩
  refine ⟨(box 0 1 (by decide)).par_sub (hparAll 0 1 (by decide)),hparAll,?_⟩
  intro H F P
  let A := fun i => s3R4LiteralToReferencePhase (Q (slot i)) μ
  let B := fun i => s3R4LiteralFromReferencePhase (Q (slot i)) μ
  let G₀ := s3FixedOldNativePhaseGuard G μ
  let D := fun i => s3FixedOldNativePhaseGuard (V (slot i)) μ ∩ T i
  have hGbasic := s3FixedOldNativePhaseGuardBasic G μ hGo
  have hD (i : Fin 4) : IsOpen (D i) ∧ f1IsConic (D i) := by
    have hold := s3FixedOldNativePhaseGuardBasic (V (slot i)) μ (hV (slot i))
    exact ⟨hold.1.inter (hT i).1,fun v hv t ht =>
      ⟨hold.2 v hv.1 t ht, (hT i).2.1 v hv.2 t ht⟩⟩
  have hGuardD (i : Fin 4) : ∀ v ∈ D i, (μ,v) ∈ s3OldReadNativeGuard (V (slot i)) :=
    fun _ hv => hv.1
  have hGuardG : ∀ v ∈ G₀, (μ,v) ∈ s3OldReadNativeGuard G := fun _ hv => hv
  have hC (i : Fin 4) := s3R4ExactReferenceLiftsContinuousOnFibre
    (Q (slot i)) (hV (slot i)) μ (D i) G₀ (hGuardD i) hGuardG
  have hAS (i : Fin 4) (v : F1PhasePt) (_ : v ∈ D i) (s : ℂ) (hs : s ≠ 0) :
      A i (v.1,s • v.2) = ((A i v).1,s • (A i v).2) :=
    mix58_f1ContactSymplect_homog _ _ _ hs
  have hBS (i : Fin 4) (v : F1PhasePt) (_ : v ∈ G₀) (s : ℂ) (hs : s ≠ 0) :
      B i (v.1,s • v.2) = ((B i v).1,s • (B i v).2) :=
    mix58_f1ContactSymplect_homog _ _ _ hs
  have hInv (i : Fin 4) := s3R4ExactReferenceLiftsReciprocal (Q (slot i)) μ
  have hLR (i : Fin 4) (v : F1PhasePt) (hv : v ∈ D i) : B i (A i v) = v :=
    (hInv i).1 v (hGuardD i v hv)
  have hRL (i : Fin 4) (v : F1PhasePt) (hv : v ∈ G₀) : A i (B i v) = v :=
    (hInv i).2 v (hGuardG v hv)
  have hEq (i j : Fin 4) : EqOn (F i j) (fun v => B j (A i v)) (D i) := by
    intro v hv
    by_cases hij : i < j
    · simp only [F,ite_eq_left hij]
      exact (s3R4LiteralBoxSharedReferencePhase hContact (Q (slot i)) (Q (slot j)) (x i) μ (D i) (D j)
        (hGuardD i) (hGuardD j)).1 hv
    · by_cases hji : j < i
      · simp only [F,ite_eq_right hij,ite_eq_left hji]
        exact (s3R4LiteralBoxSharedReferencePhase hContact (Q (slot j)) (Q (slot i)) (x j) μ (D j) (D i)
          (hGuardD j) (hGuardD i)).2 hv
      · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst j
        simpa only [F,lt_irrefl,ite_false] using (hLR i v hv).symm
  have hAM (i : Fin 4) : MapsTo (A i) (D i) G₀ := by
    intro v hv
    let R := Q (slot i)
    let xv := f1PhaseToContact v
    have hDom : (μ,xv) ∈ V (slot i) := (hGuardD i v hv).2
    have hs := mul_ne_zero (inv_ne_zero (R.to_contact _ hDom).1) (hGuardD i v hv).1
    refine ⟨hs,?_⟩
    change (μ,f1PhaseToContact (f1ContactToPhase (R.toRef μ xv)
      ((R.toFactor μ xv)⁻¹ * v.2 0))) ∈ G
    rw [s3NativeCenterContact _ hs]
    exact R.to_mem _ hDom
  let W := G₀ ∩ ⋂ j : Fin 4, G₀ ∩ (B j) ⁻¹' D j
  let N := fun i => D i ∩ (A i) ⁻¹' W
  obtain ⟨hN,hKeep,hM,hTri,hRev⟩ := s3R4SimultaneousFibrePreimagesOnSameReference
    G₀ D A B F hGbasic.1 hGbasic.2 hD
    (fun i => (hC i).1) (fun i => (hC i).2) hAS hBS hLR hRL hEq
  have hMove (z : P9Pt) (hz : (μ,z) ∈ U) (t : ℂ) (ht : t ≠ 0) (i : Fin 4) :
      let y := (Q (slot i)).fromRef μ z
      f1ContactToPhase y ((Q (slot i)).toFactor μ y * t) ∈ N i := by
    have hq : f1ContactToPhase z t ∈ G₀ := by
      refine ⟨ht,?_⟩
      change (μ,f1PhaseToContact (f1ContactToPhase z t)) ∈ G
      rw [s3NativeCenterContact z ht]
      exact hz.1.2
    have hv (j : Fin 4) := (hR j).2 μ z (mem_iInter.mp hz.2 j) t ht
    have hB (j : Fin 4) : B j (f1ContactToPhase z t) ∈ D j := by
      rw [show B j (f1ContactToPhase z t) = _ from (hv j).1]
      exact (hv j).2
    have hmark := hKeep _ hq hB i
    change s3R4LiteralFromReferencePhase (Q (slot i)) μ (f1ContactToPhase z t) ∈ N i at hmark
    rw [(hv i).1] at hmark
    exact hmark
  have hNsub (i : Fin 4) : N i ⊆ D i := (hN i).2.2
  have hNC (i : Fin 4) : N i ⊆ f1ConicSector := fun v hv => (hGuardD i v (hNsub i hv)).1
  have hFC (i j : Fin 4) : ContinuousOn (F i j) (N i) :=
    (((hC j).2.comp (hC i).1 (hAM i)).congr (hEq i j)).mono (hNsub i)
  have hFS (i j : Fin 4) (v : F1PhasePt) (hv : v ∈ N i) (s : ℂ) (hs : s ≠ 0) :
      F i j (v.1,s • v.2) = ((F i j v).1,s • (F i j v).2) := by
    have hd := hNsub i hv
    change F i j (v.1,s • v.2) = _
    rw [hEq i j ((hD i).2 v hd s hs),hEq i j hd]
    change B j (A i (v.1,s • v.2)) = ((B j (A i v)).1,s • (B j (A i v)).2)
    rw [hAS i v hd s hs,hBS j _ (hAM i hd) s hs]
  have hBoxes (i j : Fin 4) (hij : i < j) :
      N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).rt ∧
      N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).ri ∧
      N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rs ∧
      N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rr := by
    have hi := (hNsub i).trans (inter_subset_right.trans ((hT i).2.2.2 (i,j)))
    have hj := (hNsub j).trans (inter_subset_right.trans ((hT j).2.2.2 (i,j)))
    simp only [s3R4SixBoxVertexTubeV1,dite_eq_left hij] at hi
    simp only [s3R4SixBoxVertexTubeV1,dite_eq_left hij,ite_eq_right (ne_of_gt hij)] at hj
    exact ⟨fun _ hv => (hi hv).1,fun _ hv => (hi hv).2,fun _ hv => (hj hv).1,fun _ hv => (hj hv).2⟩
  have hCancel (i j : Fin 4) (hij : i < j) :
      (∀ m X, f1ZIsAnalytic m (N j) X → f1ZEqOn (N j) (H j i (H i j X)) X) ∧
      (∀ m X, f1ZIsAnalytic m (N i) X → f1ZEqOn (N i) (H i j (H j i X)) X) := by
    let e := box i j hij
    have hb := hBoxes i j hij
    have he := s3SameBoxNativeCancellationsOnSimultaneousWindows hContact (Q (slot i)) (Q (slot j))
      Ω p μ (x i) (x j) e (hparAll i j hij) (N i) (N j)
      (hN i).1 (hN i).2.1 (hN j).1 (hN j).2.1 (hNC i)
      hb.2.1 hb.2.2.1 hb.2.2.2
      (by simpa only [F,ite_eq_left hij] using hM i j)
      (by simpa only [F,ite_eq_right (not_lt_of_gt hij),ite_eq_left hij] using hM j i)
    simpa only [H,dite_eq_left hij,dite_eq_right (not_lt_of_gt hij),e] using
      he
  have hSL (i j : Fin 4) (hn : i ≠ j) :
      f1IsSheafLocalOpMap (N j) (N i) (H i j) (F i j) := by
    rcases lt_or_gt_of_ne hn with hij | hji
    · simp only [H,F,dite_eq_left hij,ite_eq_left hij]
      exact s34u_sheafLocal_mono ((box i j hij).forward.sheaf μ (hparAll i j hij))
        (hBoxes i j hij).2.2.1 (hBoxes i j hij).1
    · simp only [H,F,dite_eq_right (not_lt_of_gt hji),ite_eq_right (not_lt_of_gt hji),dite_eq_left hji,ite_eq_left hji]
      exact s34u_sheafLocal_mono ((box j i hji).inverse.sheaf μ (hparAll j i hji))
        (hBoxes j i hji).1 (hBoxes j i hji).2.2.2
  have hWord : f1IsSheafLocalOpMap (N 0) (N 0)
      (fun X => H 0 1 (H 1 2 (H 2 3 (H 3 0 X)))) id := by
    have h012 : f1IsSheafLocalOpMap (N 2) (N 0)
        (fun X => H 0 1 (H 1 2 X)) (F 0 2) :=
      h4s_sheaf_comp (hN 1).1 (hN 1).2.1 (hM 0 1) (hFC 1 2) (hFS 1 2)
        (fun _ hv => hTri 0 1 2 hv) (hSL 1 2 (by decide)) (hSL 0 1 (by decide))
    have h0123 : f1IsSheafLocalOpMap (N 3) (N 0)
        (fun X => H 0 1 (H 1 2 (H 2 3 X))) (F 0 3) :=
      h4s_sheaf_comp (g1 := H 2 3) (g2 := fun X => H 0 1 (H 1 2 X))
        (hN 2).1 (hN 2).2.1 (hM 0 2) (hFC 2 3) (hFS 2 3)
        (fun _ hv => hTri 0 2 3 hv) (hSL 2 3 (by decide)) h012
    exact h4s_sheaf_comp (g1 := H 3 0) (g2 := fun X => H 0 1 (H 1 2 (H 2 3 X)))
      (hN 3).1 (hN 3).2.1 (hM 0 3) (hFC 3 0) (hFS 3 0)
      (fun _ hv => hRev 0 3 hv) (hSL 3 0 (by decide)) h0123
  have hQuad := s3SamePointQuadFromExactNativeWindows hCanon hStructured hF8 N H F
    (fun i => ⟨(hN i).1,(hN i).2.1,hNC i⟩) hM hFC hFS
    (fun i j l v hv => by
      have htri : F j l (F i j v) = F i l v := hTri i j l hv
      rw [htri]
      exact hRev i l hv) hSL hWord
    (fun i j hij => (hCancel i j hij).1 0) ((hCancel 0 3 (by decide)).2 0)
  exact ⟨N,fun i => ⟨(hN i).1,(hN i).2.1,hNC i,
    fun v hv => (hGuardD i v (hNsub i hv)).2⟩,
    hMove,hBoxes,hM,hSL,hCancel,hQuad,hFixedQuad hQuad⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
