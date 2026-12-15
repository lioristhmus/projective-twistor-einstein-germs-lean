module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_affine_roundtrip_in_chosen_charts_v1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ar_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hs := ar_atlasSame_symm hAt hpq
  have hcoc := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hs.1 (by rw [hs.2]; exact hi)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hs.2]⟩

private lemma ar_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := ar_atlasCoord_overlap hAt hk.1.self_of_nhds hi
  have hevO : ∀ᶠ x in 𝓝 x₀, atlasCoord φ (g x) k ∈ O k i :=
    hk.2.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hk.1, hevO] with x h1 h2
    exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).1
  · have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) := by
      filter_upwards [hk.1, hevO] with x h1 h2
      exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).2.symm
    have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
    exact hComp.congr_of_eventuallyEq hEq

private theorem h4c2_f1PhaseToContact_contactToPhase_roundtrip (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_roundtrip {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul_roundtrip (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_roundtrip (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_continuousOn_f1PhaseToContact_roundtrip :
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

private lemma h4c2_continuous_f1ContactToPhase_roundtrip :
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

private theorem open_atlas_inside {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    (W : ι → Set P9Pt) (hW : ∀ i, IsOpen (W i)) (i : ι) :
    IsOpen {x : P9Pt | AtlasIn O φ W (i,x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨⟨j,y⟩,hS,hy⟩ := hx
  have hD := (hAt.2.2.2.1 i j).differentiableAt ((hAt.2.1 i j).1.mem_nhds hS.1)
  have hEq : φ i j x = y := hS.2
  have hY : φ i j x ∈ W j := hEq.symm ▸ hy
  filter_upwards [(hAt.2.1 i j).1.mem_nhds hS.1,
    hD.continuousAt.tendsto.eventually ((hW j).mem_nhds hY)] with v hv hV
  exact ⟨(j,φ i j v),⟨hv,rfl⟩,hV⟩

private theorem forward_chart_open {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt : IsHoloAtlas 5 D.U D.O D.phi)
    (hV : ∀ i, IsOpen (h.Vsrc i))
    (hF : IsAtlasMapOn C.O C.phi D.O D.phi h.Vsrc h.f) (i : ι) (j : κ) :
    let V := {x ∈ h.Vsrc i | AtlasInChart D.O (h.f (i,x)) j}
    IsOpen V ∧ ContinuousOn (fun x => atlasCoord D.phi (h.f (i,x)) j) V := by
  intro V
  have hLoc : ∀ x ∈ V, IsAtlasHolAt D.O D.phi (fun w => h.f (i,w)) x j := by
    intro x hx
    obtain ⟨k,hk⟩ := hF.2 (i,x) hx.1
    exact ar_atlasHolAt_inChart hAt hk hx.2
  refine ⟨isOpen_iff_mem_nhds.mpr fun x hx => ?_,fun x hx => (hLoc x hx).2.continuousAt.continuousWithinAt⟩
  filter_upwards [(hV i).mem_nhds hx.1,(hLoc x hx).1] with w hW hWin
  exact ⟨hW,hWin⟩

private theorem inverse_chart_from_forward {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hAtC : IsHoloAtlas 5 C.U C.O C.phi)
    (hh : IsCalibratedAffineComparison C D h)
    {i : ι} {j : κ} {x y : P9Pt}
    (hx : x ∈ h.Vsrc i) (hy : y ∈ h.Vtgt j)
    (hF : AtlasSame D.O D.phi (h.f (i,x)) (j,y)) :
    AtlasSame C.O C.phi (h.fInv (j,y)) (i,x) := by
  obtain ⟨_,_,_,hV,hW,_,hBack,hFwd,_⟩ := hh
  have hX : AtlasSame C.O C.phi (i,x) (i,x) := ar_atlasSame_refl hAtC ((hV.1 i).2 hx)
  obtain ⟨p,hp,hpV,hpF⟩ := hFwd (i,x) (j,y) ⟨(i,x),hX,hx,hF⟩
  exact ar_atlasSame_trans hAtC (hBack.1 (j,y) p hy hpV hp) hpF

private theorem f1Phase_zero_coordinate (y : P9Pt) (c : ℂ) : (f1ContactToPhase y c).2 0 = c := rfl

private theorem phase_contact_map_smul {ι κ : Type} {O : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O h i j (q.1,c • q.2) =
      ((opCompPhaseMap O h i j q).1,c • (opCompPhaseMap O h i j q).2) := by
  simp only [opCompPhaseMap,h4c2_f1PhaseToContact_smul_roundtrip _ hc,
    h4c2_f1ContactToPhase_smul_roundtrip,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

private theorem one_roundtrip_phase_side {ι κ : Type} {Lam : ℂ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) g)
    {W : ι → Set P9Pt} (hW : ∀ i, IsOpen (W i))
    (hCancel : ∀ i j x, AtlasIn O1.OY O1.phiY W (i,x) →
      x ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i,x)) j →
      let y := atlasCoord O2.phiY (h.f (i,x)) j
      y ∈ g.Vsrc j →
      AtlasSame O1.OY O1.phiY (g.f (j,y)) (i,x) ∧
        g.unit j i y * h.unit i j x = 1 ∧
        (g.unit j i y)⁻¹ * h.shift i j x + g.shift j i y = 0)
    (i : ι) (j : κ) :
    let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
    let Φ := opCompPhaseMap O1 h i j
    let Ψ := opCompPhaseMap O2 g j i
    IsOpen A ∧ f1IsConic A ∧ A ⊆ opCompDtgt O2 O1 g j i ∧ ContinuousOn Ψ A ∧
      (∀ q ∈ A, Φ (Ψ q) = q) := by
  intro A Φ Ψ
  have hOp1 := hO1.1.1 i
  have hOp2 := hO2.1.1 j
  have hSect := (hO1.2.2.2.2.1 i).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal1,_,_⟩ := hO1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCal2,_,_⟩ := hO2
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  have ⟨_,_,_,hVh,hTh,hF,_,_,_,hDiff,hUnit,_⟩ := hh
  have ⟨_,_,_,_,hTg,_⟩ := hg
  let H := fun x => atlasCoord O2.phiY (h.f (i,x)) j
  let D := {x ∈ h.Vsrc i | AtlasInChart O2.OY (h.f (i,x)) j}
  let B := {x : P9Pt | AtlasIn O1.OY O1.phiY W (i,x)}
  let G := (D ∩ B ∩ g.Vtgt i) ∩ H ⁻¹' (h.Vtgt j ∩ g.Vsrc j)
  have hD : IsOpen D ∧ ContinuousOn H D := forward_chart_open hAt2 (fun k => (hVh.1 k).1) hF i j
  have hB : IsOpen B := open_atlas_inside hAt1 W hW i
  have hG : IsOpen G := (hD.2.mono fun _ hx => hx.1.1).isOpen_inter_preimage
    ((hD.1.inter hB).inter (hTg.1 i).1) ((hTh.1 j).1.inter (hg.2.2.2.1.1 j).1)
  let P := O1.UOp i ∩ f1PhaseToContact ⁻¹' G
  let L := fun q : F1PhasePt => f1ContactToPhase (H (f1PhaseToContact q))
    ((h.unit i j (f1PhaseToContact q))⁻¹ * q.2 0)
  have hCont := h4c2_continuousOn_f1PhaseToContact_roundtrip.mono hSect
  have hP : IsOpen P := hCont.isOpen_inter_preimage hOp1.1 hG
  have hPD (q : F1PhasePt) (hq : q ∈ P) : f1PhaseToContact q ∈ D := hq.2.1.1.1
  have hUnitNe (x : P9Pt) (hx : x ∈ D) : h.unit i j x ≠ 0 := (hUnit i x j hx.1 hx.2).1
  have hL : ContinuousOn L P := by
    have hp := hCont.mono (show P ⊆ O1.UOp i from Set.inter_subset_left)
    have hh1 := hD.2.comp hp hPD
    have hv := ((hDiff i j).1.continuousOn.inv₀ hUnitNe).comp hp hPD
    have ht : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
    exact h4c2_continuous_f1ContactToPhase_roundtrip.continuousOn.comp
      (hh1.prodMk (hv.mul ht.continuousOn)) (fun _ _ => Set.mem_univ _)
  have hAeq : A = P ∩ L ⁻¹' (O2.UOp j) := by
    ext q
    simp only [A,h4RoundtripPhaseSideV1,P,G,B,D,L,H,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage]
    tauto
  have hAo : IsOpen A := by
    rw [hAeq]
    exact hL.isOpen_inter_preimage hP hOp2.1
  have hAc : f1IsConic A := by
    intro q hq c hc
    have hc' := h4c2_f1PhaseToContact_smul_roundtrip q hc
    have hL' : L (q.1,c • q.2) = ((L q).1,c • (L q).2) := by
      simp only [L,hc',Pi.smul_apply,smul_eq_mul,h4c2_f1ContactToPhase_smul_roundtrip]
      congr 1
      ring
    rw [hAeq] at hq ⊢
    refine ⟨⟨hOp1.2 q hq.1.1 c hc,?_⟩,?_⟩
    · change f1PhaseToContact (q.1,c • q.2) ∈ G
      rw [hc']
      exact hq.1.2
    · change L (q.1,c • q.2) ∈ O2.UOp j
      rw [hL']
      exact hOp2.2 _ hq.2 c hc
  have hEval (q : F1PhasePt) (hq : q ∈ A) :
      q ∈ opCompDtgt O2 O1 g j i ∧ Ψ q = L q ∧ Φ (Ψ q) = q := by
    obtain ⟨hQ,hqW,hx,hs,hChart,hy,ht,hLq⟩ := hq
    let x := f1PhaseToContact q
    let y := H x
    have hu : h.unit i j x ≠ 0 := hUnitNe x ⟨hx,hChart⟩
    have ⟨hGph,hProd,_⟩ := hCancel i j x hqW hx hChart ht
    have hi : g.unit j i y = (h.unit i j x)⁻¹ := by
      calc
        _ = (g.unit j i y * h.unit i j x) * (h.unit i j x)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hu,mul_one]
        _ = _ := by rw [hProd,one_mul]
    have hgBack := inverse_chart_from_forward hAt2 hg ht hs hGph
    have hhBack := inverse_chart_from_forward hAt1 hh hx hy
      (show AtlasSame O2.OY O2.phiY (h.f (i,x)) (j,y) from ⟨hChart,rfl⟩)
    have hGcoord : atlasCoord O2.phiY (g.fInv (i,x)) j = y := hgBack.2
    have hHcoord : atlasCoord O1.phiY (h.fInv (j,y)) i = x := hhBack.2
    have hEq : Ψ q = L q := by
      change f1ContactToPhase (atlasCoord O2.phiY (g.fInv (i,x)) j)
        (g.unit j i (atlasCoord O2.phiY (g.fInv (i,x)) j) * q.2 0) =
        f1ContactToPhase y ((h.unit i j x)⁻¹ * q.2 0)
      rw [hGcoord,hi]
    have hPsi : Ψ q ∈ O2.UOp j := by rw [hEq]; exact hLq
    refine ⟨⟨hQ,hs,hgBack.1,hPsi⟩,hEq,?_⟩
    rw [hEq]
    have htne : (h.unit i j x)⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hu) (hSect hQ)
    change f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j,f1PhaseToContact (f1ContactToPhase y ((h.unit i j x)⁻¹ * q.2 0)))) i)
      (h.unit i j (atlasCoord O1.phiY (h.fInv (j,f1PhaseToContact (f1ContactToPhase y ((h.unit i j x)⁻¹ * q.2 0)))) i) *
        (f1ContactToPhase y ((h.unit i j x)⁻¹ * q.2 0)).2 0) = q
    rw [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ htne,hHcoord,f1Phase_zero_coordinate,
      ← mul_assoc,mul_inv_cancel₀ hu,one_mul]
    exact h4c2_f1ContactToPhase_phaseToContact_roundtrip (hSect hQ)
  have hAP : A ⊆ P := by rw [hAeq]; exact Set.inter_subset_left
  exact ⟨hAo,hAc,fun q hq => (hEval q hq).1,
    (hL.mono hAP).congr (fun q hq => (hEval q hq).2.1),
    fun q hq => (hEval q hq).2.2⟩

theorem S_h_4c2c_actual_roundtrip_phase_parents_v1_v1
    (hChart : T_h_4c2c_affine_roundtrip_in_chosen_charts_v1) :
    T_h_4c2c_actual_roundtrip_phase_parents_v1 := by
  intro ι κ Lam O1 O2 h g C D hO1 hO2 hh hg hCompS hCompT
  have hCal1 : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCal2 : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W,hW,hCS⟩ := hChart C D h g hCal1 hCal2 hh hg hCompS
  obtain ⟨Z,hZ,hCT⟩ := hChart D C g h hCal2 hCal1 hg hh hCompT
  refine ⟨W,Z,hW,hZ,?_⟩
  intro i j
  let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
  let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
  let Φ := opCompPhaseMap O1 h i j
  let Ψ := opCompPhaseMap O2 g j i
  obtain ⟨hAo,hAc,hAs,hACont,hASq⟩ := one_roundtrip_phase_side hO1 hO2 hh hg
    (fun i => (hW.1 i).1) hCS i j
  obtain ⟨hBo,hBc,hBs,hBCont,hBSq⟩ := one_roundtrip_phase_side hO2 hO1 hg hh
    (fun j => (hZ.1 j).1) hCT j i
  let U := A ∩ Ψ ⁻¹' B
  let V := B ∩ Φ ⁻¹' A
  have hU : U ⊆ A := Set.inter_subset_left
  have hV : V ⊆ B := Set.inter_subset_left
  have hUo : IsOpen U := hACont.isOpen_inter_preimage hAo hBo
  have hVo : IsOpen V := hBCont.isOpen_inter_preimage hBo hAo
  have hUh : ∀ p ∈ U, ∀ c : ℂ, c ≠ 0 → Ψ (p.1,c • p.2) = ((Ψ p).1,c • (Ψ p).2) :=
    fun p _ c hc => phase_contact_map_smul p hc
  have hVh : ∀ p ∈ V, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2) :=
    fun p _ c hc => phase_contact_map_smul p hc
  have hUc : f1IsConic U := by
    intro q hq c hc
    refine ⟨hAc q hq.1 c hc,?_⟩
    change Ψ (q.1,c • q.2) ∈ B
    rw [hUh q hq c hc]
    exact hBc _ hq.2 c hc
  have hVc : f1IsConic V := by
    intro q hq c hc
    refine ⟨hBc q hq.1 c hc,?_⟩
    change Φ (q.1,c • q.2) ∈ A
    rw [hVh q hq c hc]
    exact hAc _ hq.2 c hc
  have hF : Set.MapsTo Ψ U V := by
    intro q hq
    refine ⟨hq.2,?_⟩
    change Φ (Ψ q) ∈ A
    have he : Φ (Ψ q) = q := hASq q hq.1
    rw [he]
    exact hq.1
  have hG : Set.MapsTo Φ V U := by
    intro q hq
    refine ⟨hq.2,?_⟩
    change Ψ (Φ q) ∈ B
    have he : Ψ (Φ q) = q := hBSq q hq.1
    rw [he]
    exact hq.1
  exact ⟨U,V,rfl,rfl,hUo,hUc,hU.trans hAs,hVo,hVc,hV.trans hBs,hACont.mono hU,hBCont.mono hV,
    hUh,hVh,hF,hG,fun q hq => hASq q hq.1,fun q hq => hBSq q hq.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
