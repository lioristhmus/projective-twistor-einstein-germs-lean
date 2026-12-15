module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_root_framed_germ_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_straightened_moving_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_algebra_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_supported_module_gluing_on_refined_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_root_germ_coordinate_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]


private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h4c1_contactToPhase_in_sector (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y t ∈ f1ConicSector := by
  simpa [f1ConicSector, f1ContactToPhase] using ht


private lemma h4c1_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c1_phaseToContact_contactToPhase _ ht


private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring


private lemma h4c1_phaseToContact_continuousOn :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn


private lemma h4c1_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c1_phaseToContact_continuousOn.mono hU
  have hPhiU : ContinuousOn (fun q => phi (f1PhaseToContact q)) U := hphi.comp hP hMap
  have hcU : ContinuousOn (fun q => (c (f1PhaseToContact q))⁻¹ * q.2 0) U :=
    ((hc.comp hP hMap).inv₀ fun q hq => hcnz _ (hMap hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact ((continuous_apply (0 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (1 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (4 : Fin 5)).comp_continuousOn hPhiU)
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact hcU
    · exact hcU.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiU)
    · exact hcU.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiU)


private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

theorem S_9_7_stored_root_framed_germ_coordinates_v1_v1
    (hMoving : T_9_7_straightened_moving_cover_v1)
    (hRefine : T_9_7_stored_algebra_refinement_v1)
    (hGlue : T_9_7_supported_module_gluing_on_refined_atlas_v1)
    (hGerm : T_h_1_generated_root_germ_coordinate_v1) :
    T_9_7_stored_root_framed_germ_coordinates_v1 := by
  intro Lam n C₀ patch₀ W frame₀ op C hC₀ hDarb₀ hWN hWO hCover hFrame hFrameTr
    U O O3 A O4 hQuant hLocal hDiag hTriple hInv
  obtain ⟨n', C', ref, W', V, rZ, rTh, φ_st, φInv_st, straight, straightInv,
    h_to, h_from, hC', hDarb', hFin, hToId, hFromId, hTo, hFrom, hRound, hRound',
    hW'N, hW'O, hSmaller, hCover', hSame, hAngles, hMargins, hSt⟩ :=
    hMoving Lam n C₀ patch₀ W hC₀ hDarb₀ hWN hWO hCover
  let patch' := fun a => patch₀ (ref a)
  let frame' := fun x a => frame₀ x (ref a)
  let U' := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.U a}
  let O' := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b}
  let A' := fun a b => f1ContactSymplect (C'.phi a b) (C'.c a b)
  let O3' := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b ∧
    C'.phi a b (f1PhaseToContact q) ∈ C'.O b c ∧ f1PhaseToContact q ∈ C'.O a c}
  let O4' := fun a b c d => {q ∈ O3' a b c | q ∈ O3' a c d ∧ q ∈ O3' a b d ∧ A' a b q ∈ O3' b c d}
  have hAt := hC'.1.1
  have hCon := hC'.1.2.1
  have hBelow2 (a b : Fin n') : O' a b ⊆ O (ref a) (ref b) := by
    intro q hq
    exact ⟨hq.1, hFin.2.1 a b hq.2⟩
  have hBelow3 (a b c : Fin n') : O3' a b c ⊆ O3 (ref a) (ref b) (ref c) := by
    intro q hq
    have hPhi := (hFin.2.2.1 a b _ hq.2.1).1
    exact ⟨hq.1, hFin.2.1 a b hq.2.1, by rw [← hPhi]; exact hFin.2.1 b c hq.2.2.1,
      hFin.2.1 a c hq.2.2.2⟩
  have hSector : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hTube (V0 : Set P9Pt) (ho : IsOpen V0) :
      IsOpen {q ∈ f1ConicSector | f1PhaseToContact q ∈ V0} ∧
      f1IsConic {q ∈ f1ConicSector | f1PhaseToContact q ∈ V0} :=
    ⟨h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSector ho,
      fun q hq t ht => ⟨mul_ne_zero ht hq.1, by rw [h4c1_phaseToContact_conic ht]; exact hq.2⟩⟩
  have hUData (a : Fin n') : IsOpen (U' a) ∧ f1IsConic (U' a) ∧ U' a ⊆ U (ref a) := by
    obtain ⟨ho, hc⟩ := hTube (C'.U a) (hAt.1 a)
    exact ⟨ho, hc, fun q hq => ⟨hq.1, hFin.1 a hq.2⟩⟩
  have hNe (a b : Fin n') (z : P9Pt) (hz : z ∈ C'.O a b) : C'.c a b z ≠ 0 := by
    have he := hCon.1.2.2 a b a z hz (hAt.2.2.2.2.1 a b hz)
    rw [hCon.1.2.1 a z ((hAt.2.1 a b).2 hz)] at he
    intro hz0
    rw [hz0, mul_zero] at he
    exact one_ne_zero he.symm
  have hProj (a b : Fin n') (q : F1PhasePt) (hq : q ∈ O' a b) :
      f1PhaseToContact (A' a b q) = C'.phi a b (f1PhaseToContact q) :=
    h4c1_phaseToContact_symplect _ _ hq.1 (hNe a b _ hq.2)
  have hImage (a b : Fin n') (q : F1PhasePt) (hq : q ∈ O' a b) :
      A' a b q ∈ f1ConicSector := mul_ne_zero (inv_ne_zero (hNe a b _ hq.2)) hq.1
  have hOData (a b : Fin n') : IsOpen (O' a b) ∧ f1IsConic (O' a b) ∧
      O' a b ⊆ U' a ∧ O' a b ⊆ O (ref a) (ref b) ∧
      EqOn (A' a b) (A (ref a) (ref b)) (O' a b) ∧ MapsTo (A' a b) (O' a b) (O' b a) := by
    obtain ⟨ho, hc⟩ := hTube (C'.O a b) (hAt.2.1 a b).1
    refine ⟨ho, hc, fun q hq => ⟨hq.1, (hAt.2.1 a b).2 hq.2⟩, hBelow2 a b, ?_, ?_⟩
    · intro q hq
      obtain ⟨hphi, hmul, _⟩ := hFin.2.2.1 a b _ hq.2
      dsimp only [A', A, f1ContactSymplect]
      rw [hphi, hmul]
    · intro q hq
      exact ⟨hImage a b q hq, by rw [hProj a b q hq]; exact hAt.2.2.2.2.1 a b hq.2⟩
  have hCont (a b : Fin n') : ContinuousOn (A' a b) (O' a b) :=
    h4c1_symplect_continuousOn (fun _ h => h.1) (fun _ h => h.2)
      (hAt.2.2.2.1 a b).continuousOn (hCon.1.1 a b).continuousOn (hNe a b)
  have hO3Data (a b c : Fin n') : IsOpen (O3' a b c) ∧ f1IsConic (O3' a b c) ∧
      O3' a b c ⊆ O' a b ∧ O3' a b c ⊆ O' a c ∧ O3' a b c ⊆ O3 (ref a) (ref b) (ref c) ∧
      MapsTo (A' a b) (O3' a b c) (O' b c) := by
    have h1 := (hOData a b).1.inter (hOData a c).1
    have hEq : O3' a b c = (O' a b ∩ O' a c) ∩ (A' a b) ⁻¹' O' b c := by
      ext q
      constructor
      · intro h
        have hq : q ∈ O' a b := ⟨h.1, h.2.1⟩
        exact ⟨⟨hq, h.1, h.2.2.2⟩, hImage a b q hq, by rw [hProj a b q hq]; exact h.2.2.1⟩
      · intro h
        have hq : q ∈ O' a b := h.1.1
        have hv : f1PhaseToContact (A' a b q) ∈ C'.O b c := h.2.2
        rw [hProj a b q hq] at hv
        exact ⟨hq.1, hq.2, hv, h.1.2.2⟩
    refine ⟨by rw [hEq]; exact ((hCont a b).mono inter_subset_left).isOpen_inter_preimage h1 (hOData b c).1,
      fun q hq t ht => ⟨mul_ne_zero ht hq.1, by simpa only [h4c1_phaseToContact_conic ht] using hq.2⟩,
      fun _ h => ⟨h.1, h.2.1⟩, fun _ h => ⟨h.1, h.2.2.2⟩, hBelow3 a b c, ?_⟩
    intro q hq
    rw [hEq] at hq
    exact hq.2
  have hBelow4 (a b c d : Fin n') : O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d) := by
    intro q hq
    have hAB : q ∈ O' a b := ⟨hq.1.1, hq.1.2.1⟩
    refine ⟨hBelow3 a b c hq.1, hBelow3 a c d hq.2.1, hBelow3 a b d hq.2.2.1, ?_⟩
    rw [← (hOData a b).2.2.2.2.1 hAB]
    exact hBelow3 b c d hq.2.2.2
  have hO4Data (a b c d : Fin n') : IsOpen (O4' a b c d) ∧ f1IsConic (O4' a b c d) ∧
      O4' a b c d ⊆ O3' a b c ∧ O4' a b c d ⊆ O3' a c d ∧ O4' a b c d ⊆ O3' a b d ∧
      O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d) ∧ MapsTo (A' a b) (O4' a b c d) (O3' b c d) := by
    have h1 := ((hO3Data a b c).1.inter (hO3Data a c d).1).inter (hO3Data a b d).1
    have hEq : O4' a b c d =
        (O3' a b c ∩ O3' a c d ∩ O3' a b d) ∩ (A' a b) ⁻¹' O3' b c d := by
      ext q
      exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
        fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    refine ⟨?_, ?_, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2.1, hBelow4 a b c d,
      fun _ h => h.2.2.2⟩
    · rw [hEq]
      exact ((hCont a b).mono (fun _ h => (hO3Data a b c).2.2.1 h.1.1)).isOpen_inter_preimage h1 (hO3Data b c d).1
    · intro q hq t ht
      refine ⟨(hO3Data a b c).2.1 q hq.1 t ht, (hO3Data a c d).2.1 q hq.2.1 t ht,
        (hO3Data a b d).2.1 q hq.2.2.1 t ht, ?_⟩
      rw [show A' a b (q.1, t • q.2) = ((A' a b q).1, t • (A' a b q).2) from h4c1_symplect_conic _ _ ht]
      exact (hO3Data b c d).2.1 _ hq.2.2.2 t ht
  let op' := fun a b => op (ref a) (ref b)
  let C'Op := fun a b c => C (ref a) (ref b) (ref c)
  obtain ⟨hQuant', hLocal', hTriple', hInv'⟩ :=
    hRefine (Fin n) (Fin n') ref U O O O3 O4 op C A U' O' O3' O4' A' hQuant
      (fun _ _ => Subset.rfl) hLocal hTriple (fun i j => hInv j i) hUData hOData hO3Data hO4Data
  have hFrame' (a : Fin n') (x : MPt) (q : ℂ × ℂ) (hx : x ∈ W')
      (hq : AtlasInChart C'.O (C'.Q x (patch' a).1 (patch' a).2 q) a) :
      AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => frame' p.1 a p.2) (x, q) ∧ frame' x a q ≠ 0 :=
    hFrame (ref a) x q (hSmaller hx) (hSame x hx _ _ q a hq).1
  have hFrameTr' (x : MPt) (a b : Fin n') (q : ℂ × ℂ) (hx : x ∈ W')
      (h1 : (patch' a).1 ≠ (patch' b).1 → q.1 ≠ 0)
      (h2 : (patch' a).2 ≠ (patch' b).2 → q.2 ≠ 0)
      (ha : AtlasInChart C'.O (C'.Q x (patch' a).1 (patch' a).2 q) a)
      (hb : AtlasInChart C'.O (C'.Q x (patch' a).1 (patch' a).2 q) b) :
      C'.c a b (atlasCoord C'.phi (C'.Q x (patch' a).1 (patch' a).2 q) a) * frame' x a q =
        h4P1RootTrans (patch' a) (patch' b) q * frame' x b (p1p1Coord (patch' a) (patch' b) q) := by
    have hAB := (h4c1_atlas_in_overlap hAt ha hb).1
    obtain ⟨ha₀, hy⟩ := hSame x hx _ _ q a ha
    have hb₀ := (hSame x hx _ _ q b hb).1
    rw [(hFin.2.2.1 a b _ hAB).2.1, hy]
    exact hFrameTr x (ref a) (ref b) q (hSmaller hx) h1 h2 ha₀ hb₀
  have hInverseForGlue (a b : Fin n') (X Y : Set F1PhasePt)
      (hXo : IsOpen X) (hXc : f1IsConic X) (hX : X ⊆ U' b)
      (hYo : IsOpen Y) (hYc : f1IsConic Y) (hY : Y ⊆ O' b a) (hYX : Y ⊆ X)
      (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m X P) :
      f1ZEqOn Y (op' b a (op' a b P)) P :=
    hInv' b a X Y hXo hXc hX hYo hYc hY hYX m P hP
  obtain ⟨Q, hQ, hOps, hUnits, hUQ, hOQ, _, _, hPatch, hFQ, _, hRootTrans, hTor, hAdmitted, hSym⟩ :=
    hGlue Lam n' C' patch' W' frame' V rZ rTh φ_st φInv_st straight straightInv op' C'Op hC' hDarb'
      hW'N hW'O hCover' hAngles hFrame' hFrameTr' hMargins hQuant' hLocal'
      (fun a P => hDiag (ref a) P) hQuant'.2.2.2.2.2.2.2.1 hTriple' hInverseForGlue hSt
  have hOverlap (a b : Fin n') :
      Q.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY a b} := by
    have he : Q.OY = C'.O := congrArg CalibratedAffineTuple.O hQ
    rw [he, hOQ]
  have hTor' (a b : Fin n') :
      Q.u1Torsor a b = f1UnitOfNeg1 (fun q =>
        Q.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * Q.u1Shift a b (f1PhaseToContact q)) := by
    have hc : Q.cY = C'.c := congrArg CalibratedAffineTuple.c hQ
    have ha : Q.u1Shift = C'.a := congrArg CalibratedAffineTuple.a hQ
    rw [hc, ha]
    exact hTor a b
  refine ⟨n', Q, ref, h_to, h_from, hQ.symm ▸ hC', hQ.symm ▸ hDarb', hQ.symm ▸ hFin,
    hToId, hFromId, ?_, ?_, ?_, ?_, fun a b => congrFun (congrFun hOps a) b,
    fun a b c => congrFun (congrFun (congrFun hUnits a) b) c,
    fun a => congrFun hPatch a, fun x a q => congrFun (congrFun (congrFun hFQ x) a) q,
    hRootTrans, hOverlap, hTor', hAdmitted, hSym, ?_⟩
  · simpa only [hQ] using hTo
  · simpa only [hQ] using hFrom
  · simpa only [hQ] using hRound
  · simpa only [hQ] using hRound'
  · intro i
    have hx0 : (0 : MPt) ∈ W' := mem_of_mem_nhds hW'N
    obtain ⟨W_std,hStdN,_,hStdAll,_⟩ := hAdmitted.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hStd := hStdAll 0 (mem_of_mem_nhds hStdN)
    let angle := fun w : F1PhasePt => ((φInv_st i 0 w).1 1,(φInv_st i 0 w).1 2)
    obtain ⟨_,_,hrZ,hrTh,hV,_hForwardAn,hInverseAn,_,hInvLeft,_,_,hInvScale,_,hAxis,_⟩ :=
      hSt 0 hx0 i
    have hU_eq : Q.UOp i = U' i := congrFun hUQ i
    have hAngle : AnalyticOnNhd ℂ angle (Q.UOp i) := by
      rw [hU_eq]
      intro w hw
      have h := analyticAt_fst.comp (hInverseAn w hw)
      exact (((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h).prod
        (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h)
    have hScale (w : F1PhasePt) (hw : w ∈ Q.UOp i) (c : ℂ) (hc : c ≠ 0) :
        angle (w.1, c • w.2) = angle w := by
      rw [hU_eq] at hw
      unfold angle
      rw [hInvScale w hw c hc]
    have hRepr (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Q.modDom 0 i) :
        angle (h1SymbolSkyLift Q 0 i p) = p.1 := by
      obtain ⟨ht,hQchart⟩ := (hStd.2.1 i p.1 p.2).mp hp
      let w := h1SymbolAxis ![p.1.1,p.1.2]
      have hB : h3BaseQ w = ![p.1.1,p.1.2] := by
        funext j
        fin_cases j <;> rfl
      have hPatch_i : Q.modPatch i = patch' i := congrFun hPatch i
      have hO_eq : Q.OY = C'.O := congrArg CalibratedAffineTuple.O hQ
      have hΦ_eq : Q.phiY = C'.phi := congrArg CalibratedAffineTuple.phi hQ
      have hQ_eq : Q.Q = C'.Q := congrArg CalibratedAffineTuple.Q hQ
      rw [hPatch_i,hO_eq,hQ_eq] at hQchart
      have hw : w ∈ h3Tube (V i) (rZ i) (rTh i) := by
        refine ⟨one_ne_zero,by rw [hB]; exact hV p.1 hQchart,?_,?_,?_⟩
        · simpa [w,h1SymbolAxis] using hrZ
        · simpa [w,h1SymbolAxis] using hrTh
        · simpa [w,h1SymbolAxis] using hrTh
      have hw0 : w ∈ h3Lambda0Set := ⟨rfl,rfl,rfl,one_ne_zero⟩
      have hQchart' : AtlasInChart C'.O
          (C'.Q 0 (patch' i).1 (patch' i).2 (h3BaseQ w 0,h3BaseQ w 1)) i := by
        rw [hB]
        simpa using hQchart
      obtain ⟨t,ht',he⟩ := hAxis w ⟨hw,hw0⟩ hQchart'
      simp only [hB,Matrix.cons_val_zero,Matrix.cons_val_one] at he
      let y := atlasCoord C'.phi (C'.Q 0 (patch' i).1 (patch' i).2 p.1) i
      change φ_st i 0 w = f1ContactToPhase y t at he
      have hyU : f1ContactToPhase y t ∈ U' i := by
        have hy := (hStd.2.2.1 i p hp)
        rw [hU_eq,hPatch_i,hQ_eq,hΦ_eq] at hy
        have hyc := (hUData i).2.1 _ hy (t / p.2) (div_ne_zero ht' ht)
        have heq : ((f1ContactToPhase y p.2).1,(t / p.2) • (f1ContactToPhase y p.2).2) =
            f1ContactToPhase y t := by
          refine Prod.ext rfl ?_
          funext k
          fin_cases k <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ ht]
        rw [heq] at hyc
        exact hyc
      have hl : angle (f1ContactToPhase y t) = p.1 := by
        unfold angle
        rw [← he,(hInvLeft w hw).2]
        rfl
      have hScale_eq : ((f1ContactToPhase y t).1,(p.2 / t) • (f1ContactToPhase y t).2) =
          f1ContactToPhase y p.2 := by
        refine Prod.ext rfl ?_
        funext k
        fin_cases k <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ ht']
      have hs := hScale (f1ContactToPhase y t) (hU_eq.symm ▸ hyU) (p.2 / t) (div_ne_zero ht ht')
      rw [hScale_eq] at hs
      simpa only [h1SymbolSkyLift,hPatch_i,hQ_eq,hΦ_eq,y] using hs.trans hl
    have hOpen : IsOpen (Q.UOp i) := hU_eq.symm ▸ (hUData i).1
    have hConic : f1IsConic (Q.UOp i) := hU_eq.symm ▸ (hUData i).2.1
    exact hGerm Q 0 i angle hOpen hConic hAngle hScale hRepr hStd hSym.self_of_nhds


end ProjectiveTwistorEinsteinGerms.Cards

end
