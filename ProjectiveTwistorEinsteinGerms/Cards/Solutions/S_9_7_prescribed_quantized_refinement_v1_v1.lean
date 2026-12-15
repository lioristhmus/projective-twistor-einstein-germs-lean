module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_quantized_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f6_core_parent_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_affine_root_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_algebra_refinement_v1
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


theorem S_9_7_prescribed_quantized_refinement_v1_v1
    (hCore : T_9_7_f6_core_parent_refinement_v1)
    (hRootRef : T_9_7_prescribed_affine_root_refinement_v1)
    (hRefine : T_9_7_stored_algebra_refinement_v1) :
    T_9_7_prescribed_quantized_refinement_v1 := by
  intro Lam C₀ U O_par O O3 O4 op C A hC hDarb hModel hU0 hA hCore2 hCore3 hCore4
    hOp hPar hLocal hTriple hInv
  let parent (d : Fin 4 → K5Chart) := O (d 0) (d 1) ∩ (O3 (d 0) (d 1) (d 2) ∩ O4 (d 0) (d 1) (d 2) (d 3))
  have hParents (d : Fin 4 → K5Chart) : IsOpen (parent d) ∧ f1IsConic (parent d) := by
    have h2 := hOp.2.1 (d 0) (d 1)
    have h3 := hOp.2.2.1 (d 0) (d 1) (d 2)
    have h4 := hOp.2.2.2.1 (d 0) (d 1) (d 2) (d 3)
    exact ⟨h2.1.inter (h3.1.inter h4.1), fun q hq t ht =>
      ⟨h2.2.1 q hq.1 t ht, h3.2.1 q hq.2.1 t ht, h4.2.1 q hq.2.2 t ht⟩⟩
  obtain ⟨V, hV, hCover, hBound⟩ := hCore Lam C₀ parent hC hModel hParents
    (fun d q hq h => ⟨hCore2 _ _ q hq (h 1), hCore3 _ _ _ q hq (h 1) (h 2),
      hCore4 _ _ _ _ q hq (h 1) (h 2) (h 3)⟩)
  obtain ⟨n, C', ref, modPatch, skyFrame, W_sky, hTo, hFrom, hC', hDarb', hFin, hU', hO',
    hPhi, hMul, _, hToId, hFromId, hCmpTo, hCmpFrom, hComp1, hComp2, hSkyN, hSkyO, hSkyCov, hSkyAn, hSkyRoot⟩ :=
    hRootRef Lam C₀ V hC hDarb (fun i => ⟨(hV i).1, (hV i).2.2⟩) hCover
  let U' := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.U a}
  let O' := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b}
  let A' := fun a b => f1ContactSymplect (C'.phi a b) (C'.c a b)
  let O3' := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b ∧
    C'.phi a b (f1PhaseToContact q) ∈ C'.O b c ∧ f1PhaseToContact q ∈ C'.O a c}
  let O4' := fun a b c d => {q ∈ O3' a b c | q ∈ O3' a c d ∧ q ∈ O3' a b d ∧ A' a b q ∈ O3' b c d}
  have hAt := hC'.1.1
  have hCon := hC'.1.2.1
  have hOn (a b : Fin n) {z : P9Pt} (hz : z ∈ C'.O a b) :
      z ∈ C₀.O (ref a) (ref b) ∧ z ∈ V (ref a) ∧ C₀.phi (ref a) (ref b) z ∈ V (ref b) := by
    rwa [hO' a b] at hz
  have hDiag (a : Fin n) {z : P9Pt} (hz : z ∈ V (ref a)) :
      z ∈ C₀.O (ref a) (ref a) ∧ C₀.phi (ref a) (ref a) z ∈ V (ref a) := by
    have hz0 := (hV (ref a)).2.2 hz
    have h0 := hC.1.1.2.2.1 (ref a)
    exact ⟨by rw [h0.1]; exact hz0, by rw [h0.2 z hz0]; exact hz⟩
  have hBelow2 (a b : Fin n) : O' a b ⊆ O (ref a) (ref b) := by
    intro q hq
    have hEdge := hOn a b hq.2
    have hSelf := hDiag a hEdge.2.1
    have h := hBound (![ref a, ref b, ref a, ref a]) q hq.1 (by
      dsimp only
      intro k
      fin_cases k
      · exact hSelf
      · exact ⟨hEdge.1, hEdge.2.2⟩
      · exact hSelf
      · exact hSelf)
    exact h.1
  have hBelow3 (a b c : Fin n) : O3' a b c ⊆ O3 (ref a) (ref b) (ref c) := by
    intro q hq
    have hAB := hOn a b hq.2.1
    have hAC := hOn a c hq.2.2.2
    have hSelf := hDiag a hAB.2.1
    have h := hBound (![ref a, ref b, ref c, ref a]) q hq.1 (by
      dsimp only
      intro k
      fin_cases k
      · exact hSelf
      · exact ⟨hAB.1, hAB.2.2⟩
      · exact ⟨hAC.1, hAC.2.2⟩
      · exact hSelf)
    exact h.2.1
  have hBelow4 (a b c d : Fin n) : O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d) := by
    intro q hq
    have hAB := hOn a b hq.1.2.1
    have hAC := hOn a c hq.1.2.2.2
    have hAD := hOn a d hq.2.1.2.2.2
    have hSelf := hDiag a hAB.2.1
    have h := hBound (![ref a, ref b, ref c, ref d]) q hq.1.1 (by
      dsimp only
      intro k
      fin_cases k
      · exact hSelf
      · exact ⟨hAB.1, hAB.2.2⟩
      · exact ⟨hAC.1, hAC.2.2⟩
      · exact ⟨hAD.1, hAD.2.2⟩)
    exact h.2.2
  have hSector : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hTube (V0 : Set P9Pt) (ho : IsOpen V0) :
      IsOpen {q ∈ f1ConicSector | f1PhaseToContact q ∈ V0} ∧
      f1IsConic {q ∈ f1ConicSector | f1PhaseToContact q ∈ V0} :=
    ⟨h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSector ho,
      fun q hq t ht => ⟨mul_ne_zero ht hq.1, by rw [h4c1_phaseToContact_conic ht]; exact hq.2⟩⟩
  have hUData (a : Fin n) : IsOpen (U' a) ∧ f1IsConic (U' a) ∧ U' a ⊆ U (ref a) := by
    obtain ⟨ho, hc⟩ := hTube (C'.U a) (hAt.1 a)
    exact ⟨ho, hc, fun q hq => hU0 _ q hq.1 (hFin.1 a hq.2)⟩
  have hNe (a b : Fin n) (z : P9Pt) (hz : z ∈ C'.O a b) : C'.c a b z ≠ 0 := by
    have he := hCon.1.2.2 a b a z hz (hAt.2.2.2.2.1 a b hz)
    rw [hCon.1.2.1 a z ((hAt.2.1 a b).2 hz)] at he
    intro hz0
    rw [hz0, mul_zero] at he
    exact zero_ne_one he
  have hProj (a b : Fin n) (q : F1PhasePt) (hq : q ∈ O' a b) :
      f1PhaseToContact (A' a b q) = C'.phi a b (f1PhaseToContact q) :=
    h4c1_phaseToContact_symplect _ _ hq.1 (hNe a b _ hq.2)
  have hImage (a b : Fin n) (q : F1PhasePt) (hq : q ∈ O' a b) :
      A' a b q ∈ f1ConicSector := mul_ne_zero (inv_ne_zero (hNe a b _ hq.2)) hq.1
  have hOData (a b : Fin n) : IsOpen (O' a b) ∧ f1IsConic (O' a b) ∧
      O' a b ⊆ U' a ∧ O' a b ⊆ O (ref a) (ref b) ∧
      EqOn (A' a b) (A (ref a) (ref b)) (O' a b) ∧ MapsTo (A' a b) (O' a b) (O' b a) := by
    obtain ⟨ho, hc⟩ := hTube (C'.O a b) (hAt.2.1 a b).1
    refine ⟨ho, hc, fun q hq => ⟨hq.1, (hAt.2.1 a b).2 hq.2⟩, hBelow2 a b, ?_, ?_⟩
    · intro q hq
      dsimp only [A']
      rw [hPhi, hMul]
      exact hA _ _ q hq.1 (hOn a b hq.2).1
    · intro q hq
      exact ⟨hImage a b q hq, by rw [hProj a b q hq]; exact hAt.2.2.2.2.1 a b hq.2⟩
  have hCont (a b : Fin n) : ContinuousOn (A' a b) (O' a b) :=
    h4c1_symplect_continuousOn (fun _ h => h.1) (fun _ h => h.2)
      (hAt.2.2.2.1 a b).continuousOn (hCon.1.1 a b).continuousOn (hNe a b)
  have hO3Data (a b c : Fin n) : IsOpen (O3' a b c) ∧ f1IsConic (O3' a b c) ∧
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
  have hO4Data (a b c d : Fin n) : IsOpen (O4' a b c d) ∧ f1IsConic (O4' a b c d) ∧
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
  have hResult := hRefine K5Chart (Fin n) ref U O_par O O3 O4 op C A U' O' O3' O4' A' hOp hPar hLocal
    hTriple hInv hUData hOData hO3Data hO4Data
  exact ⟨n, C', ref, modPatch, skyFrame, W_sky, hTo, hFrom, hC', hDarb', hFin,
    hToId, hFromId, hCmpTo, hCmpFrom, hComp1, hComp2, hSkyN, hSkyO, hSkyCov, hSkyAn, hSkyRoot,
    hBelow2, hBelow3, hBelow4, hResult⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
