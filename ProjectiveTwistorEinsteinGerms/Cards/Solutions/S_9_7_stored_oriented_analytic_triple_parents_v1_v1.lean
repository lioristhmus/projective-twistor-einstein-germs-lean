module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_geometric_hierarchy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_triple_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

private theorem storedRef_formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (h : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.1⟩

private theorem storedRef_pi_nonzero (i j : K5Chart) (q : F1PhasePt)
    (h : h5TrialRefPhase i j q ∈ f1ConicSector) (hπ : i.1 ≠ j.1) : q.1 2 ≠ 0 := by
  intro hz
  change (h5TrialRefPhase i j q).2 0 ≠ 0 at h
  by_cases hκ : i.2 = j.2 <;>
    simp [h5TrialRefPhase, h5PiRefPhase, h5KappaRefPhase, hπ, hκ, hz] at h

set_option maxHeartbeats 1000000 in
theorem S_9_7_stored_oriented_analytic_triple_parents_v1_v1
    (hGeometry : T_9_7_stored_f4_geometric_hierarchy_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hSector : T_9_7_flat_phase_good_sector_v1)
    (hH5Phase : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1) (hDescent : T_f_6_analytic_descent_v1) :
    T_9_7_stored_oriented_analytic_triple_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT isFwd hOrient hDiag
    E A A₀ Φ Ψ H tube C₂ C₃ C₄
  obtain ⟨Ω, U_big, U_mid, U_tgt, V_mid, V_src, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hPh, hPar, hO, h3Par, h3, h4, hClassEdge, hClass, hTests⟩ :=
    hGeometry P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT
  obtain ⟨p₀, hp₀⟩ := ha.2.2.1
  have hR : 1 < Rs * Re := by nlinarith
  have hZeroR : (0 : ℂ) ∈ Metric.closedBall 0 (Rs * Re) :=
    mem_closedBall_self (zero_le_one.trans hR.le)
  have hp : p₀ ∈ Ω := hRet hp₀
  let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
  let U := fun i : K5Chart => tube (B.D.chart i)
  let Q := fun i j : K5Chart => U_tgt i j ∩ V_src j i
  let O_src := fun i j => tube (U_big i j) ∩ (A₀ i j) ⁻¹' tube (V_src i j)
  let O_src_big := fun i j => tube (U_big i j) ∩ (A₀ i j) ⁻¹' tube (V_mid i j)
  let O_tgt := fun i j => tube (U_tgt i j)
  let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
  have hU (i : K5Chart) : IsOpen (U i) ∧ f1IsConic (U i) :=
    hSector.1 _ (hB.1.2.1.2.2.2.1 i)
  have hTubeMono {X Y : Set P9Pt} (h : X ⊆ Y) : tube X ⊆ tube Y :=
    fun _ hq => ⟨hq.1, h hq.2⟩
  have hTests' := hTests isFwd h5K5RefOp
    (fun i j X Y hXs _ hXo hXc hYo hYc hm =>
      hRef.2.1 i j X Y hXo hYo hXc hYc hXs hm
        (fun q hq => storedRef_pi_nonzero i j q (hXs (hm hq))))
  have hZeroImage (i j : K5Chart) (X Y : Set P9Pt)
      (hz : ∀ p ∈ Ω, EqOn (A i j p 0) (A₀ i j) (tube X))
      (himg : ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) (Rs * Re), ∀ q ∈ tube X,
        f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q j i)) :
      MapsTo (A₀ i j) (tube X) (tube Y) := by
    intro q hq
    have h := (himg p₀ hp 0 hZeroR q hq).2
    have hz' : A i j p₀ 0 q = A₀ i j q := hz p₀ hp hq
    rw [hz'] at h
    exact ⟨h.1, h.2.1⟩
  have hParMap (i j : K5Chart) : MapsTo (A₀ i j) (tube (O_par i j)) (U j) :=
    hZeroImage i j _ _ (hPar i j).2.2.2.2.1 (hPar i j).2.2.2.2.2
  have hOMap (i j : K5Chart) : MapsTo (A₀ i j) (tube (O i j)) (tube (O_par j i)) :=
    hZeroImage i j _ _ (hO i j).2.2.2.1 (hO i j).2.2.2.2
  have h3ParMap (i j l : K5Chart) : MapsTo (A₀ i j) (tube (O3_par i j l)) (tube (O j l)) :=
    hZeroImage i j _ _ (h3Par i j l).2.2.2.2.1 (h3Par i j l).2.2.2.2.2
  have h3Map (i j l : K5Chart) : MapsTo (A₀ i j) (tube (O3 i j l)) (tube (O3_par j l i)) :=
    hZeroImage i j _ _ (h3 i j l).2.2.2.2.2.1 (h3 i j l).2.2.2.2.2.2
  have h4Map (i j l m : K5Chart) : MapsTo (A₀ i j) (tube (O4 i j l m)) (tube (O3 j l m)) :=
    hZeroImage i j _ _ (h4 i j l m).2.2.2.2.2.1 (h4 i j l m).2.2.2.2.2.2
  have hRefAt (i j : K5Chart) (q : F1PhasePt)
      (hq : q ∈ f1ConicSector) (hy : A₀ i j q ∈ f1ConicSector) :
      h5TrialRefPhase i j q = A₀ i j q :=
    hH5Phase i j q hq (hSector.2.2 i j q hq hy).1
  have hPiAt (i j : K5Chart) (q : F1PhasePt)
      (hq : q ∈ f1ConicSector) (hy : A₀ i j q ∈ f1ConicSector)
      (hπ : i.1 ≠ j.1) : q.1 2 ≠ 0 :=
    (hSector.2.2 i j q hq hy).1.1 hπ
  have hLocal (i j : K5Chart) (X Y : Set F1PhasePt)
      (hXs : X ⊆ f1ConicSector) (hYs : Y ⊆ f1ConicSector)
      (hXo : IsOpen X) (hXc : f1IsConic X) (hYo : IsOpen Y) (hYc : f1IsConic Y)
      (hm : MapsTo (A₀ i j) Y X) : f1IsLocalOpMap X Y (h5K5RefOp i j) (E₀ i j) := by
    have hEq : EqOn (h5TrialRefPhase i j) (A₀ i j) Y := fun q hq => hRefAt i j q (hYs hq) (hXs (hm hq))
    have hM' : MapsTo (h5TrialRefPhase i j) Y X := by
      intro q hq
      rw [hEq hq]
      exact hm hq
    obtain ⟨⟨hEqOp, hOne, hAdd, hSmul, hSym, hMul, hAdj⟩, _⟩ :=
      hRef.2.1 i j X Y hXo hYo hXc hYc hXs hM'
        (fun q hq => hPiAt i j q (hYs hq) (hXs (hm hq)))
    refine ⟨hEqOp, hOne, hAdd, hSmul, ?_, hMul, hAdj⟩
    intro m F hF
    obtain ⟨hSymbol, hPrincipal⟩ := hSym m F hF
    exact ⟨hSymbol, fun q hq => (hPrincipal q hq).trans (congrArg (f1Principal m F) (hEq hq))⟩
  have hLocalTube (i j : K5Chart) (X Y : Set P9Pt) (hX : IsOpen X) (hY : IsOpen Y)
      (hMap : MapsTo (A₀ i j) (tube Y) (tube X)) :
      f1IsLocalOpMap (tube X) (tube Y) (h5K5RefOp i j) (E₀ i j) :=
    hLocal i j _ _ (fun _ hq => hq.1) (fun _ hq => hq.1)
      (hSector.1 X hX).1 (hSector.1 X hX).2 (hSector.1 Y hY).1 (hSector.1 Y hY).2 hMap
  have hTriPi (i j l : K5Chart) (q : F1PhasePt) (hq : q ∈ tube (O3 i j l)) :
      i.1 ≠ j.1 ∨ j.1 ≠ l.1 → q.1 2 ≠ 0 := by
    let q' := A₀ i j q
    have hw : q' ∈ tube (O3_par j l i) := h3Map i j l hq
    have hv := h3ParMap j l i hw
    intro h
    by_cases hi : i.1 = j.1
    · have hj := h.resolve_left (fun hn => hn hi)
      have hz : q'.1 2 = q.1 2 := by
        have he : h5TrialRefPhase i j q = q' := hRefAt i j q hq.1 hw.1
        rw [← he]
        by_cases hκ : i.2 = j.2 <;> simp [h5TrialRefPhase, h5KappaRefPhase, hi, hκ]
      rw [← hz]
      exact hPiAt j l q' hw.1 hv.1 hj
    · exact hPiAt i j q hq.1 hw.1 hi
  have hTriEq (i j l : K5Chart) (X : Set F1PhasePt) (m : ℤ) (F : F1ZSym)
      (hF : f1ZIsAnalytic m X F) (hXs : X ⊆ f1ConicSector)
      (hMap : MapsTo (A₀ i l) (tube (O3 i j l)) X) :
      f1ZEqOn (tube (O3 i j l)) (h5K5RefOp i j (h5K5RefOp j l F)) (h5K5RefOp i l F) := by
    intro d q hq
    have hx := hMap hq
    have he := hRefAt i l q hq.1 (hXs hx)
    exact hRef.2.2 i j l X m F (storedRef_formal hF) d q
      ⟨by rw [he]; exact hx, hTriPi i j l q hq⟩
  have hInvEq (i j : K5Chart) (X Y : Set F1PhasePt) (m : ℤ) (F : F1ZSym)
      (hF : f1ZIsAnalytic m X F) (hYX : Y ⊆ X)
      (hYs : Y ⊆ f1ConicSector) (hM' : MapsTo (A₀ i j) Y f1ConicSector) :
      f1ZEqOn Y (h5K5RefOp i j (h5K5RefOp j i F)) F := by
    intro d q hq
    have he : h5TrialRefPhase i i q = q := by simp [h5TrialRefPhase]
    have hπ : i.1 ≠ j.1 ∨ j.1 ≠ i.1 → q.1 2 ≠ 0 := fun hj =>
      hPiAt i j q (hYs hq) (hM' hq) (hj.elim id Ne.symm)
    have hh := hRef.2.2 i j i X m F (storedRef_formal hF) d q
      ⟨by rw [he]; exact hYX hq, hπ⟩
    simpa only [hRef.1 i, id_eq] using hh
  have hOParSub (i j : K5Chart) : tube (O i j) ⊆ tube (O_par i j) :=
    hTubeMono (hO i j).2.2.1
  have hOChart (i j : K5Chart) : tube (O i j) ⊆ U i :=
    (hOParSub i j).trans (hTubeMono (hPar i j).2.2.1)
  have h3Oij (i j l : K5Chart) : tube (O3 i j l) ⊆ tube (O i j) :=
    hTubeMono (h3 i j l).2.2.2.1
  have h3Oil (i j l : K5Chart) : tube (O3 i j l) ⊆ tube (O i l) :=
    hTubeMono (h3 i j l).2.2.2.2.1
  have hAtlas : f1IsRefHalfDensityAtlas U (fun i j => tube (O i j)) (fun i j l => tube (O3 i j l))
      (fun i j l m => tube (O4 i j l m)) h5K5RefOp E₀ := by
    refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact ⟨(hSector.1 _ (hO i j).1).1, (hSector.1 _ (hO i j).1).2, hOChart i j⟩
    · intro i j l
      exact ⟨(hSector.1 _ (h3 i j l).1).1, (hSector.1 _ (h3 i j l).1).2, h3Oij i j l, h3Oil i j l⟩
    · intro i j l m
      exact ⟨(hSector.1 _ (h4 i j l m).1).1, (hSector.1 _ (h4 i j l m).1).2,
        hTubeMono (h4 i j l m).2.2.1, hTubeMono (h4 i j l m).2.2.2.1,
        hTubeMono (h4 i j l m).2.2.2.2.1⟩
    · intro i j
      exact hLocalTube i j _ _ (hB.1.2.1.2.2.2.1 j) (hO i j).1
        ((hParMap i j).mono_left (hOParSub i j))
    · intro i j l
      exact hLocalTube i j _ _ (hO j l).1 (h3 i j l).1
        ((h3ParMap i j l).mono_left (hTubeMono (h3 i j l).2.2.1))
    · intro i j l m
      exact hLocalTube i j _ _ (h3 j l m).1 (h4 i j l m).1 (h4Map i j l m)
    · intro i F
      rw [hRef.1 i]
      exact fun _ _ _ => rfl
    · intro i j l m F hF
      exact hTriEq i j l (U l) m F hF (fun _ hq => hq.1)
        ((hParMap i l).mono_left ((h3Oil i j l).trans (hOParSub i l)))
    · intro i j l n m F hF d q hq
      have ht : q ∈ tube (O3 i j l) := hTubeMono (h4 i j l n).2.2.1 hq
      have ht' : q ∈ tube (O3 i l n) := hTubeMono (h4 i j l n).2.2.2.1 hq
      have hr : A₀ i l q ∈ tube (O l n) := h3ParMap i l n (hTubeMono (h3 i l n).2.2.1 ht')
      have he := hRefAt i l q hq.1 hr.1
      exact hRef.2.2 i j l (tube (O l n)) m F (storedRef_formal hF) d q
        ⟨by rw [he]; exact hr, hTriPi i j l q ht⟩
    · intro i j m F hF
      exact hInvEq i j (U i) (tube (O i j)) m F hF (hOChart i j) (fun _ hq => hq.1)
        (fun _ hq => (hOMap i j hq).1)
    · intro i j l m F hF
      exact hInvEq i l (tube (O3 i j l)) (tube (O3 i j l)) m F hF Subset.rfl (fun _ hq => hq.1)
        (fun _ hq => (hOMap i l (h3Oil i j l hq)).1)
  have hInversePhase (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ tube (O_par i j))
      (hw : A₀ i j q ∈ tube (O_par j i)) : A₀ j i (A₀ i j q) = q := by
    have hz1 : A i j p₀ 0 q = A₀ i j q := (hPar i j).2.2.2.2.1 p₀ hp hq
    have hz2 : A j i p₀ 0 (A₀ i j q) = A₀ j i (A₀ i j q) := (hPar j i).2.2.2.2.1 p₀ hp hw
    have hr := (hPar i j).2.2.2.2.2 p₀ hp 0 hZeroR q hq
    have hRT₀ := closedBall_subset_closedBall hRT.le hZeroR
    have hInv := ((hCocycle P a W B ha hB.1 p₀ (hΩB hp) 0 hRT₀).2.1 i j q ⟨hq.1, hr.1⟩).2.1
    change A j i p₀ 0 (A i j p₀ 0 q) = q at hInv
    rwa [hz1, hz2] at hInv
  refine ⟨Ω, (fun i j => tube (O_par i j)), (fun i j => tube (O i j)),
    (fun i j l => tube (O3_par i j l)), (fun i j l => tube (O3 i j l)),
    (fun i j l m => tube (O4 i j l m)), hΩ, hRet, hΩB,
    (fun i j => hTubeMono (hO i j).2.1), (fun i j l => hTubeMono (h3 i j l).2.1),
    (fun i j l m => hTubeMono (h4 i j l m).2.1), ?_, ?_,
    (fun i j p hp => (hPar i j).2.2.2.2.1 p hp), hParMap, hOMap, ?_⟩
  · intro i j s hs μ hμ q hq
    have ht : s * μ.1 ∈ Metric.closedBall (0 : ℂ) (Rs * Re) := by
      apply ball_subset_closedBall
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      exact mul_lt_mul' (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hμ.1)
        (norm_nonneg _) (zero_lt_one.trans hRs)
    exact ⟨((hPar i j).2.2.2.2.2 μ.2 hμ.2 (s * μ.1) ht q hq).1,
      hClassEdge isFwd i j s hs μ hμ q hq⟩
  · intro i j
    obtain ⟨hParO,hParC⟩ := hSector.1 _ (hPar i j).1
    obtain ⟨hOO,hOC⟩ := hSector.1 _ (hO i j).1
    exact ⟨hParO,hParC,fun _ h => h.1,hOO,hOC,hOParSub i j⟩
  have hBound : f4IsBoundedContactOverlapFamily Rs M isFwd U
      (fun i j => tube (U_big i j)) O_src_big O_src (fun i j => tube (U_mid i j))
      O_tgt (fun i j => tube (O_par i j)) (fun i j => tube (O i j))
      (fun i j l => tube (O3_par i j l)) (fun i j l => tube (O3 i j l))
      (fun i j l m => tube (O4 i j l m)) h5K5RefOp E₀ H Φ Ψ := by
    obtain ⟨hTest1, hTest2, hTest3, hTest4, hTest5⟩ := hTests'
    refine ⟨hRs, isOpen_ball.prod hΩ, hOrient, hDiag, hAtlas, (fun _ _ hq => hq.1), ?_, ?_, ?_,
      hTest1, hTest2, hTest3, hTest4, hTest5, ?_, ?_, ?_, ?_⟩
    · intro i j
      obtain ⟨hBig, hTM, hMB, hSub, _, hFlowBig, hFlowSmall, _, _⟩ := hPh i j
      obtain ⟨_, _, hSrcBigO, hSrcBigC, hMidO, hMidC, hBigO, hBigC, _⟩ := hFlowBig
      obtain ⟨_, _, hSrcO, hSrcC, hTgtO, hTgtC, _⟩ := hFlowSmall
      exact ⟨hBigO, hBigC, hTubeMono hBig, hSrcBigO, hSrcBigC, hSrcO, hSrcC, hSub,
        hMidO, hMidC, hTubeMono hMB, hTgtO, hTgtC, hTubeMono hTM,
        (hSector.1 _ (hPar i j).1).1, (hSector.1 _ (hPar i j).1).2,
        hTubeMono (fun _ hz => ((hPar i j).2.2.2.1 hz).1), hOParSub i j⟩
    · intro i j l
      exact ⟨(hSector.1 _ (h3Par i j l).1).1, (hSector.1 _ (h3Par i j l).1).2,
        hTubeMono (h3Par i j l).2.2.1, hTubeMono (h3Par i j l).2.2.2.1,
        hTubeMono (h3 i j l).2.2.1⟩
    · intro i j _
      obtain ⟨_, _, _, _, _, hFlowBig, hFlowSmall, hFrac, hAct⟩ := hPh i j
      exact ⟨hFlowBig, hFlowSmall, fun s hs μ hμ => (hAct s hs μ hμ).1, hFrac⟩
    · intro i j _ V m F _ _ hSub _ hF
      exact hInvEq i j V V m F hF Subset.rfl
        (fun _ hq => (hSub hq).1.1) (fun _ hq => (hSub hq).2.1)
    · intro i j l m F hF
      let X := tube (O_par i l)
      let Y := tube (O_par l i) ∩ (A₀ l i) ⁻¹' X
      have hYc : f1IsConic Y := by
        intro q hq c hc
        refine ⟨(hSector.1 _ (hPar l i).1).2 q hq.1 c hc, ?_⟩
        change A₀ l i (q.1, c • q.2) ∈ X
        have hScale : A₀ l i (q.1, c • q.2) = ((A₀ l i q).1, c • (A₀ l i q).2) :=
          hSector.2.1 l i q c hc
        rw [hScale]
        exact (hSector.1 _ (hPar i l).1).2 _ hq.2 c hc
      have hCont : ContinuousOn (A₀ l i) (tube (O_par l i)) := fun q hq =>
        (hSector.2.2 l i q hq.1 (hParMap l i hq).1).2.continuousWithinAt
      have hYo : IsOpen Y :=
        hCont.isOpen_inter_preimage (hSector.1 _ (hPar l i).1).1 (hSector.1 _ (hPar i l).1).1
      have hMap : MapsTo (A₀ i l) (tube (O3 i j l)) Y := by
        intro q hq
        have hq' := h3Oil i j l hq
        have hw := hOMap i l hq'
        refine ⟨hw, ?_⟩
        change A₀ l i (A₀ i l q) ∈ X
        rw [hInversePhase i l q (hOParSub i l hq') hw]
        exact hOParSub i l hq'
      have hF' := ((hLocal l i X Y (fun _ hq => hq.1) (fun _ hq => hq.1.1)
        (hSector.1 _ (hPar i l).1).1 (hSector.1 _ (hPar i l).1).2 hYo hYc (fun _ hq => hq.2)).2.2.2.2.1
        m F hF).1
      have hComp := hTriEq i j l Y m (h5K5RefOp l i F) hF' (fun _ hq => hq.1.1) hMap
      have hInv := hInvEq i l X (tube (O3 i j l)) m F hF
        ((h3Oil i j l).trans (hOParSub i l)) (fun _ hq => hq.1) (fun _ hq => (hMap hq).1.1)
      exact fun d q hq => (hComp d q hq).trans (hInv d q hq)
    · intro i j l m F hF
      exact hTriEq i j l (tube (O_par l i)) m F hF (fun _ hq => hq.1)
        ((hOMap i l).mono_left (h3Oil i j l))
    · intro i j l s hs μ hμ q hq f _
      exact hClass isFwd i j l s hs μ hμ q hq f
  
  have h := hDescent.1 K5Chart E Rs M isFwd U (fun i j => tube (U_big i j)) O_src_big O_src
    (fun i j => tube (U_mid i j)) O_tgt (fun i j => tube (O_par i j)) (fun i j => tube (O i j))
    (fun i j l => tube (O3_par i j l)) (fun i j l => tube (O3 i j l))
    (fun i j l m => tube (O4 i j l m)) h5K5RefOp E₀ H Φ Ψ hBound
  refine ⟨fun i j => ⟨(h.1 i j).1,(h.1 i j).2.1⟩,h.2.2.1.2,hAtlas,?_,?_,?_,?_,?_⟩
  · intro i j l
    exact ⟨(hSector.1 _ (h3Par i j l).1).1,(hSector.1 _ (h3Par i j l).1).2,
      hTubeMono (h3Par i j l).2.2.1,hTubeMono (h3Par i j l).2.2.2.1⟩
  · intro i j
    exact hLocalTube i j _ _ (hPar j i).1 (hO i j).1 (hOMap i j)
  · intro i j l
    exact hLocalTube i j _ _ (hO j l).1 (h3Par i j l).1 (h3ParMap i j l)
  · intro i j l
    exact hLocalTube i j _ _ (h3Par j l i).1 (h3 i j l).1 (h3Map i j l)
  · intro i j l m F hF
    exact hTriEq i j l (tube (O_par l i)) m F hF (fun _ hq => hq.1)
      ((hOMap i l).mono_left (h3Oil i j l))

end ProjectiveTwistorEinsteinGerms.Cards

end
