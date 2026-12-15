module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f4_edge_domains_from_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_two_level_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_mixed_phase_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_tested_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_geometric_hierarchy_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

private theorem geomHierarchy_flow_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Set ℂ} {M₁ M₂ : Set E} {X Y Z : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hOpen : IsOpen M₁) (hSub : M₁ ⊆ M₂)
    (h : f4IsClassicalTubeFlow T M₂ X Y Z H Φ Ψ) :
    f4IsClassicalTubeFlow T M₁ X Y Z H Φ Ψ := by
  obtain ⟨hStar, _, hXO, hXC, hYO, hYC, hZO, hZC, hYZ, hHa, hHh, hΦa, hΨa,
    hFwd, hRev, hΦ0, hΨ0, hΦscale, hΨscale, hEq⟩ := h
  have hProd (V : Set F1PhasePt) : T ×ˢ M₁ ×ˢ V ⊆ T ×ˢ M₂ ×ˢ V :=
    prod_mono Subset.rfl (prod_mono hSub Subset.rfl)
  exact ⟨hStar, hOpen, hXO, hXC, hYO, hYC, hZO, hZC, hYZ, hHa.mono (hProd Z),
    fun s hs μ hμ => hHh s hs μ (hSub hμ),
    hΦa.mono (hProd Z), hΨa.mono (hProd X),
    fun s hs μ hμ => hFwd s hs μ (hSub hμ),
    fun s hs μ hμ => hRev s hs μ (hSub hμ),
    fun μ hμ => hΦ0 μ (hSub hμ),
    fun μ hμ => hΨ0 μ (hSub hμ),
    fun s hs μ hμ => hΦscale s hs μ (hSub hμ),
    fun s hs μ hμ => hΨscale s hs μ (hSub hμ),
    fun s hs μ hμ => hEq s hs μ (hSub hμ)⟩

private theorem geomHierarchy_project (z : P9Pt) :
    f1PhaseToContact (f1ContactToPhase z 1) = z := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase]

set_option maxHeartbeats 1000000 in
theorem S_9_7_stored_f4_geometric_hierarchy_v1_v1
    (hPhase : T_9_7_stored_two_level_phase_parents_v1)
    (hMixed : T_9_7_stored_mixed_phase_parent_v1)
    (hTest : T_9_7_stored_f4_tested_parents_v1) (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hSector : T_9_7_flat_phase_good_sector_v1) (hAttach : T_9_7_f4_edge_domains_from_phase_v1)
    (hH5Phase : T_9_7_h5_fixed_reference_phase_v1) :
    T_9_7_stored_f4_geometric_hierarchy_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT E A A₀ Φ Ψ H tube T C₂ C₃ C₄
  obtain ⟨Ω₀, hΩ₀, hRet₀, hΩB, hTwo⟩ := hPhase P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT
  choose U_big U_mid U_tgt V_mid V_src hU hV hTM hMB hVM hSub hCore hFlowBig hFlowSmall hActual using hTwo
  obtain ⟨p₀, hp₀⟩ := ha.2.2.1
  have hpΩ₀ : p₀ ∈ Ω₀ := hRet₀ hp₀
  have hT₀ : (0 : ℂ) ∈ T := mem_ball_self (zero_lt_one.trans hRs)
  have hE₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Re := mem_ball_self (zero_lt_one.trans hRe)
  have hTc₀ : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) B.Tc :=
    mem_closedBall_self (zero_lt_one.trans hB.1.2.2.1).le
  have hGeom := (hB.1.2.2.2.2.2.2.2.2 p₀ (hΩB hpΩ₀) 0 hTc₀).2.2.2.2.1
  have hCharts := hGeom.1
  have hAtlas := hGeom.2.2.2.2.2.2.2.1
  have hBigChart (i j : K5Chart) : U_big i j ⊆ B.D.chart i := by
    intro z hz
    let q := f1ContactToPhase z 1
    have hq : q ∈ tube (U_big i j) := ⟨one_ne_zero, by simpa [q, geomHierarchy_project] using hz⟩
    have ho := ((hActual i j 0 hT₀ (0, p₀) ⟨hE₀, hpΩ₀⟩).2.2.1 q hq).1
    change f1PhaseToContact q ∈ (B.ray p₀ ((0 : ℂ) * 0)).2.1 i j at ho
    rw [zero_mul] at ho
    have hChart : f1PhaseToContact q ∈ (B.ray p₀ 0).1 i := (hAtlas.2.1 i j).2 ho
    rw [hCharts] at hChart
    simpa [q, geomHierarchy_project] using hChart
  have hChart (i : K5Chart) : IsOpen (B.D.chart i) ∧ C₂ i i ⊆ B.D.chart i :=
    ⟨hB.1.2.1.2.2.2.1 i, ((hU i i (U_big i i) (by simp)).2).trans (hBigChart i i)⟩
  let Q := fun i j : K5Chart => U_tgt i j ∩ V_src j i
  have hQ (i j : K5Chart) : IsOpen (Q i j) ∧ C₂ i j ⊆ Q i j := by
    have h1 := hU i j (U_tgt i j) (by simp)
    have h2 := hV j i (V_src j i) (by simp)
    exact ⟨h1.1.inter h2.1, fun _ hz => ⟨h1.2 hz, h2.2 hz⟩⟩
  obtain ⟨Ω₁, Q', hΩ₁, hRet₁, _, hMixed'⟩ :=
    hMixed P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT Q hQ
  have hQ' (i j : K5Chart) : IsOpen (Q' i j) ∧ C₂ i j ⊆ Q' i j :=
    ⟨(hMixed' i j).1, (hMixed' i j).2.1⟩
  have hR : 1 < Rs * Re := by nlinarith
  obtain ⟨Ω₂, O_par, O, O3_par, O3, O4, hΩ₂, hRet₂, _, hPar, hPair, h3Par, h3, h4⟩ :=
    hTest P a W B ℓ ℓMax K Cc ha hP hW hB (Rs * Re) hR hRT B.D.chart Q' hChart hQ'
  let Ω := Ω₀ ∩ (Ω₁ ∩ Ω₂)
  have hΩ : IsOpen Ω := hΩ₀.inter (hΩ₁.inter hΩ₂)
  let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
  have hM : IsOpen M := isOpen_ball.prod hΩ
  have hSubM : M ⊆ Metric.ball (0 : ℂ) Re ×ˢ Ω₀ := prod_mono Subset.rfl inter_subset_left
  have hEdge (i j : K5Chart) (X Y : Set P9Pt)
      (hZ : ∀ p ∈ Ω₂, EqOn (A i j p 0) (A₀ i j) (tube X))
      (hE : ∀ p ∈ Ω₂, ∀ t ∈ Metric.closedBall (0 : ℂ) (Rs * Re), ∀ q ∈ tube X,
        f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q' j i)) :
      (∀ p ∈ Ω, EqOn (A i j p 0) (A₀ i j) (tube X)) ∧
      ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) (Rs * Re), ∀ q ∈ tube X,
        f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q j i) := by
    refine ⟨fun p hp => hZ p hp.2.2, ?_⟩
    intro p hp t ht q hq
    obtain ⟨hSrc, hDst⟩ := hE p hp.2.2 t ht q hq
    exact ⟨hSrc, ⟨hDst.1, hDst.2.1, (hMixed' j i).2.2.1 hDst.2.2⟩⟩
  let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
  let Act := fun (isFwd : K5Chart → K5Chart → Bool) (i j : K5Chart) (s : ℂ) (μ : E) =>
    f4OrientedClassicalAction isFwd E₀ (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  have hAmp (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) :
      s * μ.1 ∈ Metric.closedBall (0 : ℂ) (Rs * Re) := by
    apply ball_subset_closedBall
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact mul_lt_mul' (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hμ.1)
      (norm_nonneg _) (zero_lt_one.trans hRs)
  have hPhaseCocycle (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) :=
    hCocycle P a W B ha hB.1 μ.2 (hΩB hμ.2.1) (s * μ.1)
      (closedBall_subset_closedBall hRT.le (hAmp s hs μ hμ))
  have hAct (isFwd : K5Chart → K5Chart → Bool) (i j : K5Chart)
      (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ tube (O_par i j))
      (f : F1PhasePt → ℂ) : Act isFwd i j s μ f q = f (A i j μ.2 (s * μ.1) q) := by
    have hQq : f1PhaseToContact q ∈ Q i j :=
      (hMixed' i j).2.2.1 ((hPar i j).2.2.2.1 hq.2)
    by_cases h : i = j
    · subst j
      have hId : A i i μ.2 (s * μ.1) q = q :=
        (hPhaseCocycle s hs μ hμ).1 i q hq.1 ((hPar i i).2.2.1 hq.2)
      have hId0 : A i i μ.2 (0 * μ.1) q = q :=
        (hPhaseCocycle 0 hT₀ μ hμ).1 i q hq.1 ((hPar i i).2.2.1 hq.2)
      have hz : A i i μ.2 0 q = A₀ i i q := (hPar i i).2.2.2.2.1 μ.2 hμ.2.2.2 hq
      have hRef : A₀ i i q = q := hz.symm.trans (by simpa only [zero_mul] using hId0)
      unfold Act f4OrientedClassicalAction
      rw [ite_eq_left rfl, hId]
      exact congrArg f hRef
    · unfold Act f4OrientedClassicalAction
      rw [ite_eq_right h]
      by_cases hF : isFwd i j = true
      · rw [ite_eq_left hF]
        exact congrArg f ((hActual i j s hs μ (hSubM hμ)).2.2.2.1 q ⟨hq.1, hQq.1⟩)
      · rw [ite_eq_right hF]
        exact congrArg f (((hActual j i s hs μ (hSubM hμ)).2.2.2.2 q ⟨hq.1, hQq.2⟩).2.2)
  refine ⟨Ω, U_big, U_mid, U_tgt, V_mid, V_src, O_par, O, O3_par, O3, O4, hΩ,
    fun p hp => ⟨hRet₀ hp, hRet₁ hp, hRet₂ hp⟩, inter_subset_left.trans hΩB, ?_, ?_, ?_, ?_, ?_, ?_, hAct, ?_, ?_⟩
  · intro i j
    refine ⟨hBigChart i j, hTM i j, hMB i j, hSub i j, hCore i j,
      geomHierarchy_flow_mono hM hSubM (hFlowBig i j),
      geomHierarchy_flow_mono hM hSubM (hFlowSmall i j), ?_, ?_⟩
    · intro s hs σ hσ μ hμ q hq
      have hq' : q ∈ tube (Q' i j) := ⟨hq.1, (hPar i j).2.2.2.1 hq.2⟩
      have h := (hMixed' i j).2.2.2 μ.2 hμ.2.2.1 s (ball_subset_closedBall hs)
        μ.1 (ball_subset_closedBall hμ.1) σ hσ q hq'
      exact ⟨h.1, h.2.1⟩
    · intro s hs μ hμ
      obtain ⟨_, hInv, _, hFwd, hRev⟩ := hActual i j s hs μ (hSubM hμ)
      exact ⟨hInv, hFwd, fun q hq => (hRev q hq).2⟩
  · intro i j
    obtain ⟨hOpen, hCore, hU, hQin, hZ, hE⟩ := hPar i j
    exact ⟨hOpen, hCore, hU, hQin.trans (hMixed' i j).2.2.1, hEdge i j _ _ hZ hE⟩
  · intro i j
    obtain ⟨hOpen, hCore, hInc, hZ, hE⟩ := hPair i j
    exact ⟨hOpen, hCore, hInc, hEdge i j _ _ hZ hE⟩
  · intro i j l
    obtain ⟨hOpen, hCore, hInc, hInc', hZ, hE⟩ := h3Par i j l
    exact ⟨hOpen, hCore, hInc, hInc', hEdge i j _ _ hZ hE⟩
  · intro i j l
    obtain ⟨hOpen, hCore, hInc, hInc', hInc'', hZ, hE⟩ := h3 i j l
    exact ⟨hOpen, hCore, hInc, hInc', hInc'', hEdge i j _ _ hZ hE⟩
  · intro i j l m
    obtain ⟨hOpen, hCore, hInc, hInc', hInc'', hZ, hE⟩ := h4 i j l m
    exact ⟨hOpen, hCore, hInc, hInc', hInc'', hEdge i j _ _ hZ hE⟩
  · intro isFwd i j l s hs μ hμ q hq f
    obtain ⟨_, _, _, hToOij, hToOil, _, hPath⟩ := h3 i j l
    have hqij : q ∈ tube (O_par i j) := ⟨hq.1, (hPair i j).2.2.1 (hToOij hq.2)⟩
    have hqil : q ∈ tube (O_par i l) := ⟨hq.1, (hPair i l).2.2.1 (hToOil hq.2)⟩
    let w := A i j μ.2 (s * μ.1) q
    have ht := hAmp s hs μ hμ
    obtain ⟨hij, hw⟩ := hPath μ.2 hμ.2.2.2 (s * μ.1) ht q hq
    have hwjl : w ∈ tube (O_par j l) := ⟨hw.1, (h3Par j l i).2.2.1 hw.2.1⟩
    have hjl := ((hPar j l).2.2.2.2.2 μ.2 hμ.2.2.2 (s * μ.1) ht w hwjl).1
    have hComp : A j l μ.2 (s * μ.1) w = A i l μ.2 (s * μ.1) q :=
      ((hPhaseCocycle s hs μ hμ).2.2 i j l q ⟨hq.1, hij⟩ ⟨hw.1, hjl⟩).2
    calc
      _ = Act isFwd j l s μ f w := hAct isFwd i j s hs μ hμ q hqij (Act isFwd j l s μ f)
      _ = f (A j l μ.2 (s * μ.1) w) := hAct isFwd j l s hs μ hμ w hwjl f
      _ = f (A i l μ.2 (s * μ.1) q) := congrArg f hComp
      _ = _ := (hAct isFwd i l s hs μ hμ q hqil f).symm
  · intro O_src O_tgt isFwd φ₀ hLocal
    let μ₀ : E := (0, p₀)
    have hpΩ : p₀ ∈ Ω := ⟨hpΩ₀, hRet₁ hp₀, hRet₂ hp₀⟩
    have hμ₀ : μ₀ ∈ M := ⟨hE₀, hpΩ⟩
    have hBigTgt (i j : K5Chart) : O_tgt i j ⊆ tube (U_big i j) :=
      fun _ hq => ⟨hq.1, hMB i j (hTM i j hq.2)⟩
    have hFlowData (i j : K5Chart) : f4IsClassicalTubeFlow T M (O_src i j) (O_tgt i j)
        (tube (U_big i j)) (H i j) (Φ i j) (Ψ i j) :=
      geomHierarchy_flow_mono hM hSubM (hFlowSmall i j)
    have hDir (i j : K5Chart) (s : ℂ) (hs : s ∈ T) (μ : E) (hm : μ ∈ M)
        (q : F1PhasePt) (hq : q ∈ O_tgt i j) : Φ i j s μ q ∈ O_src i j := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hΦ, _⟩ := hFlowData i j
      exact (hΦ s hs μ hm q hq).1
    have hΦzero (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ O_tgt i j) : Φ i j 0 μ₀ q = q := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hz, _⟩ := hFlowData i j
      exact hz μ₀ hμ₀ q (hBigTgt i j hq)
    have hTgtSrc (i j : K5Chart) : O_tgt i j ⊆ O_src i j := by
      intro q hq
      have h := hDir i j 0 hT₀ μ₀ hμ₀ q hq
      rwa [hΦzero i j q hq] at h
    have hZeroRef (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ O_tgt i j) : A₀ i j q = A i j p₀ 0 q := by
      have h : A₀ i j (Φ i j 0 μ₀ q) = A i j p₀ (0 * 0) q :=
        (hActual i j 0 hT₀ μ₀ (hSubM hμ₀)).2.2.2.1 q hq
      rwa [hΦzero i j q hq, zero_mul] at h
    have hA₀inv (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ O_tgt i j)
        (hw : A₀ i j q ∈ O_tgt j i) : A₀ j i (A₀ i j q) = q := by
      rw [hZeroRef j i _ hw, hZeroRef i j q hq]
      have h := hΦzero i j q hq
      change A j i p₀ 0 (A i j p₀ (0 * 0) q) = q at h
      simpa only [zero_mul] using h
    have hCont (i j : K5Chart) : ContinuousOn (A₀ i j) (O_src i j) := by
      intro q hq
      exact ((hSector.2.2 i j q hq.1.1 hq.2.1).2).continuousWithinAt
    have hLocalExact (i j : K5Chart) (X Y : Set F1PhasePt)
        (hXs : X ⊆ f1ConicSector) (hYs : Y ⊆ f1ConicSector)
        (hXo : IsOpen X) (hXc : f1IsConic X) (hYo : IsOpen Y) (hYc : f1IsConic Y)
        (hm : MapsTo (A₀ i j) Y X) : f4IsAnalyticLocalOpMap X Y (φ₀ i j) (E₀ i j) := by
      have hEq : EqOn (h5TrialRefPhase i j) (A₀ i j) Y := fun q hq =>
        hH5Phase i j q (hYs hq) (hSector.2.2 i j q (hYs hq) (hXs (hm hq))).1
      have hM' : MapsTo (h5TrialRefPhase i j) Y X := by
        intro q hq
        rw [hEq hq]
        exact hm hq
      obtain ⟨⟨hEqOp, hOne, hAdd, hSmul, hSym, hMul, hAdj⟩, hFamily⟩ :=
        hLocal i j X Y hXs hYs hXo hXc hYo hYc hM'
      refine ⟨⟨hEqOp, hOne, hAdd, hSmul, ?_, hMul, hAdj⟩, hFamily⟩
      intro m P hP
      obtain ⟨hSymbol, hPrincipal⟩ := hSym m P hP
      exact ⟨hSymbol, fun q hq => (hPrincipal q hq).trans (congrArg (f1Principal m P) (hEq hq))⟩
    have hAllEdges (i j : K5Chart) (X Y : Set P9Pt)
        (hX : IsOpen X) (hY : IsOpen Y) (hIn : X ⊆ Q i j)
        (hImage : ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) (Rs * Re), ∀ q ∈ tube X,
          f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q j i)) :
        f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j (tube Y) (tube X) := by
      obtain ⟨_, _, hSo, hSc, _, _, _, _, _⟩ := hFlowData i j
      obtain ⟨_, _, _, _, hTo, hTc, _, _, _⟩ := hFlowData j i
      obtain ⟨hXo, hXc⟩ := hSector.1 X hX
      obtain ⟨hYo, hYc⟩ := hSector.1 Y hY
      have hXtgt : tube X ⊆ O_tgt i j := fun _ hz => ⟨hz.1, (hIn hz.2).1⟩
      have hXrev : tube X ⊆ tube (V_src j i) := fun _ hz => ⟨hz.1, (hIn hz.2).2⟩
      have hRefImage (q : F1PhasePt) (hq : q ∈ tube X) : A₀ i j q ∈ tube (Y ∩ Q j i) := by
        rw [hZeroRef i j q (hXtgt hq)]
        exact (hImage p₀ hpΩ 0 (mem_closedBall_self (zero_le_one.trans hR.le)) q hq).2
      refine hAttach K5Chart E Rs M isFwd O_src O_tgt φ₀ A₀ Φ Ψ
        (fun u v s μ => A u v μ.2 (s * μ.1)) i j (tube Y) (tube X)
        hYo hYc hXo hXc hSo hSc hTo hTc
        (fun _ hq => hq.1) (fun _ hq => hq.1) (fun _ hq => hq.1.1) (fun _ hq => hq.1)
        (hCont i j) ((hCont j i).mono (hTgtSrc j i))
        (fun u v q c _ hc => hSector.2.1 u v q c hc) (hLocalExact i j)
        (fun _ q hq => ⟨(hRefImage q hq).1, (hRefImage q hq).2.1⟩) hXtgt ?_ ?_ ?_
      · intro q hq
        have h := hRefImage q hq
        have ht : A₀ i j q ∈ O_tgt j i := ⟨h.1, h.2.2.1⟩
        refine ⟨ht, ?_⟩
        change A₀ j i (A₀ i j q) ∈ tube X
        rwa [hA₀inv i j q (hXtgt hq) ht]
      · intro s hs μ hμ q hq
        have h := (hImage μ.2 hμ.2 (s * μ.1) (hAmp s hs μ hμ) q hq).2
        refine ⟨⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2.1⟩⟩, hDir i j s hs μ hμ q (hXtgt hq),
          (hActual i j s hs μ (hSubM hμ)).2.2.2.1 q (hXtgt hq), ?_⟩
        exact ((hActual j i s hs μ (hSubM hμ)).2.2.2.2 q (hXrev hq)).2.2
      · intro q hq hWq
        exact hA₀inv j i q hq (hXtgt hWq)
    have hParIn (i j : K5Chart) : O_par i j ⊆ Q i j :=
      ((hPar i j).2.2.2.1).trans (hMixed' i j).2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      obtain ⟨hOpen, _, _, _, hz, he⟩ := hPar i j
      exact hAllEdges i j _ _ hOpen (hChart j).1 (hParIn i j) (hEdge i j _ _ hz he).2
    · intro i j
      obtain ⟨hOpen, _, hIn, hz, he⟩ := hPair i j
      exact hAllEdges i j _ _ hOpen (hPar j i).1 (hIn.trans (hParIn i j)) (hEdge i j _ _ hz he).2
    · intro i j l
      obtain ⟨hOpen, _, hIn, _, hz, he⟩ := h3Par i j l
      exact hAllEdges i j _ _ hOpen (hPair j l).1 (hIn.trans (hParIn i j)) (hEdge i j _ _ hz he).2
    · intro i j l
      obtain ⟨hOpen, _, hIn, _, _, hz, he⟩ := h3 i j l
      exact hAllEdges i j _ _ hOpen (h3Par j l i).1 (hIn.trans ((h3Par i j l).2.2.1.trans (hParIn i j)))
        (hEdge i j _ _ hz he).2
    · intro i j l m
      obtain ⟨hOpen, _, hIn, _, _, hz, he⟩ := h4 i j l m
      exact hAllEdges i j _ _ hOpen (h3 j l m).1
        (hIn.trans ((h3 i j l).2.2.2.1.trans ((hPair i j).2.2.1.trans (hParIn i j))))
        (hEdge i j _ _ hz he).2

end ProjectiveTwistorEinsteinGerms.Cards

end
