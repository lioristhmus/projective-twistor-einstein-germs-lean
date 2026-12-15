module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_oriented_triple_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_opposite_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_operator_triple_on_stored_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_tested_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem selectedTriple_local_restrict
    {U₀ U V₀ V : Set F1PhasePt} {r : F1ZSym → F1ZSym}
    {E₀ E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hU : U ⊆ U₀) (hV : V₀ ⊆ V)
    (hoU : IsOpen U) (hcU : f1IsConic U) (hoV₀ : IsOpen V₀) (hcV₀ : f1IsConic V₀)
    (hE : ∀ f, EqOn (E₀ f) (E f) U)
    (hLocal : f1IsLocalOpMap V₀ U₀ r E₀) : f1IsLocalOpMap V U r E := by
  obtain ⟨hEq,hOne,hAdd,hScale,hSym,hProd,hAdj⟩ := hLocal
  let restrictAnalytic := fun {m : ℤ} {F : F1ZSym} =>
    selectedTriple_analytic_mono (m := m) (P := F) hoV₀ hcV₀ hV
  exact ⟨fun P Q he d q hq => hEq P Q (fun e w hw => he e w (hV hw)) d q (hU hq),
    fun d q hq => hOne d q (hU hq),
    fun P Q d q hq => hAdd P Q d q (hU hq),
    fun c P d q hq => hScale c P d q (hU hq),
    fun m P hP => let h := hSym m P (restrictAnalytic hP)
      ⟨selectedTriple_analytic_mono hoU hcU hU h.1, fun q hq => (h.2 q (hU hq)).trans (hE _ hq)⟩,
    fun m n P Q hP hQ d q hq => hProd m n P Q (restrictAnalytic hP) (restrictAnalytic hQ) d q (hU hq),
    fun m P hP d q hq => hAdj m P (restrictAnalytic hP) d q (hU hq)⟩

private theorem fixedOppositeRay (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {z : P9Pt} {q : F1PhasePt} (hz : CompactModelSkyOverlap i j z)
    (hq : q ∈ f1ConicSector) (hqz : f1PhaseToContact q = z) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    let z' := k5Transition i j z
    CompactModelSkyOverlap j i z' ∧ R q ∈ f1ConicSector ∧ f1PhaseToContact (R q) = z' ∧ S (R q) = q := by
  intro R S z'
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz.2.1
  have hMult := (hFlat.2.2.1 i j i z hz.2.1 hOv).2.2
  rw [(hFlat.1 i z).2.2] at hMult
  change k5Multiplier j i z' * k5Multiplier i j z = 1 at hMult
  have hn : k5Multiplier i j z ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hMult
    exact zero_ne_one hMult
  let t := (k5Multiplier i j z)⁻¹ * q.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hn) hq
  have hR : R q = f1ContactToPhase z' t := by
    change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
      ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
    rw [hqz]
  have hY : f1PhaseToContact (R q) = z' := by
    rw [hR]
    funext l
    fin_cases l
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hT : (R q).2 0 = t := by simp [hR,f1ContactToPhase]
  have hC : (k5Multiplier j i z')⁻¹ * t = q.2 0 := by
    change (k5Multiplier j i z')⁻¹ * ((k5Multiplier i j z)⁻¹ * q.2 0) = q.2 0
    rw [← mul_assoc,← mul_inv]
    rw [hMult,inv_one,one_mul]
  have hId : f1ContactToPhase z (q.2 0) = q := by
    rw [← hqz]
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  refine ⟨⟨hz.2.2,hOv,?_⟩,?_,hY,?_⟩
  · rw [hPt]
    exact hz.1
  · change (R q).2 0 ≠ 0
    rwa [hT]
  · change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
      ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
    rw [hY,hT,hC,hPt,hId]

set_option maxHeartbeats 1700000 in
theorem S_9_7_selected_oriented_triple_with_inverse_windows_v1_v1
    (hOld : T_9_7_actual_opposite_with_inverse_windows_v1)
    (hTriple : T_9_7_old_operator_triple_on_stored_overlap_v1)
    (hParents : T_9_7_stored_f4_tested_parents_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hCore : T_9_7_compact_model_chart_core_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1)
    (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hFlat : T_5_flat_charts_cocycle) :
    T_9_7_selected_oriented_triple_with_inverse_windows_v1 := by
  intro k P a E F W J Bn ℓ ℓMax K Cc N p L Aphys S Y C D Z c ha hP hW hJ hFR hFull hp hBn hSame hWit hH
  let α : ℝ := (1 + Bn.Tc) / 2
  have hα1 : 1 < α := by have h := hBn.1.2.2.1; dsimp [α]; linarith
  have hαB : α < Bn.Tc := by have h := hBn.1.2.2.1; dsimp [α]; linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hpB : p ∈ Bn.nearby := hBn.1.1.2.1 hp
  have hpFB : p ∈ storedJetComparisonBase F Bn := ⟨hFull.1.2.1 hp,hpB⟩
  let C₂ := fun i j : K5Chart => {z | CompactModelSkyOverlap i j z}
  let Q := fun _ _ : K5Chart => (univ : Set P9Pt)
  obtain ⟨Ω,Opar,O,O3par,O3,O4,hΩ,hRet,hSub,hPar,hPair,h3par,h3,h4⟩ :=
    hParents P a W Bn ℓ ℓMax K Cc ha hP hW hBn α hα1 hαB
      (fun _ => univ) Q (fun _ => ⟨isOpen_univ,subset_univ _⟩) (fun _ _ => ⟨isOpen_univ,subset_univ _⟩)
  have hpΩ := hRet hp
  obtain ⟨I,hI⟩ := hOld P a E F W J Bn ℓ ℓMax K Cc N p L Aphys S Y ha hP hW hJ hFR hFull hp hBn hSame hWit hH
  refine ⟨I,?_⟩
  intro Φ Ψ H V i j l z hij hjl hil hzj hzl q hq hqz A0 r R A Old Unit Admits Windows ComesFrom
    U₁ U₂ U₃ ho₁ hc₁ hq₁ ho₂ hc₂ hq₂ ho₃ hc₃ hq₃
  let tube := fun D : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ D}
  have tubeOpen := hGood.1
  let Wjl := tube (O j l)
  let Wil := tube (O i l)
  let W3 := tube (O3par i j l)
  have hqWil : q ∈ Wil := ⟨hq,hqz.symm ▸ (hPair i l).2.1 hzl⟩
  have hqW3 : q ∈ W3 := ⟨hq,hqz.symm ▸ (h3par i j l).2.1 ⟨hzj,hzl⟩⟩
  have hqij : A i j 0 q = A0 i j q := (h3par i j l).2.2.2.2.1 p hpΩ hqW3
  have hqil : A i l 0 q = A0 i l q := (hPair i l).2.2.2.1 p hpΩ hqWil
  let qj := A0 i j q
  let ql := A0 i l q
  let zj := k5Transition i j z
  have hqj : qj ∈ Wjl := by
    have hr := ((h3par i j l).2.2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) q hqW3).2
    change A i j 0 q ∈ tube (O j l ∩ Q j i) at hr
    rw [hqij] at hr
    exact ⟨hr.1,hr.2.1⟩
  have hql : ql ∈ tube (Opar l i) := by
    have hr := ((hPair i l).2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) q hqWil).2
    change A i l 0 q ∈ tube (Opar l i ∩ Q l i) at hr
    rw [hqil] at hr
    exact ⟨hr.1,hr.2.1⟩
  obtain ⟨_,hInv,hTri⟩ := hCocycle P a W Bn ha hBn.1 p hpB 0
    (mem_closedBall_self (hα0.le.trans hαB.le))
  have hInv0 : A l i 0 ql = q := by
    have hDom := ((hPair i l).2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) q hqWil).1
    have h := (hInv i l q ⟨hq,hDom⟩).2.1
    change A l i 0 (A i l 0 q) = q at h
    rwa [hqil] at h
  have hJl0 : A0 j l qj = ql := by
    have hijDom := ((h3par i j l).2.2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) q hqW3).1
    have hjlDom := ((hPair j l).2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) qj hqj).1
    have hTarget : A i j 0 q ∈ f1ConicSector ∧ f1PhaseToContact (A i j 0 q) ∈ (Bn.ray p 0).2.1 j l := by
      rw [hqij]
      exact ⟨hqj.1,hjlDom⟩
    have ht := (hTri i j l q ⟨hq,hijDom⟩ hTarget).2
    change A j l 0 (A i j 0 q) = A i l 0 q at ht
    rw [hqij,hqil] at ht
    exact ((hPair j l).2.2.2.1 p hpΩ hqj).symm.trans ht
  have hlGood : A0 l i ql ∈ f1ConicSector := by
    have h := (hPar l i).2.2.2.2.1 p hpΩ hql
    change A l i 0 ql = A0 l i ql at h
    rw [hInv0] at h
    exact h ▸ hq
  have hzj0 : f1PhaseToContact qj = zj := by
    let t := (k5Multiplier i j z)⁻¹ * q.2 0
    have hp0 : ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := hqj.1
    rw [hqz] at hp0
    have he : qj = f1ContactToPhase zj t := by
      change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
        ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
      rw [hqz]
    have ht : t ≠ 0 := hp0
    rw [he]
    funext m
    fin_cases m
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hCoreJL : CompactModelSkyOverlap j l zj := by
    let chart := fun b : Bool => if b then l else j
    have hz := (hCore.2 Bool i chart).2 z ⟨hzj.1,fun b => by cases b <;> assumption⟩ false true
    exact hz.1
  let T₀ := {v ∈ f1ConicSector | A0 l i v ∈ f1ConicSector}
  let T := T₀ ∩ U₃
  have hT₀ : IsOpen T₀ ∧ f1IsConic T₀ := by
    have hS : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
      have ht := tubeOpen univ isOpen_univ
      have he : tube univ = f1ConicSector := by ext v; simp [tube]
      change (IsOpen (tube univ) ∧ f1IsConic (tube univ)) at ht
      rwa [he] at ht
    constructor
    · rw [isOpen_iff_mem_nhds]
      intro v hv
      have hNear : ∀ᶠ w in 𝓝 v, w ∈ f1ConicSector := hS.1.mem_nhds hv.1
      exact hNear.and ((hGood.2.2 l i v hv.1 hv.2).2.eventually (hS.1.mem_nhds hv.2))
    · intro v hv b hb
      refine ⟨hS.2 v hv.1 b hb,?_⟩
      have he : A0 l i (v.1,b • v.2) = ((A0 l i v).1,b • (A0 l i v).2) :=
        hGood.2.1 l i v b hb
      rw [he]
      exact hS.2 _ hv.2 b hb
  have hT : IsOpen T ∧ f1IsConic T :=
    ⟨hT₀.1.inter ho₃,fun v hv b hb => ⟨hT₀.2 v hv.1 b hb,hc₃ v hv.2 b hb⟩⟩
  have hqT : ql ∈ T := ⟨⟨hql.1,hlGood⟩,hq₃⟩
  have hEdgeJL : EqOn (A j l 0) (A0 j l) Wjl := (hPair j l).2.2.2.1 p hpΩ
  have hEdgeIL : EqOn (A i l 0) (A0 i l) Wil := (hPair i l).2.2.2.1 p hpΩ
  have hEdgeIJ : EqOn (A i j 0) (A0 i j) W3 := (h3par i j l).2.2.2.2.1 p hpΩ
  have chooseDirected (i j : K5Chart) (hne : i ≠ j) (z : P9Pt)
      (hz : CompactModelSkyOverlap i j z) (q : F1PhasePt)
      (hq : q ∈ f1ConicSector) (hqz : f1PhaseToContact q = z)
      (U₀ W₀ : Set F1PhasePt) (hoU₀ : IsOpen U₀) (hcU₀ : f1IsConic U₀) (hsU₀ : U₀ ⊆ f1ConicSector)
      (hoW₀ : IsOpen W₀) (hcW₀ : f1IsConic W₀) (hsW₀ : W₀ ⊆ f1ConicSector)
      (hqU₀ : q ∈ U₀) (hwW₀ : A0 i j q ∈ W₀) :
      ∃ (U : Set F1PhasePt) (X : F1JetSym N),
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧
        MapsTo (A0 i j) U W₀ ∧ f1IsLocalOpMap W₀ U (r i j) (fun f v => f (R i j v)) ∧
        ComesFrom i j z q U X ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X)) ∧ f1JetInIdeal N U X ∧
        f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X) ∧
        ∀ v ∈ U, AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A i j x.1 x.2) (0,v) ∧
          ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 W₀ (f1JetCoeff N n Q)) →
          f1JetPrincipal N 0 (f1FiniteOverlapMap N (r i j) X 0 Q) v =
            jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
              ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A i j ε v)) := by
    classical
    by_cases hInd : P.independent i j
    · obtain ⟨U,W,Ut,Wt,X,hoU,hcU,hU,hoW,hcW,hW,hoUt,hcUt,hqUt,hUt,_,_,_,_,
        hMap,_,hLoc,_,hA,_,hXA,hXI,hXS,_,_,_,hX,_,hInvWin,_,_,hTest,_⟩ :=
        hI i j z hInd hz q hq hqz U₀ W₀ hoU₀ hcU₀ hsU₀ hoW₀ hcW₀ hsW₀ hqU₀ hwW₀
      have hL := selectedTriple_local_restrict hUt hW hoUt hcUt hoW hcW
        (fun _ _ _ => rfl) hLoc
      obtain ⟨D₁,D₂,s₁,s₂,hD₁,hD₂,hW₁,hW₂⟩ := hInvWin
      have hWin : Windows i j z Ut :=
        ⟨D₁,D₂,s₁,s₂,hUt.trans hD₁,fun _ hv => hD₂ (hMap (hUt hv)),
          ⟨hW₁.1,hW₁.2.1,hW₁.2.2.1,hW₁.2.2.2.1,hW₁.2.2.2.2.1,hW₁.2.2.2.2.2.1,hW₁.2.2.2.2.2.2.1⟩,
          hW₂.1,hW₂.2.1,hW₂.2.2.1,hW₂.2.2.2.1,hW₂.2.2.2.2.1,hW₂.2.2.2.2.2.1,hW₂.2.2.2.2.2.2.1⟩
      refine ⟨Ut,X,hoUt,hcUt,hqUt,hUt.trans hU,fun _ h => hW (hMap (hUt h)),hL,
        Or.inl ⟨hInd,(fun d v hv => hX d v (hUt hv)),hWin⟩,
        fun n hn => selectedTriple_analytic_mono hoUt hcUt hUt (hXA n hn),
        fun d v hv => hXI d v (hUt hv),fun d v hv => hXS d v (hUt hv),?_⟩
      intro v hv
      exact ⟨hA v hv,fun Q hQ => hTest Q (fun n hn => selectedTriple_analytic_mono hoW hcW hW (hQ n hn)) v hv⟩
    · have hOpp : P.independent j i := (hFR.1.1.1.2.2.1 j i hne.symm).mpr hInd
      let zj := k5Transition i j z
      let qj := A0 i j q
      obtain ⟨hzj,hqj,hqjz,hInv⟩ := fixedOppositeRay hFlat i j hz hq hqz
      have hAt : A0 j i qj = q := hInv
      have hqOpp : A0 j i qj ∈ U₀ := hAt.symm ▸ hqU₀
      obtain ⟨W,U,Wt,Ut,Y,hoW,hcW,hW,hoU,hcU,hU,hoWt,hcWt,hqWt,hWt,hoUt,hcUt,hqUt,hUt,
        hMapF,hMap,_,hLoc,_,hA,hYA,hYI,_,hXA,hXI,hXS,hY,_,hInvWin,_,_,_,hTest⟩ :=
        hI j i zj hOpp hzj qj hqj hqjz W₀ U₀ hoW₀ hcW₀ hsW₀ hoU₀ hcU₀ hsU₀ hwW₀ hqOpp
      let X := f1JetNeg N (f1JetExtend N (r i j) Y)
      have hqUt' : q ∈ Ut := hAt ▸ hqUt
      have hL := selectedTriple_local_restrict hUt hW hoUt hcUt hoW hcW
        (fun _ _ _ => rfl) hLoc
      obtain ⟨D₁,D₂,s₁,s₂,hD₁,hD₂,hW₁,hW₂⟩ := hInvWin
      have hWin : Windows j i zj W :=
        ⟨D₁,D₂,s₁,s₂,hD₁,fun _ hv => hD₂ (hMapF hv),
          ⟨hW₁.1,hW₁.2.1,hW₁.2.2.1,hW₁.2.2.2.1,hW₁.2.2.2.2.1,hW₁.2.2.2.2.2.1,hW₁.2.2.2.2.2.2.1⟩,
          hW₂.1,hW₂.2.1,hW₂.2.2.1,hW₂.2.2.2.1,hW₂.2.2.2.2.1,hW₂.2.2.2.2.2.1,hW₂.2.2.2.2.2.2.1⟩
      refine ⟨Ut,X,hoUt,hcUt,hqUt',hUt.trans hU,fun _ h => hW (hMap (hUt h)),hL,
        Or.inr ⟨hOpp,W,Y,hoW,hcW,hWt hqWt,rfl,hY,hYA,hYI,hWin⟩,
        fun n hn => selectedTriple_analytic_mono hoUt hcUt hUt (hXA n hn),
        fun d v hv => hXI d v (hUt hv),fun d v hv => hXS d v (hUt hv),?_⟩
      intro v hv
      exact ⟨hA v hv,fun Q hQ => hTest Q (fun n hn => selectedTriple_analytic_mono hoW hcW hW (hQ n hn)) v hv⟩
  obtain ⟨M,Bjl,hoM,hcM,hqM,hM,hA0Tl,hLjl,hOrigJL,hAJL,hIJL,hSJL,hTestM⟩ :=
    chooseDirected j l hjl zj hCoreJL qj hqj.1 hzj0 (Wjl ∩ U₂) T
      ((tubeOpen _ (hPair j l).1).1.inter ho₂)
      (fun v hv b hb => ⟨(tubeOpen _ (hPair j l).1).2 v hv.1 b hb,hc₂ v hv.2 b hb⟩)
      (fun _ h => h.1.1)
      hT.1 hT.2 (fun _ h => h.1.1) ⟨hqj,hq₂⟩ (show A0 j l qj ∈ T by rwa [hJl0])
  obtain ⟨Uil',Bil,hoUil',hcUil',hqUil',hUil',hA0Til,hLil',hOrigIL,hAIL',hIIL',hSIL',hTestL⟩ :=
    chooseDirected i l hil z hzl q hq hqz (Wil ∩ U₁) T
      ((tubeOpen _ (hPair i l).1).1.inter ho₁)
      (fun v hv b hb => ⟨(tubeOpen _ (hPair i l).1).2 v hv.1 b hb,hc₁ v hv.2 b hb⟩)
      (fun _ h => h.1.1)
      hT.1 hT.2 (fun _ h => h.1.1) ⟨hqWil,hq₁⟩ hqT
  let U₀ := W3 ∩ Uil'
  have hU₀ : IsOpen U₀ ∧ f1IsConic U₀ := by
    have h3 := tubeOpen _ (h3par i j l).1
    exact ⟨h3.1.inter hoUil',fun w hw b hb => ⟨h3.2 _ hw.1 b hb,hcUil' _ hw.2 b hb⟩⟩
  obtain ⟨U,Bij,hoU,hcU,hqU,hU,hA0M,hLij,hOrigIJ,hAIJ,hIIJ,hSIJ,hTestU⟩ :=
    chooseDirected i j hij z hzj q hq hqz U₀ M hU₀.1 hU₀.2 (fun _ h => h.1.1)
      hoM hcM (fun _ h => (hM h).1.1) ⟨hqW3,hqUil'⟩ hqM
  have hU3 : U ⊆ W3 := fun v hv => (hU hv).1
  have hUIl' : U ⊆ Uil' := fun v hv => (hU hv).2
  have hA0Ti : MapsTo (A0 i l) U T := fun v hv => hA0Til (hUIl' hv)
  have hUS : U ⊆ f1ConicSector := fun _ h => (hU3 h).1
  have hMS : M ⊆ f1ConicSector := fun _ h => (hM h).1.1
  have hTS : T ⊆ f1ConicSector := fun _ h => h.1.1
  have phaseEq {U' V' : Set F1PhasePt} (i j : K5Chart) (hu : U' ⊆ f1ConicSector)
      (hv : V' ⊆ f1ConicSector) (hMap : MapsTo (A0 i j) U' V') :
      EqOn (R i j) (A0 i j) U' :=
    fun v hv' => hReference i j v (hu hv') (hGood.2.2 i j v (hu hv') (hv (hMap hv'))).1
  have heIJ := phaseEq i j hUS hMS hA0M
  have heIL := phaseEq i l hUS hTS hA0Ti
  have hLil := selectedTriple_local_restrict hUIl' (Subset.rfl : T ⊆ T) hoU hcU hT.1 hT.2
    (fun _ _ _ => rfl) hLil'
  have hSector : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
    have ht := tubeOpen univ isOpen_univ
    have he : tube univ = f1ConicSector := by ext v; simp [tube]
    change (IsOpen (tube univ) ∧ f1IsConic (tube univ)) at ht
    rwa [he] at ht
  have hRliEq := phaseEq l i hTS (Subset.rfl : f1ConicSector ⊆ f1ConicSector)
    (show MapsTo (A0 l i) T f1ConicSector from fun _ h => h.1.2)
  have hLli : f1IsLocalOpMap f1ConicSector T (r l i) (fun f q => f (R l i q)) :=
    (hRef.2.1 l i f1ConicSector T hSector.1 hT.1 hSector.2 hT.2 Subset.rfl
      (fun v hv => by
        change R l i v ∈ f1ConicSector
        rw [hRliEq hv]
        exact hv.1.2)
      (fun v hv hn => (hGood.2.2 l i v hv.1.1 hv.1.2).1.1 hn)).1
  have hChart : ∀ v ∈ U, R i l v ∈ T ∧
      (i.1 ≠ j.1 ∨ j.1 ≠ l.1 ∨ i.1 ≠ l.1 → v.1 2 ≠ 0) := by
    intro v hv
    refine ⟨?_,?_⟩
    · rw [heIL hv]
      exact hA0Ti hv
    · have hPi := (hGood.2.2 i j v (hUS hv) (hMS (hA0M hv))).1.1
      have hPi' := (hGood.2.2 i l v (hUS hv) (hTS (hA0Ti hv))).1.1
      rintro (hn | hn | hn)
      · exact hPi hn
      · by_cases hSame : i.1 = j.1
        · exact hPi' (hSame.symm ▸ hn)
        · exact hPi hSame
      · exact hPi' hn
  have hPath (v : F1PhasePt) (hv : v ∈ U) :
      A i j 0 v ∈ M ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A i j x.1 x.2) (0,v) ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A j l x.1 x.2) (0,A i j 0 v) ∧
      A i l 0 v ∈ T ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 Bn.Tc ∧
        f1PhaseToContact v ∈ (Bn.ray p ε).2.1 i j ∧ A i j ε v ∈ f1ConicSector ∧
        f1PhaseToContact (A i j ε v) ∈ (Bn.ray p ε).2.1 j l := by
    have hvM : A i j 0 v ∈ M := by
      have he : A i j 0 v = A0 i j v := (h3par i j l).2.2.2.2.1 p hpΩ (hU3 hv)
      rw [he]
      exact hA0M hv
    have hvT : A i l 0 v ∈ T := by
      have he : A i l 0 v = A0 i l v := (hPair i l).2.2.2.1 p hpΩ (hUil' (hUIl' hv)).1
      rw [he]
      exact hA0Ti hv
    refine ⟨hvM,(hTestU v hv).1,(hTestM _ hvM).1,hvT,?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hα0] with ε hε
    have hij := (h3par i j l).2.2.2.2.2 p hpΩ ε hε v (hU3 hv)
    have hjl := (hPair j l).2.2.2.2 p hpΩ ε hε (A i j ε v) ⟨hij.2.1,hij.2.2.1⟩
    exact ⟨closedBall_subset_closedBall hαB.le hε,hij.1,hij.2.1,hjl.1⟩
  have hAIL : ∀ m ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N m Bil) :=
    fun m hm => selectedTriple_analytic_mono hoU hcU hUIl' (hAIL' m hm)
  have hNorm := hTriple P a W Bn p N i j l U M T Bij Bjl Bil ha hBn.1 hpB
    hoU hcU hUS hoM hcM hMS hT.1 hT.2 hTS hLij hLjl hLil hLli hChart
    hAIJ hIIJ hSIJ hAJL hIJL hSJL
    hAIL (fun d v hv => hIIL' d v (hUIl' hv)) (fun d v hv => hSIL' d v (hUIl' hv))
    hPath (fun Q hQ v hv => (hTestU v hv).2 Q hQ)
    (fun Q hQ v hv => (hTestM v hv).2 Q hQ)
    (fun Q hQ v hv => (hTestL v (hUIl' hv)).2 Q hQ)
  have hOrigIL' : ComesFrom i l z q U Bil := by
    rcases hOrigIL with hF | hR
    · obtain ⟨D₁,D₂,s₁,s₂,hD₁,hD₂,hA₁,hA₂⟩ := hF.2.2
      exact Or.inl ⟨hF.1,(fun d v hv => hF.2.1 d v (hUIl' hv)),
        D₁,D₂,s₁,s₂,hUIl'.trans hD₁,(fun _ hv => hD₂ (hUIl' hv)),hA₁,hA₂⟩
    · exact Or.inr hR
  exact ⟨U,M,T,Bij,Bjl,Bil,hoU,hcU,hqU,hoM,hcM,(heIJ hqU).symm ▸ hqM,
    hT.1,hT.2,(heIL hqU).symm ▸ hqT,
    (fun _ hv => (hUil' (hUIl' hv)).2),(fun _ hv => (hM hv).2),(fun _ hv => hv.2),
    hUS,hMS,hTS,hLij,hLjl,hLil,hPath,
    hOrigIJ,hOrigJL,hOrigIL',hAIJ,hAJL,hAIL,hIIJ,hIJL,(fun d v hv => hIIL' d v (hUIl' hv)),
    hSIJ,hSJL,(fun d v hv => hSIL' d v (hUIl' hv)),
    fun Q hQ v hv => (hTestU v hv).2 Q hQ,fun Q hQ v hv => (hTestM v hv).2 Q hQ,
    fun Q hQ v hv => (hTestL v (hUIl' hv)).2 Q hQ,hNorm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
