module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_raw_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_gevrey_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_product_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_adjoint_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private def zeta : F1PhasePt → ℂ := fun q => q.1 2
private abbrev dx := f1DP 2

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem analyticZeta (q : F1PhasePt) : AnalyticAt ℂ zeta q :=
  ((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q


private theorem analyticRef {q : F1PhasePt} (hz : zeta q ≠ 0) :
    AnalyticAt ℂ h5PiRefPhase q := by
  have y (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have p (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have h₁ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).1) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 0).div (y 2) hz
    · exact (y 1).div (y 2) hz
    · exact (y 2).inv hz
  have h₂ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).2) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 2).mul (p 0)
    · exact (y 2).mul (p 1)
    · exact (y 2).neg.mul (((y 0).mul (p 0)).add ((y 1).mul (p 1)) |>.add ((y 2).mul (p 2)))
  exact h₁.prod h₂

private def paramDir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E × F1PhasePt → ℂ) (x : E × F1PhasePt) : ℂ :=
  fderiv ℂ F x (0,h5PiTraceDirection)

private theorem paramDirAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × F1PhasePt → ℂ} {x : E × F1PhasePt} (h : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (paramDir F) x :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,h5PiTraceDirection) : E × F1PhasePt)).analyticAt _).comp h.fderiv

private theorem iterParamAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × F1PhasePt → ℂ} {x : E × F1PhasePt} (h : AnalyticAt ℂ F x) (k : ℕ) :
    AnalyticAt ℂ (paramDir^[k] F) x := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact paramDirAnalytic ih

private theorem derivativeSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × F1PhasePt → ℂ} {x : E × F1PhasePt} (h : AnalyticAt ℂ F x) :
    dx (fun q => F (x.1,q)) x.2 = paramDir F x := by
  let L := (0 : F1PhasePt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F1PhasePt)
  have hL := (L.hasFDerivAt (x := x.2)).const_add (x.1,0)
  have he : (fun q : F1PhasePt => (x.1,0) + L q) = fun q => (x.1,q) := by
    funext q
    ext <;> simp [L]
  rw [he] at hL
  have hf' : HasFDerivAt F (fderiv ℂ F x) ((fun q => (x.1,q)) x.2) := h.differentiableAt.hasFDerivAt
  have f := congrArg (fun D : F1PhasePt →L[ℂ] ℂ => D h5PiTraceDirection) (hf'.comp x.2 hL).fderiv
  change dx (fun q => F (x.1,q)) x.2 = paramDir F x at f
  exact f

private theorem iterSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hU : IsOpen U) {F : E × F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ F (Ω ×ˢ U)) {μ : E} (hμ : μ ∈ Ω) (k : ℕ) :
    Set.EqOn (dx^[k] (fun q => F (μ,q))) (fun q => paramDir^[k] F (μ,q)) U := by
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    have ev : (dx^[k] (fun z => F (μ,z))) =ᶠ[𝓝 q] (fun z => paramDir^[k] F (μ,z)) :=
      Filter.eventually_of_mem (hU.mem_nhds hq) ih
    rw [Function.iterate_succ_apply']
    have ed := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L h5PiTraceDirection) ev.fderiv_eq
    change fderiv ℂ (dx^[k] (fun z => F (μ,z))) q h5PiTraceDirection = _
    rw [ed]
    change dx (fun t => paramDir^[k] F (μ,t)) q = paramDir^[k+1] F (μ,q)
    rw [Function.iterate_succ_apply']
    exact derivativeSlice (iterParamAnalytic (hf (μ,q) ⟨hμ,hq⟩) k)

private theorem sumAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ℕ) {F : ℕ → E × F1PhasePt → ℂ} {x : E × F1PhasePt}
    (h : ∀ i ∈ s, AnalyticAt ℂ (F i) x) : AnalyticAt ℂ (fun z => ∑ i ∈ s, F i z) x := by
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem familyDropHolomorphy {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U V : Set F1PhasePt} (hU : IsOpen U) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hm : ∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U)
    (m : ℤ) (P : E → F1DropSym) (k : ℕ)
    (hp : ∀ r, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1Piece (P x.1) r x.2) (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1Piece (h5PiRefDrop m (P x.1)) k x.2) (Ω ×ˢ V) := by
  let F := fun r (x : E × F1PhasePt) => f1Piece (P x.1) r x.2
  let M := fun x : E × F1PhasePt => (x.1,h5PiRefPhase x.2)
  let g := fun r (x : E × F1PhasePt) => (-x.2.1 2)^(k-r) *
    h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) * paramDir^[k-r] (F r) (M x)
  intro x hx
  have hxU := hm x.2 hx.2
  have haM : AnalyticAt ℂ M x :=
    (ContinuousLinearMap.fst ℂ E F1PhasePt).analyticAt x |>.prod
      ((analyticRef hxU.1).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x))
  have haζ := (analyticZeta x.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x)
  have hA : AnalyticAt ℂ (fun z => ∑ r ∈ Finset.range (k+1), g r z) x := by
    apply sumAnalytic
    intro r _
    exact ((haζ.neg.pow (k-r)).mul analyticAt_const).mul
      ((iterParamAnalytic (hp r (M x) ⟨hx.1,hxU.2⟩) (k-r)).comp haM)
  refine hA.congr ?_
  filter_upwards [(hΩ.prod hV).mem_nhds hx] with z hz
  have hu := (hm z.2 hz.2).2
  unfold f1Piece h5PiRefDrop
  refine Finset.sum_congr rfl fun r _ => ?_
  have e := iterSlice hU (hp r) hz.1 (k-r) hu
  exact congrArg (fun a : ℂ => (-z.2.1 2)^(k-r) *
    h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) * a) e.symm

private theorem formalOfAnalytic {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (h : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.1⟩

private theorem sliceFormal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set F1PhasePt} {Ω : Set E} {m : ℤ} {P : E → F1ZSym}
    (hp : f4FamilyIsFormalAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsFormalAnalytic m U (P μ) := by
  refine ⟨hp.2.1,hp.2.2.1,hp.2.2.2.1 μ hμ,?_⟩
  intro r
  refine ⟨fun q hq => ?_,(hp.2.2.2.2 r).2 μ hμ⟩
  exact ((hp.2.2.2.2 r).1 (μ,q) ⟨hμ,hq⟩).comp (analyticAt_const.prod analyticAt_id)

private theorem constFamily {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ => P) := by
  refine ⟨⟨isOpen_univ,hP.2.1,hP.2.2.1,fun _ _ => hP.1,?_⟩,?_⟩
  · intro r
    refine ⟨fun x hx => ?_,fun _ _ => (hP.2.2.2.1 r).2⟩
    exact ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
  · intro S K _ _ hK hKU
    obtain ⟨M,A,hM,hA,hb⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M,A,hM,hA,fun _ _ => ⟨hM,hA,hb⟩⟩

private theorem restrictEq {U V : Set F1PhasePt}
    (hs : V ⊆ U) {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hs hq)

private theorem eqTrans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h : f1ZEqOn U P Q) (g : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h d q hq).trans (g d q hq)

private theorem eqSymm {U : Set F1PhasePt} {P Q : F1ZSym}
    (h : f1ZEqOn U P Q) : f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private theorem f1EqDrop {U : Set F1PhasePt} {P Q : F1ZSym} (m : ℤ) (k : ℕ)
    (h : f1ZEqOn U P Q) : h5DropAgree U k (f1ToDrop m P) (f1ToDrop m Q) :=
  fun r _ q hq => h (m-(r : ℤ)) q hq

private theorem formalOfDrop {U : Set F1PhasePt} {m : ℤ} {P : F1DropSym}
    (hU : IsOpen U) (hC : f1IsConic U) (hP : h5DropFormal m U P) :
    f1ZIsFormalAnalytic m U (f1OfDrop m P) := by
  refine ⟨hU,hC,fun d hd q _ => ?_,?_⟩
  · exact ite_eq_right (not_le.mpr hd)
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1OfDrop m P)) r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece (f1ToDrop m (f1OfDrop m P)) r)
    rw [f1ToOfDrop]
    exact hP r

private theorem productEq {U : Set F1PhasePt} (calculus : T_h_5_termwise_drop_calculus_v1)
    (hU : IsOpen U) (hc : f1IsConic U) (m n : ℤ) {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn U P P') (hQ : f1ZEqOn U Q Q') :
    f1ZEqOn U (f1ZProd m n P Q) (f1ZProd m n P' Q') := by
  intro d q hq
  by_cases hd : d ≤ m+n
  · simp only [f1ZProd,f1OfDrop,ite_eq_left hd]
    let k := (m+n-d).toNat
    exact (calculus U hU hc).1 k _ _ _ _ (f1EqDrop m k hP) (f1EqDrop n k hQ) k le_rfl hq
  · simp [f1ZProd,f1OfDrop,hd]

private theorem adjEq {U : Set F1PhasePt} (calculus : T_h_5_termwise_drop_calculus_v1)
    (hU : IsOpen U) (hc : f1IsConic U) (m : ℤ) {P P' : F1ZSym}
    (hP : f1ZEqOn U P P') : f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m P') := by
  intro d q hq
  by_cases hd : d ≤ m
  · simp only [f1ZAdjoint,f1OfDrop,ite_eq_left hd]
    let k := (m-d).toNat
    exact (calculus U hU hc).2.1 k _ _ (f1EqDrop m k hP) k le_rfl hq
  · simp [f1ZAdjoint,f1OfDrop,hd]

private theorem rawFamily (raw : T_h_5_pi_raw_reference_v1)
    (gev : T_h_5_pi_reference_gevrey_v1) (ref : T_h_5_pi_formal_symbol_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Set F1PhasePt} {Ω : Set E} {m : ℤ} {P : E → F1ZSym}
    (hV : IsOpen V) (hc : f1IsConic V)
    (hm : ∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U)
    (hp : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω V (fun μ => h5PiRefRaw (P μ)) := by
  have hs {μ : E} (hμ : μ ∈ Ω) : f1ZIsFormalAnalytic m U (P μ) := sliceFormal hp.1 hμ
  have ha {μ : E} (hμ : μ ∈ Ω) : f1ZEqOn V (h5PiRefRaw (P μ)) (h5PiRefOp m (P μ)) :=
    restrictEq (fun q hq => (hm q hq).2) (raw.2.2.2 U m (P μ) (hs hμ))
  have hh {μ : E} (hμ : μ ∈ Ω) : h5DropFormal m (h5PiAdjDom U)
      (h5PiRefDrop m (f1ToDrop m (P μ))) :=
    (ref U hp.1.2.1 hp.1.2.2.1).2.2.2.1 m _ (hs hμ).2.2.2
  refine ⟨⟨hp.1.1,hV,hc,?_,?_⟩,?_⟩
  · intro μ hμ d hd q hq
    change h5PiRefRaw (P μ) d q.1 q.2 = 0
    rw [ha hμ d q hq]
    simp [h5PiRefOp,f1OfDrop,not_le.mpr hd]
  · intro r
    refine ⟨?_,?_⟩
    · have hA := familyDropHolomorphy hp.1.2.1 hp.1.1 hV hm m
        (fun μ => f1ToDrop m (P μ)) r (fun j => (hp.1.2.2.2.2 j).1)
      intro x hx
      refine (hA x hx).congr ?_
      filter_upwards [(hp.1.1.prod hV).mem_nhds hx] with z hz
      rw [ha hz.1 (m-(r : ℤ)) z.2 hz.2]
      have h := congrFun (congrFun (congrFun
        (f1ToOfDrop m (h5PiRefDrop m (f1ToDrop m (P z.1)))) r) z.2.1) z.2.2
      exact h.symm
    · intro μ hμ q hq c hC
      rw [show f1ZPiece (h5PiRefRaw (P μ)) (m-(r : ℤ)) (q.1,c • q.2) =
          f1ZPiece (h5PiRefOp m (P μ)) (m-(r : ℤ)) (q.1,c • q.2) from ha hμ _ _ (hc q hq c hC)]
      rw [show f1ZPiece (h5PiRefRaw (P μ)) (m-(r : ℤ)) q =
          f1ZPiece (h5PiRefOp m (P μ)) (m-(r : ℤ)) q from ha hμ _ _ hq]
      change f1Piece (f1ToDrop m (h5PiRefOp m (P μ))) r (q.1,c • q.2) =
        c^(m-(r : ℤ)) * f1Piece (f1ToDrop m (h5PiRefOp m (P μ))) r q
      simp only [h5PiRefOp,f1ToOfDrop]
      exact (hh hμ r).2 q (hm q hq) c hC
  · intro S K hS hSΩ hK hKV
    obtain ⟨M,A,hM,hA,h⟩ := gev E Ω U V m P hp hm S K hS hSΩ hK hKV
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r q hq => ?_⟩⟩
    have hqV := hKV hq
    change ‖h5PiRefRaw (P μ) (m-(r : ℤ)) q.1 q.2‖ ≤ _
    rw [ha (hSΩ hμ) _ q hqV]
    exact (h μ hμ).2.2 r q hq

private theorem rawSymbol (raw : T_h_5_pi_raw_reference_v1)
    (gev : T_h_5_pi_reference_gevrey_v1) (ref : T_h_5_pi_formal_symbol_calculus_v1)
    {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hV : IsOpen V) (hc : f1IsConic V) (hm : ∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U)
    (hp : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V (h5PiRefRaw P) := by
  have hr := rawFamily raw gev ref hV hc hm (constFamily hp)
  have hf := sliceFormal hr.1 (μ := (0 : ℂ)) (Set.mem_univ _)
  refine ⟨hf.2.2.1,hV,hc,hf.2.2.2,?_⟩
  intro K hK hKV
  obtain ⟨M,A,_,_,h⟩ := hr.2 ({0} : Set ℂ) K isCompact_singleton (Set.subset_univ _) hK hKV
  exact ⟨M,A,h _ (Set.mem_singleton _)⟩

private theorem oneFormal {U : Set F1PhasePt} (hU : IsOpen U) (hc : f1IsConic U) :
    f1ZIsFormalAnalytic 0 U f1ZOne := by
  apply formalOfDrop hU hc
  intro r
  by_cases hr : r = 0
  · subst r
    exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => by simp [f1Piece,f1DropOne]⟩
  · have h0 : f1Piece f1DropOne r = fun _ => (0 : ℂ) :=
      funext fun _ => by simp [f1Piece,f1DropOne,hr]
    rw [h0]
    exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => by simp⟩

private theorem dxConst (n : ℕ) (c : ℂ) :
    dx^[n] (fun _ : F1PhasePt => c) = fun _ => if n = 0 then c else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext q
    simp [f1DP]

private theorem oneRef (q : F1PhasePt) (d : ℤ) :
    h5PiRefOp 0 f1ZOne d q.1 q.2 = f1ZOne d q.1 q.2 := by
  unfold h5PiRefOp f1ZOne
  rw [f1ToOfDrop]
  by_cases hd : d ≤ 0
  · simp only [f1OfDrop,ite_eq_left hd]
    let k := (0-d).toNat
    change h5PiRefDrop 0 f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2
    by_cases hk : k=0
    · simp [hk,h5PiRefDrop,f1Piece,f1DropOne,h5PiBinom]
    · have hconst (r : ℕ) : f1Piece f1DropOne r = fun _ => if r=0 then 1 else 0 := rfl
      unfold h5PiRefDrop
      rw [Finset.sum_eq_zero]
      · simp [f1DropOne,hk]
      · intro r hr
        rw [hconst,dxConst]
        by_cases hr' : r=0
        · subst r
          simp [hk]
        · simp [hr']
  · simp [f1OfDrop,hd]

private theorem topRef (m : ℤ) (P : F1ZSym) (q : F1PhasePt) :
    f1Principal m (h5PiRefOp m P) q = f1Principal m P (h5PiRefPhase q) := by
  simp [f1Principal,h5PiRefOp,f1OfDrop,h5PiRefDrop,f1ToDrop,f1Piece,h5PiBinom]

theorem S_h_5_pi_reference_analytic_v1_v1 (raw : T_h_5_pi_raw_reference_v1)
    (gev : T_h_5_pi_reference_gevrey_v1) (ref : T_h_5_pi_formal_symbol_calculus_v1)
    (calculus : T_h_5_termwise_drop_calculus_v1) (prod : T_h_5_pi_reference_product_v1)
    (adj : T_h_5_pi_reference_adjoint_v1) : T_h_5_pi_reference_analytic_v1 := by
  intro U V hU hV hcU hcV hm
  have hs : V ⊆ {q | h5PiRefPhase q ∈ U} := fun q hq => (hm q hq).2.1
  have hd : ∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U :=
    fun q hq => ⟨(hm q hq).1,(hm q hq).2.1⟩
  have agree {m : ℤ} {P : F1ZSym} (h : f1ZIsFormalAnalytic m U P) :
      f1ZEqOn V (h5PiRefRaw P) (h5PiRefOp m P) := restrictEq hs (raw.2.2.2 U m P h)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro P Q h
    exact restrictEq hs (raw.2.2.1 U hU P Q h)
  · intro d q hq
    exact (agree (oneFormal hU hcU) d q hq).trans (oneRef q d)
  · intro P Q d q _
    rw [raw.1 P Q]
  · intro c P d q _
    rw [raw.2.1 c P]
  · intro m P hp
    exact ⟨rawSymbol raw gev ref hV hcV hd hp,fun q hq =>
      (agree (formalOfAnalytic hp) m q hq).trans (topRef m P q)⟩
  · intro m n P Q hp hq
    have hAP := formalOfAnalytic hp
    have hAQ := formalOfAnalytic hq
    have hprod := formalOfDrop hU hcU ((calculus U hU hcU).2.2.1 m n _ _ hAP.2.2.2 hAQ.2.2.2)
    exact eqTrans (agree hprod) (eqTrans
      (restrictEq (fun q hq => hm q hq) (prod U m n P Q hAP hAQ))
      (productEq calculus hV hcV m n (eqSymm (agree hAP)) (eqSymm (agree hAQ))))
  · intro m P hp
    have hAP := formalOfAnalytic hp
    have hAdj := formalOfDrop hU hcU ((calculus U hU hcU).2.2.2.1 m _ hAP.2.2.2)
    exact eqTrans (agree hAdj) (eqTrans (eqSymm (restrictEq hd (adj U m P hAP)))
      (adjEq calculus hV hcV m (eqSymm (agree hAP))))
  · intro E _ _ Ω m P hp
    exact rawFamily raw gev ref hV hcV hd hp

end ProjectiveTwistorEinsteinGerms.Cards
end
