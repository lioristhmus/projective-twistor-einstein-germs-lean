module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_base_functions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators Topology
open Filter Set

private def pd (i : Fin 3) : F1PhasePt := (0,Pi.single i 1)
private abbrev dx := f1DP 2

private theorem analyticDp {f : F1PhasePt → ℂ} {q : F1PhasePt} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (dx f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ (pd 2)).analyticAt _).comp hf.fderiv

private theorem analyticIterDp (n : ℕ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (dx^[n] f) q := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analyticDp ih

private theorem dpCongr (n : ℕ) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (h : f =ᶠ[𝓝 q] g) : dx^[n] f =ᶠ[𝓝 q] dx^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.fderiv.fun_comp fun L => L (pd 2)

private abbrev B (b : F1Coord → ℂ) (q : F1PhasePt) := b q.1
private def yDeriv (i : Fin 3) (b : F1Coord → ℂ) (y : F1Coord) :=
  fderiv ℂ b y (Pi.single i 1)

private theorem nonDiffBase {b : F1Coord → ℂ} {q : F1PhasePt}
    (h : ¬ DifferentiableAt ℂ b q.1) : ¬ DifferentiableAt ℂ (B b) q := by
  intro e
  apply h
  have hs : DifferentiableAt ℂ (fun v : F1Coord => (v,q.2)) q.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have he : DifferentiableAt ℂ ((B b) ∘ fun v : F1Coord => (v,q.2)) q.1 := e.comp q.1 hs
  exact he

private theorem dPBase (i : Fin 3) (b : F1Coord → ℂ) : f1DP i (B b) = fun _ => 0 := by
  funext q
  by_cases h : DifferentiableAt ℂ b q.1
  · change fderiv ℂ (b ∘ Prod.fst) q (pd i) = 0
    rw [fderiv_comp q h (ContinuousLinearMap.fst ℂ F1Coord F1Coord).differentiableAt,
      fderiv_fst]
    simp [pd]
  · unfold f1DP
    rw [fderiv_zero_of_not_differentiableAt (nonDiffBase h)]
    rfl

private theorem dYBase (i : Fin 3) (b : F1Coord → ℂ) :
    f1DY i (B b) = B (yDeriv i b) := by
  funext q
  by_cases h : DifferentiableAt ℂ b q.1
  · change fderiv ℂ (b ∘ Prod.fst) q (Pi.single i 1,0) = _
    rw [fderiv_comp q h (ContinuousLinearMap.fst ℂ F1Coord F1Coord).differentiableAt,
      fderiv_fst]
    rfl
  · unfold f1DY B yDeriv
    rw [fderiv_zero_of_not_differentiableAt (nonDiffBase h),fderiv_zero_of_not_differentiableAt h]
    rfl

private theorem iterDBase (i : Fin 3) (n : ℕ) (b : F1Coord → ℂ) :
    (f1DP i)^[n] (B b) = B (if n=0 then b else fun _ => 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Function.iterate_succ_apply, dPBase]
    have z : f1DP i (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := dPBase i (fun _ => 0)
    rw [Function.iterate_fixed z]
    simp

private theorem iterPBase (α : Fin 3 → ℕ) (b : F1Coord → ℂ) :
    f1IterP α (B b) = B (if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then b else fun _ => 0) := by
  unfold f1IterP
  rw [iterDBase,iterDBase,iterDBase]
  split_ifs <;> simp_all

private theorem iterYBase (α : Fin 3 → ℕ) (b : F1Coord → ℂ) :
    ∃ c, f1IterY α (B b) = B c := by
  have iterDir (i : Fin 3) (n : ℕ) (f : F1Coord → ℂ) :
      (f1DY i)^[n] (B f) = B ((yDeriv i)^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,dYBase]
  unfold f1IterY
  rw [iterDir,iterDir,iterDir]
  exact ⟨_,rfl⟩

private theorem q0BasePiece (b : F1Coord → ℂ) (r : ℕ) :
    f1Piece (h5BaseSymbol b) r = B (if r=0 then b else fun _ => 0) := by
  funext q
  by_cases hr : r=0 <;> simp [h5BaseSymbol,f1Piece,f1DropQ0,hr]

private theorem sumBase (l : ℕ) (b : F1Coord → ℂ) (g : (Fin 3 → ℕ) → ℂ) (q : F1PhasePt) :
    f1MultiSum l (fun α => g α * f1IterP α (B b) q) =
      if l=0 then g ![0,0,0] * b q.1 else 0 := by
  by_cases hl : l=0
  · subst l
    simp [f1MultiSum,f1IterP]
  · rw [ite_eq_right hl]
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun d hd => ?_
    have hn : ¬ (a=0 ∧ d=0 ∧ l-a-d=0) := by simp only [Finset.mem_range] at ha hd; omega
    change g ![a,d,l-a-d] * f1IterP ![a,d,l-a-d] (B b) q = 0
    have hn' : ¬ (![a,d,l-a-d] (0 : Fin 3) = 0 ∧ ![a,d,l-a-d] (1 : Fin 3) = 0 ∧
        ![a,d,l-a-d] (2 : Fin 3) = 0) := hn
    rw [iterPBase,ite_eq_right hn']
    exact mul_zero _

private theorem adjBaseSum (l : ℕ) (b : F1Coord → ℂ) (q : F1PhasePt) :
    f1MultiSum l (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (B b)) q) =
      if l=0 then b q.1 else 0 := by
  by_cases hl : l=0
  · subst l
    simp [f1MultiSum,f1IterP,f1IterY,f1MultiFact]
  · rw [ite_eq_right hl]
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun d hd => ?_
    have hn : ¬ (a=0 ∧ d=0 ∧ l-a-d=0) := by simp only [Finset.mem_range] at ha hd; omega
    obtain ⟨c,hc⟩ := iterYBase ![a,d,l-a-d] b
    change _ * f1IterP ![a,d,l-a-d] (f1IterY ![a,d,l-a-d] (B b)) q = 0
    have hn' : ¬ (![a,d,l-a-d] (0 : Fin 3) = 0 ∧ ![a,d,l-a-d] (1 : Fin 3) = 0 ∧
        ![a,d,l-a-d] (2 : Fin 3) = 0) := hn
    rw [hc,iterPBase,ite_eq_right hn']
    exact mul_zero _

private theorem adjBase (b : F1Coord → ℂ) : f1DropAdjoint (h5BaseSymbol b) = h5BaseSymbol b := by
  funext k y p
  let q : F1PhasePt := (y,p)
  change (∑ r ∈ Finset.range (k+1), f1MultiSum (k-r) (fun α =>
    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (f1Piece (h5BaseSymbol b) r))) q)) = _
  have e (r : ℕ) : f1NegMom (f1Piece (h5BaseSymbol b) r) =
      B (if r=0 then b else fun _ => 0) := by rw [q0BasePiece]; rfl
  simp_rw [e,adjBaseSum]
  rw [Finset.sum_eq_single 0]
  · by_cases hk : k=0 <;> simp [h5BaseSymbol,f1DropQ0,hk,q]
  · intro r _ hr
    simp [hr]
  · simp

private theorem baseLeft (b : F1Coord → ℂ) (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1Piece (f1DropProd (h5BaseSymbol b) P) k q = b q.1 * f1Piece P k q := by
  unfold f1Piece f1DropProd
  have aux (r s : ℕ) :
    f1MultiSum (k-r-s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (f1Piece (h5BaseSymbol b) r) q * f1IterY α (f1Piece P s) q) =
      if k-r-s=0 then (if r=0 then b q.1 else 0) * f1Piece P s q else 0 := by
    rw [q0BasePiece]
    let g := fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterY α (f1Piece P s) q
    have h := sumBase (k-r-s) (if r=0 then b else fun _ => 0) g q
    have e : (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (B (if r=0 then b else fun _ => 0)) q * f1IterY α (f1Piece P s) q) =
        fun α => g α * f1IterP α (B (if r=0 then b else fun _ => 0)) q := by
      funext α
      dsimp [g]
      ring
    rw [e,h]
    by_cases hl : k-r-s=0 <;> by_cases hr : r=0 <;>
      simp [g,f1MultiFact,f1IterY,mul_comm,hl,hr]
  simp_rw [aux]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, ite_true]
    rw [Finset.sum_eq_single k]
    · simp [f1Piece]
    · intro s hs hn
      simp only [Finset.mem_range] at hs
      rw [ite_eq_right (by omega : ¬ k-s=0)]
    · simp
  · intro r _ hr
    simp [hr]
  · simp

private theorem refBase (b : F1Coord → ℂ) :
    h5PiRefDrop 0 (h5BaseSymbol b) = h5BaseSymbol (h5PiBase b) := by
  funext k y p
  let q : F1PhasePt := (y,p)
  unfold h5PiRefDrop
  simp_rw [q0BasePiece,iterDBase]
  rw [Finset.sum_eq_single 0]
  · by_cases h : k=0 <;> simp [h5BaseSymbol,f1DropQ0,h5PiBase,h,h5PiBinom,h5PiRefPhase]
  · intro r _ hr
    simp [hr]
  · simp

private theorem formalBase (b : F1Coord → ℂ) {U : Set F1PhasePt}
    (hb : AnalyticOnNhd ℂ (B b) U) : h5DropFormal 0 U (h5BaseSymbol b) := by
  intro r
  rw [q0BasePiece]
  by_cases hr : r=0
  · subst r
    exact ⟨hb, fun q _ c _ => by simp⟩
  · rw [ite_eq_right hr]
    exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => (mul_zero _).symm⟩

private theorem dpMulBase (b : F1Coord → ℂ) (n : ℕ) {q : F1PhasePt} {f : F1PhasePt → ℂ}
    (hb : AnalyticAt ℂ (B b) q) (hf : AnalyticAt ℂ f q) :
    dx^[n] (fun u => b u.1 * f u) =ᶠ[𝓝 q] fun u => b u.1 * dx^[n] f u := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine (dpCongr 1 ih).trans ?_
    filter_upwards [hb.eventually_analyticAt,(analyticIterDp n hf).eventually_analyticAt] with u hu hv
    have z : fderiv ℂ (B b) u (pd 2) = 0 := congrFun (dPBase 2 b) u
    change fderiv ℂ (fun w => B b w * dx^[n] f w) u (pd 2) =
      B b u * fderiv ℂ (dx^[n] f) u (pd 2)
    rw [fderiv_fun_mul hu.differentiableAt hv.differentiableAt]
    simp [z]

private theorem refLeft {U : Set F1PhasePt} (m : ℤ) (P : F1DropSym) (b : F1Coord → ℂ)
    (hp : h5DropFormal m U P) (hb : AnalyticOnNhd ℂ (B b) U) (k : ℕ) :
    h5DropAgree (h5PiAdjDom U) k
      (h5PiRefDrop m (f1DropProd (h5BaseSymbol b) P))
      (f1DropProd (h5BaseSymbol (h5PiBase b)) (h5PiRefDrop m P)) := by
  intro j _ q hq
  rw [baseLeft]
  unfold f1Piece h5PiRefDrop
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : f1Piece (f1DropProd (h5BaseSymbol b) P) r = fun u => b u.1 * f1Piece P r u :=
    funext (baseLeft b P r)
  rw [e,(dpMulBase b (j-r) (hb _ hq.2) ((hp r).1 _ hq.2)).eq_of_nhds]
  change _ * (h5PiBase b q.1 * _) = _
  ring

theorem S_h_5_pi_reference_base_functions_v1_v1
    (formal : T_h_5_termwise_drop_calculus_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1) : T_h_5_pi_reference_base_functions_v1 := by
  refine ⟨baseLeft,refBase,adjBase,?_⟩
  intro U hU hC m P b hp hb k
  let U' := h5PiAdjDom U
  let F := h5PiRefDrop m
  let M := h5BaseSymbol b
  let M' := h5BaseSymbol (h5PiBase b)
  have hm : h5DropFormal 0 U M := formalBase b hb
  have ⟨hU',hC',congrRef,formalRef,adjRef,_⟩ := ref U hU hC
  have ⟨_,_,prod,adj,_,_,rev⟩ := formal U hU hC
  have ⟨congrProd',congrAdj',prod',_,_,invol',rev'⟩ := formal U' hU' hC'
  have hm' : h5DropFormal 0 U' M' := by
    rw [show M' = h5PiRefDrop 0 M from (refBase b).symm]
    exact formalRef 0 M hm
  have hp' := formalRef m P hp
  have hl : h5DropFormal m U (f1DropProd P M) := by
    simpa only [add_zero] using prod m 0 P M hp hm
  have R : h5DropFormal m U' (F (f1DropProd P M)) := formalRef m _ hl
  have S : h5DropFormal m U' (f1DropProd (F P) M') := by
    simpa only [add_zero] using prod' m 0 _ _ hp' hm'
  have anti := rev m 0 P M hp hm k
  have anti' := rev' m 0 (F P) M' hp' hm' k
  have e : h5DropAgree U' k (f1DropAdjoint (F (f1DropProd P M)))
      (f1DropAdjoint (f1DropProd (F P) M')) := by
    intro j hj q hq
    calc
      _ = _ := adjRef m _ hl k j hj hq
      _ = _ := congrRef m k _ _ anti j hj hq
      _ = _ := by rw [show f1DropAdjoint M = M from adjBase b]
      _ = _ := refLeft m (f1DropAdjoint P) b (adj m P hp) hb k j hj hq
      _ = _ := congrProd' k M' M' _ _ (fun _ _ _ _ => rfl)
        (fun r hr u hu => (adjRef m P hp k r hr hu).symm) j hj hq
      _ = _ := by rw [show f1DropAdjoint M' = M' from adjBase (h5PiBase b)] at anti'; exact (anti' j hj hq).symm
  intro j hj q hq
  exact (((invol' m _ R k).1 j hj hq).symm.trans (congrAdj' k _ _ e j hj hq)).trans
    ((invol' m _ S k).1 j hj hq)

end ProjectiveTwistorEinsteinGerms.Cards
end
