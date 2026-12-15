module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_laurent_polynomials_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_right_symbols_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_laurent_kernel_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators Topology
open Filter Set

private theorem dYMom (i : Fin 3) (g : F1Coord → ℂ) :
    f1DY i (fun q => g q.2) = fun _ => 0 := by
  funext q
  let v : F1PhasePt := (Pi.single i 1,0)
  by_cases hd : DifferentiableAt ℂ (fun q : F1PhasePt => g q.2) q
  · have hv : HasDerivAt (fun c : ℂ => q+c • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add q)
    have hp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hd.hasFDerivAt hv (by simp)
    have hc : HasDerivAt (fun c : ℂ => g (q+c • v).2) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (g q.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun c => by simp [v])
    exact hp.unique hc
  · simp [f1DY,fderiv_zero_of_not_differentiableAt hd]

private theorem iterMomY (i : Fin 3) (j : ℕ) (g : F1Coord → ℂ) :
    (f1DY i)^[j] (fun q => g q.2) = (fun q => (if j=0 then g else fun _ => 0) q.2) := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [Function.iterate_succ_apply,dYMom]
    have h : f1DY i (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := dYMom i (fun _ => 0)
    rw [Function.iterate_fixed h]
    simp

private theorem iterYMom (α : Fin 3 → ℕ) (g : F1Coord → ℂ) :
    f1IterY α (fun q => g q.2) =
      fun q => (if α 0=0 ∧ α 1=0 ∧ α 2=0 then g else fun _ => 0) q.2 := by
  unfold f1IterY
  rw [iterMomY,iterMomY,iterMomY]
  split_ifs <;> simp_all

private theorem sumMom (l : ℕ) (f : F1PhasePt → ℂ) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1MultiSum l (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q *
      f1IterY α (fun u => g u.2) q) = if l=0 then f q * g q.2 else 0 := by
  by_cases hl : l=0
  · subst l
    simp [f1MultiSum,f1IterP,f1IterY,f1MultiFact]
  · rw [ite_eq_right hl]
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun d hd => ?_
    let α : Fin 3 → ℕ := ![a,d,l-a-d]
    have hn : ¬(α 0=0 ∧ α 1=0 ∧ α 2=0) := by
      change ¬(a=0 ∧ d=0 ∧ l-a-d=0)
      omega
    change _ * f1IterY α (fun u => g u.2) q = 0
    rw [iterYMom,ite_eq_right hn]
    exact mul_zero _

private theorem iterPZero (α : Fin 3 → ℕ) : f1IterP α (fun _ => 0) = fun _ => 0 := by
  have h (i : Fin 3) : f1DP i (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := by
    funext q; simp [f1DP]
  simp only [f1IterP,Function.iterate_fixed (h 0),Function.iterate_fixed (h 1),
    Function.iterate_fixed (h 2)]

private theorem iterYZero (α : Fin 3 → ℕ) : f1IterY α (fun _ => 0) = fun _ => 0 := by
  have h (i : Fin 3) : f1DY i (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := dYMom i (fun _ => 0)
  simp only [f1IterY,Function.iterate_fixed (h 0),Function.iterate_fixed (h 1),
    Function.iterate_fixed (h 2)]

private theorem pureProd (f : F1PhasePt → ℂ) (g : F1Coord → ℂ) :
    f1DropProd (f1DropQ0 f) (f1DropQ0 fun u => g u.2) =
      f1DropQ0 (fun q => f q * g q.2) := by
  funext k y p
  let q : F1PhasePt := (y,p)
  unfold f1DropProd
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [Finset.sum_eq_single 0]
    · change f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q *
          f1IterY α (fun u => g u.2) q) = _
      rw [sumMom]
      rfl
    · intro r _ hr
      have e : f1Piece (f1DropQ0 fun u => g u.2) r = fun _ => 0 := by
        funext q; simp [f1Piece,f1DropQ0,hr]
      simp [e,f1MultiSum,iterYZero]
    · simp
  · intro r _ hr
    have e : f1Piece (f1DropQ0 f) r = fun _ => 0 := by
      funext q; simp [f1Piece,f1DropQ0,hr]
    simp [e,f1MultiSum,iterPZero]
  · simp

private theorem q0Add (f g : F1PhasePt → ℂ) :
    f1DropQ0 f + f1DropQ0 g = f1DropQ0 (fun q => f q + g q) := by
  funext r y p
  change (if r=0 then f (y,p) else 0)+(if r=0 then g (y,p) else 0) =
    if r=0 then f (y,p)+g (y,p) else 0
  split <;> simp

private theorem covCongr (formal : T_h_5_termwise_drop_calculus_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (n : ℤ) {Q R : F1DropSym}
    (hQ : h5PiCovariantRight U n Q) (hR : h5DropFormal n U R)
    (h : ∀ k, h5DropAgree U k Q R) : h5PiCovariantRight U n R := by
  refine ⟨hR,?_⟩
  intro m P hp k j hj q hq
  have l := (ref U hU hC).2.2.1
  have loc := (formal U hU hC).1
  have loc' := (formal _ (ref U hU hC).1 (ref U hU hC).2.1).1
  have e := l (m+n) k _ _ (loc k P P Q R (fun _ _ _ _ => rfl) (h k)) j hj hq
  exact (e.symm.trans (hQ.2 m P hp k j hj hq)).trans
    (loc' k (h5PiRefDrop m P) (h5PiRefDrop m P) (h5PiRefDrop n Q) (h5PiRefDrop n R)
      (fun _ _ _ _ => rfl) (l n k Q R (h k)) j hj hq)

theorem S_h_5_pi_laurent_polynomials_v1_v1
    (formal : T_h_5_termwise_drop_calculus_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1)
    (cov : T_h_5_pi_covariant_right_symbols_v1)
    (ker : T_h_5_pi_reference_laurent_kernel_v1) : T_h_5_pi_laurent_polynomials_v1 := by
  intro U hU hC hp0 b hb e ι s J c
  obtain ⟨base,mom,inv,prod,add⟩ := cov U hU hC hp0
  have one : h5PiCovariantRight U 0 (f1DropQ0 fun _ => 1) :=
    base (fun _ => 1) (fun _ _ => analyticAt_const)
  have l1 : h5PiCovariantRight U 1 (h5LaurentSymbol false 1) := by
    rw [ker.2.2.2.2.2]
    exact mom 0
  have l0 : h5PiCovariantRight U 0 (h5LaurentSymbol false 0) := by
    rw [ker.2.2.2.2.1]
    exact one
  have laurProd (a b : ℤ) (ha : h5PiCovariantRight U a (h5LaurentSymbol false a))
      (hb : h5PiCovariantRight U b (h5LaurentSymbol false b)) :
      h5PiCovariantRight U (a+b) (h5LaurentSymbol false (a+b)) :=
    covCongr formal ref hU hC (a+b) (prod a b _ _ ha hb)
      (ker.2.1 U false (a+b) (fun q h => hp0 h))
      (fun k => ker.2.2.2.1 U false a b k (fun q h => hp0 h))
  have pos (j : ℕ) : h5PiCovariantRight U (j : ℤ) (h5LaurentSymbol false (j : ℤ)) := by
    induction j with
    | zero => exact l0
    | succ j ih => exact laurProd (j : ℤ) 1 ih l1
  have neg (j : ℕ) : h5PiCovariantRight U (-(j : ℤ)) (h5LaurentSymbol false (-(j : ℤ))) := by
    induction j with
    | zero => simpa only [Nat.cast_zero,neg_zero] using l0
    | succ j ih =>
      have h := laurProd (-(j : ℤ)) (-1) ih inv
      rwa [show -(j : ℤ)+(-1) = -((j+1 : ℕ) : ℤ) by omega] at h
  have le : h5PiCovariantRight U e (h5LaurentSymbol false e) := by
    cases e with
    | ofNat j => exact pos j
    | negSucc j => exact neg (j+1)
  have angle (i : Fin 3) (a : ℂ) :
      h5PiCovariantRight U 0 (f1DropQ0 fun q => q.2 i / q.2 0 - a) := by
    have h := prod 1 (-1) _ _ (mom i) inv
    change h5PiCovariantRight U (1+(-1)) (f1DropProd
      (f1DropQ0 fun u => u.2 i) (f1DropQ0 fun u => u.2 0 ^ (-1 : ℤ))) at h
    rw [pureProd (fun u => u.2 i) (fun p => p 0^(-1 : ℤ)),
      show (1 : ℤ)+(-1)=0 by norm_num] at h
    have h' := add 0 _ _ h (base (fun _ => -a) (fun _ _ => analyticAt_const))
    change h5PiCovariantRight U 0
      ((f1DropQ0 fun q => q.2 i * q.2 0 ^ (-1 : ℤ)) + f1DropQ0 fun _ => -a) at h'
    rw [q0Add] at h'
    simpa only [zpow_neg_one,div_eq_mul_inv,sub_eq_add_neg] using h'
  have angles : h5PiCovariantRight U 0 (f1DropQ0 fun q =>
      ∏ a ∈ s, (q.2 (J a) / q.2 0 - c a)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using one
    | insert a s ha hs =>
      have h := prod 0 0 _ _ (angle (J a) (c a)) hs
      rw [pureProd (fun q => q.2 (J a)/q.2 0-c a)
        (fun p => ∏ j ∈ s, (p (J j)/p 0-c j)),add_zero] at h
      simpa only [Finset.prod_insert ha] using h
  have h1 := prod e 0 _ _ le angles
  change h5PiCovariantRight U (e+0) (f1DropProd
    (f1DropQ0 fun q => q.2 0^e)
    (f1DropQ0 fun q => ∏ a ∈ s, (q.2 (J a) / q.2 0 - c a))) at h1
  rw [pureProd (fun q => q.2 0^e) (fun p => ∏ a ∈ s, (p (J a)/p 0-c a)),add_zero] at h1
  have h2 := prod 0 e _ _ (base b hb) h1
  change h5PiCovariantRight U (0+e) (f1DropProd (f1DropQ0 fun q => b q.1)
    (f1DropQ0 fun q => q.2 0^e * ∏ a ∈ s, (q.2 (J a) / q.2 0 - c a))) at h2
  rw [pureProd (fun q => b q.1) (fun p => p 0^e * ∏ a ∈ s, (p (J a)/p 0-c a)),zero_add] at h2
  exact h2

end ProjectiveTwistorEinsteinGerms.Cards
end
