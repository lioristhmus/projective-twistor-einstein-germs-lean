module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_product_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_right_symbols_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_drop_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_jet_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_drop_jet_locality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem covSum {ι : Type} {U : Set F1PhasePt} {n : ℤ}
    (zero : h5PiCovariantRight U n 0)
    (add : ∀ P Q, h5PiCovariantRight U n P → h5PiCovariantRight U n Q →
      h5PiCovariantRight U n (P+Q))
    {s : Finset ι} {F : ι → F1DropSym}
    (h : ∀ i ∈ s, h5PiCovariantRight U n (F i)) : h5PiCovariantRight U n (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem assembled (cov : T_h_5_pi_covariant_right_symbols_v1)
    (shift : T_h_5_pi_drop_shift_v1) (rep : T_h_5_pi_covariant_jet_representatives_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (hN : U ⊆ f1ConicSector)
    (n : ℤ) (Q : F1DropSym) (hQ : h5DropFormal n U Q) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ U) :
    ∃ R, h5PiCovariantRight U n R ∧ h5DropJetEq k q Q R := by
  have w (i : Fin (k+1)) := rep U hU hC hN q hq (n-(i.val : ℤ)) (k-i.val)
    (f1Piece Q i.val) (hQ i.val).1 (hQ i.val).2
  choose G covG jetG using w
  let r (i : Fin (k+1)) := h5DropShift i.val (f1DropQ0 (G i))
  let R := ∑ i : Fin (k+1), r i
  have p (i : Fin (k+1)) : h5PiCovariantRight U n (r i) := by
    simpa only [sub_add_cancel] using shift.2.2.1 U (n-(i.val : ℤ)) i.val _ (covG i)
  refine ⟨R,covSum (shift.2.2.2 U n) ((cov U hU hC hN).2.2.2.2 n) (fun i _ => p i),?_⟩
  intro j hj
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have e : f1Piece R j = G i := by
    funext u
    simp only [R,f1Piece,Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [r,i,h5DropShift,f1DropQ0]
    · intro l _ h
      have ne : l.val ≠ j := fun he => h (Fin.ext he)
      have sub : l.val ≤ j → j - l.val ≠ 0 := by omega
      by_cases hl : l.val ≤ j
      · simp [r,h5DropShift,f1DropQ0,hl,sub hl]
      · simp [r,h5DropShift,hl]
    · simp
  rw [e]
  exact jetG i

private theorem dropProduct (jet : T_h_5_finite_analytic_jets_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1) (cov : T_h_5_pi_covariant_right_symbols_v1)
    (shift : T_h_5_pi_drop_shift_v1) (rep : T_h_5_pi_covariant_jet_representatives_v1)
    (loc : T_h_5_pi_drop_jet_locality_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (hN : U ⊆ f1ConicSector)
    (m n : ℤ) (P Q : F1DropSym)
    (hP : h5DropFormal m U P) (hQ : h5DropFormal n U Q) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    f1Piece (h5PiRefDrop (m+n) (f1DropProd P Q)) k q =
      f1Piece (f1DropProd (h5PiRefDrop m P) (h5PiRefDrop n Q)) k q := by
  obtain ⟨R,hR,hQR⟩ := assembled cov shift rep hU hC hN n Q hQ k hq.2
  have L := loc.1 k (h5PiRefPhase q) P Q R (fun r _ => (hP r).1 _ hq.2) hQR
  have hL := loc.2 k q (m+n) _ _ hq.1 L k (Nat.le_refl _)
  have hRP := (ref U hU hC).2.2.2.1 m P hP
  have hT := loc.2 k q n Q R hq.1 hQR
  have hRight := loc.1 k q (h5PiRefDrop m P) _ _ (fun r _ => (hRP r).1 q hq)
    hT k (Nat.le_refl _)
  calc
    _ = _ := (jet F1PhasePt ℂ ℂ).1 _ _ _ _ hL
    _ = _ := hR.2 m P hP k k (Nat.le_refl _) hq
    _ = _ := ((jet F1PhasePt ℂ ℂ).1 _ _ _ _ hRight).symm

theorem S_h_5_pi_reference_product_v1_v1 (jet : T_h_5_finite_analytic_jets_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1) (cov : T_h_5_pi_covariant_right_symbols_v1)
    (shift : T_h_5_pi_drop_shift_v1) (rep : T_h_5_pi_covariant_jet_representatives_v1)
    (loc : T_h_5_pi_drop_jet_locality_v1) : T_h_5_pi_reference_product_v1 := by
  intro U m n P Q hp hq d q h
  by_cases hd : d ≤ m+n
  · let U' := U ∩ f1ConicSector
    have hS : IsOpen f1ConicSector := by
      have hCont : Continuous (fun q : F1PhasePt => q.2 0) :=
        ((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous
      have hZero : IsOpen {p : ℂ | p ≠ 0} := isOpen_ne
      exact hZero.preimage hCont
    have hC : f1IsConic U' := by
      intro u hu c hc
      exact ⟨hp.2.1 u hu.1 c hc,mul_ne_zero hc hu.2⟩
    have hP : h5DropFormal m U' (f1ToDrop m P) :=
      fun r => ⟨fun u hu => (hp.2.2.2 r).1 u hu.1,
        fun u hu c hc => (hp.2.2.2 r).2 u hu.1 c hc⟩
    have hQ : h5DropFormal n U' (f1ToDrop n Q) :=
      fun r => ⟨fun u hu => (hq.2.2.2 r).1 u hu.1,
        fun u hu c hc => (hq.2.2.2 r).2 u hu.1 c hc⟩
    have hq' : q ∈ h5PiAdjDom U' := ⟨h.1,h.2.1,h.2.2⟩
    unfold h5PiRefOp f1ZProd
    simp only [f1ToOfDrop,f1OfDrop,ite_eq_left hd]
    exact dropProduct jet ref cov shift rep loc (hp.1.inter hS) hC (fun _ ht => ht.2)
      m n _ _ hP hQ ((m+n-d).toNat) hq'
  · simp [h5PiRefOp,f1ZProd,f1OfDrop,hd]

end ProjectiveTwistorEinsteinGerms.Cards
end
