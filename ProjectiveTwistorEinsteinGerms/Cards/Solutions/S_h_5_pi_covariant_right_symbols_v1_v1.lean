module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_right_symbols_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_base_functions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_laurent_kernel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum_generators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem toFormal {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) (P : F1DropSym) (hP : h5DropFormal m U P) :
    f1ZIsFormalAnalytic m U (f1OfDrop m P) := by
  refine ⟨hU,hC,?_,?_⟩
  · intro d hd q _
    exact ite_eq_right (not_le.mpr hd)
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1OfDrop m P)) r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece (f1ToDrop m (f1OfDrop m P)) r)
    rw [f1ToOfDrop]
    exact hP r

private theorem reflDrops (U : Set F1PhasePt) (k : ℕ) (P : F1DropSym) :
    h5DropAgree U k P P := fun _ _ _ _ => rfl

private theorem symmDrops {U : Set F1PhasePt} {k : ℕ} {P Q : F1DropSym}
    (h : h5DropAgree U k P Q) : h5DropAgree U k Q P :=
  fun j hj _ hq => (h j hj hq).symm

private theorem transDrops {U : Set F1PhasePt} {k : ℕ} {P Q R : F1DropSym}
    (h : h5DropAgree U k P Q) (g : h5DropAgree U k Q R) : h5DropAgree U k P R :=
  fun j hj _ hq => (h j hj hq).trans (g j hj hq)

private theorem addDrops {U : Set F1PhasePt} {k : ℕ} {P Q R S : F1DropSym}
    (h : h5DropAgree U k P Q) (g : h5DropAgree U k R S) : h5DropAgree U k (P+R) (Q+S) := by
  intro j hj q hq
  exact congrArg₂ (·+·) (h j hj hq) (g j hj hq)

private theorem addFormal {U : Set F1PhasePt} {n : ℤ} {P Q : F1DropSym}
    (h : h5DropFormal n U P) (g : h5DropFormal n U Q) : h5DropFormal n U (P+Q) := by
  intro r
  refine ⟨fun q hq => ((h r).1 q hq).add ((g r).1 q hq),?_⟩
  intro q hq c hc
  change f1Piece P r (q.1,c • q.2) + f1Piece Q r (q.1,c • q.2) =
    c^(n-(r : ℤ)) * (f1Piece P r q + f1Piece Q r q)
  rw [(h r).2 q hq c hc,(g r).2 q hq c hc,mul_add]

private theorem addRight (cal : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (m n : ℤ) (P Q R : F1DropSym)
    (hQ : h5DropFormal n U Q) (hR : h5DropFormal n U R) (k : ℕ) :
    h5DropAgree U k (f1DropProd P (Q+R)) (f1DropProd P Q + f1DropProd P R) := by
  intro j _ q hq
  have op := cal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht : f1ToDrop n (f1ZAdd (f1OfDrop n Q) (f1OfDrop n R)) = Q+R := by
    change f1ToDrop n (f1OfDrop n Q) + f1ToDrop n (f1OfDrop n R) = _
    rw [f1ToOfDrop,f1ToOfDrop]
  have hA : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n (f1OfDrop n Q)) r) U := by
    rw [f1ToOfDrop]
    exact fun r => (hQ r).1
  have hB : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n (f1OfDrop n R)) r) U := by
    rw [f1ToOfDrop]
    exact fun r => (hR r).1
  have h := op m n U hU (f1OfDrop m P) (f1OfDrop n Q) (f1OfDrop n R)
    hA hB (m+n-(j : ℤ)) q hq
  have hl : m+n-(j : ℤ) ≤ m+n := by omega
  have hj : (m+n-(m+n-(j : ℤ))).toNat = j := by omega
  simp only [f1ZProd,ht,f1ToOfDrop,f1ZAdd,f1OfDrop,ite_eq_left hl,hj] at h
  exact h

private theorem momentDrop (mom : T_h_5_pi_reference_momentum_generators_v1)
    (ker : T_h_5_pi_reference_laurent_kernel_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hC : f1IsConic U) (i : Fin 3) : h5PiCovariantRight U 1 (h5MomentumSymbol i) := by
  refine ⟨ker.1 U i, ?_⟩
  intro m P hp k j _ q hq
  have e : f1ToDrop 1 (f1ZCoordP i) = h5MomentumSymbol i := by
    rw [f1ZCoordP,f1ToOfDrop]
    rfl
  have h := mom U m (f1OfDrop m P) i (toFormal hU hC m P hp) (m+1-(j : ℤ)) q hq
  have hl : m+1-(j : ℤ) ≤ m+1 := by omega
  have hj : (m+1-(m+1-(j : ℤ))).toNat = j := by omega
  simp only [f1ZProd,h5PiRefOp,e,f1ToOfDrop,f1OfDrop,ite_eq_left hl,hj] at h
  exact h

theorem S_h_5_pi_covariant_right_symbols_v1_v1
    (cal : T_f_1_local_model_v1)
    (formal : T_h_5_termwise_drop_calculus_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1)
    (base : T_h_5_pi_reference_base_functions_v1)
    (ker : T_h_5_pi_reference_laurent_kernel_v1)
    (mom : T_h_5_pi_reference_momentum_generators_v1) : T_h_5_pi_covariant_right_symbols_v1 := by
  intro U hU hC hN
  let U' := h5PiAdjDom U
  obtain ⟨hU',hC',localRef,formalRef,_,addRef⟩ := ref U hU hC
  obtain ⟨localProd,_,prod,_,assoc,unit,_⟩ := formal U hU hC
  obtain ⟨localProd',_,_,_,assoc',unit',_⟩ := formal U' hU' hC'
  have gen := momentDrop mom ker hU hC
  refine ⟨?_, gen, ?_, ?_, ?_⟩
  · intro b hb
    refine ⟨?_,?_⟩
    · intro r
      by_cases hr : r = 0
      · subst r
        change AnalyticOnNhd ℂ (fun q : F1PhasePt => b q.1) U ∧
          f1IsHomog (0-(0 : ℤ)) U (fun q : F1PhasePt => b q.1)
        exact ⟨hb,fun q _ c _ => by simp⟩
      · have e : f1Piece (h5BaseSymbol b) r = fun _ => 0 := by
          funext q; simp [f1Piece,h5BaseSymbol,f1DropQ0,hr]
        rw [e]
        exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => (mul_zero _).symm⟩
    · intro m P hP k
      rw [add_zero,base.2.1]
      exact base.2.2.2 U hU hC m P b hP hb k
  · let V := h5LaurentSymbol false (-1)
    let A := h5LaurentSymbol false 1
    let V' := h5PiRefDrop (-1) V
    let A' := h5PiRefDrop 1 A
    have hA : A = h5MomentumSymbol 0 := ker.2.2.2.2.2
    have p0 : ∀ q ∈ U, h5LaurentMomentum false q ≠ 0 := fun q hq => hN hq
    have p0' : ∀ q ∈ U', h5LaurentMomentum true q ≠ 0 := fun q hq => hN hq.2
    have v : h5DropFormal (-1) U V := ker.2.1 U false (-1) p0
    have a : h5DropFormal 1 U A := by rw [hA]; exact (gen 0).1
    have v' := formalRef (-1) V v
    have a' := formalRef 1 A a
    have pos : h5PiCovariantRight U 1 A := by rw [hA]; exact gen 0
    refine ⟨v,?_⟩
    intro m P hp k
    let F := h5PiRefDrop (m+(-1)) (f1DropProd P V)
    let T := h5PiRefDrop m P
    have hF := formalRef _ _ (prod m (-1) P V hp v)
    have srcInv : h5DropAgree U k (f1DropProd V A) f1DropOne := by
      have h := ker.2.2.2.1 U false (-1) 1 k p0
      rw [show (-1 : ℤ)+1=0 by norm_num,ker.2.2.2.2.1] at h
      exact h
    have tgtInv : h5DropAgree U' k (f1DropProd A' V') f1DropOne := by
      have h := ker.2.2.2.1 U' true 1 (-1) k p0'
      rw [show (1 : ℤ)+(-1)=0 by norm_num,ker.2.2.2.2.1] at h
      rw [show A' = h5LaurentSymbol true 1 from ker.2.2.1 1,
        show V' = h5LaurentSymbol true (-1) from ker.2.2.1 (-1)]
      exact h
    have src : h5DropAgree U k (f1DropProd (f1DropProd P V) A) P :=
      transDrops (assoc m (-1) 1 P V A hp v a k)
        (transDrops (localProd k P P _ _ (reflDrops U k P) srcInv) (unit m P hp k).2.1)
    have q := pos.2 (m+(-1)) (f1DropProd P V) (prod m (-1) P V hp v) k
    rw [show m+(-1)+1=m by omega] at q
    have tgt : h5DropAgree U' k T (f1DropProd F A') :=
      transDrops (localRef m k _ _ (symmDrops src)) q
    exact transDrops (symmDrops (unit' _ F hF k).2.1)
      (transDrops (localProd' k F F _ _ (reflDrops U' k F) (symmDrops tgtInv))
        (transDrops (symmDrops (assoc' _ 1 (-1) F A' V' hF a' v' k))
          (localProd' k _ T V' V' (symmDrops tgt) (reflDrops U' k V'))))
  · intro a b P Q hp hq
    refine ⟨prod a b P Q hp.1 hq.1,?_⟩
    intro m R hr k
    let Rp := h5PiRefDrop m R
    let Pp := h5PiRefDrop a P
    let Qp := h5PiRefDrop b Q
    have ms : m+(a+b) = (m+a)+b := by omega
    have hs := hq.2 (m+a) (f1DropProd R P) (prod m a R P hr hp.1) k
    rw [← ms] at hs
    exact transDrops (localRef _ k _ _ (symmDrops (assoc m a b R P Q hr hp.1 hq.1 k)))
      (transDrops hs
        (transDrops (localProd' k _ _ Qp Qp (hp.2 m R hr k) (reflDrops U' k Qp))
          (transDrops (assoc' m a b Rp Pp Qp
            (formalRef m R hr) (formalRef a P hp.1) (formalRef b Q hq.1) k)
            (localProd' k Rp Rp _ _ (reflDrops U' k Rp) (symmDrops (hq.2 a P hp.1 k))))))
  · intro n P Q hp hq
    refine ⟨addFormal hp.1 hq.1,?_⟩
    intro m R hr k
    let Rp := h5PiRefDrop m R
    let Pp := h5PiRefDrop n P
    let Qp := h5PiRefDrop n Q
    exact transDrops (localRef _ k _ _ (addRight cal hU m n R P Q hp.1 hq.1 k))
      (transDrops (addRef _ _ _ (prod m n R P hr hp.1) (prod m n R Q hr hq.1) k)
        (transDrops (addDrops (hp.2 m R hr k) (hq.2 m R hr k))
          (transDrops (symmDrops (addRight cal hU' m n Rp Pp Qp
            (formalRef n P hp.1) (formalRef n Q hq.1) k))
            (localProd' k Rp Rp _ _ (reflDrops U' k Rp)
              (symmDrops (addRef n P Q hp.1 hq.1 k))))))

end ProjectiveTwistorEinsteinGerms.Cards
end
