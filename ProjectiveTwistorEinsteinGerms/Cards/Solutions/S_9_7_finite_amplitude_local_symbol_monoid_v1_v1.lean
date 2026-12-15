module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_amplitude_local_symbol_monoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

private theorem s7CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]; rfl
  rw [hmk]
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k hk => ?_
  have hkn : k < N + 1 := Finset.mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) (WithBot.coe_lt_coe.mpr hkn)

private theorem s7JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s7JetEqOn_iff_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq; unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    have hpoly : coefficientPolynomial N (P d q.1 q.2) = coefficientPolynomial N (Q d q.1 q.2) := by
      ext k
      by_cases hk : k ≤ N
      · exact h k hk d q hq
      · have hdegP : (coefficientPolynomial N (P d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (P d q.1 q.2)
          by_cases hz : coefficientPolynomial N (P d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        have hdegQ : (coefficientPolynomial N (Q d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (Q d q.1 q.2)
          by_cases hz : coefficientPolynomial N (Q d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← coefficientPolynomial_represents N (P d q.1 q.2),
      ← coefficientPolynomial_represents N (Q d q.1 q.2), hpoly]

private theorem adjoint_independent (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P : F1JetSym N} {m m' : ℤ}
    (hmm : m ≤ m') (hP : ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n P)) :
    f1JetEqOn N U (f1JetAdjoint N m' P) (f1JetAdjoint N m P) := by
  refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
  intro n hn d q hq
  unfold f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_ofCoeffs N n hn]
  exact hF1.2.2.2.2.2.2.2.2.2.1.2.1 U ho hc m m' hmm _ (hP n hn).1 d q hq

private theorem adjoint_congr (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P Q : F1JetSym N} (m : ℤ)
    (hPQ : f1JetEqOn N U P Q) :
    f1JetEqOn N U (f1JetAdjoint N m P) (f1JetAdjoint N m Q) := by
  refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
  intro n hn d q hq
  unfold f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_ofCoeffs N n hn]
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc m _ _
    ((s7JetEqOn_iff_coeff N U _ _).mp hPQ n hn) d q hq

private theorem adjoint_involution (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} {P : F1JetSym N} (m : ℤ)
    (hP : ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n P)) :
    f1JetEqOn N U (f1JetAdjoint N m (f1JetAdjoint N m P)) P := by
  refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
  intro n hn d q hq
  have he : f1JetCoeff N n (f1JetAdjoint N m P) = f1ZAdjoint m (f1JetCoeff N n P) := by
    ext e y p
    exact s7JetCoeff_ofCoeffs N n hn _ e y p
  unfold f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N n hn]
  change f1ZAdjoint m (f1JetCoeff N n (f1JetAdjoint N m P)) d q.1 q.2 = _
  rw [he]
  unfold f1ZAdjoint f1OfDrop
  by_cases hd : d ≤ m
  · rw [ite_eq_left hd]
    have hTo : f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m (f1JetCoeff N n P)))) =
        f1DropAdjoint (f1ToDrop m (f1JetCoeff N n P)) := by
      ext n y p
      unfold f1ToDrop f1OfDrop
      rw [ite_eq_left (by omega : m - (n : ℤ) ≤ m),show (m-(m-(n : ℤ))).toNat = n by omega]
    change f1DropAdjoint (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m (f1JetCoeff N n P)))))
      (m-d).toNat q.1 q.2 = _
    rw [hTo]
    have h := (hF1.2.2.1 U m m _ _ (hP n hn).2 (hP n hn).2).2.2.1 (m-d).toNat q hq
    rw [h]
    unfold f1ToDrop
    congr 1
    omega
  · rw [ite_eq_right hd]
    exact ((hP n hn).1 d (by omega) q hq).symm



private abbrev Bounded (N : ℕ) (U : Set F1PhasePt) (m : ℤ) :=
  {P : F1JetSym N // ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n P)}

private abbrev WithBound (N : ℕ) (U : Set F1PhasePt) := Σ m : ℤ, Bounded N U m

private def localSymbolSetoid (N : ℕ) (U : Set F1PhasePt) : Setoid (WithBound N U) where
  r a b := f1JetEqOn N U a.2.1 b.2.1
  iseqv := ⟨fun _ _ _ _ => rfl, fun h d q hq => (h d q hq).symm,
    fun h₁ h₂ d q hq => (h₁ d q hq).trans (h₂ d q hq)⟩

private abbrev LocalSymbol (N : ℕ) (U : Set F1PhasePt) := Quotient (localSymbolSetoid N U)

private def formalProduct (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) (A B : WithBound N U) : WithBound N U :=
  ⟨A.1 + B.1, f1JetProd N A.1 B.1 A.2.1 B.2.1,
    hBCH.1.2.2.2.2.2.2.2.1 N A.1 B.1 U ho hc A.2.1 B.2.1 A.2.2 B.2.2⟩

private theorem formalProduct_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {A A' B B' : WithBound N U}
    (hA : f1JetEqOn N U A.2.1 A'.2.1) (hB : f1JetEqOn N U B.2.1 B'.2.1) :
    f1JetEqOn N U (formalProduct hBCH ho hc A B).2.1 (formalProduct hBCH ho hc A' B').2.1 := by
  let m := max A.1 A'.1
  let n := max B.1 B'.1
  have hl := hBCH.1.2.1 N U ho A.1 m B.1 n (le_max_left _ _) (le_max_left _ _) _ _ A.2.2 B.2.2
  have hr := hBCH.1.2.1 N U ho A'.1 m B'.1 n (le_max_right _ _) (le_max_right _ _) _ _ A'.2.2 B'.2.2
  have he := hBCH.1.1 N U ho m n _ _ _ _ hA hB
  exact fun d q hq => (hl d q hq).symm.trans ((he d q hq).trans (hr d q hq))

@[instance_reducible] private def localMonoid (hBCH : T_f_1_jet_bch_v1) (N : ℕ) {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U)
    (hOne : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n (f1JetOne N))) :
    Monoid (LocalSymbol N U) where
  mul := fun x y => Quotient.map₂ (formalProduct hBCH ho hc)
    (fun A A' hA B B' hB => formalProduct_congr hBCH ho hc (A := A) (A' := A') (B := B) (B' := B') hA hB) x y
  one := Quotient.mk _ ⟨0, f1JetOne N,hOne⟩
  mul_assoc := by
    intro A B C
    induction A using Quotient.inductionOn with
    | h A =>
      induction B using Quotient.inductionOn with
      | h B =>
        induction C using Quotient.inductionOn with
        | h C =>
          apply Quotient.sound
          exact hBCH.1.2.2.1 N U ho hc A.1 B.1 C.1 _ _ _ A.2.2 B.2.2 C.2.2
  one_mul := by
    intro A
    induction A using Quotient.inductionOn with
    | h A =>
      apply Quotient.sound
      exact hBCH.1.2.2.2.1 N U ho hc A.1 A.2.1 A.2.2
  mul_one := by
    intro A
    induction A using Quotient.inductionOn with
    | h A =>
      apply Quotient.sound
      exact hBCH.1.2.2.2.2.1 N U ho hc A.1 A.2.1 A.2.2

private def formalAdjoint (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (A : WithBound N U) : WithBound N U :=
  ⟨A.1, f1JetAdjoint N A.1 A.2.1,hBCH.1.2.2.2.2.2.2.2.2.1 N A.1 U _ A.2.2⟩

private theorem formalAdjoint_congr (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    {A B : WithBound N U} (hAB : f1JetEqOn N U A.2.1 B.2.1) :
    f1JetEqOn N U (formalAdjoint hBCH A).2.1 (formalAdjoint hBCH B).2.1 := by
  let m := max A.1 B.1
  have hl := adjoint_independent hF1 ho hc (m' := m) (le_max_left _ _) A.2.2
  have hr := adjoint_independent hF1 ho hc (m' := m) (le_max_right _ _) B.2.2
  have he := adjoint_congr hF1 ho hc m hAB
  exact fun d q hq => (hl d q hq).symm.trans ((he d q hq).trans (hr d q hq))

private def localAdjoint (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (N : ℕ) {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) : LocalSymbol N U → LocalSymbol N U :=
  Quotient.map (formalAdjoint hBCH)
    (fun A B hAB => formalAdjoint_congr hF1 hBCH ho hc (A := A) (B := B) hAB)

set_option maxHeartbeats 1500000 in
theorem S_9_7_finite_amplitude_local_symbol_monoid_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_finite_amplitude_local_symbol_monoid_v1 := by
  intro N U ho hc Bound
  have hOne := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U ho hc
  let inst : Monoid (LocalSymbol N U) := localMonoid hBCH N ho hc hOne
  let cls (m : ℤ) (P : F1JetSym N) (hP : Bound m P) : LocalSymbol N U := Quotient.mk _ ⟨m,P,hP⟩
  refine ⟨hOne,(fun m n => hBCH.1.2.2.2.2.2.2.2.1 N m n U ho hc),
    (fun m => hBCH.1.2.2.2.2.2.2.2.2.1 N m U),LocalSymbol N U,inst,cls,
    localAdjoint hF1 hBCH N ho hc,rfl,(fun _ _ _ _ _ _ => rfl),(fun _ _ _ _ _ _ => Quotient.eq),
    (fun _ _ _ => rfl),?_,?_⟩
  · intro A B
    induction A using Quotient.inductionOn with
    | h A =>
      induction B using Quotient.inductionOn with
      | h B =>
        apply Quotient.sound
        exact hBCH.1.2.2.2.2.2.2.1 N U ho hc A.1 B.1 _ _ A.2.2 B.2.2
  · intro A
    induction A using Quotient.inductionOn with
    | h A =>
      apply Quotient.sound
      exact adjoint_involution hF1 A.1 A.2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
