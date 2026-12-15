module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_fundamental_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_amplitude_local_symbol_monoid_v1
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

private theorem s7JetCoeff_one (N k : ℕ) (hk : k ≤ N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOne N) d y p = if k = 0 then f1ZOne d y p else 0 := by
  unfold f1JetOne; rw [s7JetCoeff_ofCoeffs N k hk]; split_ifs <;> rfl


private theorem s7JetExtend_laws {N : ℕ} {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ0 : f1IsLocalOpMap D_src D_tgt φ0 E0) :
    (∀ P Q : F1JetSym N, f1JetEqOn N D_src P Q →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q)) ∧
    (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      ∀ r ≤ N, f1ZIsAnalytic m D_tgt (f1JetCoeff N r (f1JetExtend N φ0 P))) ∧
    (∀ (m n : ℤ) (P Q : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      (∀ r ≤ N, f1ZIsAnalytic n D_src (f1JetCoeff N r Q)) →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetProd N m n P Q))
        (f1JetProd N m n (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q))) ∧
    (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetAdjoint N m P))
        (f1JetAdjoint N m (f1JetExtend N φ0 P))) := by
  have hAdd_sum : ∀ (s : Finset ℕ) (F : ℕ → F1ZSym),
      f1ZEqOn D_tgt (φ0 (fun d y p => ∑ a ∈ s, F a d y p))
        (fun d y p => ∑ a ∈ s, φ0 (F a) d y p) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro d q hq
      have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
        have hsm := hφ0.2.2.2.1 0 f1ZOne
        have hz : f1ZEqOn D_src f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
        intro e z hz'; rw [hφ0.1 _ _ hz e z hz', hsm e z hz']; simp [f1ZSmul, f1ZZero]
      change φ0 f1ZZero d q.1 q.2 = 0
      simpa [f1ZZero] using h0 d q hq
    | insert a s ha ih =>
      intro d q hq
      have hEq : (fun e y p => ∑ b ∈ insert a s, F b e y p) = f1ZAdd (F a) (fun e y p => ∑ b ∈ s, F b e y p) := by
        ext e y p; rw [Finset.sum_insert ha]; rfl
      rw [hEq, hφ0.2.2.1 _ _ d q hq]; dsimp only; rw [Finset.sum_insert ha]
      unfold f1ZAdd; rw [ih d q hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q hPQ; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    exact hφ0.1 _ _ ((s7JetEqOn_iff_coeff N D_src P Q).mp hPQ k hk) d q hq
  · intro m P hP r hr
    have hEq : f1JetCoeff N r (f1JetExtend N φ0 P) = φ0 (f1JetCoeff N r P) := by
      ext e y p; unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N r hr]
    rw [hEq]; exact (hφ0.2.2.2.2.1 m _ (hP r hr)).1
  · intro m n P Q hP hQ; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend f1JetProd
    rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    have hIn : f1JetCoeff N k (f1JetOfCoeffs N fun r d' y' p' =>
          ∑ a ∈ Finset.range (r + 1), f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (r - a) Q) d' y' p') =
        fun d' y' p' => ∑ a ∈ Finset.range (k + 1), f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d' y' p' := by
      ext d' y' p'; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [hIn, hAdd_sum (Finset.range (k + 1)) _ d q hq]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hφ0.2.2.2.2.2.1 m n _ _ (hP a (by omega)) (hQ (k - a) (by omega)) d q hq]
    have hEa : f1JetCoeff N a (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r P)) = φ0 (f1JetCoeff N a P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N a (by omega)]
    have hEb : f1JetCoeff N (k - a) (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r Q)) = φ0 (f1JetCoeff N (k - a) Q) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N (k - a) (by omega)]
    rw [hEa, hEb]
  · intro m P hP; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend f1JetAdjoint
    rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    have h1 : f1JetCoeff N k (f1JetOfCoeffs N fun r => f1ZAdjoint m (f1JetCoeff N r P)) = f1ZAdjoint m (f1JetCoeff N k P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N k hk]
    have h2 : f1JetCoeff N k (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r P)) = φ0 (f1JetCoeff N k P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [h1, h2]; exact hφ0.2.2.2.2.2.2 m _ (hP k hk) d q hq


set_option maxHeartbeats 1700000 in
theorem S_9_7_analytic_triple_fundamental_action_v1_v1
    (hMon : T_9_7_finite_amplitude_local_symbol_monoid_v1)
    (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_analytic_triple_fundamental_action_v1 := by
  intro N U M r R A₁ A₂ A₃ P Q X Y C A₂' C_fund ho hc hoM hcM hLoc
    hA₁ hA₂ hA₃ hA₁U hA₂U hA₃U hP hQ hY hC hCfund hApp₂ hApp₁ hApp₃
  obtain ⟨hOne,hProd,hAdj,G,hInst,cls,star,hclsOne,hclsMul,hclsEq,hclsAdj,hStarMul,hStarStar⟩ :=
    hMon N U ho hc
  let _ : Monoid G := hInst
  let P' := f1JetExtend N r P
  let Q' := f1JetExtend N r Q
  have hExt := s7JetExtend_laws (N := N) hLoc
  have hP' := hExt.2.1 0 P hP
  have hQ' := hExt.2.1 0 Q hQ
  have hA₂' := hExt.2.1 N A₂ hA₂
  have hA₂Adj := hBCH.1.2.2.2.2.2.2.2.2.1 N N M A₂ hA₂
  have hA₂P := hBCH.1.2.2.2.2.2.2.2.1 N N 0 M hoM hcM A₂ P hA₂ hP
  have hExtAdj := hExt.2.2.2 N A₂ hA₂
  have hExtOne : f1JetEqOn N U (f1JetExtend N r (f1JetOne N)) (f1JetOne N) := by
    refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
    intro n hn d q hq
    unfold f1JetExtend
    rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_one N n hn]
    have he : f1JetCoeff N n (f1JetOne N) = (if n = 0 then f1ZOne else f1ZZero) := by
      ext d y p
      rw [s7JetCoeff_one N n hn]; split_ifs <;> rfl
    rw [he]
    split_ifs
    · exact hLoc.2.1 d q hq
    · have h : f1ZEqOn M f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero,f1ZSmul]
      rw [hLoc.1 _ _ h d q hq,hLoc.2.2.2.1 0 f1ZOne d q hq]
      simp [f1ZSmul]
  have hQeq : f1JetEqOn N U (f1JetAd N N 0 A₂' (f1JetAdjoint N N A₂') P') Q' := by
    intro d q hq
    have hIn : f1JetEqOn N U (f1JetExtend N r (f1JetProd N N 0 A₂ P)) (f1JetProd N N 0 A₂' P') :=
      hExt.2.2.1 N 0 A₂ P hA₂ hP
    change f1JetProd N ((N : ℤ)+0) N (f1JetProd N N 0 A₂' P') (f1JetAdjoint N N A₂') d q.1 q.2 = _
    rw [← hBCH.1.1 N U ho ((N : ℤ)+0) N _ _ _ _ hIn hExtAdj d q hq,
      ← hExt.2.2.1 ((N : ℤ)+0) N _ _ hA₂P hA₂Adj d q hq]
    exact hExt.1 _ _ hApp₂ d q hq
  have hL₂ : f1JetEqOn N U (f1JetProd N N N (f1JetAdjoint N N A₂') A₂') (f1JetOne N) := by
    intro d q hq
    rw [← hBCH.1.1 N U ho N N _ _ _ _ hExtAdj (fun _ _ _ => rfl) d q hq,
      ← hExt.2.2.1 N N _ _ hA₂Adj hA₂ d q hq,hExt.1 _ _ hA₂U.1 d q hq]
    exact hExtOne d q hq
  have hR₂ : f1JetEqOn N U (f1JetProd N N N A₂' (f1JetAdjoint N N A₂')) (f1JetOne N) := by
    intro d q hq
    rw [← hBCH.1.1 N U ho N N _ _ _ _ (fun _ _ _ => rfl) hExtAdj d q hq,
      ← hExt.2.2.1 N N _ _ hA₂ hA₂Adj d q hq,hExt.1 _ _ hA₂U.2 d q hq]
    exact hExtOne d q hq
  let a := cls N A₁ hA₁
  let b := cls N A₂' hA₂'
  let c := cls N A₃ hA₃
  let w := cls 0 C hC
  let p := cls 0 P' hP'
  let q := cls 0 Q' hQ'
  let y := cls 0 Y hY
  have unitG {A : F1JetSym N} (hA : ∀ n ≤ N, f1ZIsAnalytic N U (f1JetCoeff N n A))
      (hU : f1JetIsUnitary N N U A) :
      star (cls N A hA) * cls N A hA = 1 ∧ cls N A hA * star (cls N A hA) = 1 := by
    rw [hclsAdj, ← hclsMul, ← hclsMul, ← hclsOne]
    exact ⟨(hclsEq _ _ _ _ _ _).mpr hU.1,(hclsEq _ _ _ _ _ _).mpr hU.2⟩
  have hau := unitG hA₁ hA₁U
  have hbu := unitG hA₂' ⟨hL₂,hR₂⟩
  have hcu := unitG hA₃ hA₃U
  have hQG : b * p * star b = q := by
    unfold b p q
    rw [hclsAdj,← hclsMul,← hclsMul]
    exact (hclsEq _ _ _ _ _ _).mpr hQeq
  have hYG : c * p * star c = y := by
    unfold c p y
    rw [hclsAdj,← hclsMul,← hclsMul]
    exact (hclsEq _ _ _ _ _ _).mpr hApp₃
  have hWG : a * b * star c = w := by
    unfold a b c w
    rw [hclsAdj,← hclsMul,← hclsMul]
    exact (hclsEq _ _ _ _ _ _).mpr hCfund
  have hWstar : star w = c * (star b * star a) := by
    rw [← hWG,hStarMul,hStarMul,hStarStar]
  have hwL : star w * w = 1 := calc
    star w * w = (c * ((star b * (star a * a)) * b)) * star c := by
      rw [hWstar,← hWG]
      simp only [mul_assoc]
    _ = 1 := by rw [hau.1,mul_one,hbu.1,mul_one,hcu.2]
  have hwR : w * star w = 1 := calc
    w * star w = (a * (b * ((star c * c) * star b))) * star a := by
      rw [hWstar,← hWG]
      simp only [mul_assoc]
    _ = 1 := by rw [hcu.1,one_mul,hbu.2,mul_one,hau.2]
  have hWact : a * q * star a = w * y * star w := by
    symm
    calc
      w * y * star w =
          a * (b * ((star c * c) * p * (star c * c)) * star b) * star a := by
        rw [hWstar,← hWG,← hYG]
        simp only [mul_assoc]
      _ = a * q * star a := by
        rw [hcu.1,one_mul,mul_one,hQG]
  have hCunit : f1JetIsUnitary N 0 U C := by
    constructor
    · apply (hclsEq _ _ _ _ (hProd 0 0 _ _ (hAdj 0 _ hC) hC) hOne).mp
      rw [hclsMul 0 0 _ _ (hAdj 0 C hC) hC, ← hclsAdj 0 C hC, hclsOne]
      exact hwL
    · apply (hclsEq _ _ _ _ (hProd 0 0 _ _ hC (hAdj 0 _ hC)) hOne).mp
      rw [hclsMul 0 0 _ _ hC (hAdj 0 C hC), ← hclsAdj 0 C hC, hclsOne]
      exact hwR
  refine ⟨hCunit,?_⟩
  have hAct : f1JetEqOn N U (f1JetAd N N 0 A₁ (f1JetAdjoint N N A₁) Q')
      (f1JetAd N 0 0 C (f1JetAdjoint N 0 C) Y) := by
    apply (hclsEq _ _ _ _
      (hProd _ _ _ _ (hProd N 0 _ _ hA₁ hQ') (hAdj N _ hA₁))
      (hProd _ _ _ _ (hProd 0 0 _ _ hC hY) (hAdj 0 _ hC))).mp
    rw [hclsMul ((N : ℤ)+0) N _ _ (hProd N 0 A₁ Q' hA₁ hQ') (hAdj N A₁ hA₁),
      hclsMul ((0 : ℤ)+0) 0 _ _ (hProd 0 0 C Y hC hY) (hAdj 0 C hC),
      hclsMul N 0 A₁ Q' hA₁ hQ', hclsMul 0 0 C Y hC hY,
      ← hclsAdj N A₁ hA₁, ← hclsAdj 0 C hC]
    exact hWact
  exact fun d q hq => (hApp₁ d q hq).symm.trans (hAct d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
