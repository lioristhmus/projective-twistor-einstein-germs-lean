module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_triple_change_normalization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Amplitude
open scoped Topology BigOperators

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

private theorem s7JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  unfold f1JetCoeff f1JetSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

private theorem s7JetCoeff_zero_iff (N : ℕ) (x : Amplitude.JetAlgebra N) :
    x = 0 ↔ ∀ k ≤ N, (coefficientPolynomial N x).coeff k = 0 := by
  constructor
  · intro hx k _; rw [hx, map_zero, Polynomial.coeff_zero]
  · intro h
    have hpoly : coefficientPolynomial N x = 0 := by
      ext k
      by_cases hk : k ≤ N
      · rw [h k hk, Polynomial.coeff_zero]
      · have hdeg : (coefficientPolynomial N x).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N x
          by_cases hz : coefficientPolynomial N x = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
    rw [← coefficientPolynomial_represents N x, hpoly, map_zero]

private theorem s7JetCoeff_one_iff (N : ℕ) (x : Amplitude.JetAlgebra N) :
    x = 1 ↔ ∀ k ≤ N, (coefficientPolynomial N x).coeff k = if k = 0 then 1 else 0 := by
  have h1 : (1 : Amplitude.JetAlgebra N) = ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℂ) else 0) • parameter N ^ k := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  constructor
  · intro hx k hk
    rw [hx, h1, s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · intro h
    have hsub : x - 1 = 0 := by
      rw [s7JetCoeff_zero_iff]
      intro k hk
      rw [map_sub, Polynomial.coeff_sub, h k hk]
      have hc1 : (coefficientPolynomial N (1 : Amplitude.JetAlgebra N)).coeff k = if k = 0 then 1 else 0 := by
        rw [h1, s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      rw [hc1, sub_self]
    exact sub_eq_zero.mp hsub


/-- Factorial shift budget `(r + k)! ≤ k! * 2^(r + k) * r!`. -/

private theorem unit_top_prod (N : ℕ) {U : Set F1PhasePt} {A B : F1JetSym N}
    (hA : ∀ q ∈ U, A 0 q.1 q.2 = 1) (hB : ∀ q ∈ U, B 0 q.1 q.2 = 1) :
    ∀ q ∈ U, f1JetProd N 0 0 A B 0 q.1 q.2 = 1 := by
  intro q hq
  rw [s7JetCoeff_one_iff]
  intro n hn
  change f1JetCoeff N n (f1JetProd N 0 0 A B) 0 q.1 q.2 = _
  unfold f1JetProd
  rw [s7JetCoeff_ofCoeffs N n hn]
  have hP (X Y : F1ZSym) : f1ZProd 0 0 X Y 0 q.1 q.2 = X 0 q.1 q.2 * Y 0 q.1 q.2 := by
    simp [f1ZProd,f1OfDrop,f1DropProd,f1MultiSum,f1MultiFact,f1IterP,f1IterY,f1Piece,f1ToDrop]
  have hA' (n : ℕ) (hn : n ≤ N) : f1JetCoeff N n A 0 q.1 q.2 = if n = 0 then 1 else 0 :=
    (s7JetCoeff_one_iff N (A 0 q.1 q.2)).mp (hA q hq) n hn
  have hB' (n : ℕ) (hn : n ≤ N) : f1JetCoeff N n B 0 q.1 q.2 = if n = 0 then 1 else 0 :=
    (s7JetCoeff_one_iff N (B 0 q.1 q.2)).mp (hB q hq) n hn
  simp_rw [hP]
  by_cases h0 : n = 0
  · subst n
    rw [Finset.sum_range_one,Nat.sub_zero,hA' 0 (Nat.zero_le N),hB' 0 (Nat.zero_le N)]
    simp
  · rw [ite_eq_right h0]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hA' k (by omega), hB' (n-k) (by omega)]
    split_ifs <;> [omega; simp; simp; simp]

private theorem poisson_constant {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U)
    (H f : F1PhasePt → JetAlgebra N) {c : JetAlgebra N} (hf : ∀ q ∈ U, f q = c) :
    ∀ q ∈ U, f1JetPoissonStep N H f q = 0 := by
  intro q hq
  unfold f1JetPoissonStep
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [show (∑ a ∈ Finset.range (k + 1), _) = (0 : ℂ) from Finset.sum_eq_zero fun a _ => ?_,zero_smul]
  let g := fun v => (coefficientPolynomial N (f v)).coeff (k-a)
  have hg : g =ᶠ[𝓝 q] fun _ => (coefficientPolynomial N c).coeff (k-a) :=
    Filter.eventually_of_mem (ho.mem_nhds hq) fun v hv => congrArg (fun z => (coefficientPolynomial N z).coeff (k-a)) (hf v hv)
  unfold f1Poisson
  refine Finset.sum_eq_zero fun i _ => ?_
  have hP : f1DP i g q = 0 := by unfold f1DP; rw [hg.fderiv_eq]; simp
  have hY : f1DY i g q = 0 := by unfold f1DY; rw [hg.fderiv_eq]; simp
  change f1DP i _ q * f1DY i g q - f1DY i _ q * f1DP i g q = 0
  rw [hP,hY]
  simp

set_option maxHeartbeats 1800000 in
theorem S_9_7_finite_triple_change_normalization_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_finite_triple_change_normalization_v1 := by
  intro N U M r R B W₁ W₂ W₃ C_old ho hc hMap hLoc hB hI hW₁ hW₂ hW₃ hCO hN₁ hN₂ hN₃ hNCO R_N
  let V := f1JetExtend N r W₂
  let D := f1FiniteOverlapMap N r B 0 W₂
  let S := f1JetAdjoint N 0 W₃
  let H := f1JetPrincipal N 1 B
  let g := f1JetPrincipal N 0 V
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hV (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 U (f1JetCoeff N n V) := by
    have he : f1JetCoeff N n V = r (f1JetCoeff N n W₂) := by
      ext d y p
      exact s7JetCoeff_ofCoeffs N n hn _ d y p
    rw [he]
    exact (hLoc.2.2.2.2.1 0 _ (hW₂ n hn)).1
  have hg : ∀ q ∈ U, g q = 1 := by
    intro q hq
    change V 0 q.1 q.2 = 1
    rw [s7JetCoeff_one_iff]
    intro n hn
    change f1JetCoeff N n V 0 q.1 q.2 = _
    unfold V f1JetExtend
    rw [s7JetCoeff_ofCoeffs N n hn]
    have hP := (hLoc.2.2.2.2.1 0 _ (hW₂ n hn)).2 q hq
    exact hP.trans ((s7JetCoeff_one_iff N (W₂ 0 (R q).1 (R q).2)).mp (hN₂.2 _ (hMap hq)) n hn)
  have hAd := hBCH.2.2.1.1 N 0 U ho hc B V hB hI hV
  have hD (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 U (f1JetCoeff N n D) := by
    have hSum := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N+1)) N 0 U ho hc _ fun t _ a ha => by
      have he : f1JetCoeff N a (fun d y p => ((t.factorial : ℂ))⁻¹ •
            (fun X => f1JetSub N (f1JetProd N 1 0 B X) (f1JetProd N 0 1 X B))^[t] V d y p) =
          f1ZSmul ((t.factorial : ℂ))⁻¹ (f1JetCoeff N a
            ((fun X => f1JetSub N (f1JetProd N 1 0 B X) (f1JetProd N 0 1 X B))^[t] V)) := by
        ext d y p
        exact s7JetCoeff_smul N a _ _ d y p
      rw [he]
      exact hZA.2.2.2.2.1 U 0 _ _ ((hAd.1 t).1 a ha)
    exact hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hSum n hn)
      (fun d q hq => ((s7JetEqOn_iff_coeff N U _ _).mp hAd.2 n hn d q hq).symm)
  have hD0 : ∀ q ∈ U, D 0 q.1 q.2 = 1 := by
    intro q hq
    change f1FiniteOverlapMap N r B 0 W₂ 0 q.1 q.2 = 1
    unfold f1FiniteOverlapMap
    rw [hAd.2 0 q hq]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,Function.iterate_zero_apply]
      exact hg q hq
    · intro t _ ht
      change ((t.factorial : ℂ))⁻¹ • f1JetPrincipal N 0
        ((fun X => f1JetSub N (f1JetProd N 1 0 B X) (f1JetProd N 0 1 X B))^[t] V) q = 0
      rw [(hAd.1 t).2.2 q hq]
      have hZero (t : ℕ) : ∀ q ∈ U, (f1JetPoissonStep N H)^[t+1] g q = 0 := by
        induction t with
        | zero =>
          simpa only [Nat.zero_add,Function.iterate_one] using poisson_constant ho H g hg
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          exact poisson_constant ho H _ ih
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [hZero t q hq,smul_zero]
    · simp
  have hS := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W₃ hW₃
  have hS0 : ∀ q ∈ U, S 0 q.1 q.2 = 1 := by
    intro q hq
    rw [s7JetCoeff_one_iff]
    intro n hn
    change f1JetCoeff N n S 0 q.1 q.2 = _
    unfold S f1JetAdjoint
    rw [s7JetCoeff_ofCoeffs N n hn]
    have hAdj : f1ZAdjoint 0 (f1JetCoeff N n W₃) 0 q.1 q.2 = f1JetCoeff N n W₃ 0 q.1 (-q.2) := by
      simp [f1ZAdjoint,f1OfDrop,f1DropAdjoint,f1MultiSum,f1MultiFact,f1ToDrop,f1Piece,f1IterP,f1IterY,f1NegMom]
    rw [hAdj]
    have hneg : (q.1,-q.2) ∈ U := by simpa only [neg_one_smul] using hc q hq (-1) (neg_ne_zero.mpr one_ne_zero)
    exact (s7JetCoeff_one_iff N _).mp (hN₃.2 _ hneg) n hn
  have pp {X Y : F1JetSym N} (hX : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n X))
      (hY : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n Y)) :
      ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n (f1JetProd N 0 0 X Y)) :=
    hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U ho hc X Y hX hY
  have hRA : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n R_N) := pp (pp (pp hW₁ hD) hCO) hS
  refine ⟨hRA,⟨?_,unit_top_prod N (unit_top_prod N (unit_top_prod N hN₁.2 hD0) hNCO.2) hS0⟩⟩
  intro e he q hq
  rw [s7JetCoeff_zero_iff]
  intro n hn
  exact (hRA n hn).1 e he q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
