module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_triple_change_by_edge_units_v1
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

private theorem s7JetCoeff_neg (N k : ℕ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetNeg N P) d y p = -(f1JetCoeff N k P d y p) := by
  unfold f1JetCoeff f1JetNeg; rw [map_neg, Polynomial.coeff_neg]

private theorem s7JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  unfold f1JetCoeff f1JetSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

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

private def amplitudeFiltration (N : ℕ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ n ≤ N, f1ZIsAnalytic (n : ℤ) U (f1JetCoeff N n P)

private theorem fundamental_order (hF1 : T_f_1_local_model_v1) (N : ℕ)
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    {b : ℕ → F1ZSym} (hb : ∀ k, f1ZIsAnalytic 1 U (b k)) :
    amplitudeFiltration N U (f4FiniteFundUnit N b) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hB (n : ℕ) : f1ZIsAnalytic n U (f4FiniteFundCoeff b n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa only [Nat.cast_zero,f4FiniteFundCoeff] using hZA.2.1 U ho hc
      | succ m =>
        rw [f4FiniteFundCoeff]
        refine hZA.2.2.2.2.1 U (m+1) _ _
          (hZA.2.2.2.2.2.2.1 ℕ (Finset.range (m+1)) U ho hc _ _ (fun k hk => ?_))
        have hmk : m-k < m+1 := by omega
        have ht := hZA.2.2.2.2.2.2.2.1 U 1 (m-k : ℕ) _ _ (hb k) (ih (m-k) hmk)
        exact hZA.2.2.1 U _ _ (by omega) _ ht
  intro n hn
  have he : f1JetCoeff N n (f4FiniteFundUnit N b) = f4FiniteFundCoeff b n := by
    ext d y p
    unfold f4FiniteFundUnit f4FiniteFundUnitAt
    rw [s7JetCoeff_ofCoeffs N n hn]
    simp [f1ZSmul]
  rw [he]
  exact hB n

private theorem multiply_order (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P Q : F1JetSym N}
    (hP : amplitudeFiltration N U P) (hQ : amplitudeFiltration N U Q) :
    amplitudeFiltration N U (f1JetProd N N N P Q) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hOrder := hF1.2.2.2.2.2.2.2.2.2.1.1
  intro n hn
  have he : f1JetCoeff N n (f1JetProd N N N P Q) =
      fun d y p => ∑ a ∈ Finset.range (n+1),
        f1ZProd N N (f1JetCoeff N a P) (f1JetCoeff N (n-a) Q) d y p := by
    ext d y p
    exact s7JetCoeff_ofCoeffs N n hn _ d y p
  rw [he]
  refine hZA.2.2.2.2.2.2.1 ℕ (Finset.range (n+1)) U ho hc _ _ (fun a ha => ?_)
  have ham := Finset.mem_range.mp ha
  have ha' : a ≤ N := by omega
  have hb' : n-a ≤ N := by omega
  have hpa := hP a ha'
  have hqa := hQ (n-a) hb'
  have hsmall := hZA.2.2.2.2.2.2.2.1 U (a : ℤ) (n-a : ℕ) _ _ hpa hqa
  have hLarge := hOrder U ho (a : ℤ) N ((n-a : ℕ) : ℤ) N
    (by exact_mod_cast ha') (by exact_mod_cast hb') _ _ hpa.1 hqa.1
  exact hZA.2.2.2.2.2.2.2.2.2.1 U n _ _
    (by convert hsmall using 1; omega) (fun e z hz => (hLarge e z hz).symm)

private theorem adjoint_order (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P : F1JetSym N}
    (hP : amplitudeFiltration N U P) :
    amplitudeFiltration N U (f1JetAdjoint N N P) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hOrder := hF1.2.2.2.2.2.2.2.2.2.1.2.1
  intro n hn
  have he : f1JetCoeff N n (f1JetAdjoint N N P) =
      f1ZAdjoint N (f1JetCoeff N n P) := by
    ext d y p
    exact s7JetCoeff_ofCoeffs N n hn _ d y p
  rw [he]
  exact hZA.2.2.2.2.2.2.2.2.2.1 U n _ _
    (hZA.2.2.2.2.2.2.2.2.1 U n _ (hP n hn))
    (fun e z hz => (hOrder U ho hc n N (by exact_mod_cast hn) _ (hP n hn).1 e z hz).symm)

private theorem s7JetCoeff_finset_sum {ι : Type} (s : Finset ι) (N k : ℕ) (F : ι → F1JetSym N)
    (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (fun d y p => ∑ i ∈ s, F i d y p) d y p =
      ∑ i ∈ s, f1JetCoeff N k (F i) d y p := by
  unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]


private theorem exponential_order (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {B : F1JetSym N}
    (hB : ∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B)) (hI : f1JetInIdeal N U B) :
    amplitudeFiltration N U (f1JetExp N B) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPow := hBCH.2.1.1 N 1 U ho hc B hB hI
  intro n hn
  unfold f1JetExp
  have he : f1JetCoeff N n (fun d y p =>
      ∑ j ∈ Finset.range (N+1), ((j.factorial : ℂ))⁻¹ • f1JetPow N 1 B j d y p) =
      fun d y p => ∑ j ∈ Finset.range (N+1), f1ZSmul ((j.factorial : ℂ))⁻¹
        (f1JetCoeff N n (f1JetPow N 1 B j)) d y p := by
    ext d y p
    rw [s7JetCoeff_finset_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact s7JetCoeff_smul N n _ _ d y p
  rw [he]
  refine hZA.2.2.2.2.2.2.1 ℕ (Finset.range (N+1)) U ho hc n _ (fun j _ => ?_)
  refine hZA.2.2.2.2.1 U n _ _ ?_
  by_cases hj : j ≤ n
  · exact hZA.2.2.1 U (j * 1) n (by exact_mod_cast (show j*1 ≤ n by simpa using hj)) _ ((hPow j).1 n hn)
  · exact hZA.2.2.2.2.2.2.2.2.2.1 U n _ _ (hZA.1 U ho hc n)
      (fun e q hq => ((hPow j).2 n (by omega) hn e q hq).symm)

local notation:70 P:70 " ⋆[" N "] " Q:71 => f1JetProd N N N P Q

set_option maxHeartbeats 3400000 in
theorem S_9_7_finite_triple_change_by_edge_units_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_finite_triple_change_by_edge_units_v1 := by
  intro N U M r R₀ B₁ B₂ B₃ b₁ b₂ b₃ A₁ A₂ A₃ hoU hcU hoM hcM hLoc
    hB₁ hI₁ hB₂ hI₂ hB₃ hI₃ hb₁ hb₂ hb₃ W₁ W₂ W₃ old C_old hCold
    hW₁ hW₂ hW₃ hWin₁ hWin₂ hWin₃
  let Eq := f1JetEqOn N U
  let P₁ := f1JetExp N B₁
  let P₂ := f1JetExp N B₂
  let S₁ := f1JetExp N (f1JetNeg N B₁)
  let S₃ := f1JetExp N (f1JetNeg N B₃)
  let starW₃ := f1JetAdjoint N 0 W₃
  let One := f1JetOne N
  let Rf := f1JetExtend N r
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hExt := s7JetExtend_laws (N := N) hLoc
  have trans {A B C : F1JetSym N} (hAB : Eq A B) (hBC : Eq B C) : Eq A C :=
    fun d q hq => (hAB d q hq).trans (hBC d q hq)
  have symm {A B : F1JetSym N} (hAB : Eq A B) : Eq B A := fun d q hq => (hAB d q hq).symm
  have refl (A : F1JetSym N) : Eq A A := fun _ _ _ => rfl
  have cong {A B A' B' : F1JetSym N} (hA : Eq A A') (hB : Eq B B') :
      Eq (A ⋆[N] B) (A' ⋆[N] B') := hBCH.1.1 N U hoU N N _ _ _ _ hA hB
  have hoN {U : Set F1PhasePt} {P : F1JetSym N} (hP : amplitudeFiltration N U P) :
      ∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k P) :=
    fun k hk => hZA.2.2.1 U k N (by exact_mod_cast hk) _ (hP k hk)
  have ofZero {U : Set F1PhasePt} {P : F1JetSym N}
      (hP : ∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k P)) :
      amplitudeFiltration N U P := fun k hk => hZA.2.2.1 U 0 k (by omega) _ (hP k hk)
  have prod {A B : F1JetSym N} (hA : amplitudeFiltration N U A) (hB : amplitudeFiltration N U B) :
      amplitudeFiltration N U (A ⋆[N] B) := multiply_order hF1 hoU hcU hA hB
  have assoc {A B C : F1JetSym N}
      (hA : amplitudeFiltration N U A) (hB : amplitudeFiltration N U B) (hC : amplitudeFiltration N U C) :
      Eq ((A ⋆[N] B) ⋆[N] C) (A ⋆[N] (B ⋆[N] C)) :=
    trans (symm (hBCH.1.2.1 N U hoU N ((N : ℤ)+N) N N (by omega) le_rfl _ _ (hoN (prod hA hB)) (hoN hC)))
      (trans (hBCH.1.2.2.1 N U hoU hcU N N N _ _ _ (hoN hA) (hoN hB) (hoN hC))
        (hBCH.1.2.1 N U hoU N N N ((N : ℤ)+N) le_rfl (by omega) _ _ (hoN hA) (hoN (prod hB hC))))
  have hOne := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hoU hcU
  have left {A : F1JetSym N} (hA : amplitudeFiltration N U A) : Eq (One ⋆[N] A) A :=
    trans (hBCH.1.2.1 N U hoU 0 N N N (by omega) le_rfl _ _ hOne (hoN hA))
      (hBCH.1.2.2.2.1 N U hoU hcU N A (hoN hA))
  have negData {B : F1JetSym N} (hB : ∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B))
      (hI : f1JetInIdeal N U B) :
      (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n (f1JetNeg N B))) ∧
      f1JetInIdeal N U (f1JetNeg N B) := by
    refine ⟨fun n hn => ?_,fun d q hq => by rw [s7JetCoeff_neg,hI d q hq,neg_zero]⟩
    have he : f1JetCoeff N n (f1JetNeg N B) = f1ZSmul (-1) (f1JetCoeff N n B) := by
      ext e y p
      rw [s7JetCoeff_neg]
      simp [f1ZSmul]
    rw [he]
    exact hZA.2.2.2.2.1 U 1 _ _ (hB n hn)
  have refBound {X : F1JetSym N} (hX : amplitudeFiltration N M X) :
      amplitudeFiltration N U (Rf X) := by
    intro n hn
    have he : f1JetCoeff N n (Rf X) = r (f1JetCoeff N n X) := by
      ext e y p
      exact s7JetCoeff_ofCoeffs N n hn _ e y p
    rw [he]
    exact (hLoc.2.2.2.2.1 n _ (hX n hn)).1
  have hP₁ := exponential_order hF1 hBCH hoU hcU hB₁ hI₁
  have hP₂ := exponential_order hF1 hBCH hoM hcM hB₂ hI₂
  have hS₁ := exponential_order hF1 hBCH hoU hcU (negData hB₁ hI₁).1 (negData hB₁ hI₁).2
  have hS₃ := exponential_order hF1 hBCH hoU hcU (negData hB₃ hI₃).1 (negData hB₃ hI₃).2
  have hA₁ := fundamental_order hF1 N hoU hcU hb₁
  have hA₂ := fundamental_order hF1 N hoM hcM hb₂
  have hA₃ := fundamental_order hF1 N hoU hcU hb₃
  have hStarA₃ := adjoint_order hF1 hoU hcU hA₃
  have hStarW₃ := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W₃ hW₃
  have hRP₂ := refBound hP₂
  have hRA₂ := refBound hA₂
  have hRW₂ := refBound (ofZero hW₂)
  have hRw₂ := hExt.2.1 0 W₂ hW₂
  have hWin₁' : Eq (W₁ ⋆[N] P₁) A₁ :=
    trans (hBCH.1.2.1 N U hoU 0 N N N (by omega) le_rfl _ _ hW₁ (hoN hP₁)) hWin₁
  have hWin₂' : Eq (Rf W₂ ⋆[N] Rf P₂) (Rf A₂) :=
    trans (symm (hExt.2.2.1 N N W₂ P₂ (hoN (ofZero hW₂)) (hoN hP₂)))
      (hExt.1 _ _ (fun d q hq =>
        (hBCH.1.2.1 N M hoM 0 N N N (by omega) le_rfl _ _ hW₂ (hoN hP₂) d q hq).trans (hWin₂ d q hq)))
  have hWin₃' : Eq (S₃ ⋆[N] starW₃) (f1JetAdjoint N N A₃) :=
    trans (hBCH.1.2.1 N U hoU N N 0 N le_rfl (by omega) _ _ (hoN hS₃) hStarW₃) hWin₃
  have hInv : Eq (S₁ ⋆[N] P₁) One := hBCH.2.1.2.2.2.2.1 N U hoU hcU B₁ hB₁ hI₁
  have hCeq : Eq ((P₁ ⋆[N] Rf P₂) ⋆[N] S₃) C_old := by
    have hh := hBCH.1.2.1 N U hoU N ((N : ℤ)+N) N N (by omega) le_rfl _ _
      (hoN (prod hP₁ hRP₂)) (hoN hS₃)
    simpa [C_old,f1FiniteTripleUnit,two_mul,P₁,Rf,P₂,S₃] using symm hh
  have hOldEq : Eq (old 0 W₂) ((P₁ ⋆[N] Rf W₂) ⋆[N] S₁) :=
    hBCH.1.1 N U hoU N N _ _ _ _
      (fun d q hq => (hBCH.1.2.1 N U hoU N N 0 N le_rfl (by omega) _ _ (hoN hP₁) hRw₂ d q hq).symm)
      (refl S₁)
  have hOldA : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n (old 0 W₂)) := by
    have hAd := hBCH.2.2.1.1 N 0 U hoU hcU B₁ (Rf W₂) hB₁ hI₁ hRw₂
    have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N 0 U hoU hcU _ fun l _ a ha => by
      have hEq : f1JetCoeff N a (fun d y p => ((l.factorial : ℂ))⁻¹ •
            (fun X => f1JetSub N (f1JetProd N 1 0 B₁ X) (f1JetProd N 0 1 X B₁))^[l]
              (Rf W₂) d y p) =
          f1ZSmul ((l.factorial : ℂ))⁻¹ (f1JetCoeff N a
            ((fun X => f1JetSub N (f1JetProd N 1 0 B₁ X) (f1JetProd N 0 1 X B₁))^[l]
              (Rf W₂))) := by ext e y p; exact s7JetCoeff_smul N a _ _ e y p
      rw [hEq]
      exact hZA.2.2.2.2.1 U 0 _ _ ((hAd.1 l).1 a ha)
    exact fun n hn => hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hSumA n hn)
      (fun e z hz => ((s7JetEqOn_iff_coeff N U _ _).mp hAd.2 n hn e z hz).symm)
  have hWOld : Eq (W₁ ⋆[N] old 0 W₂) ((A₁ ⋆[N] Rf W₂) ⋆[N] S₁) :=
    trans (cong (refl _) hOldEq)
      (trans (symm (assoc (ofZero hW₁) (prod hP₁ hRW₂) hS₁))
        (cong (trans (symm (assoc (ofZero hW₁) hP₁ hRW₂)) (cong hWin₁' (refl _))) (refl _)))
  have hSC : Eq (S₁ ⋆[N] C_old) (Rf P₂ ⋆[N] S₃) :=
    trans (cong (refl _) (symm hCeq))
      (trans (symm (assoc hS₁ (prod hP₁ hRP₂) hS₃))
        (cong (trans (symm (assoc hS₁ hP₁ hRP₂)) (trans (cong hInv (refl _)) (left hRP₂))) (refl _)))
  have hMid : Eq ((W₁ ⋆[N] old 0 W₂) ⋆[N] C_old) ((A₁ ⋆[N] Rf A₂) ⋆[N] S₃) :=
    trans (cong hWOld (refl _))
      (trans (assoc (prod hA₁ hRW₂) hS₁ (ofZero hCold))
        (trans (cong (refl _) hSC)
          (trans (symm (assoc (prod hA₁ hRW₂) hRP₂ hS₃))
            (cong (trans (assoc hA₁ hRW₂ hRP₂) (cong (refl _) hWin₂')) (refl _)))))
  have hFinal : Eq (((W₁ ⋆[N] old 0 W₂) ⋆[N] C_old) ⋆[N] starW₃)
      ((A₁ ⋆[N] Rf A₂) ⋆[N] f1JetAdjoint N N A₃) :=
    trans (cong hMid (refl _))
      (trans (assoc (prod hA₁ hRA₂) hS₃ (ofZero hStarW₃)) (cong (refl _) hWin₃'))
  have low {P Q : F1JetSym N} (hP : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n P))
      (hQ : ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n Q)) :
      Eq (f1JetProd N 0 0 P Q) (P ⋆[N] Q) :=
    symm (hBCH.1.2.1 N U hoU 0 N 0 N (by omega) (by omega) _ _ hP hQ)
  have hL := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U hoU hcU _ _ hW₁ hOldA
  have hM := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U hoU hcU _ _ hL hCold
  exact trans (low hM hStarW₃)
    (trans (cong (trans (low hL hCold) (cong (low hW₁ hOldA) (refl _))) (refl _))
      (trans hFinal (symm (hBCH.1.2.1 N U hoU N ((N : ℤ)+N) N N (by omega) le_rfl _ _
        (hoN (prod hA₁ hRA₂)) (hoN hStarA₃)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
