module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_prescribed_old_log_v1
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

private theorem s7JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  unfold f1JetCoeff f1JetSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

private def amplitudeFiltration (N : ℕ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ n ≤ N, f1ZIsAnalytic (n : ℤ) U (f1JetCoeff N n P)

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

private theorem vertexExp_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1JetSym N} (hAB : f1JetEqOn N U A B) :
    f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hPow : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 A j) (f1JetPow N 1 B j) := by
    intro j; induction j with
    | zero => intro _ _ _; rfl
    | succ j ih => exact hBCH.1.1 N U hU 1 (j * 1) A B _ _ hAB ih
  intro d q hq
  unfold f1JetExp
  refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow j d q hq]


private theorem vertexCoeff_trunc (N k : ℕ) (hk : k ≤ N) (P : F1JetSym (N + 1)) :
    f1JetCoeff N k (f1JetTrunc N P) = f1JetCoeff (N + 1) k P := by
  ext d y p
  unfold f1JetCoeff f1JetTrunc f1JetScalarTrunc
  rw [s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem extend_prefix {N : ℕ} {M U : Set F1PhasePt} {r : F1ZSym → F1ZSym}
    {R : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (hr : f1IsLocalOpMap M U r R)
    {P Q : F1JetSym N} (hPQ : f1JetEqOn N M P Q) :
    f1JetEqOn N U (f1JetExtend N r P) (f1JetExtend N r Q) := by
  intro d v hv
  unfold f1JetExtend f1JetOfCoeffs
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hCoeff : f1ZEqOn M (f1JetCoeff N n P) (f1JetCoeff N n Q) :=
    fun e w hw => congrArg (fun x : JetAlgebra N => (coefficientPolynomial N x).coeff n) (hPQ e w hw)
  exact congrArg (fun x : ℂ => x • parameter N ^ n) (hr.1 _ _ hCoeff d v hv)

set_option maxHeartbeats 1800000 in
theorem S_9_7_f7_adjacent_prescribed_old_log_v1_v1 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) : T_9_7_f7_adjacent_prescribed_old_log_v1 := by
  intro N U M r R P Q B X P' Q' B' X' hoU hcU hoM hcM hLoc hP hQ hB hBI hB' hB'I hX hXI hX' hX'I
    hPT hQT hBT hOld hOld'
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have order {D : Set F1PhasePt} {L : F1JetSym N} (hL : amplitudeFiltration N D L) :
      ∀ k ≤ N, f1ZIsAnalytic N D (f1JetCoeff N k L) :=
    fun k hk => hZA.2.2.1 D k N (by exact_mod_cast hk) _ (hL k hk)
  have hExpT : f1JetEqOn N M (f1JetTrunc N (f1JetExp (N+1) B')) (f1JetExp N B) := by
    intro d v hv
    exact (hBCH.2.2.2.2.2.2.2 N M hoM hcM B' hB' hB'I d v hv).trans (vertexExp_congr hBCH hoM hBT d v hv)
  have join {D : Set F1PhasePt} (ho : IsOpen D) {L K : F1JetSym N} {L' K' : F1JetSym (N+1)}
      (hL : ∀ k ≤ N, f1ZIsAnalytic N D (f1JetCoeff N k L))
      (hK : ∀ k ≤ N, f1ZIsAnalytic N D (f1JetCoeff N k K))
      (hLT : f1JetEqOn N D (f1JetTrunc N L') L) (hKT : f1JetEqOn N D (f1JetTrunc N K') K) :
      f1JetEqOn N D (f1JetTrunc N (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) L' K')) (f1JetProd N N N L K) := by
    rw [hBCH.2.2.2.2.2.2.1]
    have hCap : (N : ℤ) ≤ ((N+1 : ℕ) : ℤ) := by omega
    intro d v hv
    exact (hBCH.1.1 N D ho _ _ _ _ _ _ hLT hKT d v hv).trans
      (hBCH.1.2.1 N D ho N _ N _ hCap hCap L K hL hK d v hv)
  let Inner := f1JetProd N N N (f1JetExp N B) Q
  let Inner' := f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) (f1JetExp (N+1) B') Q'
  have hEa := exponential_order hF1 hBCH hoM hcM hB hBI
  have hInner : f1JetEqOn N M (f1JetTrunc N Inner') Inner := join hoM (order hEa) (order hQ) hExpT hQT
  have hR : ∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k (f1JetExtend N r Inner)) := by
    have hA := order (multiply_order hF1 hoM hcM hEa hQ)
    intro k hk
    have he : f1JetCoeff N k (f1JetExtend N r Inner) = r (f1JetCoeff N k Inner) := by
      ext d y p
      exact s7JetCoeff_ofCoeffs N k hk _ d y p
    rw [he]
    exact (hLoc.2.2.2.2.1 N _ (hA k hk)).1
  have hInnerR : f1JetEqOn N U (f1JetTrunc N (f1JetExtend (N+1) r Inner')) (f1JetExtend N r Inner) := by
    rw [hBCH.2.2.2.2.2.1]
    exact extend_prefix hLoc hInner
  have hActual := join hoU (order hP) hR hPT hInnerR
  have hExpX : f1JetEqOn N U (f1JetExp N (f1JetTrunc N X')) (f1JetExp N X) := by
    intro d v hv
    exact ((hBCH.2.2.2.2.2.2.2 N U hoU hcU X' hX' hX'I d v hv).symm).trans
      ((congrArg (f1JetScalarTrunc N) (hOld' d v hv)).trans ((hActual d v hv).trans (hOld d v hv).symm))
  have hTrX : f1JetEqOn N U (f1JetTrunc N X') X := by
    refine hBCH.2.2.1.2.2 N U hoU hcU _ X ?_ ?_ hX hXI hExpX
    · intro k hk
      rw [vertexCoeff_trunc N k hk]
      exact hX' k (by omega)
    · intro d q hq
      rw [vertexCoeff_trunc N 0 (Nat.zero_le N)]
      exact hX'I d q hq
  refine ⟨hTrX,?_⟩
  intro s S hS
  rw [hBCH.2.2.2.2.1,hBCH.2.2.2.2.2.1]
  exact fun d v hv => congrArg Neg.neg (extend_prefix hS hTrX d v hv)

end ProjectiveTwistorEinsteinGerms.Cards

end
