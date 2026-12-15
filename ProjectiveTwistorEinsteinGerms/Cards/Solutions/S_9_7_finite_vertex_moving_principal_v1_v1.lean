module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_moving_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped BigOperators

private def s1JetAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)

private theorem clockCoeffOfCoeffs (hBasic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (b : ℕ → F1ZSym) :
    f1JetCoeff N r (f1JetOfCoeffs N b) = b r := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial N)
  change c (∑ k ∈ Finset.range (N+1), b k d y p • parameter N ^ k) = _
  rw [map_sum c]
  rw [Finset.sum_eq_single r]
  · change jetCoeff N (b r d y p • parameter N ^ r) r = b r d y p
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 r r hr, ite_eq_left rfl]
    simp
  · intro k hk hkr
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    change jetCoeff N (b k d y p • parameter N ^ k) r = 0
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 k r hkN,
      ite_eq_right (Ne.symm hkr), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem s1JetOfCoeffs_coeff (N : ℕ) (P : F1JetSym N) :
    f1JetOfCoeffs N (fun k => f1JetCoeff N k P) = P := by
  ext d y p
  unfold f1JetOfCoeffs f1JetCoeff
  have hdeg : (coefficientPolynomial N (P d y p)).natDegree < N + 1 := by
    by_cases hz : coefficientPolynomial N (P d y p) = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt N _)
  have hsum : coefficientPolynomial N (P d y p) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((coefficientPolynomial N (P d y p)).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N (P d y p)) (N + 1) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs => rw [← coefficientPolynomial_represents N (P d y p), hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Algebra.smul_def]
  rfl

private theorem s1JetEqOn_iff_coeff (N : ℕ) {U : Set F1PhasePt} {P Q : F1JetSym N} :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq
    unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    rw [← s1JetOfCoeffs_coeff N P, ← s1JetOfCoeffs_coeff N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) d q hq]

private theorem s1JetCoeff_prod (hBasic : T_5_jet_coeff_basic) (N k : ℕ) (hk : k ≤ N) (m n : ℤ) (P Q : F1JetSym N) :
    f1JetCoeff N k (f1JetProd N m n P Q) =
      fun d y p => ∑ a ∈ Finset.range (k + 1),
        f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d y p :=
  clockCoeffOfCoeffs hBasic N k hk _

private theorem s1JetProd_finset_sum_left {ι : Type} (hBasic : T_5_jet_coeff_basic) (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hF1 : T_f_1_local_model_v1) (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (F : ι → F1JetSym N) (Q : F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N m U (F a)) :
    f1JetEqOn N U (f1JetProd N m n (fun d y p => ∑ a ∈ s, F a d y p) Q)
      (fun d y p => ∑ a ∈ s, f1JetProd N m n (F a) Q d y p) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod hBasic N r hr]
  have hRHS : f1JetCoeff N r (fun d y p => ∑ a ∈ s, f1JetProd N m n (F a) Q d y p) d q.1 q.2 =
      ∑ a ∈ s, f1JetCoeff N r (f1JetProd N m n (F a) Q) d q.1 q.2 := by
    unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
  rw [hRHS]
  have hstep : ∀ j ∈ Finset.range (r + 1),
      f1ZProd m n (f1JetCoeff N j (fun d y p => ∑ a ∈ s, F a d y p)) (f1JetCoeff N (r - j) Q) d q.1 q.2 =
      ∑ a ∈ s, f1ZProd m n (f1JetCoeff N j (F a)) (f1JetCoeff N (r - j) Q) d q.1 q.2 := by
    intro j hj
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hc : f1JetCoeff N j (fun d y p => ∑ a ∈ s, F a d y p) =
        fun d y p => ∑ a ∈ s, f1JetCoeff N j (F a) d y p := by
      ext x y p; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    exact hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ι s m n U hU hUc (fun a => f1JetCoeff N j (F a))
      (f1JetCoeff N (r - j) Q) (fun a ha => hF a ha j hjN) d q hq
  dsimp only; rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s1JetCoeff_prod hBasic N r hr]

private def clockShift (N l : ℕ) (Q : F1JetSym N) : F1JetSym N :=
  f1JetOfCoeffs N fun k => if l ≤ k then f1JetCoeff N (k-l) Q else f1ZZero

private theorem clockShiftCoeff (hBasic : T_5_jet_coeff_basic) (N l k : ℕ)
    (hk : k ≤ N) (Q : F1JetSym N) :
    f1JetCoeff N k (clockShift N l Q) = if l ≤ k then f1JetCoeff N (k-l) Q else f1ZZero :=
  clockCoeffOfCoeffs hBasic N k hk _

private theorem clockShift_congr (hBasic : T_5_jet_coeff_basic) {N l : ℕ}
    {U : Set F1PhasePt} {P Q : F1JetSym N} (h : f1JetEqOn N U P Q) :
    f1JetEqOn N U (clockShift N l P) (clockShift N l Q) := by
  refine (s1JetEqOn_iff_coeff N).2 fun k hk => ?_
  rw [clockShiftCoeff hBasic N l k hk,clockShiftCoeff hBasic N l k hk]
  split_ifs
  · exact (s1JetEqOn_iff_coeff N).1 h (k-l) (by omega)
  · exact fun _ _ _ => rfl

private theorem vertexProdZero (hF1 : T_f_1_local_model_v1) (U : Set F1PhasePt)
    (ho : IsOpen U) (hc : f1IsConic U) (m n : ℤ) (P Q : F1ZSym) :
    f1ZEqOn U (f1ZProd m n f1ZZero Q) f1ZZero ∧
    f1ZEqOn U (f1ZProd m n P f1ZZero) f1ZZero := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZero : f1ZSmul 0 f1ZZero = f1ZZero := by
    funext d y p
    simp [f1ZSmul,f1ZZero]
  have hL := hZP.2.2.2.2.2.2.2.1 m n U ho 0 f1ZZero Q
    (fun k => ((hZA.1 U ho hc m).2.2.2.1 k).1)
  have hR := hZP.2.2.2.2.2.2.2.2.1 m n U ho 0 P f1ZZero
    (fun k => ((hZA.1 U ho hc n).2.2.2.1 k).1)
  constructor
  · intro d q hq
    have h := hL d q hq
    rw [hZero] at h
    simpa [f1ZSmul,f1ZZero] using h
  · intro d q hq
    have h := hR d q hq
    rw [hZero] at h
    simpa [f1ZSmul,f1ZZero] using h

private theorem vertexProdShiftRight (hF1 : T_f_1_local_model_v1)
    (hBasic : T_5_jet_coeff_basic) (N l : ℕ) {U : Set F1PhasePt} (ho : IsOpen U)
    (hc : f1IsConic U) (m n : ℤ) (P Q : F1JetSym N) :
    f1JetEqOn N U (f1JetProd N m n P (clockShift N l Q)) (clockShift N l (f1JetProd N m n P Q)) := by
  refine (s1JetEqOn_iff_coeff N).2 fun k hk d q hq => ?_
  rw [s1JetCoeff_prod hBasic N k hk,clockShiftCoeff hBasic N l k hk]
  by_cases hl : l ≤ k
  · rw [ite_eq_left hl,s1JetCoeff_prod hBasic N (k-l) (by omega)]
    have hsub : Finset.range (k-l+1) ⊆ Finset.range (k+1) := Finset.range_mono (by omega)
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · intro a ha hn
      have haN : k-a ≤ N := by omega
      have hn' : ¬ l ≤ k-a := by
        have := Finset.mem_range.mp ha
        have hnot : ¬ a < k-l+1 := fun h => hn (Finset.mem_range.mpr h)
        omega
      rw [clockShiftCoeff hBasic N l (k-a) haN,ite_eq_right hn']
      exact (vertexProdZero hF1 U ho hc m n _ f1ZZero).2 d q hq
    · refine Finset.sum_congr rfl fun a ha => ?_
      have haa := Finset.mem_range.mp ha
      rw [clockShiftCoeff hBasic N l (k-a) (by omega),ite_eq_left (by omega : l ≤ k-a)]
      have he : k-a-l = k-l-a := by omega
      rw [he]
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [clockShiftCoeff hBasic N l (k-a) (by omega),ite_eq_right (by omega : ¬ l ≤ k-a)]
    exact (vertexProdZero hF1 U ho hc m n _ f1ZZero).2 d q hq

private theorem vertexProdShiftLeft (hF1 : T_f_1_local_model_v1)
    (hBasic : T_5_jet_coeff_basic) (N l : ℕ) {U : Set F1PhasePt} (ho : IsOpen U)
    (hc : f1IsConic U) (m n : ℤ) (P Q : F1JetSym N) :
    f1JetEqOn N U (f1JetProd N m n (clockShift N l P) Q) (clockShift N l (f1JetProd N m n P Q)) := by
  refine (s1JetEqOn_iff_coeff N).2 fun k hk d q hq => ?_
  rw [s1JetCoeff_prod hBasic N k hk,clockShiftCoeff hBasic N l k hk]
  by_cases hl : l ≤ k
  · rw [ite_eq_left hl,s1JetCoeff_prod hBasic N (k-l) (by omega)]
    dsimp only
    rw [← Finset.sum_range_reflect
          (fun a => f1ZProd m n (f1JetCoeff N a (clockShift N l P)) (f1JetCoeff N (k-a) Q) d q.1 q.2) (k+1),
        ← Finset.sum_range_reflect
          (fun a => f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N ((k-l)-a) Q) d q.1 q.2) (k-l+1)]
    simp only [Nat.add_sub_cancel]
    have hsub : Finset.range (k-l+1) ⊆ Finset.range (k+1) := Finset.range_mono (by omega)
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · intro a ha hn
      have haa := Finset.mem_range.mp ha
      have hn' : ¬ l ≤ k-a := by
        have hnot : ¬ a < k-l+1 := fun h => hn (Finset.mem_range.mpr h)
        omega
      rw [clockShiftCoeff hBasic N l (k-a) (by omega), ite_eq_right hn']
      exact (vertexProdZero hF1 U ho hc m n f1ZZero _).1 d q hq
    · refine Finset.sum_congr rfl fun a ha => ?_
      have haa := Finset.mem_range.mp ha
      rw [clockShiftCoeff hBasic N l (k-a) (by omega), ite_eq_left (by omega : l ≤ k-a)]
      have he : k-a-l = k-l-a := by omega
      have h₁ : k-(k-a) = a := by omega
      have h₂ : (k-l)-((k-l)-a) = a := by omega
      rw [he,h₁,h₂]
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haa := Finset.mem_range.mp ha
    rw [clockShiftCoeff hBasic N l a (by omega),ite_eq_right (by omega : ¬ l ≤ a)]
    exact (vertexProdZero hF1 U ho hc m n f1ZZero _).1 d q hq

private theorem s1JetProd_finset_sum_right {ι : Type} (hBasic : T_5_jet_coeff_basic) (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hF1 : T_f_1_local_model_v1) (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (P : F1JetSym N) (F : ι → F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N n U (F a)) :
    f1JetEqOn N U (f1JetProd N m n P (fun d y p => ∑ a ∈ s, F a d y p))
      (fun d y p => ∑ a ∈ s, f1JetProd N m n P (F a) d y p) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod hBasic N r hr]
  have hRHS : f1JetCoeff N r (fun d y p => ∑ a ∈ s, f1JetProd N m n P (F a) d y p) d q.1 q.2 =
      ∑ a ∈ s, f1JetCoeff N r (f1JetProd N m n P (F a)) d q.1 q.2 := by
    unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
  rw [hRHS]
  have hstep : ∀ j ∈ Finset.range (r + 1),
      f1ZProd m n (f1JetCoeff N j P) (f1JetCoeff N (r - j) (fun d y p => ∑ a ∈ s, F a d y p)) d q.1 q.2 =
      ∑ a ∈ s, f1ZProd m n (f1JetCoeff N j P) (f1JetCoeff N (r - j) (F a)) d q.1 q.2 := by
    intro j _
    have hc : f1JetCoeff N (r - j) (fun d y p => ∑ a ∈ s, F a d y p) =
        fun d y p => ∑ a ∈ s, f1JetCoeff N (r - j) (F a) d y p := by
      ext x y p; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    exact hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ι s m n U hU hUc (f1JetCoeff N j P)
      (fun a => f1JetCoeff N (r - j) (F a)) (fun a ha => hF a ha (r - j) (by omega)) d q hq
  dsimp only; rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s1JetCoeff_prod hBasic N r hr]

private theorem vertexClockScalar (hBasic : T_5_jet_coeff_basic)
    (hMul : T_5_jet_coeff_mul) (N l : ℕ) (hl : l ≤ N) (Q : F1JetSym N) :
    f1JetEqOn N univ (clockShift N l Q) (fun d y p => parameter N ^ l * (Q d y p)) := by
  refine (s1JetEqOn_iff_coeff N).2 fun k hk d q _ => ?_
  rw [clockShiftCoeff hBasic N l k hk]
  have hm : f1JetCoeff N k (fun d y p => parameter N ^ l * Q d y p) d q.1 q.2 =
      ∑ j ∈ Finset.range (k+1), (if j = l then 1 else 0) * jetCoeff N (Q d q.1 q.2) (k-j) := by
    change jetCoeff N (parameter N ^ l * Q d q.1 q.2) k = _
    rw [hMul N _ _ k hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hBasic N).2.2.2.2.1 l j hl]
  rw [hm]
  by_cases hlk : l ≤ k
  · rw [ite_eq_left hlk,Finset.sum_eq_single l]
    · simp [f1JetCoeff,jetCoeff]
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hlk]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk := Finset.mem_range.mp hj
    simp [show j ≠ l by omega]

set_option maxHeartbeats 1300000 in
theorem S_9_7_finite_vertex_moving_principal_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (hMul : T_5_jet_coeff_mul) :
    T_9_7_finite_vertex_moving_principal_v1 := by
  intro N U W Ψ V VInv act ho hc hsub hV hAct P hP q hq
  let K := Finset.range (N+1)
  let C := fun l => f1JetOfCoeffs N (fun k => if k = 0 then P l else f1ZZero)
  let B := fun l => clockShift N l (C l)
  let PV := fun l => f1JetProd N N 0 V (B l)
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hSum (l k : ℕ) (hk : k ≤ N) :
      f1JetCoeff N k (B l) = if k = l then P l else f1ZZero := by
    rw [show B l = clockShift N l (C l) from rfl,clockShiftCoeff hBasic N l k hk]
    by_cases hl : l ≤ k
    · rw [ite_eq_left hl,show C l = f1JetOfCoeffs N (fun k => if k = 0 then P l else f1ZZero) from rfl,
        clockCoeffOfCoeffs hBasic N (k-l) (by omega)]
      by_cases he : k = l
      · subst k
        simp
      · rw [ite_eq_right he,ite_eq_right (by omega : k-l ≠ 0)]
    · exact (ite_eq_right hl).trans (ite_eq_right (by omega : k ≠ l)).symm
  have hExpand : f1JetOfCoeffs N P = fun d y p => ∑ l ∈ K, (B l) d y p := by
    have he : f1JetEqOn N univ (f1JetOfCoeffs N P) (fun d y p => ∑ l ∈ K, (B l) d y p) := by
      refine (s1JetEqOn_iff_coeff N).2 fun k hk d q _ => ?_
      rw [clockCoeffOfCoeffs hBasic N k hk]
      have hCoeff : f1JetCoeff N k (fun d y p => ∑ l ∈ K, B l d y p) d q.1 q.2 =
          ∑ l ∈ K, f1JetCoeff N k (B l) d q.1 q.2 := by
        unfold f1JetCoeff
        rw [map_sum, Polynomial.finsetSum_coeff]
      rw [hCoeff, Finset.sum_eq_single k]
      · rw [hSum k k hk,ite_eq_left rfl]
      · intro l _ hl
        rw [hSum l k hk,ite_eq_right (Ne.symm hl)]
        rfl
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    funext d y p
    exact he d (y,p) (mem_univ _)
  have hB (l : ℕ) (hl : l ∈ K) : s1JetAna N 0 U (B l) := by
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    intro r hr
    rw [hSum l r hr]
    split_ifs
    · let h := hP l hlN
      exact ⟨fun d hd q hq => h.1 d hd q (hsub hq),ho,hc,
        (fun k => ⟨(h.2.2.2.1 k).1.mono hsub,fun q hq t ht => (h.2.2.2.1 k).2 q (hsub hq) t ht⟩),
        fun K hK hKU => h.2.2.2.2 K hK (hKU.trans hsub)⟩
    · exact hZA.1 U ho hc 0
  have hPV (l : ℕ) (hl : l ∈ K) : s1JetAna N (N+0 : ℤ) U (PV l) :=
    hBCH.1.2.2.2.2.2.2.2.1 N N 0 U ho hc V (B l) hV (hB l hl)
  have hLin1 := s1JetProd_finset_sum_right hBasic K N hF1 ho hc N 0 V B hB
  have hLin2 := s1JetProd_finset_sum_left hBasic K N hF1 ho hc (N+0) N PV VInv hPV
  have hAdSum : f1JetEqOn N U (act (f1JetOfCoeffs N P)) (fun d y p => ∑ l ∈ K, act (B l) d y p) := by
    unfold act f1JetAd
    rw [hExpand]
    have hRep := hBCH.1.1 N U ho (N+0) N _ _ VInv VInv hLin1 (fun _ _ _ => rfl)
    exact fun d q hq => (hRep d q hq).trans (hLin2 d q hq)
  have hActShift (l : ℕ) :
      f1JetEqOn N U (act (B l)) (clockShift N l (act (C l))) := by
    have hR := vertexProdShiftRight hF1 hBasic N l ho hc (N : ℤ) 0 V (C l)
    have hL := vertexProdShiftLeft hF1 hBasic N l ho hc (N+0) N (f1JetProd N N 0 V (C l)) VInv
    have hRep := hBCH.1.1 N U ho (N+0) N _ _ VInv VInv hR (fun _ _ _ => rfl)
    exact fun d q hq => (hRep d q hq).trans (hL d q hq)
  unfold f1JetPrincipal
  rw [hAdSum 0 q hq]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have he := vertexClockScalar hBasic hMul N l hlN (act (C l)) 0 q (mem_univ _)
  rw [hActShift l 0 q hq, he]
  exact congrArg (fun x => parameter N ^ l * x) (hAct (P l) (hP l hlN) q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end

