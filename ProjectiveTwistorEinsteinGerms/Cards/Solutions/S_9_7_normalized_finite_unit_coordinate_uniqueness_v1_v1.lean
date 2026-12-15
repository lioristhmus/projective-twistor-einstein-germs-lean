module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_normalized_finite_unit_coordinate_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

private def s7DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s7DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s7DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s7DY_eq (i : Fin 3) : f1DY i = s7DirD (s7DirY i) := rfl
private theorem s7DP_eq (i : Fin 3) : f1DP i = s7DirD (s7DirP i) := rfl

private theorem s7DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s7DirD v f) (s7DirD v g) U := fun _ hq =>
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) hfg))

private theorem s7DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s7DirD v)^[n] f) ((s7DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (s7DirD_congr v hU hfg) hq

private theorem s7IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s7DirD_iter_congr (s7DirY 2) (α 2) hU
    (s7DirD_iter_congr (s7DirY 1) (α 1) hU (s7DirD_iter_congr (s7DirY 0) (α 0) hU hfg))

private theorem s7IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s7DirD_iter_congr (s7DirP 2) (β 2) hU
    (s7DirD_iter_congr (s7DirP 1) (β 1) hU (s7DirD_iter_congr (s7DirP 0) (β 0) hU hfg))

private theorem s7DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s7DirD v (fun _ => c) q = 0 := by
  unfold s7DirD; rw [fderiv_const_apply]; rfl

private theorem s7DirD_iter_zero (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, (s7DirD v)^[n] (fun _ => (0 : ℂ)) q = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]
    rw [s7DirD_iter_congr v n hU (fun w _ => s7DirD_const v 0 w) hq]; exact ih q hq

private theorem s7IterY_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterY α (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterY; simp only [s7DY_eq]
  rw [s7DirD_iter_congr (s7DirY 2) (α 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirY 1) (α 1) hU (fun z hz => s7DirD_iter_zero (s7DirY 0) (α 0) hU z hz) hw).trans
      (s7DirD_iter_zero (s7DirY 1) (α 1) hU w hw)) hq]
  exact s7DirD_iter_zero (s7DirY 2) (α 2) hU q hq

private theorem s7IterP_zero (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterP β (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterP; simp only [s7DP_eq]
  rw [s7DirD_iter_congr (s7DirP 2) (β 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirP 1) (β 1) hU (fun z hz => s7DirD_iter_zero (s7DirP 0) (β 0) hU z hz) hw).trans
      (s7DirD_iter_zero (s7DirP 1) (β 1) hU w hw)) hq]
  exact s7DirD_iter_zero (s7DirP 2) (β 2) hU q hq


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

private theorem s7CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
    hU, hUc, fun r => ⟨fun q _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      have hEq : (fun z : F1PhasePt => if 0 - (r : ℤ) ≤ 0 then if (0 - (0 - (r : ℤ))).toNat = 0 then z.1 s else 0 else 0) =
          fun z => if r = 0 then z.1 s else 0 := by
        ext z; rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; by_cases hr : r = 0
      · simp only [hr, ↓reduceIte]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
      · simp only [hr, ↓reduceIte]; exact analyticAt_const,
    fun q _ c _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      cases r <;> simp⟩,
    fun K hK _ => by
      by_cases hne : K.Nonempty
      · have hc : ContinuousOn (fun q : F1PhasePt => ‖q.1 s‖) K :=
          (((continuous_apply s).comp continuous_fst).norm).continuousOn
        obtain ⟨q0, _, hq0⟩ := hK.exists_isMaxOn hne hc
        refine ⟨‖q0.1 s‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        cases r with
        | zero => simpa using isMaxOn_iff.mp hq0 q hq
        | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun r q hq => absurd ⟨q, hq⟩ hne⟩⟩

/-- Helper: `f1ZProd m n f1ZZero Q = 0` and `f1ZProd m n P f1ZZero = 0`. -/
private theorem s7ZProd_zero_left (m n : ℤ) (Q : F1ZSym) (d : ℤ) (q : F1PhasePt) :
    f1ZProd m n f1ZZero Q d q.1 q.2 = 0 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + n
  · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    dsimp only; have hz : f1Piece (f1ToDrop m f1ZZero) r = fun _ => 0 := rfl
    rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
  · rw [ite_eq_right hd]

private theorem s7ZProd_zero_right (m n : ℤ) (P : F1ZSym) (d : ℤ) (q : F1PhasePt) :
    f1ZProd m n P f1ZZero d q.1 q.2 = 0 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + n
  · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    dsimp only; have hz : f1Piece (f1ToDrop n f1ZZero) s = fun _ => 0 := rfl
    rw [hz, s7IterY_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
  · rw [ite_eq_right hd]


/-- Left and right unitality of `f1ZProd` on arbitrary symbols in filtration `m` (no Gevrey bound needed). -/

private theorem principalProd (P Q : F1ZSym) (q : F1PhasePt) :
    f1ZProd 0 0 P Q 0 q.1 q.2 = P 0 q.1 q.2 * Q 0 q.1 q.2 := by
  simp [f1ZProd,f1OfDrop,f1DropProd,f1MultiSum,f1MultiFact,f1ToDrop,f1Piece,f1IterP,f1IterY]

private theorem principalAdjoint (P : F1ZSym) (q : F1PhasePt) :
    f1ZAdjoint 0 P 0 q.1 q.2 = P 0 q.1 (-q.2) := by
  simp [f1ZAdjoint,f1OfDrop,f1DropAdjoint,f1MultiSum,f1MultiFact,f1ToDrop,f1Piece,f1IterP,
    f1IterY,f1NegMom]

local notation:70 P:70 " ⋆[" N "] " Q:71 => f1JetProd N 0 0 P Q

set_option maxHeartbeats 1850000 in
theorem S_9_7_normalized_finite_unit_coordinate_uniqueness_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1) :
    T_9_7_normalized_finite_unit_coordinate_uniqueness_v1 := by
  intro N U P Q ho hc hPA hQA hPN hQN hPU hQU hAction
  let star := f1JetAdjoint N 0
  let U₀ := f1JetOne N
  let H := f1JetProd N 0 0 (star P) Q
  let As := fun X => ∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n X)
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hProd {A B : F1JetSym N} (ha : As A) (hb : As B) : As (A ⋆[N] B) :=
    hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U ho hc A B ha hb
  have hAssoc {A B C : F1JetSym N} (ha : As A) (hb : As B) (hc' : As C) :
      f1JetEqOn N U ((A ⋆[N] B) ⋆[N] C) (A ⋆[N] (B ⋆[N] C)) :=
    hBCH.1.2.2.1 N U ho hc 0 0 0 A B C ha hb hc'
  have hLeft {A : F1JetSym N} (ha : As A) : f1JetEqOn N U (U₀ ⋆[N] A) A :=
    hBCH.1.2.2.2.1 N U ho hc 0 A ha
  have hRight {A : F1JetSym N} (ha : As A) : f1JetEqOn N U (A ⋆[N] U₀) A :=
    hBCH.1.2.2.2.2.1 N U ho hc 0 A ha
  have hCong {A A' B B' : F1JetSym N} (ha : f1JetEqOn N U A A') (hb : f1JetEqOn N U B B') :
      f1JetEqOn N U (A ⋆[N] B) (A' ⋆[N] B') :=
    hBCH.1.1 N U ho 0 0 A A' B B' ha hb
  have hPt : As (star P) := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U P hPA
  have hQt : As (star Q) := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U Q hQA
  have hHA : As H := hProd hPt hQA
  have hComm (s : Fin 3) :
      let Y := f1JetOfCoeffs N fun n => if n = 0 then f1ZCoordY s else f1ZZero
      f1JetEqOn N U (H ⋆[N] Y) (Y ⋆[N] H) := by
    intro Y d q hq
    have hYA : As Y := by
      intro n hn
      have he : f1JetCoeff N n Y = (if n = 0 then f1ZCoordY s else f1ZZero) := by
        ext d y p; exact s7JetCoeff_ofCoeffs N n hn _ d y p
      rw [he]
      split_ifs
      · exact s7CoordY_isAnalytic ho hc s
      · exact hZA.1 U ho hc 0
    have hEq : f1JetEqOn N U ((P ⋆[N] Y) ⋆[N] star P) ((Q ⋆[N] Y) ⋆[N] star Q) := hAction s
    have hPQ : f1JetEqOn N U (((P ⋆[N] Y) ⋆[N] star P) ⋆[N] Q) ((Q ⋆[N] Y) ⋆[N] (star Q ⋆[N] Q)) :=
      fun e v hv => (hCong hEq (fun _ _ _ => rfl) e v hv).trans
        (hAssoc (hProd hQA hYA) hQt hQA e v hv)
    have hForward : f1JetEqOn N U ((P ⋆[N] Y) ⋆[N] H) (Q ⋆[N] Y) := fun e v hv => by
      rw [← hAssoc (hProd hPA hYA) hPt hQA e v hv,hPQ e v hv,
        hCong (fun _ _ _ => rfl) hQU.1 e v hv,hRight (hProd hQA hYA) e v hv]
    calc
      (H ⋆[N] Y) d q.1 q.2 = (star P ⋆[N] (Q ⋆[N] Y)) d q.1 q.2 := hAssoc hPt hQA hYA d q hq
      _ = (star P ⋆[N] ((P ⋆[N] Y) ⋆[N] H)) d q.1 q.2 :=
        (hCong (fun _ _ _ => rfl) hForward d q hq).symm
      _ = (star P ⋆[N] (P ⋆[N] (Y ⋆[N] H))) d q.1 q.2 :=
        hCong (fun _ _ _ => rfl) (hAssoc hPA hYA hHA) d q hq
      _ = ((star P ⋆[N] P) ⋆[N] (Y ⋆[N] H)) d q.1 q.2 := (hAssoc hPt hPA (hProd hYA hHA) d q hq).symm
      _ = (U₀ ⋆[N] (Y ⋆[N] H)) d q.1 q.2 := hCong hPU.1 (fun _ _ _ => rfl) d q hq
      _ = (Y ⋆[N] H) d q.1 q.2 := hLeft (hProd hYA hHA) d q hq
  have hCoefficient (A : F1JetSym N) (hA : f1JetIsNormalizedUnit N U A)
      {n : ℕ} (hn : n ≤ N) {q : F1PhasePt} (hq : q ∈ U) :
      f1JetCoeff N n A 0 q.1 q.2 = if n = 0 then 1 else 0 := by
    have hOne : U₀ 0 q.1 q.2 = 1 := by
      unfold U₀ f1JetOne f1JetOfCoeffs
      rw [Finset.sum_eq_single 0]
      · simp [f1ZOne,f1OfDrop,f1DropOne]
      · intro k _ h; simp [h,f1ZZero]
      · simp
    have he : f1JetCoeff N n A 0 q.1 q.2 = f1JetCoeff N n U₀ 0 q.1 q.2 :=
      congrArg (fun y => (coefficientPolynomial N y).coeff n) ((hA.2 q hq).trans hOne.symm)
    rw [he]
    simpa [U₀,f1ZOne,f1OfDrop,f1DropOne] using s7JetCoeff_one N n hn 0 q.1 q.2
  have hPtop {n : ℕ} (hn : n ≤ N) {q : F1PhasePt} (hq : q ∈ U) :
      f1JetCoeff N n (star P) 0 q.1 q.2 = if n = 0 then 1 else 0 := by
    change f1JetCoeff N n (f1JetOfCoeffs N fun k => f1ZAdjoint 0 (f1JetCoeff N k P)) 0 q.1 q.2 = _
    rw [s7JetCoeff_ofCoeffs N n hn,principalAdjoint]
    have hNeg : (q.1,-q.2) ∈ U := by
      simpa only [neg_one_smul] using hc q hq (-1) (neg_ne_zero.mpr one_ne_zero)
    exact hCoefficient P hPN hn hNeg
  have hHtop {n : ℕ} (hn : n ≤ N) {q : F1PhasePt} (hq : q ∈ U) :
      f1JetCoeff N n H 0 q.1 q.2 = if n = 0 then 1 else 0 := by
    unfold H f1JetProd
    rw [s7JetCoeff_ofCoeffs N n hn, Finset.sum_eq_single 0]
    · rw [principalProd,hPtop (Nat.zero_le N) hq]
      simp only [↓reduceIte,one_mul,Nat.sub_zero]
      exact hCoefficient Q hQN hn hq
    · intro a ha hne
      rw [principalProd,hPtop (by have h := Finset.mem_range.mp ha; omega) hq,ite_eq_right hne,zero_mul]
    · simp
  have hCommCoeff (n : ℕ) (hn : n ≤ N) (s : Fin 3) :
      f1ZEqOn U (f1ZComm 0 0 (f1JetCoeff N n H) (f1ZCoordY s)) f1ZZero := by
    intro d q hq
    let Y := f1JetOfCoeffs N fun r => if r = 0 then f1ZCoordY s else f1ZZero
    have hCY (r : ℕ) (hr : r ≤ N) :
        f1JetCoeff N r Y = (if r = 0 then f1ZCoordY s else f1ZZero) := by
      ext e y p
      exact s7JetCoeff_ofCoeffs N r hr _ e y p
    have hc' := (s7JetEqOn_iff_coeff N U (H ⋆[N] Y) (Y ⋆[N] H)).mp (hComm s) n hn d q hq
    have hL : f1JetCoeff N n (H ⋆[N] Y) d q.1 q.2 =
        f1ZProd 0 0 (f1JetCoeff N n H) (f1ZCoordY s) d q.1 q.2 := by
      unfold f1JetProd
      rw [s7JetCoeff_ofCoeffs N n hn, Finset.sum_eq_single n]
      · rw [Nat.sub_self,hCY 0 (Nat.zero_le N),ite_eq_left rfl]
      · intro a ha hne
        have hal := Finset.mem_range.mp ha
        rw [hCY (n-a) (by omega),ite_eq_right (by omega),s7ZProd_zero_right]
      · simp
    have hR : f1JetCoeff N n (Y ⋆[N] H) d q.1 q.2 =
        f1ZProd 0 0 (f1ZCoordY s) (f1JetCoeff N n H) d q.1 q.2 := by
      unfold f1JetProd
      rw [s7JetCoeff_ofCoeffs N n hn, Finset.sum_eq_single 0]
      · rw [hCY 0 (Nat.zero_le N),ite_eq_left rfl,Nat.sub_zero]
      · intro a ha hne
        have hal := Finset.mem_range.mp ha
        rw [hCY a (by omega),ite_eq_right hne,s7ZProd_zero_left]
      · simp
    unfold f1ZComm f1ZSub f1ZZero
    rw [← hL,← hR,hc']; ring
  have hH : f1JetEqOn N U H U₀ := by
    refine (s7JetEqOn_iff_coeff N U H U₀).mpr ?_
    intro n hn
    let Z := f1JetCoeff N n H
    let D := if n = 0 then Z else f1ZAdd f1ZOne Z
    have hDA : f1ZIsAnalytic 0 U D := by
      dsimp only [D]
      split_ifs
      · exact hHA n hn
      · exact hZA.2.2.2.1 U 0 _ _ (hZA.2.1 U ho hc) (hHA n hn)
    have hDF : f1ZIsFormalAnalytic 0 U D := ⟨ho,hc,hDA.1,hDA.2.2.2.1⟩
    have hDN : f1FirstUnitClass U D := ⟨hDA.1,fun q hq => by
      dsimp only [D]
      split_ifs with h
      · simpa only [Z,h,↓reduceIte] using hHtop hn hq
      · have hz := hHtop hn hq
        dsimp only [Z]
        rw [ite_eq_right h] at hz
        simp [f1ZAdd,f1ZOne,f1OfDrop,f1DropOne,hz]⟩
    have hDC : ∀ s, f1ZEqOn U (f1ZComm 0 0 D (f1ZCoordY s)) f1ZZero := by
      intro s d q hq
      dsimp only [D]
      split_ifs
      · exact hCommCoeff n hn s d q hq
      · have hY := s7CoordY_isAnalytic ho hc s
        unfold f1ZComm f1ZSub
        have hAf := fun k => ((hZA.2.1 U ho hc).2.2.2.1 k).1
        have hZf := fun k => ((hHA n hn).2.2.2.1 k).1
        rw [hZP.2.2.2.2.2.1 0 0 U ho f1ZOne Z _ hAf hZf d q hq,
          hZP.2.2.2.2.2.2.1 0 0 U ho _ f1ZOne Z hAf hZf d q hq]
        unfold f1ZAdd
        rw [hZP.2.2.2.1 U 0 _ hY d q hq,hZP.2.2.2.2.1 U 0 _ hY d q hq]
        have hh := hCommCoeff n hn s d q hq
        unfold f1ZComm f1ZSub f1ZZero at hh
        unfold Z f1ZZero
        linear_combination hh
    have hD := hF8.2.2.2.2.1.1 U D hDF hDN hDC
    intro e q hq
    change Z e q.1 q.2 = f1JetCoeff N n (f1JetOne N) e q.1 q.2
    rw [s7JetCoeff_one N n hn]
    by_cases he : n = 0
    · simpa [D,he] using hD e q hq
    · have hh := hD e q hq
      simp only [D,ite_eq_right he,f1ZAdd] at hh ⊢
      linear_combination hh
  intro d q hq
  calc
    P d q.1 q.2 = (P ⋆[N] U₀) d q.1 q.2 := (hRight hPA d q hq).symm
    _ = (P ⋆[N] H) d q.1 q.2 := (hCong (fun _ _ _ => rfl) hH d q hq).symm
    _ = ((P ⋆[N] star P) ⋆[N] Q) d q.1 q.2 := (hAssoc hPA hPt hQA d q hq).symm
    _ = (U₀ ⋆[N] Q) d q.1 q.2 := hCong hPU.2 (fun _ _ _ => rfl) d q hq
    _ = Q d q.1 q.2 := hLeft hQA d q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
