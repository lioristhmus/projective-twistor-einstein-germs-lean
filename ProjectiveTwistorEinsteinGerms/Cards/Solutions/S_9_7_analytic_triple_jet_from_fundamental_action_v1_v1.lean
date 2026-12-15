module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_jet_from_fundamental_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_coordinate_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_fundamental_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_normalized_finite_unit_coordinate_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

/-- Helper: constant family `fun _ => P` is `f4FamilyIsAnalytic`. -/
private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

/-- Coordinate symbol `f1ZCoordY s` is `f1ZIsAnalytic 0 U` on any conic open `U`. -/
private theorem s6CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd _ _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)], hU, hUc, fun r => ?_, fun K hK _ => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY s)) r = fun q => if r = 0 then q.1 s else 0 := by
      ext q; unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    rw [hEq]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ c hc => by simp⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
      (((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous.continuousOn)
    refine ⟨max 0 M0, 1, le_max_left 0 M0, one_pos, fun r q hq => ?_⟩
    unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
    rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (hM0 q hq) (le_max_right 0 M0)
    · simp only [hr, ↓reduceIte, norm_zero]; positivity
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


private theorem s7ParamJet_congr {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (N : ℕ) {F G : ℂ → F1ZSym}
    (hFG : ∀ a ∈ Metric.ball a0 r_a, f1ZEqOn U (F a) (G a)) :
    f1JetEqOn N U (f4ParamJet N a0 F) (f4ParamJet N a0 G) := by
  rw [s7JetEqOn_iff_coeff]
  intro k hk d q hq
  unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
  have hev : (fun a => F a d q.1 q.2) =ᶠ[𝓝 a0] fun a => G a d q.1 q.2 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun a ha => hFG a ha d q hq
  rw [hev.iteratedDeriv_eq k]

/-- `f4ParamJet N a0` sends `fun _ => P` to `f1JetOfCoeffs N (if k = 0 then P else 0)`. -/
private theorem s7ParamJet_const (N : ℕ) (a0 : ℂ) (P : F1ZSym) :
    f4ParamJet N a0 (fun _ => P) = f1JetOfCoeffs N (fun k => if k = 0 then P else f1ZZero) := by
  ext d y p
  unfold f4ParamJet f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp
  | succ k =>
    have h0 : iteratedDeriv (k + 1) (fun _ : ℂ => P d y p) a0 = 0 := by
      rw [iteratedDeriv_succ', show deriv (fun _ : ℂ => P d y p) = fun _ => 0 from funext fun _ => deriv_const _ _]
      cases k <;> simp
    simp [h0, f1ZZero]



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


set_option maxHeartbeats 3400000 in
theorem S_9_7_analytic_triple_jet_from_fundamental_action_v1_v1
    (hCoordinates : T_9_7_analytic_triple_coordinate_jets_v1)
    (hAction : T_9_7_analytic_triple_fundamental_action_v1)
    (hUnique : T_9_7_normalized_finite_unit_coordinate_uniqueness_v1)
    (hFU : T_f_7_fund_unit_v1) (hJE : T_f_7_jet_equiv_v1)
    (hBCH : T_f_1_jet_bch_v1) (hF1 : T_f_1_local_model_v1) :
    T_9_7_analytic_triple_jet_from_fundamental_action_v1 := by
  intro ι E _ _ N R Ω μ U O_par O O3_par O3 O4 r φ B C E_cl hμ hU h3 hDec
    i j l W M V V' b A C_fund hoW hcW hoM hcM hoV hcV hoV' hcV' hsW hsM
    hWO₃ hWP₁ hWP₃ hMP₂ hVV' hG E_ij E_jl E_il hL₁ hL₂ hL₃ hRef K hKA hKN hKF
  let L := f4ParamJet N 0 (fun a => C i j l a μ)
  have hR : 0 < R := zero_lt_one.trans hDec.1
  have hG₁ := s6Family_restrict (hG i j).1 isOpen_ball Subset.rfl hoW hcW hWP₁
  have hG₂ := s6Family_restrict (hG j l).1 isOpen_ball Subset.rfl hoM hcM hMP₂
  have hG₃ := s6Family_restrict (hG i l).1 isOpen_ball Subset.rfl hoW hcW hWP₃
  have hS₁ : ∀ a ∈ ball (0 : ℂ) R,
      f1ZEqOn W (f1ZAdjoint 1 (B i j a μ)) (f1ZSmul (-1) (B i j a μ)) :=
    fun a ha d q hq => (hG i j).2 a ha d q (hWP₁ hq)
  have hS₂ : ∀ a ∈ ball (0 : ℂ) R,
      f1ZEqOn M (f1ZAdjoint 1 (B j l a μ)) (f1ZSmul (-1) (B j l a μ)) :=
    fun a ha d q hq => (hG j l).2 a ha d q (hMP₂ hq)
  have hS₃ : ∀ a ∈ ball (0 : ℂ) R,
      f1ZEqOn W (f1ZAdjoint 1 (B i l a μ)) (f1ZSmul (-1) (B i l a μ)) :=
    fun a ha d q hq => (hG i l).2 a ha d q (hWP₃ hq)
  have hA₁ := hFU.1 N R W (fun a => B i j a μ) hR hsW hG₁ hS₁
  have hA₂ := hFU.1 N R M (fun a => B j l a μ) hR hsM hG₂ hS₂
  have hA₃ := hFU.1 N R W (fun a => B i l a μ) hR hsW hG₃ hS₃
  have hL := hCoordinates ι E N R Ω μ U O_par O O3_par O3 O4 r φ B C E_cl hμ hU h3 hDec i j l
  have hCoordinateAction (s : Fin 3) :
      let Y := f1JetOfCoeffs N fun n => if n = 0 then f1ZCoordY s else f1ZZero
      f1JetIsUnitary N 0 W K ∧
      f1JetEqOn N W (f1JetAd N 0 0 L (f1JetAdjoint N 0 L) Y)
        (f1JetAd N 0 0 K (f1JetAdjoint N 0 K) Y) := by
    intro Y
    let y := f1ZCoordY s
    let P := fun a => φ l i a μ 0 y
    let Q := fun a => φ j l a μ 0 (P a)
    let P_N := f4ParamJet N 0 P
    let Q_N := f4ParamJet N 0 Q
    let X := f4ParamJet N 0 (fun a => φ i j a μ 0 (Q a))
    have hY := s6CoordY_isAnalytic (hU i).1 (hU i).2 s
    have hP := ((hDec.2.2.1 l i).2.1 0 μ (fun _ => y) hμ (s6Family_const isOpen_ball hY)).1
    have hPV := s6Family_restrict hP isOpen_ball Subset.rfl hoV hcV hVV'
    have hQ := ((hDec.2.2.2.2.2.1 j l i).2.1 0 μ P hμ hPV).1
    have hPN (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 V' (f1JetCoeff N n P_N) := by
      have he : f1JetCoeff N n P_N = fun d y p =>
          ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => P a d y p) 0 := by
        ext d y p
        exact s7JetCoeff_ofCoeffs N n hn _ d y p
      rw [he]
      exact hFU.2.2.2.2.1 R V' 0 P hR hP n
    have hQN (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 M (f1JetCoeff N n Q_N) := by
      have he : f1JetCoeff N n Q_N = fun d y p =>
          ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => Q a d y p) 0 := by
        ext d y p
        exact s7JetCoeff_ofCoeffs N n hn _ d y p
      rw [he]
      exact hFU.2.2.2.2.1 R M 0 Q hR hQ n
    have hYN (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 W (f1JetCoeff N n Y) := by
      have he : f1JetCoeff N n Y = (if n = 0 then y else f1ZZero) := by
        ext d y p
        exact s7JetCoeff_ofCoeffs N n hn _ d y p
      rw [he]
      split_ifs
      · exact s6CoordY_isAnalytic hoW hcW s
      · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 W hoW hcW 0
    have hAd₁ := hJE.2.2 N R M W (r i j) E_ij (fun a => B i j a μ) (fun a m => φ i j a μ m) 0 Q
      hR hoM hoW hcW hL₁ hG₁ hS₁ (fun Q' hQ' => by
        have h := (hDec.2.2.2.2.2.2.1 i j l).2.1 0 μ Q' hμ hQ'
        exact ⟨(s6Family_restrict h.1 isOpen_ball Subset.rfl hoW hcW hWO₃).1,
          fun d q hq => h.2.1 d q (hWO₃ hq),
          fun a ha d hd q hq => h.2.2 a ha d hd q (hWO₃ hq)⟩) hQ
    have hAd₂ := hJE.2.2 N R V M (r j l) E_jl (fun a => B j l a μ) (fun a m => φ j l a μ m) 0 P
      hR hoV hoM hcM hL₂ hG₂ hS₂ (fun P' hP' => by
        have h := (hDec.2.2.2.2.2.1 j l i).2.1 0 μ P' hμ hP'
        exact ⟨h.1.1,h.2⟩) hPV
    have hAd₃ := hJE.2.2 N R V' W (r i l) E_il (fun a => B i l a μ) (fun a m => φ i l a μ m) 0 P
      hR hoV' hoW hcW hL₃ hG₃ hS₃ (fun P' hP' => by
        have h := (hDec.2.2.2.2.1 i l).2.1 0 μ P' hμ hP'
        exact ⟨(s6Family_restrict h.1 isOpen_ball Subset.rfl hoW hcW (hWO₃.trans (h3 i j l))).1,
          fun d q hq => h.2.1 d q (h3 i j l (hWO₃ hq)),
          fun a ha d hd q hq => h.2.2 a ha d hd q (h3 i j l (hWO₃ hq))⟩) hP
    have hYn : f1JetEqOn N W (f4ParamJet N 0 (fun a => φ i l a μ 0 (P a))) Y := by
      have h := s7ParamJet_congr hR N (U := W)
        (F := fun a => φ i l a μ 0 (P a)) (G := fun _ => y) (fun a ha d q hq =>
          hDec.2.2.2.2.2.2.2.2.1 i l 0 a μ y ha hμ hY d q (h3 i j l (hWO₃ hq)))
      simpa only [s7ParamJet_const N 0 y] using h
    have hP₀ := fun n hn => selectedTriple_analytic_mono hoV hcV hVV' (hPN n hn)
    have hStep := s7JetExtend_laws (N := N) hL₂
    have hRefJet : f1JetEqOn N W (f1JetExtend N (r i j) (f1JetExtend N (r j l) P_N))
        (f1JetExtend N (r i l) P_N) := by
      refine (s7JetEqOn_iff_coeff N W _ _).mpr ?_
      intro n hn d q hq
      unfold f1JetExtend
      rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_ofCoeffs N n hn]
      have he : f1JetCoeff N n (f1JetOfCoeffs N fun k => r j l (f1JetCoeff N k P_N)) =
          r j l (f1JetCoeff N n P_N) := by
        ext d y p
        exact s7JetCoeff_ofCoeffs N n hn _ d y p
      rw [he]
      exact hRef _ (hPN n hn) d q hq
    have hY3 : f1JetEqOn N W
        (f1JetAd N N 0 (A i l) (f1JetAdjoint N N (A i l))
          (f1JetExtend N (r i j) (f1JetExtend N (r j l) P_N))) Y := by
      intro d q hq
      have hCong := hBCH.1.1 N W hoW
      unfold f1JetAd
      rw [hCong (N+0) N _ _ _ _
        (hCong N 0 _ _ _ _ (fun _ _ _ => rfl) hRefJet) (fun _ _ _ => rfl) d q hq]
      exact (hAd₃ d q hq).symm.trans (hYn d q hq)
    have hFin := hAction N W M (r i j) E_ij (A i j) (A j l) (A i l)
      (f1JetExtend N (r j l) P_N) Q_N X Y K hoW hcW hoM hcM hL₁
      (hA₁.2.1 1) (hA₂.2.1 1) (hA₃.2.1 1)
      (hA₁.2.2.2.2.1 1) (hA₂.2.2.2.2.1 1) (hA₃.2.2.2.2.1 1)
      (hStep.2.1 0 P_N hP₀) hQN hYN hKA hKF
      (fun d q hq => (hAd₂ d q hq).symm) (fun d q hq => (hAd₁ d q hq).symm) hY3
    exact ⟨hFin.1,fun d q hq => ((hL.2.2.2 s d q (hWO₃ hq)).symm).trans (hFin.2 d q hq)⟩
  exact hUnique N W L K hoW hcW
    (fun n hn => selectedTriple_analytic_mono hoW hcW hWO₃ (hL.1 n hn)) hKA
    ⟨fun d hd q hq => hL.2.1.1 d hd q (hWO₃ hq),fun q hq => hL.2.1.2 q (hWO₃ hq)⟩ hKN
    ⟨fun d q hq => hL.2.2.1.1 d q (hWO₃ hq),fun d q hq => hL.2.2.1.2 d q (hWO₃ hq)⟩
    (hCoordinateAction 0).1 (fun s => (hCoordinateAction s).2)

end ProjectiveTwistorEinsteinGerms.Cards

end
