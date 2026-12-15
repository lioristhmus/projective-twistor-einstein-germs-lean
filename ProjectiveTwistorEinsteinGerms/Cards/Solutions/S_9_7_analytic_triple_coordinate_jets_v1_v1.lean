module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_coordinate_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

private def s6DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s6DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s6DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s6DY_eq (i : Fin 3) : f1DY i = s6DirD (s6DirY i) := rfl
private theorem s6DP_eq (i : Fin 3) : f1DP i = s6DirD (s6DirP i) := rfl
private theorem s6JointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => s6DirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hEq : Set.EqOn (fun x : E × F1PhasePt => s6DirD v (fun z => F (x.1, z)) x.2)
      (fun x : E × F1PhasePt => fderiv ℂ F x ((0 : E), v)) (Ω ×ˢ U) := by
    intro x hx
    let ι : F1PhasePt → E × F1PhasePt := fun z => (x.1, z)
    let L : F1PhasePt →L[ℂ] E × F1PhasePt :=
      (0 : F1PhasePt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F1PhasePt)
    have hι : HasFDerivAt ι L x.2 := (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := (hF x hx).differentiableAt.hasFDerivAt.comp (f := ι) x.2 hι
    unfold s6DirD
    change fderiv ℂ (F ∘ ι) x.2 v = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl
  have hAna : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x ((0 : E), v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s6JointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (s6DirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have h1 := s6JointDirD_analyticOnNhd v hΩ hU hF
    simpa only [Function.iterate_succ_apply] using ih h1

private theorem s6JointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s6JointDirD_iter_analyticOnNhd (s6DirY 2) (α 2) hΩ hU
    (s6JointDirD_iter_analyticOnNhd (s6DirY 1) (α 1) hΩ hU
      (s6JointDirD_iter_analyticOnNhd (s6DirY 0) (α 0) hΩ hU hF))

private theorem s6JointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s6JointDirD_iter_analyticOnNhd (s6DirP 2) (β 2) hΩ hU
    (s6JointDirD_iter_analyticOnNhd (s6DirP 1) (β 1) hΩ hU
      (s6JointDirD_iter_analyticOnNhd (s6DirP 0) (β 0) hΩ hU hF))

private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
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



private theorem analyticity_prod (hF1 : T_f_1_local_model_v1) {R : ℝ} {U : Set F1PhasePt}
    {F G : ℂ → F1ZSym}
    (hF : f4FamilyIsAnalytic 0 (ball (0 : ℂ) R) U F)
    (hG : f4FamilyIsAnalytic 0 (ball (0 : ℂ) R) U G) :
    f4FamilyIsFormalAnalytic 0 (ball (0 : ℂ) R) U (fun a => f1ZProd 0 0 (F a) (G a)) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨isOpen_ball,hF.1.2.1,hF.1.2.2.1,fun a _ d hd q _ => ?_,fun n => ⟨?_,?_⟩⟩
  · unfold f1ZProd f1OfDrop
    dsimp only
    rw [ite_eq_right (by omega : ¬ d ≤ 0+0)]
  · intro x hx
    unfold f1ZProd f1OfDrop
    simp only [show (0 : ℤ) - (n : ℤ) ≤ 0 + 0 by omega, ↓reduceIte,
      show (0 + 0 - (0 - (n : ℤ))).toNat = n by omega]
    unfold f1DropProd f1MultiSum
    refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
      Finset.analyticAt_fun_sum _ fun h _ => Finset.analyticAt_fun_sum _ fun k _ => ?_
    let α : Fin 3 → ℕ := ![h,k,n-a-b-h-k]
    exact (analyticAt_const.mul
      (s6JointIterP_analyticOnNhd α isOpen_ball hF.1.2.1 (hF.1.2.2.2.2 a).1 x hx)).mul
      (s6JointIterY_analyticOnNhd α isOpen_ball hG.1.2.1 (hG.1.2.2.2.2 b).1 x hx)
  · intro a ha
    exact ((hZA.2.2.2.2.2.2.2.1 U 0 0 _ _ (s6Family_eval hF ha) (s6Family_eval hG ha)).2.2.2.1 n).2

private theorem analyticity_adjoint (hF1 : T_f_1_local_model_v1) {R : ℝ} {U : Set F1PhasePt}
    {F : ℂ → F1ZSym} (hF : f4FamilyIsAnalytic 0 (ball (0 : ℂ) R) U F) :
    f4FamilyIsFormalAnalytic 0 (ball (0 : ℂ) R) U (fun a => f1ZAdjoint 0 (F a)) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨isOpen_ball,hF.1.2.1,hF.1.2.2.1,fun a _ d hd q _ => ?_,fun n => ⟨?_,?_⟩⟩
  · unfold f1ZAdjoint f1OfDrop
    dsimp only
    rw [ite_eq_right (not_le.mpr hd)]
  · intro x hx
    unfold f1ZAdjoint f1OfDrop
    simp only [show (0 : ℤ) - (n : ℤ) ≤ 0 by omega, ↓reduceIte,
      show (0 - (0 - (n : ℤ))).toNat = n by omega]
    unfold f1DropAdjoint f1MultiSum
    refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun h _ =>
      Finset.analyticAt_fun_sum _ fun k _ => ?_
    let α : Fin 3 → ℕ := ![h,k,n-b-h-k]
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    have hMap (z : F1PhasePt) (hz : z ∈ U) : L z ∈ U := by
      simpa [L] using hF.1.2.2.1 z hz (-1) (by norm_num)
    have hJ : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => f1NegMom (f1Piece (f1ToDrop 0 (F y.1)) b) y.2)
        (ball (0 : ℂ) R ×ˢ U) := by
      intro y hy
      have hLin : AnalyticAt ℂ (fun v : ℂ × F1PhasePt => (v.1,L v.2)) y :=
        ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
          (L.comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))).analyticAt y
      change AnalyticAt ℂ (fun v : ℂ × F1PhasePt => f1ZPiece (F v.1) (0 - (b : ℤ)) (L v.2)) y
      exact ((hF.1.2.2.2.2 b).1 (y.1,L y.2) ⟨hy.1,hMap y.2 hy.2⟩).comp (f := fun v : ℂ × F1PhasePt => (v.1,L v.2)) hLin
    exact analyticAt_const.mul (s6JointIterP_analyticOnNhd α isOpen_ball hF.1.2.1
      (s6JointIterY_analyticOnNhd α isOpen_ball hF.1.2.1 hJ) x hx)
  · intro a ha
    exact ((hZA.2.2.2.2.2.2.2.2.1 U 0 _ (s6Family_eval hF ha)).2.2.2.1 n).2

set_option maxHeartbeats 1800000 in
theorem S_9_7_analytic_triple_coordinate_jets_v1_v1
    (hFU : T_f_7_fund_unit_v1) (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_analytic_triple_coordinate_jets_v1 := by
  intro ι E _ _ N R Ω μ U O_par O O3_par O3 O4 r φ B C E_cl hμ hU h3 hDec
    i j l C_N
  have hR : 0 < R := zero_lt_one.trans hDec.1
  let W := O3 i j l
  let A := fun a => C i j l a μ
  have hC := hDec.2.2.2.2.2.2.2.2.2.1 i j l
  have hA := s6Family_comp hC.1 isOpen_ball
    (show AnalyticOnNhd ℂ (fun a : ℂ => (a,μ)) (ball (0 : ℂ) R) from
      fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ ha => ⟨ha,hμ⟩)
  have hoW := hA.1.2.1
  have hcW := hA.1.2.2.1
  have hAstar := analyticity_adjoint hF1 hA
  have hJstar := hFU.2.2.1 0 R W N 0 A hR hoW hcW hA.1
  have hAn (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 W (f1JetCoeff N n C_N) := by
    have he : f1JetCoeff N n C_N = fun d y p =>
        ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => A a d y p) 0 := by
      ext d y p
      exact s7JetCoeff_ofCoeffs N n hn _ d y p
    rw [he]
    exact hFU.2.2.2.2.1 R W 0 A hR hA n
  have hNorm : f1JetIsNormalizedUnit N W C_N := by
    constructor
    · intro e he q hq
      change f4ParamJet N 0 A e q.1 q.2 = 0
      have hz (n : ℕ) : ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => A a e q.1 q.2) 0 = 0 := by
        have heq : (fun a => A a e q.1 q.2) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR)
            (fun a ha => (hC.2.1 a ha μ hμ).1.1 e he q hq)
        rw [heq.iteratedDeriv_eq n]
        cases n <;> simp
      unfold f4ParamJet f1JetOfCoeffs
      refine Finset.sum_eq_zero fun n _ => ?_
      dsimp only
      rw [hz,zero_smul]
    · intro q hq
      change f4ParamJet N 0 A 0 q.1 q.2 = 1
      have hh (n : ℕ) : ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => A a 0 q.1 q.2) 0 =
          if n = 0 then 1 else 0 := by
        have heq : (fun a => A a 0 q.1 q.2) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR)
            (fun a ha => (hC.2.1 a ha μ hμ).1.2 q hq)
        rw [heq.iteratedDeriv_eq n]
        cases n with
        | zero => simp
        | succ n =>
          rw [iteratedDeriv_succ', show deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 from funext fun _ => deriv_const _ _]
          cases n <;> simp
      unfold f4ParamJet f1JetOfCoeffs
      rw [Finset.sum_eq_single 0]
      · dsimp only
        rw [hh]
        simp
      · intro n _ hn
        dsimp only
        rw [hh,ite_eq_right hn,zero_smul]
      · simp
  have hConst : f4ParamJet N 0 (fun _ => f1ZOne) = f1JetOne N := s7ParamJet_const N 0 f1ZOne
  have hCong := hBCH.1.1 N W hoW 0 0
  have hUnit : f1JetIsUnitary N 0 W C_N := by
    constructor
    · intro d q hq
      have hP := hFU.2.1 0 R W N 0 0 (fun a => f1ZAdjoint 0 (A a)) A hR hoW hAstar hA.1
      have hInit := s7ParamJet_congr hR N (U := W)
        (F := fun a => f1ZProd 0 0 (f1ZAdjoint 0 (A a)) (A a)) (G := fun _ => f1ZOne)
        (fun a ha => (hC.2.1 a ha μ hμ).2.1)
      rw [hCong _ _ _ _ (fun e z hz => (hJstar e z hz).symm) (fun _ _ _ => rfl) d q hq,
        ← hP d q hq,hInit d q hq,hConst]
    · intro d q hq
      have hP := hFU.2.1 0 R W N 0 0 A (fun a => f1ZAdjoint 0 (A a)) hR hoW hA.1 hAstar
      have hInit := s7ParamJet_congr hR N (U := W)
        (F := fun a => f1ZProd 0 0 (A a) (f1ZAdjoint 0 (A a))) (G := fun _ => f1ZOne)
        (fun a ha => (hC.2.1 a ha μ hμ).2.2)
      rw [hCong _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => (hJstar e z hz).symm) d q hq,
        ← hP d q hq,hInit d q hq,hConst]
  refine ⟨hAn,hNorm,hUnit,?_⟩
  intro s Y Y_N
  have hY := s6CoordY_isAnalytic (hU i).1 (hU i).2 s
  let P := fun a => φ l i a μ 0 Y
  have hP := ((hDec.2.2.1 l i).2.1 0 μ (fun _ => Y) hμ (s6Family_const isOpen_ball hY)).1
  have hTriple (a : ℂ) (ha : a ∈ ball (0 : ℂ) R) :
      f1ZEqOn W (φ i j a μ 0 (φ j l a μ 0 (P a)))
        (f1ZProd 0 0 (f1ZProd 0 0 (A a) Y) (f1ZAdjoint 0 (A a))) := by
    have hQ := s6Family_eval hP ha
    have hDec3 := hDec.2.2.2.2.2.2.2.2.2.2.2.1 i j l 0 a μ (P a) ha hμ hQ
    have hInv := hDec.2.2.2.2.2.2.2.2.1 i l 0 a μ Y ha hμ hY
    have hProd := hF1.2.2.2.2.2.2.2.2.2.2.2.1 W hoW 0 0
    have hMid : f1ZEqOn W (f1ZProd 0 0 (A a) (φ i l a μ 0 (P a)))
        (f1ZProd 0 0 (A a) Y) :=
      hProd _ _ _ _ (fun _ _ _ => rfl) (fun d q hq => hInv d q (h3 i j l hq))
    exact fun d q hq => (hDec3 d q hq).trans (hProd _ _ _ _ hMid (fun _ _ _ => rfl) d q hq)
  have hY_W := s6Family_const (E := ℂ) (Ω := ball (0 : ℂ) R) isOpen_ball
    (s6CoordY_isAnalytic hoW hcW s)
  have hAY := analyticity_prod hF1 hA hY_W
  have hTripleJet := s7ParamJet_congr hR N (U := W)
    (F := fun a => φ i j a μ 0 (φ j l a μ 0 (P a)))
    (G := fun a => f1ZProd 0 0 (f1ZProd 0 0 (A a) Y) (f1ZAdjoint 0 (A a))) hTriple
  have hAYJet := hFU.2.1 0 R W N 0 0 A (fun _ => Y) hR hoW hA.1 hY_W.1
  have hTJet := hFU.2.1 0 R W N 0 0 (fun a => f1ZProd 0 0 (A a) Y)
    (fun a => f1ZAdjoint 0 (A a)) hR hoW hAY hAstar
  intro d q hq
  rw [hTripleJet d q hq,hTJet d q hq]
  unfold f1JetAd
  have hIn : f1JetEqOn N W (f4ParamJet N 0 (fun a => f1ZProd 0 0 (A a) Y))
      (f1JetProd N 0 0 C_N Y_N) := by
    intro e v hv
    simpa only [s7ParamJet_const N 0 Y] using hAYJet e v hv
  exact hCong _ _ _ _ hIn hJstar d q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
