module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1b_elem_assoc_and_pres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1c_action_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1d_division_and_end_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Stage-1d of Appendix G.1 (`S_g_1d_division_and_end_v1_v1`)

Constructive Stage-1d proof of `T_g_1d_division_and_end_v1` (exact analytic division by the finite
left ideal `ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}`, order-zero half-form Lie invariance, and `End(ℳ_0) = ℂ / 𝒪_S`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators
private lemma sg1Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

open Filter Set
open scoped Topology BigOperators


private def sg1DirD {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℂ f x v


private def sg1DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)


private def sg1DirT : G1ModPt := (0, 1)


private def sg1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)


private def sg1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)


private theorem sg1ZProd_apply (m n : ℤ) (P Q : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZProd m n P Q d y p =
      if d ≤ m + n then
        f1DropProd (f1ToDrop m P) (f1ToDrop n Q) (m + n - d).toNat y p
      else 0 := rfl


private theorem sg1ClosedBall_prod {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (x : E) (y : F) (r : ℝ) :
    Metric.closedBall (x, y) r = Metric.closedBall x r ×ˢ Metric.closedBall y r := by
  ext ⟨a, b⟩
  simp [Metric.mem_closedBall, Prod.dist_eq]


private theorem sg1Deriv_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {g : ℂ → E} {x v : E} {w0 : ℂ}
    (hg0 : g w0 = x) (hf : DifferentiableAt ℂ f x) (hg : HasDerivAt g v w0) :
    deriv (fun w => f (g w)) w0 = fderiv ℂ f x v := by
  have h : HasFDerivAt f (fderiv ℂ f x) (g w0) := by rw [hg0]; exact hf.hasFDerivAt
  exact (h.comp_hasDerivAt w0 hg).deriv


private theorem sg1DirD_of_const_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (h : ∀ w : ℂ, f (x + w • v) = f x) :
    sg1DirD v f x = 0 := by
  by_cases hd : DifferentiableAt ℂ f x
  · have hL : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
      let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) 0 :=
        ((M.hasFDerivAt (x := 0)).const_add x).hasDerivAt
      have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    have h1 := sg1Deriv_comp (by simp) hd hL
    have h2 : deriv (fun w : ℂ => f (x + w • v)) 0 = 0 := by
      have heq : (fun w : ℂ => f (x + w • v)) = fun _ => f x := funext h
      rw [heq]; exact deriv_const 0 _
    exact h1.symm.trans h2
  · simp [sg1DirD, fderiv_zero_of_not_differentiableAt hd]


private def sg1CoordYCLM (j : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)


private def sg1CoordPCLM (j : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)


private theorem sg1ProjY_hasFDerivAt (j : Fin 3) (pt : F1PhasePt) :
    HasFDerivAt (fun q : F1PhasePt => q.1 j) (sg1CoordYCLM j) pt :=
  (sg1CoordYCLM j).hasFDerivAt


private theorem sg1ProjY_diffAt (j : Fin 3) (pt : F1PhasePt) :
    DifferentiableAt ℂ (fun q : F1PhasePt => q.1 j) pt :=
  (sg1ProjY_hasFDerivAt j pt).differentiableAt


private theorem sg1ProjY_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.1 j) pt :=
  (sg1CoordYCLM j).analyticAt pt


private theorem sg1ProjP_hasFDerivAt (j : Fin 3) (pt : F1PhasePt) :
    HasFDerivAt (fun q : F1PhasePt => q.2 j) (sg1CoordPCLM j) pt :=
  (sg1CoordPCLM j).hasFDerivAt


private theorem sg1ProjP_diffAt (j : Fin 3) (pt : F1PhasePt) :
    DifferentiableAt ℂ (fun q : F1PhasePt => q.2 j) pt :=
  (sg1ProjP_hasFDerivAt j pt).differentiableAt


private theorem sg1ProjP_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.2 j) pt :=
  (sg1CoordPCLM j).analyticAt pt


private theorem sg1AnalyticAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => w ^ k) z := by
  cases k with
  | ofNat n =>
    have heq : (fun w : ℂ => w ^ Int.ofNat n) = (id : ℂ → ℂ) ^ n :=
      funext fun w => zpow_natCast w n
    rw [heq]
    exact (analyticAt_id (𝕜 := ℂ)).pow n
  | negSucc n =>
    have heq : (fun w : ℂ => w ^ Int.negSucc n) = fun w : ℂ => (w ^ (n + 1))⁻¹ :=
      funext fun w => zpow_negSucc w n
    rw [heq]
    exact ((analyticAt_id (𝕜 := ℂ)).pow (n + 1)).inv (pow_ne_zero (n + 1) hz)


private theorem sg1P0_zpow_analyticAt (k : ℤ) {pt : F1PhasePt} (hp0 : pt.2 0 ≠ 0) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.2 0 ^ k) pt :=
  AnalyticAt.comp (f := fun q : F1PhasePt => q.2 0) (g := fun w : ℂ => w ^ k)
    (sg1AnalyticAt_zpow k hp0) (sg1ProjP_analyticAt 0 pt)


private theorem sg1Snd_zpow_analyticAt (k : ℤ) {qt : G1ModPt} (ht : qt.2 ≠ 0) :
    AnalyticAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
  AnalyticAt.comp (f := fun x : G1ModPt => x.2) (g := fun w : ℂ => w ^ k)
    (sg1AnalyticAt_zpow k ht) analyticAt_snd


private theorem sg1DifferentiableAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => w ^ k) z :=
  (hasDerivAt_zpow k z (Or.inl hz)).differentiableAt


private theorem sg1DirD_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sg1DirD v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv


private theorem sg1DirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sg1DirD v f) U :=
  fun x hx => sg1DirD_analyticAt v (hf x hx)


private theorem sg1DirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((sg1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sg1DirD_analyticOnNhd v ih


private theorem sg1DirD_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) (x : E) : sg1DirD v (fun _ => c) x = 0 := by
  simp [sg1DirD]


private theorem sg1DirD_iter_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) (c : ℂ) (x : E) :
    (sg1DirD v)^[n] (fun _ => c) x = if n = 0 then c else 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n _ =>
    rw [Function.iterate_succ_apply]
    have h0 : sg1DirD v (fun _ => c) = fun _ => 0 := funext (sg1DirD_const v c)
    rw [h0]
    have hz : ∀ k : ℕ, (sg1DirD v)^[k] (fun _ : E => (0 : ℂ)) = fun _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        exact funext (sg1DirD_const v 0)
    rw [hz n]
    simp


private theorem sg1DirD_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} :
    sg1DirD v (fun y => -f y) x = -sg1DirD v f x := by
  unfold sg1DirD
  rw [fderiv_fun_neg]
  rfl


private theorem sg1DirD_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg1DirD v (fun y => f y * g y) x = sg1DirD v f x * g x + f x * sg1DirD v g x := by
  unfold sg1DirD
  rw [fderiv_fun_mul hf hg]
  change (f x • fderiv ℂ g x) v + (g x • fderiv ℂ f x) v = _
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring


private theorem sg1DirD_iter_eq_iteratedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ x ∈ U, (sg1DirD v)^[n] f x = iteratedDeriv n (fun z : ℂ => f (x + z • v)) 0 := by
  induction n generalizing f with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : deriv (fun z : ℂ => f (x + z • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => sg1DirD v f (x + z • v) := by
      have hcont : ContinuousAt (fun z : ℂ => x + z • v) (0 : ℂ) :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hx0 : x + (0 : ℂ) • v = x := by simp
      have hmem : (fun z : ℂ => x + z • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.preimage_mem_nhds (by rw [hx0]; exact hU.mem_nhds hx)
      filter_upwards [hmem] with z hz
      have hL : HasDerivAt (fun w : ℂ => x + w • v) v z := by
        let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) z :=
          ((M.hasFDerivAt (x := z)).const_add x).hasDerivAt
        have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact ((hf _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    exact ih (sg1DirD_analyticOnNhd v hf) x hx


private theorem sg1Cauchy_1D {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (x + z • v)‖ ≤ M) :
    ‖(sg1DirD v)^[n] f x‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hx : x ∈ U := by
    have := hsub 0 (Metric.mem_closedBall_self hr.le)
    simpa using this
  rw [sg1DirD_iter_eq_iteratedDeriv v n hU hf x hx]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => x + w • v) v z := by
      let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) z :=
        ((M.hasFDerivAt (x := z)).const_add x).hasDerivAt
      have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound


private theorem sg1CompactThick {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (Kt : Set E), 0 < δ ∧ IsCompact Kt ∧ Kt ⊆ U ∧
      ∀ x ∈ K, Metric.closedBall x δ ⊆ Kt := by
  by_cases hKe : K.Nonempty
  · have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ U := by
      intro x
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
      exact ⟨ε / 2, half_pos hε, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hεU⟩
    choose r hrpos hrsub using hrad
    have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrpos ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
      (fun _ => Metric.isOpen_ball) hcov
    have hsne : s.Nonempty := by
      obtain ⟨x0, hx0⟩ := hKe
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hs hx0)
      exact ⟨i, hi⟩
    let δ : ℝ := (s.inf' hsne r) / 2
    have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hsne).mpr fun i _ => hrpos i)
    let Kt : Set E := (fun p : E × E => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E) δ)
    refine ⟨δ, Kt, hδ, ?_, ?_, ?_⟩
    · exact (hK.prod (isCompact_closedBall 0 δ)).image continuous_add
    · rintro y ⟨⟨x, h⟩, ⟨hx, hh⟩, rfl⟩
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
      have hδi : δ ≤ r i / 2 := div_le_div_of_nonneg_right (Finset.inf'_le r hi) (by norm_num)
      have hh' : ‖h‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
      have hdist : dist (x + h) i.1 < 2 * r i := by
        calc dist (x + h) i.1 ≤ dist (x + h) x + dist x i.1 := dist_triangle _ _ _
          _ = ‖h‖ + dist x i.1 := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ + r i := add_lt_add_of_le_of_lt hh' (Metric.mem_ball.mp hxi)
          _ ≤ 2 * r i := by linarith [hrpos i]
      exact hrsub i (Metric.mem_ball.mpr hdist)
    · intro x hx y hy
      refine ⟨(x, y - x), ⟨hx, ?_⟩, add_sub_cancel x y⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  · rw [Set.not_nonempty_iff_eq_empty] at hKe
    refine ⟨1, ∅, zero_lt_one, isCompact_empty, Set.empty_subset U, ?_⟩
    intro x hx
    rw [hKe] at hx
    exact False.elim hx


private theorem sg1IsOpen_g1ConeDom {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)


private theorem sg1IsConic_g1ConeDom (V : Set G1Q) : g1ModIsConic (g1ConeDom V) := by
  intro qt hqt c hc
  exact ⟨hqt.1, mul_ne_zero hc hqt.2⟩


private theorem sg1IsOpen_g1Tube {V : Set G1Q} (hV : IsOpen V) (rZ rTheta : ℝ) :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hbase : Continuous g1BaseQ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hV.preimage hbase
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_Iio.preimage (((continuous_apply 0).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt :=
      (((continuous_apply 1).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt :=
      (((continuous_apply 2).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | g1BaseQ pt ∈ V}) ∩
      ({pt : F1PhasePt | ‖pt.1 0‖ < rZ} ∩
       ({pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
        {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt
    constructor
    · rintro ⟨h1', h2', h3', h4', h5'⟩
      exact ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨h1', h4'⟩, ⟨h1', h5'⟩⟩⟩⟩
    · rintro ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨_, h4'⟩, ⟨_, h5'⟩⟩⟩⟩
      exact ⟨h1', h2', h3', h4', h5'⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))


private theorem sg1IsConic_g1Tube (V : Set G1Q) (rZ rTheta : ℝ) :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  rcases hpt with ⟨hp0, hq, hz, ht1, ht2⟩
  refine ⟨mul_ne_zero hc hp0, hq, hz, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using ht1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using ht2


private theorem sg1Embed_mem_g1Tube {V : Set G1Q} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) {q : G1Q} (hq : q ∈ V) :
    (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have hbase : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; fin_cases i <;> rfl
  rwa [hbase]


private theorem sg1Cauchy_Phase3D {U : Set F1PhasePt} (hU : IsOpen U) {g : F1PhasePt → ℂ}
    (hg : AnalyticOnNhd ℂ g U) {pt : F1PhasePt} {δ M : ℝ} (hδ : 0 < δ)
    (hsub : Metric.closedBall pt.1 δ ×ˢ Metric.closedBall pt.2 δ ⊆ U)
    (hb : ∀ w ∈ Metric.closedBall pt.1 δ ×ˢ Metric.closedBall pt.2 δ, ‖g w‖ ≤ M)
    (h b0 b1 : ℕ) :
    ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) pt‖ ≤
      M * ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ)) /
        δ ^ (h + b0 + b1) := by
  have hmemY : ∀ (y : F1Coord), ‖y 0 - pt.1 0‖ ≤ δ → ‖y 1 - pt.1 1‖ ≤ δ →
      ‖y 2 - pt.1 2‖ ≤ δ → y ∈ Metric.closedBall pt.1 δ := by
    intro y h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hmemP : ∀ (p : F1Coord), ‖p 0 - pt.2 0‖ ≤ δ → ‖p 1 - pt.2 1‖ ≤ δ →
      ‖p 2 - pt.2 2‖ ≤ δ → p ∈ Metric.closedBall pt.2 δ := by
    intro p h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  let S0 : Set F1PhasePt := {w | ‖w.1 0 - pt.1 0‖ ≤ δ ∧ w.1 1 = pt.1 1 ∧ w.1 2 = pt.1 2 ∧
    w.2 0 = pt.2 0 ∧ ‖w.2 1 - pt.2 1‖ ≤ δ ∧ w.2 2 = pt.2 2}
  let S1 : Set F1PhasePt := {w | ‖w.1 0 - pt.1 0‖ ≤ δ ∧ w.1 1 = pt.1 1 ∧ w.1 2 = pt.1 2 ∧
    w.2 = pt.2}
  have hP2 : ∀ w ∈ S0, ‖(f1DP 2)^[b1] g w‖ ≤ M * (b1.factorial : ℝ) / δ ^ b1 := by
    intro w hw
    refine sg1Cauchy_1D (sg1DirP 2) b1 hU hg hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hsub ⟨hmemY _ (by simp [sg1DirP, hw.1]) (by simp [sg1DirP, hw.2.1, hδ.le])
          (by simp [sg1DirP, hw.2.2.1, hδ.le]),
        hmemP _ (by simp [sg1DirP, hw.2.2.2.1, hδ.le]) (by simp [sg1DirP, hw.2.2.2.2.1])
          (by simp [sg1DirP, hw.2.2.2.2.2, hz'])⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hb _ ⟨hmemY _ (by simp [sg1DirP, hw.1]) (by simp [sg1DirP, hw.2.1, hδ.le])
          (by simp [sg1DirP, hw.2.2.1, hδ.le]),
        hmemP _ (by simp [sg1DirP, hw.2.2.2.1, hδ.le]) (by simp [sg1DirP, hw.2.2.2.2.1])
          (by simp [sg1DirP, hw.2.2.2.2.2, hz'])⟩
  have hP1 : ∀ w ∈ S1, ‖(f1DP 1)^[b0] ((f1DP 2)^[b1] g) w‖ ≤
      (M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0 := by
    intro w hw
    refine sg1Cauchy_1D (sg1DirP 1) b0 hU (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hg) hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirP 1 ∈ S0 :=
        ⟨by simp [sg1DirP, hw.1], by simp [sg1DirP, hw.2.1], by simp [sg1DirP, hw.2.2.1],
         by simp [sg1DirP, hw.2.2.2], by simp [sg1DirP, hw.2.2.2, hz'], by simp [sg1DirP, hw.2.2.2]⟩
      exact hsub ⟨hmemY _ hw0.1 (by simp [hw0.2.1, hδ.le]) (by simp [hw0.2.2.1, hδ.le]),
        hmemP _ (by simp [hw0.2.2.2.1, hδ.le]) hw0.2.2.2.2.1 (by simp [hw0.2.2.2.2.2, hδ.le])⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirP 1 ∈ S0 :=
        ⟨by simp [sg1DirP, hw.1], by simp [sg1DirP, hw.2.1], by simp [sg1DirP, hw.2.2.1],
         by simp [sg1DirP, hw.2.2.2], by simp [sg1DirP, hw.2.2.2, hz'], by simp [sg1DirP, hw.2.2.2]⟩
      exact hP2 _ hw0
  have hY0 : ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) pt‖ ≤
      ((M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0) *
        (h.factorial : ℝ) / δ ^ h := by
    refine sg1Cauchy_1D (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hg))
      hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : pt + z • sg1DirY 0 ∈ S1 :=
        ⟨by simp [sg1DirY, hz'], by simp [sg1DirY], by simp [sg1DirY], by simp [sg1DirY]⟩
      exact hsub ⟨hmemY _ hw1.1 (by simp [hw1.2.1, hδ.le]) (by simp [hw1.2.2.1, hδ.le]),
        by rw [hw1.2.2.2]; exact Metric.mem_closedBall_self hδ.le⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : pt + z • sg1DirY 0 ∈ S1 :=
        ⟨by simp [sg1DirY, hz'], by simp [sg1DirY], by simp [sg1DirY], by simp [sg1DirY]⟩
      exact hP1 _ hw1
  refine hY0.trans_eq ?_
  have hδne : δ ≠ 0 := hδ.ne'
  rw [pow_add, pow_add]
  field_simp [hδne]


private theorem sg1WeylZ_iter_zero (h : ℕ) (qt : G1ModPt) :
    g1WeylZ^[h] (fun _ => (0 : ℂ)) qt = 0 := by
  induction h generalizing qt with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    have h0 : g1WeylZ^[h] (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
    rw [h0]
    simp [g1WeylZ, g1ModDt]


private theorem sg1ModDt_snd (qt : G1ModPt) : g1ModDt (fun x : G1ModPt => x.2) qt = 1 := by
  have h : HasFDerivAt (fun x : G1ModPt => x.2) (ContinuousLinearMap.snd ℂ G1Q ℂ) qt :=
    hasFDerivAt_snd
  have := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L sg1DirT) h.fderiv
  simpa [g1ModDt, sg1DirT] using this


private theorem sg1DY_coordY (i j : Fin 3) (pt : F1PhasePt) :
    f1DY i (fun q : F1PhasePt => q.1 j) pt = if i = j then 1 else 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirY i)) (sg1ProjY_hasFDerivAt j pt).fderiv
  simpa [f1DY, sg1DirY, sg1CoordYCLM, Pi.single_apply, eq_comm] using this


private theorem sg1DP_coordY (i j : Fin 3) (pt : F1PhasePt) :
    f1DP i (fun q : F1PhasePt => q.1 j) pt = 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) (sg1ProjY_hasFDerivAt j pt).fderiv
  simpa [f1DP, sg1DirP, sg1CoordYCLM] using this


private theorem sg1DY_coordP (i j : Fin 3) (pt : F1PhasePt) :
    f1DY i (fun q : F1PhasePt => q.2 j) pt = 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirY i)) (sg1ProjP_hasFDerivAt j pt).fderiv
  simpa [f1DY, sg1DirY, sg1CoordPCLM] using this


private theorem sg1DP_coordP (i j : Fin 3) (pt : F1PhasePt) :
    f1DP i (fun q : F1PhasePt => q.2 j) pt = if i = j then 1 else 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) (sg1ProjP_hasFDerivAt j pt).fderiv
  simpa [f1DP, sg1DirP, sg1CoordPCLM, Pi.single_apply, eq_comm] using this


private theorem sg1IterY_indepY (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}
    (hf : ∀ i : Fin 3, ∀ pt, f1DY i f pt = 0) (pt : F1PhasePt) :
    f1IterY α f pt = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then f pt else 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ q, f1DY i g q = 0) → ∀ q, (f1DY i)^[n] g q = if n = 0 then g q else 0 := by
    intro i n g hg q
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h0 : f1DY i g = fun _ => 0 := funext hg
      rw [h0]
      change (sg1DirD (sg1DirY i))^[n] (fun _ => 0) q = _
      rw [sg1DirD_iter_const]
      simp
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · simp only [h0, Function.iterate_zero, id_eq, true_and]
    by_cases h1 : α 1 = 0
    · simp only [h1, Function.iterate_zero, id_eq, true_and]
      exact hstep 2 (α 2) f (hf 2) pt
    · have hf1 : (f1DY 1)^[α 1] f = fun _ => 0 := funext fun q => by
        rw [hstep 1 (α 1) f (hf 1) q]; simp [h1]
      rw [hf1]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]
      simp [h1]
  · have hf0 : (f1DY 0)^[α 0] f = fun _ => 0 := funext fun q => by
      rw [hstep 0 (α 0) f (hf 0) q]; simp [h0]
    rw [hf0]
    have h1z : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
      change (sg1DirD (sg1DirY 1))^[α 1] (fun _ => 0) q = 0
      rw [sg1DirD_iter_const]; simp
    rw [h1z]
    change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
    rw [sg1DirD_iter_const]
    simp [h0]


private theorem sg1IterP_indepP (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}
    (hf : ∀ i : Fin 3, ∀ pt, f1DP i f pt = 0) (pt : F1PhasePt) :
    f1IterP α f pt = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then f pt else 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ q, f1DP i g q = 0) → ∀ q, (f1DP i)^[n] g q = if n = 0 then g q else 0 := by
    intro i n g hg q
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h0 : f1DP i g = fun _ => 0 := funext hg
      rw [h0]
      change (sg1DirD (sg1DirP i))^[n] (fun _ => 0) q = _
      rw [sg1DirD_iter_const]
      simp
  unfold f1IterP
  by_cases h0 : α 0 = 0
  · simp only [h0, Function.iterate_zero, id_eq, true_and]
    by_cases h1 : α 1 = 0
    · simp only [h1, Function.iterate_zero, id_eq, true_and]
      exact hstep 2 (α 2) f (hf 2) pt
    · have hf1 : (f1DP 1)^[α 1] f = fun _ => 0 := funext fun q => by
        rw [hstep 1 (α 1) f (hf 1) q]; simp [h1]
      rw [hf1]
      change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]
      simp [h1]
  · have hf0 : (f1DP 0)^[α 0] f = fun _ => 0 := funext fun q => by
      rw [hstep 0 (α 0) f (hf 0) q]; simp [h0]
    rw [hf0]
    have h1z : (f1DP 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
      change (sg1DirD (sg1DirP 1))^[α 1] (fun _ => 0) q = 0
      rw [sg1DirD_iter_const]; simp
    rw [h1z]
    change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => 0) pt = _
    rw [sg1DirD_iter_const]
    simp [h0]


private theorem sg1MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  simp [f1MultiSum]


private theorem sg1MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
  simp [f1MultiSum, Finset.sum_range_succ]


private theorem sg1MultiSum_eq_zero {k : ℕ} {g : (Fin 3 → ℕ) → ℂ}
    (hg : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → g α = 0) :
    f1MultiSum k g = 0 := by
  unfold f1MultiSum
  refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
  have h0 : a0 ≤ k := by have := Finset.mem_range.mp ha0; omega
  have h1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
  exact hg ![a0, a1, k - a0 - a1] (by simp; omega)


private theorem sg1OpZ_Dz_prod (d : ℤ) (y p : F1Coord) :
    f1ZProd 0 1 g1OpZ g1OpDz d y p = if d = 1 then y 0 * p 0 else 0 := by
  rw [sg1ZProd_apply]
  unfold f1DropProd g1OpZ g1OpDz f1ZCoordY f1ZCoordP
  by_cases hd : d ≤ 1
  · simp only [zero_add, hd, ↓reduceIte]
    have hk : ∀ r s : ℕ,
        f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r =
          (if r = 0 then fun q : F1PhasePt => q.1 0 else fun _ => 0) ∧
        f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) s =
          (if s = 0 then fun q : F1PhasePt => q.2 0 else fun _ => 0) := by
      intro r s
      constructor
      · ext q
        cases r with
        | zero => simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        | succ r =>
          simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      · ext q
        cases s with
        | zero => simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        | succ s =>
          simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
    cases hEq : (1 - d).toNat with
    | zero =>
      have hd1 : d = 1 := by omega
      simp [hd1, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
    | succ k =>
      have hdne : d ≠ 1 := by omega
      simp only [hdne, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      rw [(hk r s).1, (hk r s).2]
      by_cases hr : r = 0
      · by_cases hs : s = 0
        · subst hr; subst hs
          simp only [↓reduceIte, Nat.sub_zero]
          refine sg1MultiSum_eq_zero fun α hα => ?_
          rw [sg1IterP_indepP α (fun i pt => sg1DP_coordY i 0 pt) (y, p)]
          have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
          simp [hne]
        · simp only [hs, ↓reduceIte]
          refine sg1MultiSum_eq_zero fun α _ => ?_
          rw [sg1IterY_indepY α (fun i pt => sg1DirD_const (sg1DirY i) 0 pt) (y, p)]
          simp
      · simp only [hr, ↓reduceIte]
        refine sg1MultiSum_eq_zero fun α _ => ?_
        rw [sg1IterP_indepP α (fun i pt => sg1DirD_const (sg1DirP i) 0 pt) (y, p)]
        simp
  · have hdne : d ≠ 1 := by omega
    simp [hd, hdne]


private theorem sg1OpP0_eval (d : ℤ) (y p : F1Coord) :
    g1OpP0 d y p = if d = 1 then y 0 * p 0 else if d = 0 then (1 / 2 : ℂ) else 0 := by
  unfold g1OpP0 f1ZAdd f1ZSmul f1ZOne f1OfDrop f1DropOne
  rw [sg1OpZ_Dz_prod]
  by_cases h1 : d = 1
  · subst h1; simp
  · by_cases h0 : d = 0
    · subst h0; simp
    · simp only [h1, h0, ↓reduceIte, zero_add]
      split_ifs with hle hto
      · omega
      · simp
      · simp


private theorem sg1IterY_y0_mul_p0 (α : Fin 3 → ℕ) (pt : F1PhasePt) :
    f1IterY α (fun q : F1PhasePt => q.1 0 * q.2 0) pt =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then pt.1 0 * pt.2 0
      else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then pt.2 0
      else 0 := by
  have hY0 : f1DY 0 (fun q : F1PhasePt => q.1 0 * q.2 0) = fun q => q.2 0 := by
    ext q
    change sg1DirD (sg1DirY 0) (fun x : F1PhasePt => x.1 0 * x.2 0) q = _
    rw [sg1DirD_mul (sg1DirY 0)
      (sg1ProjY_diffAt 0 _)
      (sg1ProjP_diffAt 0 _)]
    change f1DY 0 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 0 (fun x => x.2 0) q = _
    rw [sg1DY_coordY, sg1DY_coordP]
    simp
  have hY12 : ∀ i : Fin 3, i ≠ 0 → ∀ q, f1DY i (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0 := by
    intro i hi q
    change sg1DirD (sg1DirY i) (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0
    rw [sg1DirD_mul (sg1DirY i)
      (sg1ProjY_diffAt 0 _)
      (sg1ProjP_diffAt 0 _)]
    change f1DY i (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY i (fun x => x.2 0) q = 0
    rw [sg1DY_coordY, sg1DY_coordP]
    simp [hi]
  unfold f1IterY
  cases ha0 : α 0 with
  | zero =>
    simp only [Function.iterate_zero, id_eq, true_and, zero_ne_one, false_and, ↓reduceIte]
    have h1 : ∀ q, (f1DY 1)^[α 1] (fun x : F1PhasePt => x.1 0 * x.2 0) q =
        if α 1 = 0 then q.1 0 * q.2 0 else 0 := by
      intro q
      cases hα1 : α 1 with
      | zero => simp
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hz : f1DY 1 (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
          funext (hY12 1 (by decide))
        rw [hz]
        change (sg1DirD (sg1DirY 1))^[k] (fun _ => 0) q = _
        rw [sg1DirD_iter_const]; simp
    by_cases ha1 : α 1 = 0
    · simp only [ha1, Function.iterate_zero, id_eq, true_and]
      cases ha2 : α 2 with
      | zero => simp
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hz : f1DY 2 (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
          funext (hY12 2 (by decide))
        rw [hz]
        change (sg1DirD (sg1DirY 2))^[k] (fun _ => 0) pt = _
        rw [sg1DirD_iter_const]; simp
    · have hf1 : (f1DY 1)^[α 1] (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
        funext fun q => by rw [h1 q]; simp [ha1]
      rw [hf1]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]; simp [ha1]
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, false_and, ↓reduceIte,
        true_and]
      rw [hY0]
      have h12 := sg1IterY_indepY ![0, α 1, α 2] (fun i q => sg1DY_coordP i 0 q) pt
      simpa [f1IterY] using h12
    | succ k =>
      have h2 : (f1DY 0)^[k + 2] (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 := by
        rw [Function.iterate_succ_apply, hY0, Function.iterate_succ_apply]
        have hz : f1DY 0 (fun x : F1PhasePt => x.2 0) = fun _ => 0 :=
          funext (sg1DY_coordP 0 0)
        rw [hz]
        ext q
        change (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) q = 0
        rw [sg1DirD_iter_const]; simp
      rw [h2]
      have h1z : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
        change (sg1DirD (sg1DirY 1))^[α 1] (fun _ => 0) q = 0
        rw [sg1DirD_iter_const]; simp
      rw [h1z]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]; simp


private theorem sg1DP_zpow_p0 (k : ℤ) (i : Fin 3) {pt : F1PhasePt} (hp0 : pt.2 0 ≠ 0) :
    f1DP i (fun q : F1PhasePt => q.2 0 ^ k) pt =
      if i = 0 then (k : ℂ) * pt.2 0 ^ (k - 1) else 0 := by
  have hcomp : HasFDerivAt (fun q : F1PhasePt => q.2 0 ^ k)
      (((k : ℂ) * pt.2 0 ^ (k - 1)) • sg1CoordPCLM 0) pt := by
    have hz : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * pt.2 0 ^ (k - 1)) (pt.2 0) :=
      hasDerivAt_zpow k (pt.2 0) (Or.inl hp0)
    exact hz.comp_hasFDerivAt pt (sg1ProjP_hasFDerivAt 0 pt)
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) hcomp.fderiv
  simpa [f1DP, sg1DirP, sg1CoordPCLM, Pi.single_apply, eq_comm] using this


private theorem sg1SymTaylorCoeff_analyticOnNhd {V : Set G1Q} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P) (l h : ℕ) (β : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ (g1SymTaylorCoeff m P l h β) V := by
  intro q hq
  have hmap : AnalyticAt ℂ (fun x : G1Q => (![0, x 0, x 1], ![1, 0, 0]) : G1Q → F1PhasePt) q := by
    refine (AnalyticAt.pi fun i => ?_).prod (analyticAt_const)
    fin_cases i
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q
  have hmem : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta :=
    sg1Embed_mem_g1Tube hrZ hrTheta hq
  have hder : AnalyticOnNhd ℂ
      ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (g1Tube V rZ rTheta) :=
    sg1DirD_iter_analyticOnNhd (sg1DirY 0) h
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β 0)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 1) (hP.2.2.2.1 l).1))
  unfold g1SymTaylorCoeff
  exact analyticAt_const.mul
    (AnalyticAt.comp (g := (f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (f := fun x : G1Q => ((![0, x 0, x 1], ![1, 0, 0]) : F1PhasePt)) (hder _ hmem) hmap)


private def sg1OpDzPow (s : ℤ) : F1ZSym :=
  f1OfDrop s (f1DropQ0 fun pt => pt.2 0 ^ s)


private theorem sg1OpZ_analytic {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 0 (g1Tube V rZ rTheta) g1OpZ := by
  refine ⟨fun d hd _ _ => by simp only [g1OpZ, f1ZCoordY, f1OfDrop]; split_ifs <;> first | rfl | omega,
    sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop 0 g1OpZ) 0 = fun pt : F1PhasePt => pt.1 0 := by
        ext pt; simp [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [heq]
      exact ⟨fun pt _ => sg1ProjY_analyticAt 0 pt,
        fun _ _ _ _ => by simp⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop 0 g1OpZ) (r + 1) = fun _ => (0 : ℂ) := by
        ext pt; simp only [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [heq]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK _
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply 0).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, Int.natCast_zero, g1OpZ, f1ZCoordY, f1OfDrop, le_refl,
        ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      exact (hM pt hpt).trans (le_max_left M 0)
    | succ r =>
      have h0 : f1ToDrop 0 g1OpZ (r + 1) pt.1 pt.2 = 0 := by
        simp only [f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [h0, norm_zero]; positivity


private theorem sg1OpDzPow_analytic {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (s : ℤ) :
    f1ZIsAnalytic s (g1Tube V rZ rTheta) (sg1OpDzPow s) := by
  refine ⟨fun d hd _ _ => by simp only [sg1OpDzPow, f1OfDrop]; split_ifs <;> first | rfl | omega,
    sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop s (sg1OpDzPow s)) 0 = fun pt : F1PhasePt => pt.2 0 ^ s := by
        ext pt; simp [f1Piece, f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
      rw [heq]
      exact ⟨fun pt hpt => sg1P0_zpow_analyticAt s hpt.1,
        fun pt _ c _ => by simp [Pi.smul_apply, smul_eq_mul, mul_zpow]⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop s (sg1OpDzPow s)) (r + 1) = fun _ => (0 : ℂ) := by
        ext pt; simp only [f1Piece, f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [heq]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK hKU
    have hcont : ContinuousOn (fun pt : F1PhasePt => pt.2 0 ^ s) K := fun pt hpt =>
      (sg1P0_zpow_analyticAt s (hKU hpt).1).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, Int.natCast_zero, sub_zero, sg1OpDzPow, f1OfDrop, le_refl,
        ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      exact (hM pt hpt).trans (le_max_left M 0)
    | succ r =>
      have h0 : f1ToDrop s (sg1OpDzPow s) (r + 1) pt.1 pt.2 = 0 := by
        simp only [f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [h0, norm_zero]; positivity


private theorem sg1ZProd_right_indepY {g : F1PhasePt → ℂ}
    (hg : ∀ i : Fin 3, ∀ pt, f1DY i g pt = 0) (m n : ℤ) (P : F1ZSym) :
    ∀ l : ℕ, ∀ pt : F1PhasePt,
      f1ZProd m n P (f1OfDrop n (f1DropQ0 g)) (m + n - (l : ℤ)) pt.1 pt.2 =
        P (m - (l : ℤ)) pt.1 pt.2 * g pt := by
  intro l pt
  rw [sg1ZProd_apply]
  unfold f1DropProd
  have hle : m + n - (l : ℤ) ≤ m + n := by omega
  have hto : (m + n - (m + n - (l : ℤ))).toNat = l := by omega
  simp only [hle, ↓reduceIte, hto]
  rw [Finset.sum_eq_single l]
  · simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self,
      sg1MultiSum_zero, f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, mul_one,
      Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero, id_eq]
    simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
  · intro r hr hrne
    refine Finset.sum_eq_zero fun s hs => sg1MultiSum_eq_zero fun α hα => ?_
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : f1Piece (f1ToDrop n (f1OfDrop n (f1DropQ0 g))) 0 = g := by
        ext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
      rw [h0, sg1IterY_indepY α hg]
      have hrlt : r < l := by have := Finset.mem_range.mp hr; omega
      have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
      simp [hne]
    · have h0 : f1Piece (f1ToDrop n (f1OfDrop n (f1DropQ0 g))) s = fun _ => 0 := by
        ext q; simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [h0, sg1IterY_indepY α (fun i q => sg1DirD_const (sg1DirY i) 0 q)]
      simp
  · intro hl; exact False.elim (hl (Finset.mem_range.mpr (Nat.lt_succ_self l)))


private theorem sg1OpDq_analytic_tube (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (i : Fin 2) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) (g1OpDq i) := by
  have hsub : g1Tube V rZ rTheta ⊆ f1ConicSector := fun _ h => h.1
  have hbase := hG1a.2.1.2.1 i
  refine ⟨fun d hd q hq => hbase.1 d hd q (hsub hq), sg1IsOpen_g1Tube hV rZ rTheta,
    sg1IsConic_g1Tube V rZ rTheta,
    fun r => ⟨(hbase.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hbase.2.2.2.1 r).2 q (hsub hq) c hc⟩,
    fun K hK hKU => hbase.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem sg1OpP0_analytic_tube (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) g1OpP0 := by
  have hsub : g1Tube V rZ rTheta ⊆ f1ConicSector := fun _ h => h.1
  have hbase := hG1a.2.1.1
  refine ⟨fun d hd q hq => hbase.1 d hd q (hsub hq), sg1IsOpen_g1Tube hV rZ rTheta,
    sg1IsConic_g1Tube V rZ rTheta,
    fun r => ⟨(hbase.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hbase.2.2.2.1 r).2 q (hsub hq) c hc⟩,
    fun K hK hKU => hbase.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem sg1FormToSym_props {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (_hrZ : 0 < rZ) (_hrTheta : 0 < rTheta) (m : ℤ) {g : G1ModForm}
    (hg : g1ModIsAnalytic m (g1ConeDom V) g) :
    f1ZIsAnalytic m (g1Tube V rZ rTheta) (g1FormToSym m g) ∧
    g1ModEqOn (g1ConeDom V) (g1Act m (g1FormToSym m g) g1ModGen) g := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hproj_ana : AnalyticOnNhd ℂ (fun pt : F1PhasePt => (g1BaseQ pt, pt.2 0) : F1PhasePt → G1ModPt) U := by
    intro pt _
    refine (AnalyticAt.pi fun i => ?_).prod
      (sg1ProjP_analyticAt 0 pt)
    fin_cases i
    · exact sg1ProjY_analyticAt 1 pt
    · exact sg1ProjY_analyticAt 2 pt
  have hproj_mem : ∀ pt ∈ U, (g1BaseQ pt, pt.2 0) ∈ W := fun pt hpt => ⟨hpt.2.1, hpt.1⟩
  have hAna : f1ZIsAnalytic m U (g1FormToSym m g) := by
    refine ⟨fun d hd _ _ => by simp only [g1FormToSym, f1OfDrop]; split_ifs <;> first | rfl | omega,
      sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
    · intro r
      have hp : f1Piece (f1ToDrop m (g1FormToSym m g)) r =
          fun pt : F1PhasePt => g1ModPiece g r (g1BaseQ pt, pt.2 0) := by
        ext pt
        have hle : m - (r : ℤ) ≤ m := by omega
        simp [f1Piece, f1ToDrop, g1FormToSym, f1OfDrop, hle, g1ModPiece, g1BaseQ]
      rw [hp]
      refine ⟨fun pt hpt => AnalyticAt.comp (g := g1ModPiece g r) (f := fun x : F1PhasePt => (g1BaseQ x, x.2 0))
          ((hg.2.2.2.1 r).1 _ (hproj_mem pt hpt)) (hproj_ana pt hpt),
        fun pt hpt c hc => ?_⟩
      simpa [g1BaseQ, Pi.smul_apply, smul_eq_mul] using
        (hg.2.2.2.1 r).2 (g1BaseQ pt, pt.2 0) (hproj_mem pt hpt) c hc
    · intro K hK hKU
      have hproj_cont : ContinuousOn (fun pt : F1PhasePt => (g1BaseQ pt, pt.2 0)) K :=
        fun pt hpt => (hproj_ana pt (hKU hpt)).continuousAt.continuousWithinAt
      let KW : Set G1ModPt := (fun pt : F1PhasePt => (g1BaseQ pt, pt.2 0)) '' K
      have hKW_comp : IsCompact KW := hK.image_of_continuousOn hproj_cont
      have hKW_sub : KW ⊆ W := by rintro _ ⟨pt, hpt, rfl⟩; exact hproj_mem pt (hKU hpt)
      obtain ⟨M, A, hM, hA, hgb⟩ := hg.2.2.2.2 KW hKW_comp hKW_sub
      refine ⟨M, A, hM, hA, fun r pt hpt => ?_⟩
      have hle : m - (r : ℤ) ≤ m := by omega
      have heq : f1ToDrop m (g1FormToSym m g) r pt.1 pt.2 = g r (g1BaseQ pt) (pt.2 0) := by
        simp [f1ToDrop, g1FormToSym, f1OfDrop, hle, g1BaseQ]
      rw [heq]
      exact hgb r (g1BaseQ pt, pt.2 0) ⟨pt, hpt, rfl⟩
  have hAct : g1ModEqOn W (g1Act m (g1FormToSym m g) g1ModGen) g := by
    intro r qt hqt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff m (g1FormToSym m g) l h ![b0, b1] qt.1 =
          if h = 0 ∧ b0 = 0 ∧ b1 = 0 then g l qt.1 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hle : m - (l : ℤ) ≤ m := by omega
      have hp : f1ZPiece (g1FormToSym m g) (m - (l : ℤ)) =
          fun pt : F1PhasePt => g l ![pt.1 1, pt.1 2] (pt.2 0) := by
        ext pt; simp [f1ZPiece, g1FormToSym, f1OfDrop, hle]
      rw [hp]
      have hind2 : ∀ pt, f1DP 2 (fun x : F1PhasePt => g l ![x.1 1, x.1 2] (x.2 0)) pt = 0 :=
        fun pt => sg1DirD_of_const_along (sg1DirP 2) fun w => by simp [sg1DirP]
      have hind1 : ∀ pt, f1DP 1 (fun x : F1PhasePt => g l ![x.1 1, x.1 2] (x.2 0)) pt = 0 :=
        fun pt => sg1DirD_of_const_along (sg1DirP 1) fun w => by simp [sg1DirP]
      have hind0 : ∀ pt, f1DY 0 (fun x : F1PhasePt => g l ![x.1 1, x.1 2] (x.2 0)) pt = 0 :=
        fun pt => sg1DirD_of_const_along (sg1DirY 0) fun w => by simp [sg1DirY]
      cases b1 with
      | succ b1 =>
        rw [Function.iterate_succ_apply, show f1DP 2 _ = fun _ => 0 from funext hind2]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
      | zero =>
        simp only [Function.iterate_zero, id_eq, and_true]
        cases b0 with
        | succ b0 =>
          rw [Function.iterate_succ_apply, show f1DP 1 _ = fun _ => 0 from funext hind1]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
        | zero =>
          simp only [Function.iterate_zero, id_eq, and_true]
          cases h with
          | succ h =>
            rw [Function.iterate_succ_apply, show f1DY 0 _ = fun _ => 0 from funext hind0]
            change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
          | zero =>
            simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, mul_one, Nat.cast_one,
              inv_one, one_mul, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            have hqq : ![qt.1 0, qt.1 1] = qt.1 := by ext i; fin_cases i <;> rfl
            rw [hqq]
    unfold g1Act
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]
      rw [Finset.sum_eq_single r]
      · simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
          hcoeff, and_self, ↓reduceIte, Function.iterate_zero, id_eq, Int.natCast_zero, zero_add,
          sub_zero, g1ModIterQ]
        have hhom := (hg.2.2.2.1 r).2 (qt.1, 1) ⟨hqt.1, one_ne_zero⟩ qt.2 hqt.2
        simpa [g1ModPiece, g1ModGen, mul_comm, mul_one] using hhom.symm
      · intro l hl hlne
        have hllt : l < r := by have := Finset.mem_range.mp hl; omega
        refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
        rw [hcoeff]
        have hnot : ¬ (h = 0 ∧ b0 = 0 ∧ r - l - h - b0 = 0) := by omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))
    · intro r0 _ hr0ne
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      have h0 : g1ModPiece g1ModGen r0 = fun _ => (0 : ℂ) := funext fun _ => by simp [g1ModPiece, g1ModGen, hr0ne]
      rw [h0]
      have hq0 : g1ModIterQ ![b0, r - r0 - l - h - b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
        ext x; unfold g1ModIterQ; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (g1ModDq 0)^[b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
          change (sg1DirD (sg1DirQ 0))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
        rw [h1]; change (sg1DirD (sg1DirQ 1))^[r - r0 - l - h - b0] (fun _ => 0) x = 0
        rw [sg1DirD_iter_const]; simp
      rw [hq0]
      have hz : (fun x : G1ModPt => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) * 0) =
          fun _ => 0 := funext fun _ => mul_zero _
      rw [hz, sg1WeylZ_iter_zero, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos r)))
  exact ⟨hAna, hAct⟩


private theorem sg1TaylorRemQuot_recurrence {V : Set G1Q} {rZ rTheta : ℝ}
    (_hV : IsOpen V) (_hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {g : F1PhasePt → ℂ} (hg : AnalyticOnNhd ℂ g (g1Tube V rZ rTheta))
    {y : F1Coord} (hq : ![y 1, y 2] ∈ V) (hz : ‖y 0‖ < rZ) :
    (y 0 * g1TaylorRemQuot 0 g y = g (y, ![1, 0, 0]) - g (![0, y 1, y 2], ![1, 0, 0])) ∧
    (∀ v : ℕ, y 0 * g1TaylorRemQuot (v + 1) g y =
      g1TaylorRemQuot v g y -
        (((v + 1).factorial : ℂ))⁻¹ * ((f1DY 0)^[v + 1] g) (![0, y 1, y 2], ![1, 0, 0])) := by
  let U := g1Tube V rZ rTheta
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) ∈ U := by
    intro u hu
    refine ⟨one_ne_zero, ?_, ?_, by simpa using hrTheta, by simpa using hrTheta⟩
    · have hb : g1BaseQ (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) = ![y 1, y 2] := by
        ext i; fin_cases i <;> rfl
      rwa [hb]
    · simp only [Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1]
      calc u * ‖y 0‖ ≤ 1 * ‖y 0‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
        _ = ‖y 0‖ := one_mul _
        _ < rZ := hz
  have hderiv_step : ∀ (k : ℕ) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ => ((f1DY 0)^[k] g) (![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]))
        (y 0 * ((f1DY 0)^[k + 1] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])) u := by
    intro k u hu
    have hfk : AnalyticOnNhd ℂ ((f1DY 0)^[k] g) U := sg1DirD_iter_analyticOnNhd (sg1DirY 0) k hg
    have hline : HasDerivAt (fun s : ℝ => (![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : ℝ → F1PhasePt)
        (y 0 • sg1DirY 0) u := by
      let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (y 0 • sg1DirY 0)
      have hM : HasDerivAt (fun z : ℂ => (![0, y 1, y 2], ![1, 0, 0]) + M z) (M 1) (u : ℂ) :=
        ((M.hasFDerivAt (x := (u : ℂ))).const_add _).hasDerivAt
      have hR : HasDerivAt (fun s : ℝ => (![0, y 1, y 2], ![1, 0, 0]) + M (s : ℂ)) (M 1) u := by
        have hcomp := (hM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u Complex.ofRealCLM.hasDerivAt
        change HasDerivAt (fun s : ℝ => (![0, y 1, y 2], ![1, 0, 0]) + M (s : ℂ)) ((1 : ℂ) • M 1) u at hcomp
        rwa [one_smul] at hcomp
      have hMeq : (fun s : ℝ => (![0, y 1, y 2], ![1, 0, 0]) + M (s : ℂ)) =
          fun s : ℝ => (![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) := by
        ext s j
        · fin_cases j <;> simp [M, sg1DirY, Matrix.vecHead, Matrix.vecTail]
        · fin_cases j <;> simp [M, sg1DirY]
      have hM1 : M 1 = y 0 • sg1DirY 0 := by simp [M]
      rwa [hMeq, hM1] at hR
    have hcomp := ((hfk _ (hmem u hu)).differentiableAt.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hline
    have hval : (fderiv ℝ ((f1DY 0)^[k] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])) (y 0 • sg1DirY 0) =
        y 0 * ((f1DY 0)^[k + 1] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) := by
      have heq := ((hfk _ (hmem u hu)).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [heq]
      change (fderiv ℂ ((f1DY 0)^[k] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])) (y 0 • sg1DirY 0) = _
      rw [map_smul, smul_eq_mul, Function.iterate_succ_apply']
      rfl
    rwa [hval] at hcomp
  constructor
  · -- v = 0: FTC on u ↦ g (![u * y 0, y 1, y 2], ![1, 0, 0])
    unfold g1TaylorRemQuot
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, Nat.zero_add,
      Function.iterate_one]
    rw [← intervalIntegral.integral_const_mul]
    have hpc : Continuous (fun u : ℝ => ((![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : F1PhasePt)) :=
      (continuous_pi fun j : Fin 3 => by
        fin_cases j
        · exact Complex.continuous_ofReal.mul continuous_const
        · exact continuous_const
        · exact continuous_const).prodMk continuous_const
    have hint : IntervalIntegrable
        (fun u : ℝ => y 0 * f1DY 0 g (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun u hu => ?_
      exact (continuousAt_const.mul
        (ContinuousAt.comp (g := f1DY 0 g) (f := fun s : ℝ => ((![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : F1PhasePt))
          (sg1DirD_analyticOnNhd (sg1DirY 0) hg _ (hmem u hu)).continuousAt hpc.continuousAt)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        simpa using hderiv_step 0 u hu) hint
    have hy_eq : (![y 0, y 1, y 2] : F1Coord) = y := by
      ext j; fin_cases j <;> rfl
    simpa [hy_eq] using hftc
  · -- v → v + 1: FTC (integration by parts) on u ↦ ((v + 1)!)⁻¹ (1 - u)^(v + 1) (f1DY 0)^[v + 1] g
    intro v
    let G : ℝ → ℂ := fun u => ((f1DY 0)^[v + 1] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])
    let G' : ℝ → ℂ := fun u => y 0 * ((f1DY 0)^[v + 2] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])
    let Φ : ℝ → ℂ := fun u => (((v + 1).factorial : ℂ))⁻¹ * (((1 - u : ℝ) : ℂ) ^ (v + 1)) * G u
    let Φ' : ℝ → ℂ := fun u =>
      -(((v.factorial : ℂ))⁻¹ * (((1 - u : ℝ) : ℂ) ^ v) * G u) +
      (((v + 1).factorial : ℂ))⁻¹ * (((1 - u : ℝ) : ℂ) ^ (v + 1)) * G' u
    have hΦd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Φ (Φ' u) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) ^ (v + 1))
          (-(((v + 1 : ℕ) : ℂ) * ((1 - u : ℝ) : ℂ) ^ v)) u := by
        have hsub : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-1) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_sub 1
        have hpow := hsub.pow (v + 1)
        have heq : (fun s : ℝ => ((1 - s : ℝ) : ℂ) ^ (v + 1)) = fun s : ℝ => ((1 : ℂ) - (s : ℂ)) ^ (v + 1) := by
          ext s; push_cast; rfl
        rw [heq]
        convert hpow using 1
        simp only [Nat.add_sub_cancel]; push_cast; ring
      have h2 := hderiv_step (v + 1) u hu
      have h3 := (h1.const_mul (((v + 1).factorial : ℂ))⁻¹).mul h2
      convert h3 using 1
      simp only [Φ', G, G', Nat.factorial_succ, Nat.cast_mul]
      have hv1 : ((v + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
      have hvf : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
      field_simp [hv1, hvf]
    have hpc : Continuous (fun u : ℝ => ((![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : F1PhasePt)) :=
      (continuous_pi fun j : Fin 3 => by
        fin_cases j
        · exact Complex.continuous_ofReal.mul continuous_const
        · exact continuous_const
        · exact continuous_const).prodMk continuous_const
    have hcontG : ContinuousOn G (Set.Icc 0 1) := fun u hu =>
      (ContinuousAt.comp (g := (f1DY 0)^[v + 1] g)
        (f := fun s : ℝ => ((![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : F1PhasePt))
        (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (v + 1) hg _ (hmem u hu)).continuousAt
        hpc.continuousAt).continuousWithinAt
    have hcontG' : ContinuousOn G' (Set.Icc 0 1) := fun u hu =>
      (continuousAt_const.mul
        (ContinuousAt.comp (g := (f1DY 0)^[v + 2] g)
          (f := fun s : ℝ => ((![(s : ℂ) * y 0, y 1, y 2], ![1, 0, 0]) : F1PhasePt))
          (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (v + 2) hg _ (hmem u hu)).continuousAt
          hpc.continuousAt)).continuousWithinAt
    have hcont1 : ContinuousOn (fun u : ℝ => (((v.factorial : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) ^ v * G u))
        (Set.Icc 0 1) :=
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow v).continuousOn).mul hcontG
    have hcont2 : ContinuousOn (fun u : ℝ => (((v + 1).factorial : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) ^ (v + 1) * G' u)
        (Set.Icc 0 1) :=
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow (v + 1)).continuousOn).mul hcontG'
    have hcont1neg : ContinuousOn (fun u : ℝ => -(((v.factorial : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) ^ v * G u)) (Set.Icc 0 1) :=
      hcont1.neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦd
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hcont1neg.add hcont2))
    dsimp only [Φ'] at hftc
    rw [intervalIntegral.integral_add
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hcont1neg)
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hcont2),
      intervalIntegral.integral_neg] at hftc
    have hI1 : ∫ u in (0 : ℝ)..1, (((v.factorial : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) ^ v * G u) =
        g1TaylorRemQuot v g y := by
      unfold g1TaylorRemQuot
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [G]; ring
    have hI2 : ∫ u in (0 : ℝ)..1, (((v + 1).factorial : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) ^ (v + 1) * G' u =
        y 0 * g1TaylorRemQuot (v + 1) g y := by
      unfold g1TaylorRemQuot
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [G']; ring
    rw [hI1, hI2] at hftc
    have hΦ1 : Φ 1 = 0 := by simp [Φ]
    have hΦ0 : Φ 0 = (((v + 1).factorial : ℂ))⁻¹ * ((f1DY 0)^[v + 1] g) (![0, y 1, y 2], ![1, 0, 0]) := by
      simp [Φ, G]
    rw [hΦ1, hΦ0] at hftc
    linear_combination hftc


private theorem sg1Exact_division
    (hF1 : T_f_1_local_model_v1) (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    (hG1c : T_g_1c_action_assoc_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P) :
    let U := g1Tube V rZ rTheta
    let W := g1ConeDom V
    let Q0 := g1DivQP0 m P
    let Q1 := g1DivQTheta m P 0
    let Q2 := g1DivQTheta m P 1
    let f := g1DivRemForm m P
    f1ZIsAnalytic (m - 1) U Q0 ∧
    f1ZIsAnalytic (m - 1) U Q1 ∧
    f1ZIsAnalytic (m - 1) U Q2 ∧
    g1ModIsAnalytic m W f ∧
    f1ZEqOn U P
      (f1ZAdd
        (f1ZAdd (f1ZProd (m - 1) 1 Q0 g1OpP0)
          (f1ZAdd (f1ZProd (m - 1) 1 Q1 (g1OpDq 0))
            (f1ZProd (m - 1) 1 Q2 (g1OpDq 1))))
        (g1FormToSym m f)) ∧
    g1ModEqOn W (g1Act m P g1ModGen) f ∧
    (∀ g : G1ModForm, g1ModIsAnalytic m W g →
      f1ZIsAnalytic m U (g1FormToSym m g) ∧
      g1ModEqOn W (g1Act m (g1FormToSym m g) g1ModGen) g) ∧
    (g1ModEqOn W (g1Act m P g1ModGen) g1ModZero ↔
      ∃ R0 R1 R2 : F1ZSym,
        f1ZIsAnalytic (m - 1) U R0 ∧
        f1ZIsAnalytic (m - 1) U R1 ∧
        f1ZIsAnalytic (m - 1) U R2 ∧
        f1ZEqOn U P
          (f1ZAdd (f1ZProd (m - 1) 1 R0 g1OpP0)
            (f1ZAdd (f1ZProd (m - 1) 1 R1 (g1OpDq 0))
              (f1ZProd (m - 1) 1 R2 (g1OpDq 1))))) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hUc : f1IsConic U := sg1IsConic_g1Tube V rZ rTheta
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hWc : g1ModIsConic W := sg1IsConic_g1ConeDom V
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ h => h.2
  -- 1. Analyticity of Q_i = g1DivQTheta m P i
  have hQi_ana : ∀ i : Fin 2, f1ZIsAnalytic (m - 1) U (g1DivQTheta m P i) := by
    intro i
    let γ : F1PhasePt × ℝ → F1PhasePt := fun pa =>
      (pa.1.1, ![1, (pa.2 : ℂ) * (pa.1.2 1 / pa.1.2 0), (pa.2 : ℂ) * (pa.1.2 2 / pa.1.2 0)])
    have hγ_mem : ∀ pa ∈ U ×ˢ Set.Icc (0 : ℝ) 1, γ pa ∈ U := by
      rintro ⟨pt, a⟩ ⟨hpt, ha⟩
      refine ⟨one_ne_zero, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, div_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
        calc a * ‖pt.2 1 / pt.2 0‖ ≤ 1 * ‖pt.2 1 / pt.2 0‖ := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
          _ = ‖pt.2 1 / pt.2 0‖ := one_mul _
          _ < rTheta := hpt.2.2.2.1
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, div_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ha.1]
        calc a * ‖pt.2 2 / pt.2 0‖ ≤ 1 * ‖pt.2 2 / pt.2 0‖ := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
          _ = ‖pt.2 2 / pt.2 0‖ := one_mul _
          _ < rTheta := hpt.2.2.2.2
    have hγ_cont : ContinuousOn γ (U ×ˢ Set.Icc (0 : ℝ) 1) := by
      intro pa hpa
      have hp0 : pa.1.2 0 ≠ 0 := hpa.1.1
      have hc1 : ContinuousAt (fun x : F1PhasePt × ℝ => x.1.1) pa := continuousAt_fst.comp continuousAt_fst
      have hc2 : ContinuousAt (fun x : F1PhasePt × ℝ =>
          (![1, (x.2 : ℂ) * (x.1.2 1 / x.1.2 0), (x.2 : ℂ) * (x.1.2 2 / x.1.2 0)] : F1Coord)) pa := by
        refine continuousAt_pi.mpr fun j => ?_
        fin_cases j
        · exact continuousAt_const
        · exact (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul
            ((((continuous_apply 1).comp continuous_snd).comp continuous_fst).continuousAt.div
              (((continuous_apply 0).comp continuous_snd).comp continuous_fst).continuousAt hp0)
        · exact (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul
            ((((continuous_apply 2).comp continuous_snd).comp continuous_fst).continuousAt.div
              (((continuous_apply 0).comp continuous_snd).comp continuous_fst).continuousAt hp0)
      exact (hc1.prodMk hc2).continuousWithinAt
    refine ⟨fun d hd _ _ => by simp only [g1DivQTheta, f1OfDrop]; split_ifs <;> first | rfl | omega, hU, hUc, ?_, ?_⟩
    · intro l
      have hpiece : f1Piece (f1ToDrop (m - 1) (g1DivQTheta m P i)) l =
          fun pt : F1PhasePt => (pt.2 0) ^ (m - 1 - (l : ℤ)) *
            ∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a)) := by
        ext pt
        have hle : m - 1 - (l : ℤ) ≤ m - 1 := by omega
        simp [f1Piece, f1ToDrop, g1DivQTheta, f1OfDrop, hle, γ]
      rw [hpiece]
      constructor
      · have hint_diff : DifferentiableOn ℂ
            (fun pt : F1PhasePt => ∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))) U := by
          refine (hIntFDeriv F1PhasePt U
            (fun pt a => f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))) 0 1 hU zero_le_one ?_ ?_).1
          · exact fun pa hpa =>
              ((sg1DirD_analyticOnNhd (sg1DirP i.succ) (hP.2.2.2.1 l).1 _ (hγ_mem pa hpa)).continuousAt.comp_continuousWithinAt
                (hγ_cont pa hpa))
          · intro a ha pt hpt
            have hγa : AnalyticAt ℂ (fun x : F1PhasePt =>
                (x.1, (![(1 : ℂ), (a : ℂ) * (x.2 1 / x.2 0), (a : ℂ) * (x.2 2 / x.2 0)] : F1Coord))) pt := by
              refine analyticAt_fst.prod (AnalyticAt.pi fun j => ?_)
              fin_cases j
              · exact analyticAt_const
              · exact (analyticAt_const (v := (a : ℂ))).mul
                  ((sg1ProjP_analyticAt 1 pt).div (sg1ProjP_analyticAt 0 pt) hpt.1)
              · exact (analyticAt_const (v := (a : ℂ))).mul
                  ((sg1ProjP_analyticAt 2 pt).div (sg1ProjP_analyticAt 0 pt) hpt.1)
            exact ((AnalyticAt.comp (g := f1DP i.succ (f1ZPiece P (m - (l : ℤ))))
              (f := fun x : F1PhasePt =>
                (x.1, (![(1 : ℂ), (a : ℂ) * (x.2 1 / x.2 0), (a : ℂ) * (x.2 2 / x.2 0)] : F1Coord)))
              (sg1DirD_analyticOnNhd (sg1DirP i.succ) (hP.2.2.2.1 l).1 _ (hγ_mem (pt, a) ⟨hpt, ha⟩))
              hγa).differentiableAt).differentiableWithinAt
        have hint_ana : AnalyticOnNhd ℂ
            (fun pt : F1PhasePt => ∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))) U :=
          hOsgood F1PhasePt U _ hU hint_diff
        exact fun pt hpt => (sg1P0_zpow_analyticAt _ hpt.1).mul (hint_ana pt hpt)
      · intro pt hpt c hc
        have hγ_inv : ∀ a : ℝ, γ ((pt.1, c • pt.2), a) = γ (pt, a) := by
          intro a; simp [γ, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
        simp only [Pi.smul_apply, smul_eq_mul, mul_zpow, hγ_inv]
        ring
    · intro K hK hKU
      by_cases hKne : K.Nonempty
      · let Kseg : Set F1PhasePt := γ '' (K ×ˢ Set.Icc (0 : ℝ) 1)
        have hKseg_comp : IsCompact Kseg :=
          (hK.prod isCompact_Icc).image_of_continuousOn
            (hγ_cont.mono (Set.prod_mono hKU Subset.rfl))
        have hKseg_sub : Kseg ⊆ U := by
          rintro _ ⟨pa, hpa, rfl⟩; exact hγ_mem pa ⟨hKU hpa.1, hpa.2⟩
        obtain ⟨δ, KtU, hδ, hKtU, hKtUU, hKball⟩ := sg1CompactThick hU hKseg_comp hKseg_sub
        obtain ⟨MP, AP, hMP, hAP, hPb⟩ := hP.2.2.2.2 KtU hKtU hKtUU
        have hp0_cont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 0‖) K :=
          (((continuous_apply 0).comp continuous_snd).norm).continuousOn
        obtain ⟨pt_min, hpt_min, hmin⟩ := hK.exists_isMinOn hKne hp0_cont
        obtain ⟨pt_max, hpt_max, hmax⟩ := hK.exists_isMaxOn hKne hp0_cont
        let Rlo : ℝ := ‖pt_min.2 0‖
        let Rhi : ℝ := ‖pt_max.2 0‖
        have hRlo : 0 < Rlo := norm_pos_iff.mpr (hKU hpt_min).1
        have hRhi : 0 < Rhi := hRlo.trans_le (hmin hpt_max)
        let C0 : ℝ := max (Rhi ^ (m - 1)) (Rlo ^ (m - 1))
        have hC0 : 0 < C0 := lt_of_lt_of_le (zpow_pos hRhi (m - 1)) (le_max_left _ _)
        refine ⟨C0 * MP / δ, AP * max 1 Rlo⁻¹, by positivity, by positivity, fun l pt hpt => ?_⟩
        have hle : m - 1 - (l : ℤ) ≤ m - 1 := by omega
        have heq : f1ToDrop (m - 1) (g1DivQTheta m P i) l pt.1 pt.2 =
            (pt.2 0) ^ (m - 1 - (l : ℤ)) *
              ∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a)) := by
          simp [f1ToDrop, g1DivQTheta, f1OfDrop, hle, γ]
        rw [heq, norm_mul]
        have hp_bd : ‖(pt.2 0) ^ (m - 1 - (l : ℤ))‖ ≤ C0 * (max 1 Rlo⁻¹) ^ l := by
          have hlo : Rlo ≤ ‖pt.2 0‖ := hmin hpt
          have hhi : ‖pt.2 0‖ ≤ Rhi := hmax hpt
          have hne : pt.2 0 ≠ 0 := (hKU hpt).1
          rw [norm_zpow, zpow_sub₀ (norm_ne_zero_iff.mpr hne), zpow_natCast, div_eq_mul_inv]
          have hm1 : ‖pt.2 0‖ ^ (m - 1) ≤ C0 := by
            cases hm : m - 1 with
            | ofNat k =>
              calc ‖pt.2 0‖ ^ (k : ℤ) = ‖pt.2 0‖ ^ k := zpow_natCast _ _
                _ ≤ Rhi ^ k := pow_le_pow_left₀ (norm_nonneg _) hhi k
                _ = Rhi ^ (k : ℤ) := (zpow_natCast _ _).symm
                _ ≤ C0 := by have hkm : (k : ℤ) = m - 1 := hm.symm; rw [hkm]; exact le_max_left _ _
            | negSucc k =>
              have : ‖pt.2 0‖ ^ Int.negSucc k ≤ Rlo ^ Int.negSucc k := by
                simp only [zpow_negSucc]
                exact inv_anti₀ (pow_pos hRlo _) (pow_le_pow_left₀ hRlo.le hlo _)
              exact this.trans (by rw [← hm]; exact le_max_right _ _)
          have hinv : (‖pt.2 0‖ ^ l)⁻¹ ≤ (max 1 Rlo⁻¹) ^ l := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ hRlo hlo).trans (le_max_right 1 Rlo⁻¹)) l
          exact mul_le_mul hm1 hinv (by positivity) hC0.le
        have hint_bd : ‖∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))‖ ≤
            MP * AP ^ l * (l.factorial : ℝ) / δ := by
          have hbound : ∀ a ∈ Set.uIoc (0 : ℝ) 1,
              ‖f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))‖ ≤
                MP * AP ^ l * (l.factorial : ℝ) / δ := by
            intro a ha
            have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ha)
            have hC := sg1Cauchy_1D (sg1DirP i.succ) 1 hU (hP.2.2.2.1 l).1 hδ
              (x := γ (pt, a)) (M := MP * AP ^ l * (l.factorial : ℝ))
              (fun z hz => by
                have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                have hball : γ (pt, a) + z • sg1DirP i.succ ∈ Metric.closedBall (γ (pt, a)) δ := by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
                  have hdir : ‖sg1DirP i.succ‖ ≤ 1 := by
                    rw [Prod.norm_def]; simp [sg1DirP, Pi.norm_single]
                  calc ‖z‖ * ‖sg1DirP i.succ‖ ≤ δ * 1 := mul_le_mul hz' hdir (norm_nonneg _) hδ.le
                    _ = δ := mul_one δ
                exact hKtUU (hKball (γ (pt, a)) ⟨(pt, a), ⟨hpt, haIcc⟩, rfl⟩ hball))
              (fun z hz => by
                have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                have hball : γ (pt, a) + z • sg1DirP i.succ ∈ Metric.closedBall (γ (pt, a)) δ := by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
                  have hdir : ‖sg1DirP i.succ‖ ≤ 1 := by
                    rw [Prod.norm_def]; simp [sg1DirP, Pi.norm_single]
                  calc ‖z‖ * ‖sg1DirP i.succ‖ ≤ δ * 1 := mul_le_mul hz' hdir (norm_nonneg _) hδ.le
                    _ = δ := mul_one δ
                exact hPb l _ (hKball (γ (pt, a)) ⟨(pt, a), ⟨hpt, haIcc⟩, rfl⟩ hball))
            rw [Function.iterate_one] at hC
            change ‖f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))‖ ≤ _ at hC
            simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using hC
          have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          simpa using hI
        calc ‖(pt.2 0) ^ (m - 1 - (l : ℤ))‖ *
              ‖∫ a in (0 : ℝ)..1, f1DP i.succ (f1ZPiece P (m - (l : ℤ))) (γ (pt, a))‖
            ≤ (C0 * (max 1 Rlo⁻¹) ^ l) * (MP * AP ^ l * (l.factorial : ℝ) / δ) :=
              mul_le_mul hp_bd hint_bd (norm_nonneg _) (by positivity)
          _ = (C0 * MP / δ) * (AP * max 1 Rlo⁻¹) ^ l * (l.factorial : ℝ) := by
              rw [mul_pow]; ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, 1, le_rfl, zero_lt_one, fun _ pt hpt => ?_⟩
        rw [hKne] at hpt; exact False.elim hpt
  -- 2. Analyticity & Gevrey-1 bound of Q0 = g1DivQP0 m P and f = g1DivRemForm m P
  have hQ0_ana : f1ZIsAnalytic (m - 1) U (g1DivQP0 m P) := by
    let γz : F1PhasePt × ℝ → F1PhasePt := fun pu =>
      (![(pu.2 : ℂ) * pu.1.1 0, pu.1.1 1, pu.1.1 2], ![1, 0, 0])
    have hγz_mem : ∀ pu ∈ U ×ˢ Set.Icc (0 : ℝ) 1, γz pu ∈ U := by
      rintro ⟨pt, u⟩ ⟨hpt, hu⟩
      refine ⟨one_ne_zero, ?_, ?_, by simpa [γz] using hrTheta, by simpa [γz] using hrTheta⟩
      · have hb : g1BaseQ (γz (pt, u)) = g1BaseQ pt := by ext j; fin_cases j <;> rfl
        rw [hb]; exact hpt.2.1
      · simp only [γz, Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu.1]
        calc u * ‖pt.1 0‖ ≤ 1 * ‖pt.1 0‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
          _ = ‖pt.1 0‖ := one_mul _
          _ < rZ := hpt.2.2.1
    have hγz_cont : Continuous γz := by
      refine (continuous_pi fun j => ?_).prodMk continuous_const
      fin_cases j
      · exact (Complex.continuous_ofReal.comp continuous_snd).mul
          (((continuous_apply 0).comp continuous_fst).comp continuous_fst)
      · exact ((continuous_apply 1).comp continuous_fst).comp continuous_fst
      · exact ((continuous_apply 2).comp continuous_fst).comp continuous_fst
    refine ⟨fun d hd _ _ => by simp only [g1DivQP0, f1OfDrop, show ¬ d ≤ m - 1 by omega, ↓reduceIte], hU, hUc, ?_, ?_⟩
    · intro r
      have hpiece : f1Piece (f1ToDrop (m - 1) (g1DivQP0 m P)) r =
          fun pt : F1PhasePt => (pt.2 0) ^ (m - 1 - (r : ℤ)) *
            ∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
              g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1 := by
        ext pt
        have hle : m - 1 - (r : ℤ) ≤ m - 1 := by omega
        simp [f1Piece, f1ToDrop, g1DivQP0, f1OfDrop, hle]
      rw [hpiece]
      constructor
      · intro pt hpt
        refine (sg1P0_zpow_analyticAt _ hpt.1).mul
          (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul ?_)
        have hrem_diff : DifferentiableOn ℂ
            (fun x : F1PhasePt => ∫ u in (0 : ℝ)..1,
              ((1 - u : ℝ) : ℂ) ^ (r - l) *
                ((f1DY 0)^[r - l + 1] (f1ZPiece P (m - (l : ℤ)))) (γz (x, u))) U := by
          refine (hIntFDeriv F1PhasePt U
            (fun x u => ((1 - u : ℝ) : ℂ) ^ (r - l) *
              ((f1DY 0)^[r - l + 1] (f1ZPiece P (m - (l : ℤ)))) (γz (x, u)))
            0 1 hU zero_le_one ?_ ?_).1
          · intro pu hpu
            exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).pow (r - l)).continuousAt.mul
              ((sg1DirD_iter_analyticOnNhd (sg1DirY 0) (r - l + 1) (hP.2.2.2.1 l).1 _
                (hγz_mem pu hpu)).continuousAt.comp hγz_cont.continuousAt)).continuousWithinAt
          · intro u hu x hx
            have hγu : AnalyticAt ℂ (fun y : F1PhasePt =>
                ((![(u : ℂ) * y.1 0, y.1 1, y.1 2], ![1, 0, 0]) : F1PhasePt)) x := by
              refine (AnalyticAt.pi fun j => ?_).prod analyticAt_const
              fin_cases j
              · exact (analyticAt_const (v := (u : ℂ))).mul (sg1ProjY_analyticAt 0 x)
              · exact sg1ProjY_analyticAt 1 x
              · exact sg1ProjY_analyticAt 2 x
            exact ((analyticAt_const.mul
              (AnalyticAt.comp (g := (f1DY 0)^[r - l + 1] (f1ZPiece P (m - (l : ℤ))))
                (f := fun y : F1PhasePt => ((![(u : ℂ) * y.1 0, y.1 1, y.1 2], ![1, 0, 0]) : F1PhasePt))
                (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (r - l + 1) (hP.2.2.2.1 l).1 _
                  (hγz_mem (x, u) ⟨hx, hu⟩)) hγu)).differentiableAt).differentiableWithinAt
        exact analyticAt_const.mul (hOsgood F1PhasePt U _ hU hrem_diff pt hpt)
      · intro pt _ c _
        simp only [Pi.smul_apply, smul_eq_mul, mul_zpow]
        ring
    · intro K hK hKU
      by_cases hKne : K.Nonempty
      · let Kzseg : Set F1PhasePt := γz '' (K ×ˢ Set.Icc (0 : ℝ) 1)
        have hKz_comp : IsCompact Kzseg := (hK.prod isCompact_Icc).image hγz_cont
        have hKz_sub : Kzseg ⊆ U := by
          rintro _ ⟨pu, hpu, rfl⟩; exact hγz_mem pu ⟨hKU hpu.1, hpu.2⟩
        obtain ⟨δ, KtU, hδ, hKtU, hKtUU, hKball⟩ := sg1CompactThick hU hKz_comp hKz_sub
        obtain ⟨MP, AP, hMP, hAP, hPb⟩ := hP.2.2.2.2 KtU hKtU hKtUU
        have hp0_cont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 0‖) K :=
          (((continuous_apply 0).comp continuous_snd).norm).continuousOn
        obtain ⟨pt_min, hpt_min, hmin⟩ := hK.exists_isMinOn hKne hp0_cont
        obtain ⟨pt_max, hpt_max, hmax⟩ := hK.exists_isMaxOn hKne hp0_cont
        let Rlo : ℝ := ‖pt_min.2 0‖
        let Rhi : ℝ := ‖pt_max.2 0‖
        have hRlo : 0 < Rlo := norm_pos_iff.mpr (hKU hpt_min).1
        have hRhi : 0 < Rhi := hRlo.trans_le (hmin hpt_max)
        let C0 : ℝ := max (Rhi ^ (m - 1)) (Rlo ^ (m - 1))
        have hC0 : 0 < C0 := lt_of_lt_of_le (zpow_pos hRhi (m - 1)) (le_max_left _ _)
        let Cm : ℝ := (2 : ℝ) ^ (m.natAbs + 1)
        let B : ℝ := max AP δ⁻¹
        have hB : 0 < B := lt_of_lt_of_le hAP (le_max_left _ _)
        refine ⟨C0 * MP / δ, 2 * Cm * B * max 1 Rlo⁻¹, by positivity, by positivity, fun r pt hpt => ?_⟩
        have hle : m - 1 - (r : ℤ) ≤ m - 1 := by omega
        have heq : f1ToDrop (m - 1) (g1DivQP0 m P) r pt.1 pt.2 =
            (pt.2 0) ^ (m - 1 - (r : ℤ)) *
              ∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1 := by
          simp [f1ToDrop, g1DivQP0, f1OfDrop, hle]
        rw [heq, norm_mul]
        have hp_bd : ‖(pt.2 0) ^ (m - 1 - (r : ℤ))‖ ≤ C0 * (max 1 Rlo⁻¹) ^ r := by
          have hlo : Rlo ≤ ‖pt.2 0‖ := hmin hpt
          have hhi : ‖pt.2 0‖ ≤ Rhi := hmax hpt
          have hne : pt.2 0 ≠ 0 := (hKU hpt).1
          rw [norm_zpow, zpow_sub₀ (norm_ne_zero_iff.mpr hne), zpow_natCast, div_eq_mul_inv]
          have hm1 : ‖pt.2 0‖ ^ (m - 1) ≤ C0 := by
            cases hm : m - 1 with
            | ofNat k =>
              calc ‖pt.2 0‖ ^ (k : ℤ) = ‖pt.2 0‖ ^ k := zpow_natCast _ _
                _ ≤ Rhi ^ k := pow_le_pow_left₀ (norm_nonneg _) hhi k
                _ = Rhi ^ (k : ℤ) := (zpow_natCast _ _).symm
                _ ≤ C0 := by have hkm : (k : ℤ) = m - 1 := hm.symm; rw [hkm]; exact le_max_left _ _
            | negSucc k =>
              have : ‖pt.2 0‖ ^ Int.negSucc k ≤ Rlo ^ Int.negSucc k := by
                simp only [zpow_negSucc]
                exact inv_anti₀ (pow_pos hRlo _) (pow_le_pow_left₀ hRlo.le hlo _)
              exact this.trans (by rw [← hm]; exact le_max_right _ _)
          have hinv : (‖pt.2 0‖ ^ r)⁻¹ ≤ (max 1 Rlo⁻¹) ^ r := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ hRlo hlo).trans (le_max_right 1 Rlo⁻¹)) r
          exact mul_le_mul hm1 hinv (by positivity) hC0.le
        -- Bound g1TaylorRemQuot v (P_{m-l}) pt.1 ≤ MP * AP^l * l! / δ^(v + 1)
        have hrem_bd : ∀ l v : ℕ, ‖g1TaylorRemQuot v (f1ZPiece P (m - (l : ℤ))) pt.1‖ ≤
            MP * AP ^ l * (l.factorial : ℝ) / δ ^ (v + 1) := by
          intro l v
          unfold g1TaylorRemQuot
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hsub_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
              ‖((1 - u : ℝ) : ℂ) ^ v * ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (γz (pt, u))‖ ≤
                (1 - u) ^ v * (MP * AP ^ l * (l.factorial : ℝ) * ((v + 1).factorial : ℝ) / δ ^ (v + 1)) := by
            intro u hu
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2])]
            have hC := sg1Cauchy_1D (sg1DirY 0) (v + 1) hU (hP.2.2.2.1 l).1 hδ
              (x := γz (pt, u)) (M := MP * AP ^ l * (l.factorial : ℝ))
              (fun z hz => by
                have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                have hball : γz (pt, u) + z • sg1DirY 0 ∈ Metric.closedBall (γz (pt, u)) δ := by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
                  have hdir : ‖sg1DirY 0‖ ≤ 1 := by rw [Prod.norm_def]; simp [sg1DirY, Pi.norm_single]
                  calc ‖z‖ * ‖sg1DirY 0‖ ≤ δ * 1 := mul_le_mul hz' hdir (norm_nonneg _) hδ.le
                    _ = δ := mul_one δ
                exact hKtUU (hKball (γz (pt, u)) ⟨(pt, u), ⟨hpt, hu⟩, rfl⟩ hball))
              (fun z hz => by
                have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
                have hball : γz (pt, u) + z • sg1DirY 0 ∈ Metric.closedBall (γz (pt, u)) δ := by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
                  have hdir : ‖sg1DirY 0‖ ≤ 1 := by rw [Prod.norm_def]; simp [sg1DirY, Pi.norm_single]
                  calc ‖z‖ * ‖sg1DirY 0‖ ≤ δ * 1 := mul_le_mul hz' hdir (norm_nonneg _) hδ.le
                    _ = δ := mul_one δ
                exact hPb l _ (hKball (γz (pt, u)) ⟨(pt, u), ⟨hpt, hu⟩, rfl⟩ hball))
            exact mul_le_mul_of_nonneg_left hC (pow_nonneg (by linarith [hu.2]) v)
          have hint_le : ‖∫ u in (0 : ℝ)..1,
              ((1 - u : ℝ) : ℂ) ^ v * ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (γz (pt, u))‖ ≤
              ∫ u in (0 : ℝ)..1,
                (1 - u) ^ v * (MP * AP ^ l * (l.factorial : ℝ) * ((v + 1).factorial : ℝ) / δ ^ (v + 1)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
              (Filter.Eventually.of_forall fun u hu => hsub_bd u (Set.Ioc_subset_Icc_self hu)) ?_
            exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
              ((((continuous_const.sub continuous_id).pow v).mul continuous_const).continuousOn)
          have hIval : ∫ u in (0 : ℝ)..1, (1 - u) ^ v = ((v + 1 : ℕ) : ℝ)⁻¹ := by
            have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt (fun s : ℝ => -(((v + 1 : ℕ) : ℝ)⁻¹ * (1 - s) ^ (v + 1))) ((1 - u) ^ v) u := by
              intro u _
              have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
                simpa using (hasDerivAt_id u).const_sub 1
              have h2 := (h1.pow (v + 1)).const_mul (-(((v + 1 : ℕ) : ℝ)⁻¹))
              convert h2 using 1
              · ext s
                change -(((v + 1 : ℕ) : ℝ)⁻¹ * (1 - s) ^ (v + 1)) = -(((v + 1 : ℕ) : ℝ)⁻¹) * (1 - s) ^ (v + 1)
                ring
              · have hne : ((v + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
                rw [Nat.add_sub_cancel]
                have hval : -(((v + 1 : ℕ) : ℝ)⁻¹) * (((v + 1 : ℕ) : ℝ) * (1 - u) ^ v * -1) = (1 - u) ^ v := by
                  calc -(((v + 1 : ℕ) : ℝ)⁻¹) * (((v + 1 : ℕ) : ℝ) * (1 - u) ^ v * -1)
                      = (((v + 1 : ℕ) : ℝ)⁻¹ * ((v + 1 : ℕ) : ℝ)) * (1 - u) ^ v := by ring
                    _ = 1 * (1 - u) ^ v := by rw [inv_mul_cancel₀ hne]
                    _ = (1 - u) ^ v := one_mul _
                exact hval.symm
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (((continuous_const.sub continuous_id).pow v).intervalIntegrable 0 1)
            simpa using hftc
          rw [intervalIntegral.integral_mul_const, hIval] at hint_le
          have hvf : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
          have hv1 : ((v + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v)
          calc (v.factorial : ℝ)⁻¹ *
                ‖∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) ^ v *
                  ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (γz (pt, u))‖
              ≤ (v.factorial : ℝ)⁻¹ *
                  (((v + 1 : ℕ) : ℝ)⁻¹ *
                    (MP * AP ^ l * (l.factorial : ℝ) * ((v + 1).factorial : ℝ) / δ ^ (v + 1))) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = MP * AP ^ l * (l.factorial : ℝ) / δ ^ (v + 1) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hvf, hv1]
        have hsum_bd : ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
            g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1‖ ≤
            (MP / δ) * (2 * Cm * B) ^ r * (r.factorial : ℝ) := by
          have hcard : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
            have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
              induction n with
              | zero => simp
              | succ n ihn => have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
            exact_mod_cast hnat r
          calc ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
                  g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1‖
              ≤ ∑ l ∈ Finset.range (r + 1), ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ *
                  ‖g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_); rw [norm_mul]
            _ ≤ ∑ _l ∈ Finset.range (r + 1), (MP / δ) * (Cm * B) ^ r * (r.factorial : ℝ) := by
                refine Finset.sum_le_sum fun l hl => ?_
                have hlle : l ≤ r := by have := Finset.mem_range.mp hl; omega
                have hadd : l + (r - l) = r := by omega
                have hore := hG1a.2.2.1.2.2.2.1 m l (r - l)
                rw [hadd] at hore
                have hrm := hrem_bd l (r - l)
                have hpowB : AP ^ l * (δ⁻¹) ^ (r - l) ≤ B ^ r := by
                  calc AP ^ l * (δ⁻¹) ^ (r - l) ≤ B ^ l * B ^ (r - l) :=
                        mul_le_mul (pow_le_pow_left₀ hAP.le (le_max_left _ _) l)
                          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) (r - l))
                          (by positivity) (by positivity)
                    _ = B ^ (l + (r - l)) := (pow_add B l (r - l)).symm
                    _ = B ^ r := by rw [hadd]
                calc ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ *
                      ‖g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1‖
                    ≤ ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ *
                        (MP * AP ^ l * (l.factorial : ℝ) / δ ^ (r - l + 1)) :=
                      mul_le_mul_of_nonneg_left hrm (norm_nonneg _)
                  _ = (MP / δ) * (AP ^ l * (δ⁻¹) ^ (r - l)) *
                        ((l.factorial : ℝ) * ‖g1OreCoeff (r - l) (m - (l : ℤ))‖) := by
                      rw [pow_succ, inv_pow, div_eq_mul_inv]; ring
                  _ ≤ (MP / δ) * B ^ r * (Cm ^ r * (r.factorial : ℝ)) := by gcongr
                  _ = (MP / δ) * (Cm * B) ^ r * (r.factorial : ℝ) := by rw [mul_pow]; ring
            _ = ((r + 1 : ℕ) : ℝ) * ((MP / δ) * (Cm * B) ^ r * (r.factorial : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ r * ((MP / δ) * (Cm * B) ^ r * (r.factorial : ℝ)) := by gcongr
            _ = (MP / δ) * (2 * Cm * B) ^ r * (r.factorial : ℝ) := by
                rw [mul_pow, mul_pow, mul_pow]; ring
        calc ‖(pt.2 0) ^ (m - 1 - (r : ℤ))‖ *
              ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) pt.1‖
            ≤ (C0 * (max 1 Rlo⁻¹) ^ r) * ((MP / δ) * (2 * Cm * B) ^ r * (r.factorial : ℝ)) :=
              mul_le_mul hp_bd hsum_bd (norm_nonneg _) (by positivity)
          _ = (C0 * MP / δ) * (2 * Cm * B * max 1 Rlo⁻¹) ^ r * (r.factorial : ℝ) := by
              rw [mul_pow]; ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, 1, le_rfl, zero_lt_one, fun _ pt hpt => ?_⟩
        rw [hKne] at hpt; exact False.elim hpt
  have hf_ana : g1ModIsAnalytic m W (g1DivRemForm m P) := by
    refine ⟨hW, hWc, hW0, ?_, ?_⟩
    · intro r
      constructor
      · intro qt hqt
        exact (sg1Snd_zpow_analyticAt _ hqt.2).mul
          (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul
            ((sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l (r - l) ![0, 0] qt.1 hqt.1).comp analyticAt_fst))
      · intro qt _ c _
        unfold g1ModPiece g1DivRemForm
        rw [mul_zpow]; ring
    · intro K hK hKW
      by_cases hKne : K.Nonempty
      · let emb : G1ModPt → F1PhasePt := fun qt => (![0, qt.1 0, qt.1 1], ![1, 0, 0])
        have hemb_cont : Continuous emb := by
          refine (continuous_pi fun j => ?_).prodMk continuous_const
          fin_cases j
          · exact continuous_const
          · exact (continuous_apply 0).comp continuous_fst
          · exact (continuous_apply 1).comp continuous_fst
        let KU0 : Set F1PhasePt := emb '' K
        have hKU0_comp : IsCompact KU0 := hK.image hemb_cont
        have hKU0_sub : KU0 ⊆ U := by
          rintro _ ⟨qt, hqt, rfl⟩; exact sg1Embed_mem_g1Tube hrZ hrTheta (hKW hqt).1
        obtain ⟨δ, KtU, hδ, hKtU, hKtUU, hKball⟩ := sg1CompactThick hU hKU0_comp hKU0_sub
        obtain ⟨MP, AP, hMP, hAP, hPb⟩ := hP.2.2.2.2 KtU hKtU hKtUU
        have ht_cont : ContinuousOn (fun qt : G1ModPt => ‖qt.2‖) K := continuous_snd.norm.continuousOn
        obtain ⟨qt_min, hqt_min, hmin⟩ := hK.exists_isMinOn hKne ht_cont
        obtain ⟨qt_max, hqt_max, hmax⟩ := hK.exists_isMaxOn hKne ht_cont
        let Rlo : ℝ := ‖qt_min.2‖
        let Rhi : ℝ := ‖qt_max.2‖
        have hRlo : 0 < Rlo := norm_pos_iff.mpr (hKW hqt_min).2
        have hRhi : 0 < Rhi := hRlo.trans_le (hmin hqt_max)
        let Ct : ℝ := max (Rhi ^ m) (Rlo ^ m)
        have hCt : 0 < Ct := lt_of_lt_of_le (zpow_pos hRhi m) (le_max_left _ _)
        let Cm : ℝ := (2 : ℝ) ^ (m.natAbs + 1)
        let B : ℝ := max AP δ⁻¹
        have hB : 0 < B := lt_of_lt_of_le hAP (le_max_left _ _)
        refine ⟨Ct * MP, 2 * Cm * B * max 1 Rlo⁻¹, by positivity, by positivity, fun r qt hqt => ?_⟩
        unfold g1DivRemForm
        rw [norm_mul]
        have ht_bd : ‖qt.2 ^ (m - (r : ℤ))‖ ≤ Ct * (max 1 Rlo⁻¹) ^ r := by
          have hlo : Rlo ≤ ‖qt.2‖ := hmin hqt
          have hhi : ‖qt.2‖ ≤ Rhi := hmax hqt
          have hne : qt.2 ≠ 0 := (hKW hqt).2
          rw [norm_zpow, zpow_sub₀ (norm_ne_zero_iff.mpr hne), zpow_natCast, div_eq_mul_inv]
          have hm0 : ‖qt.2‖ ^ m ≤ Ct := by
            cases m with
            | ofNat k =>
              calc ‖qt.2‖ ^ (k : ℤ) = ‖qt.2‖ ^ k := zpow_natCast _ _
                _ ≤ Rhi ^ k := pow_le_pow_left₀ (norm_nonneg _) hhi k
                _ = Rhi ^ (k : ℤ) := (zpow_natCast _ _).symm
                _ ≤ Ct := le_max_left _ _
            | negSucc k =>
              have : ‖qt.2‖ ^ Int.negSucc k ≤ Rlo ^ Int.negSucc k := by
                simp only [zpow_negSucc]
                exact inv_anti₀ (pow_pos hRlo _) (pow_le_pow_left₀ hRlo.le hlo _)
              exact this.trans (le_max_right _ _)
          have hinv : (‖qt.2‖ ^ r)⁻¹ ≤ (max 1 Rlo⁻¹) ^ r := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ hRlo hlo).trans (le_max_right 1 Rlo⁻¹)) r
          exact mul_le_mul hm0 hinv (by positivity) hCt.le
        have hcoeff_bd : ∀ l v : ℕ, ‖g1SymTaylorCoeff m P l v ![0, 0] qt.1‖ ≤
            MP * AP ^ l * (l.factorial : ℝ) / δ ^ v := by
          intro l v
          unfold g1SymTaylorCoeff
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [norm_mul, norm_inv]
          have hsubU : Metric.closedBall (emb qt).1 δ ×ˢ Metric.closedBall (emb qt).2 δ ⊆ U := by
            rw [← sg1ClosedBall_prod]; exact (hKball (emb qt) ⟨qt, hqt, rfl⟩).trans hKtUU
          have hbU : ∀ w ∈ Metric.closedBall (emb qt).1 δ ×ˢ Metric.closedBall (emb qt).2 δ,
              ‖f1ZPiece P (m - (l : ℤ)) w‖ ≤ MP * AP ^ l * (l.factorial : ℝ) := by
            intro w hw; rw [← sg1ClosedBall_prod] at hw
            exact hPb l w (hKball (emb qt) ⟨qt, hqt, rfl⟩ hw)
          have hC := sg1Cauchy_Phase3D hU (hP.2.2.2.1 l).1 hδ hsubU hbU v 0 0
          simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, Function.iterate_zero,
            id_eq] at hC ⊢
          rw [Complex.norm_natCast]
          have hvf : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
          calc (v.factorial : ℝ)⁻¹ * ‖((f1DY 0)^[v] (f1ZPiece P (m - (l : ℤ)))) (emb qt)‖
              ≤ (v.factorial : ℝ)⁻¹ * (MP * AP ^ l * (l.factorial : ℝ) * (v.factorial : ℝ) / δ ^ v) :=
                mul_le_mul_of_nonneg_left hC (by positivity)
            _ = MP * AP ^ l * (l.factorial : ℝ) / δ ^ v := by field_simp [hvf]
        have hcard : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
          have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
            induction n with
            | zero => simp
            | succ n ihn => have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
          exact_mod_cast hnat r
        have hsum_bd : ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
            g1SymTaylorCoeff m P l (r - l) ![0, 0] qt.1‖ ≤ MP * (2 * Cm * B) ^ r * (r.factorial : ℝ) := by
          calc ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
                  g1SymTaylorCoeff m P l (r - l) ![0, 0] qt.1‖
              ≤ ∑ l ∈ Finset.range (r + 1), ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ *
                  ‖g1SymTaylorCoeff m P l (r - l) ![0, 0] qt.1‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_); rw [norm_mul]
            _ ≤ ∑ _l ∈ Finset.range (r + 1), MP * (Cm * B) ^ r * (r.factorial : ℝ) := by
                refine Finset.sum_le_sum fun l hl => ?_
                have hlle : l ≤ r := by have := Finset.mem_range.mp hl; omega
                have hadd : l + (r - l) = r := by omega
                have hore := hG1a.2.2.1.2.2.2.1 m l (r - l); rw [hadd] at hore
                have hcb := hcoeff_bd l (r - l)
                have hpowB : AP ^ l * (δ⁻¹) ^ (r - l) ≤ B ^ r := by
                  calc AP ^ l * (δ⁻¹) ^ (r - l) ≤ B ^ l * B ^ (r - l) :=
                        mul_le_mul (pow_le_pow_left₀ hAP.le (le_max_left _ _) l)
                          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) (r - l))
                          (by positivity) (by positivity)
                    _ = B ^ (l + (r - l)) := (pow_add B l (r - l)).symm
                    _ = B ^ r := by rw [hadd]
                calc ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ * ‖g1SymTaylorCoeff m P l (r - l) ![0, 0] qt.1‖
                    ≤ ‖g1OreCoeff (r - l) (m - (l : ℤ))‖ * (MP * AP ^ l * (l.factorial : ℝ) / δ ^ (r - l)) :=
                      mul_le_mul_of_nonneg_left hcb (norm_nonneg _)
                  _ = MP * (AP ^ l * (δ⁻¹) ^ (r - l)) *
                        ((l.factorial : ℝ) * ‖g1OreCoeff (r - l) (m - (l : ℤ))‖) := by
                      rw [inv_pow, div_eq_mul_inv]; ring
                  _ ≤ MP * B ^ r * (Cm ^ r * (r.factorial : ℝ)) := by gcongr
                  _ = MP * (Cm * B) ^ r * (r.factorial : ℝ) := by rw [mul_pow]; ring
            _ = ((r + 1 : ℕ) : ℝ) * (MP * (Cm * B) ^ r * (r.factorial : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ r * (MP * (Cm * B) ^ r * (r.factorial : ℝ)) := by gcongr
            _ = MP * (2 * Cm * B) ^ r * (r.factorial : ℝ) := by rw [mul_pow, mul_pow, mul_pow]; ring
        calc ‖qt.2 ^ (m - (r : ℤ))‖ * ‖∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
              g1SymTaylorCoeff m P l (r - l) ![0, 0] qt.1‖
            ≤ (Ct * (max 1 Rlo⁻¹) ^ r) * (MP * (2 * Cm * B) ^ r * (r.factorial : ℝ)) :=
              mul_le_mul ht_bd hsum_bd (norm_nonneg _) (by positivity)
          _ = (Ct * MP) * (2 * Cm * B * max 1 Rlo⁻¹) ^ r * (r.factorial : ℝ) := by
              rw [mul_pow]; ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, 1, le_rfl, zero_lt_one, fun _ qt hqt => ?_⟩
        rw [hKne] at hqt; exact False.elim hqt
  -- 3. Exact algebraic division identity P = Q0 P0 + Q1 D_{q¹} + Q2 D_{q²} + g1FormToSym m f on U
  have hDivEq : f1ZEqOn U P
      (f1ZAdd
        (f1ZAdd (f1ZProd (m - 1) 1 (g1DivQP0 m P) g1OpP0)
          (f1ZAdd (f1ZProd (m - 1) 1 (g1DivQTheta m P 0) (g1OpDq 0))
            (f1ZProd (m - 1) 1 (g1DivQTheta m P 1) (g1OpDq 1))))
        (g1FormToSym m (g1DivRemForm m P))) := by
    intro deg pt hpt
    have hsubm : m - 1 + 1 = m := sub_add_cancel m 1
    by_cases hle : deg ≤ m
    · let k : ℕ := (m - deg).toNat
      have hdeg : deg = m - (k : ℤ) := by omega
      rw [hdeg]
      -- (a) Compute (Q1 D_{q^0} + Q2 D_{q^1})_{m - k} via FTC along θ-segment!
      have hQi_prod : ∀ i : Fin 2,
          f1ZProd (m - 1) 1 (g1DivQTheta m P i) (g1OpDq i) (m - (k : ℤ)) pt.1 pt.2 =
            g1DivQTheta m P i (m - 1 - (k : ℤ)) pt.1 pt.2 * pt.2 i.succ := by
        intro i
        have hp := sg1ZProd_right_indepY (fun j q => sg1DY_coordP j i.succ q) (m - 1) 1
          (g1DivQTheta m P i) k pt
        simpa [hsubm, g1OpDq, f1ZCoordP] using hp
      have hTheta_FTC :
          f1ZProd (m - 1) 1 (g1DivQTheta m P 0) (g1OpDq 0) (m - (k : ℤ)) pt.1 pt.2 +
          f1ZProd (m - 1) 1 (g1DivQTheta m P 1) (g1OpDq 1) (m - (k : ℤ)) pt.1 pt.2 =
          P (m - (k : ℤ)) pt.1 pt.2 - (pt.2 0) ^ (m - (k : ℤ)) * P (m - (k : ℤ)) pt.1 ![1, 0, 0] := by
        rw [hQi_prod 0, hQi_prod 1]
        have hle1 : m - 1 - (k : ℤ) ≤ m - 1 := by omega
        have hto1 : (m - 1 - (m - 1 - (k : ℤ))).toNat = k := by omega
        simp only [g1DivQTheta, f1OfDrop, hle1, ↓reduceIte, hto1, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two]
        let θ1 : ℂ := pt.2 1 / pt.2 0
        let θ2 : ℂ := pt.2 2 / pt.2 0
        let path : ℝ → F1PhasePt := fun a => (pt.1, ![1, (a : ℂ) * θ1, (a : ℂ) * θ2])
        have hpath_mem : ∀ a ∈ Set.Icc (0 : ℝ) 1, path a ∈ U := by
          intro a ha
          refine ⟨one_ne_zero, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
          · simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, div_one,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
            calc a * ‖θ1‖ ≤ 1 * ‖θ1‖ := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
              _ = ‖θ1‖ := one_mul _
              _ < rTheta := hpt.2.2.2.1
          · simp only [path, Matrix.cons_val_zero, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, div_one, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg ha.1]
            calc a * ‖θ2‖ ≤ 1 * ‖θ2‖ := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
              _ = ‖θ2‖ := one_mul _
              _ < rTheta := hpt.2.2.2.2
        have hpath_d : ∀ a ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => f1ZPiece P (m - (k : ℤ)) (path s))
              (θ1 * f1DP 1 (f1ZPiece P (m - (k : ℤ))) (path a) +
               θ2 * f1DP 2 (f1ZPiece P (m - (k : ℤ))) (path a)) a := by
          intro a ha
          rw [Set.uIcc_of_le zero_le_one] at ha
          let v : F1PhasePt := θ1 • sg1DirP 1 + θ2 • sg1DirP 2
          have hline : HasDerivAt path v a := by
            let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
            have hM : HasDerivAt (fun z : ℂ => (pt.1, ![1, 0, 0]) + M z) (M 1) (a : ℂ) :=
              ((M.hasFDerivAt (x := (a : ℂ))).const_add _).hasDerivAt
            have hR : HasDerivAt (fun s : ℝ => (pt.1, ![1, 0, 0]) + M (s : ℂ)) (M 1) a := by
              have hcomp := (hM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt a Complex.ofRealCLM.hasDerivAt
              change HasDerivAt (fun s : ℝ => (pt.1, ![1, 0, 0]) + M (s : ℂ)) ((1 : ℂ) • M 1) a at hcomp
              rwa [one_smul] at hcomp
            have hMeq : (fun s : ℝ => (pt.1, ![1, 0, 0]) + M (s : ℂ)) = path := by
              ext s j
              · fin_cases j <;> simp [M, v, sg1DirP, path]
              · fin_cases j <;> simp [M, v, sg1DirP, path, Matrix.vecHead, Matrix.vecTail]
            have hM1 : M 1 = v := by simp [M]
            rwa [hMeq, hM1] at hR
          have hPk : AnalyticOnNhd ℂ (f1ZPiece P (m - (k : ℤ))) U := (hP.2.2.2.1 k).1
          have hcomp := ((hPk _ (hpath_mem a ha)).differentiableAt.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hline
          have hval : fderiv ℝ (f1ZPiece P (m - (k : ℤ))) (path a) v =
              θ1 * f1DP 1 (f1ZPiece P (m - (k : ℤ))) (path a) +
              θ2 * f1DP 2 (f1ZPiece P (m - (k : ℤ))) (path a) := by
            rw [((hPk _ (hpath_mem a ha)).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
            change fderiv ℂ (f1ZPiece P (m - (k : ℤ))) (path a) (θ1 • sg1DirP 1 + θ2 • sg1DirP 2) = _
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
          rwa [hval] at hcomp
        have hcont_i : ∀ i : Fin 2, ContinuousOn (fun a : ℝ => f1DP i.succ (f1ZPiece P (m - (k : ℤ))) (path a)) (Set.Icc 0 1) := by
          intro i a ha
          have hpc : Continuous path := continuous_const.prodMk (continuous_pi fun j => by
            fin_cases j
            · exact continuous_const
            · exact Complex.continuous_ofReal.mul continuous_const
            · exact Complex.continuous_ofReal.mul continuous_const)
          exact ((sg1DirD_analyticOnNhd (sg1DirP i.succ) (hP.2.2.2.1 k).1 _ (hpath_mem a ha)).continuousAt.comp
            hpc.continuousAt).continuousWithinAt
        have hint1 : IntervalIntegrable (fun a : ℝ => θ1 * f1DP 1 (f1ZPiece P (m - (k : ℤ))) (path a))
            MeasureTheory.volume 0 1 :=
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hcont_i 0)).const_mul θ1
        have hint2 : IntervalIntegrable (fun a : ℝ => θ2 * f1DP 2 (f1ZPiece P (m - (k : ℤ))) (path a))
            MeasureTheory.volume 0 1 :=
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hcont_i 1)).const_mul θ2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpath_d (hint1.add hint2)
        rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hftc
        have hpow : pt.2 0 ^ (m - 1 - (k : ℤ)) * pt.2 0 = pt.2 0 ^ (m - (k : ℤ)) := by
          rw [← zpow_add_one₀ hpt.1]; congr 1; ring
        have hhom : f1ZPiece P (m - (k : ℤ)) ((path 1).1, pt.2 0 • (path 1).2) =
            pt.2 0 ^ (m - (k : ℤ)) * f1ZPiece P (m - (k : ℤ)) (path 1) :=
          (hP.2.2.2.1 k).2 (path 1) (hpath_mem 1 ⟨zero_le_one, le_rfl⟩) (pt.2 0) hpt.1
        have hsc : (pt.1, pt.2 0 • ![1, (1 : ℂ) * θ1, (1 : ℂ) * θ2]) = pt := by
          ext j
          · rfl
          · fin_cases j
            · simp
            · simp [θ1, mul_div_cancel₀ _ hpt.1]
            · simp [θ2, mul_div_cancel₀ _ hpt.1]
        have hsc' : ((path 1).1, pt.2 0 • (path 1).2) = pt := hsc
        rw [hsc'] at hhom
        have h0eq : path 0 = (pt.1, ![1, 0, 0]) := by ext j <;> (try rfl); fin_cases j <;> simp [path]
        calc pt.2 0 ^ (m - 1 - (k : ℤ)) *
              (∫ a in (0 : ℝ)..1, f1DP 1 (f1ZPiece P (m - (k : ℤ))) (path a)) * pt.2 1 +
              pt.2 0 ^ (m - 1 - (k : ℤ)) *
              (∫ a in (0 : ℝ)..1, f1DP 2 (f1ZPiece P (m - (k : ℤ))) (path a)) * pt.2 2
            = (pt.2 0 ^ (m - 1 - (k : ℤ)) * pt.2 0) *
                (θ1 * (∫ a in (0 : ℝ)..1, f1DP 1 (f1ZPiece P (m - (k : ℤ))) (path a)) +
                 θ2 * (∫ a in (0 : ℝ)..1, f1DP 2 (f1ZPiece P (m - (k : ℤ))) (path a))) := by
              simp only [θ1, θ2]; field_simp [hpt.1]
          _ = pt.2 0 ^ (m - (k : ℤ)) *
                (f1ZPiece P (m - (k : ℤ)) (path 1) - f1ZPiece P (m - (k : ℤ)) (path 0)) := by
              rw [hpow, hftc]
          _ = pt.2 0 ^ (m - (k : ℤ)) * f1ZPiece P (m - (k : ℤ)) (path 1) -
                pt.2 0 ^ (m - (k : ℤ)) * P (m - (k : ℤ)) pt.1 ![1, 0, 0] := by
              rw [h0eq]; change _ = _ - _ * f1ZPiece P (m - (k : ℤ)) (pt.1, ![1, 0, 0]); ring
          _ = P (m - (k : ℤ)) pt.1 pt.2 -
                pt.2 0 ^ (m - (k : ℤ)) * P (m - (k : ℤ)) pt.1 ![1, 0, 0] := by
              rw [← hhom]; rfl
      -- (b) Compute (Q0 P0)_{m - k} + (g1FormToSym m f)_{m - k} = (pt.2 0)^(m - k) * P_{m - k}(pt.1, ![1, 0, 0])!
      let qCoeff : ℕ → F1Coord → ℂ := fun r y =>
        ∑ l ∈ Finset.range (r + 1), g1OreCoeff (r - l) (m - (l : ℤ)) *
          g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) y
      have hQ0_prod : f1ZProd (m - 1) 1 (g1DivQP0 m P) g1OpP0 (m - (k : ℤ)) pt.1 pt.2 =
          (pt.2 0) ^ (m - (k : ℤ)) *
            (pt.1 0 * qCoeff k pt.1 +
              if k = 0 then 0 else (((m - (k : ℤ) : ℤ) : ℂ) + 1 / 2) * qCoeff (k - 1) pt.1) := by
        rw [sg1ZProd_apply]
        unfold f1DropProd
        have hle' : m - (k : ℤ) ≤ m - 1 + 1 := by omega
        have hto' : (m - 1 + 1 - (m - (k : ℤ))).toNat = k := by omega
        simp only [hle', ↓reduceIte, hto']
        have hP0u : ∀ u : ℕ, f1Piece (f1ToDrop 1 g1OpP0) u =
            if u = 0 then fun q : F1PhasePt => q.1 0 * q.2 0
            else if u = 1 then fun _ => (1 / 2 : ℂ) else fun _ => 0 := by
          intro u; ext q; cases u with
          | zero => simp [f1Piece, f1ToDrop, sg1OpP0_eval]
          | succ u => cases u with
            | zero => simp [f1Piece, f1ToDrop, sg1OpP0_eval]
            | succ u =>
              have hne1 : (1 - ((u + 1 + 1 : ℕ) : ℤ)) ≠ 1 := by omega
              have hne0 : (1 - ((u + 1 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
              simp only [f1Piece, f1ToDrop, sg1OpP0_eval, hne1, hne0, ↓reduceIte]
              simp
        have hQ0r : ∀ r : ℕ, f1Piece (f1ToDrop (m - 1) (g1DivQP0 m P)) r =
            fun q : F1PhasePt => q.2 0 ^ (m - 1 - (r : ℤ)) * qCoeff r q.1 := by
          intro r; ext q
          have h1' : m - 1 - (r : ℤ) ≤ m - 1 := by omega
          simp [f1Piece, f1ToDrop, g1DivQP0, f1OfDrop, h1', qCoeff]
        have hDP0_Q0 : ∀ r : ℕ, f1DP 0 (f1Piece (f1ToDrop (m - 1) (g1DivQP0 m P)) r) pt =
            ((m - 1 - (r : ℤ) : ℤ) : ℂ) * pt.2 0 ^ (m - 1 - (r : ℤ) - 1) * qCoeff r pt.1 := by
          intro r
          rw [hQ0r r]
          have hqA : DifferentiableAt ℂ (fun x : F1PhasePt => qCoeff r x.1) pt := by
            have htot := ((hQ0_ana.2.2.2.1 r).1 pt hpt).differentiableAt
            rw [hQ0r r] at htot
            have hinv : DifferentiableAt ℂ (fun x : F1PhasePt => x.2 0 ^ (-(m - 1 - (r : ℤ)))) pt :=
              DifferentiableAt.comp (g := fun z : ℂ => z ^ (-(m - 1 - (r : ℤ)))) (f := fun x : F1PhasePt => x.2 0)
                pt (sg1DifferentiableAt_zpow _ hpt.1) (sg1ProjP_diffAt 0 pt)
            have heq : (fun x : F1PhasePt => qCoeff r x.1) =ᶠ[𝓝 pt]
                fun x : F1PhasePt => x.2 0 ^ (-(m - 1 - (r : ℤ))) * (x.2 0 ^ (m - 1 - (r : ℤ)) * qCoeff r x.1) := by
              filter_upwards [hU.mem_nhds hpt] with x hx
              rw [← mul_assoc, ← zpow_add₀ hx.1, neg_add_cancel, zpow_zero, one_mul]
            exact (hinv.mul htot).congr_of_eventuallyEq heq
          change sg1DirD (sg1DirP 0) (fun x : F1PhasePt => x.2 0 ^ (m - 1 - (r : ℤ)) * qCoeff r x.1) pt = _
          have hpdiff : DifferentiableAt ℂ (fun x : F1PhasePt => x.2 0 ^ (m - 1 - (r : ℤ))) pt :=
            DifferentiableAt.comp (g := fun z : ℂ => z ^ (m - 1 - (r : ℤ))) (f := fun x : F1PhasePt => x.2 0)
              pt (sg1DifferentiableAt_zpow _ hpt.1) (sg1ProjP_diffAt 0 pt)
          rw [sg1DirD_mul (sg1DirP 0) hpdiff hqA]
          have hq0 : sg1DirD (sg1DirP 0) (fun x : F1PhasePt => qCoeff r x.1) pt = 0 :=
            sg1DirD_of_const_along (sg1DirP 0) fun w => by simp [sg1DirP]
          change f1DP 0 (fun x : F1PhasePt => x.2 0 ^ (m - 1 - (r : ℤ))) pt * qCoeff r pt.1 +
            pt.2 0 ^ (m - 1 - (r : ℤ)) * sg1DirD (sg1DirP 0) (fun x => qCoeff r x.1) pt = _
          rw [sg1DP_zpow_p0 (m - 1 - (r : ℤ)) 0 hpt.1, hq0]
          simp
        cases k with
        | zero =>
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
            sg1MultiSum_zero, hQ0r 0, hP0u 0, ↓reduceIte, Int.natCast_zero, sub_zero, add_zero,
            f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, mul_one, Nat.cast_one,
            inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero, id_eq]
          have hpow : pt.2 0 ^ (m - 1) * pt.2 0 = pt.2 0 ^ m := by
            rw [← zpow_add_one₀ hpt.1, sub_add_cancel]
          calc pt.2 0 ^ (m - 1) * qCoeff 0 pt.1 * (pt.1 0 * pt.2 0)
              = (pt.2 0 ^ (m - 1) * pt.2 0) * (pt.1 0 * qCoeff 0 pt.1) := by ring
            _ = pt.2 0 ^ m * (pt.1 0 * qCoeff 0 pt.1) := by rw [hpow]
        | succ k =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          -- All r < k have k + 1 - r - s ≥ 2 (for s = 0) or ≥ 1 (for s = 1) or s ≥ 2: vanish!
          have hrest : (∑ r ∈ Finset.range k, ∑ s ∈ Finset.range (k + 1 + 1 - r),
              f1MultiSum (k + 1 - r - s) fun α =>
                ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop (m - 1) (g1DivQP0 m P)) r) pt *
                  f1IterY α (f1Piece (f1ToDrop 1 g1OpP0) s) pt) = 0 := by
            refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s _ =>
              sg1MultiSum_eq_zero fun α hα => ?_
            have hrlt : r < k := Finset.mem_range.mp hr
            rw [hP0u s]
            cases s with
            | zero =>
              simp only [↓reduceIte]
              rw [sg1IterY_y0_mul_p0]
              have h1' : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
              have h2' : ¬ (α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
              simp [h1', h2']
            | succ s => cases s with
              | zero =>
                simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte]
                rw [sg1IterY_indepY α (fun j q => sg1DirD_const (sg1DirY j) (1 / 2) q)]
                have h1' : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
                simp [h1']
              | succ s =>
                simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
                rw [sg1IterY_indepY α (fun j q => sg1DirD_const (sg1DirY j) 0 q)]; simp
          rw [hrest, zero_add]
          have h1 : k + 1 + 1 - k = 2 := by omega
          have h2 : k + 1 + 1 - (k + 1) = 1 := by omega
          rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
          have hs1 : k + 1 - k - 0 = 1 := by omega
          have hs2 : k + 1 - k - 1 = 0 := by omega
          have hs3 : k + 1 - (k + 1) - 0 = 0 := by omega
          rw [hs1, hs2, hs3, sg1MultiSum_one, sg1MultiSum_zero, sg1MultiSum_zero]
          simp only [hP0u 0, hP0u 1, ↓reduceIte, one_ne_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
            f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, Nat.factorial_one,
            mul_one, one_mul, Nat.cast_one, inv_one, f1IterP, f1IterY, Function.iterate_zero,
            id_eq, Function.iterate_one]
          have hy0 : ∀ j : Fin 3, f1DY j (fun q : F1PhasePt => q.1 0 * q.2 0) pt =
              if j = 0 then pt.2 0 else 0 := fun j => by
            have := sg1IterY_y0_mul_p0 (Pi.single j 1) pt
            fin_cases j <;> simpa [f1IterY] using this
          rw [hy0 0, hy0 1, hy0 2, hDP0_Q0 k, hQ0r k, hQ0r (k + 1)]
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          simp only [↓reduceIte, h10, h20, mul_zero, zero_add, add_zero]
          have hp1 : pt.2 0 ^ (m - 1 - (k : ℤ) - 1) * pt.2 0 = pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add_one₀ hpt.1]; congr 1; push_cast; ring
          have hp2 : pt.2 0 ^ (m - 1 - (k : ℤ)) = pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) := by
            congr 1; push_cast; ring
          have hp3 : pt.2 0 ^ (m - 1 - ((k + 1 : ℕ) : ℤ)) * pt.2 0 = pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add_one₀ hpt.1]; congr 1; push_cast; ring
          have hcast : ((m - 1 - (k : ℤ) : ℤ) : ℂ) = ((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
            push_cast; ring
          rw [hcast, hp2]
          calc (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * pt.2 0 ^ (m - 1 - (k : ℤ) - 1) * qCoeff k pt.1 * pt.2 0 +
                pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) * qCoeff k pt.1 * (1 / 2)) +
                pt.2 0 ^ (m - 1 - ((k + 1 : ℕ) : ℤ)) * qCoeff (k + 1) pt.1 * (pt.1 0 * pt.2 0)
              = (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (pt.2 0 ^ (m - 1 - (k : ℤ) - 1) * pt.2 0) * qCoeff k pt.1 +
                pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) * qCoeff k pt.1 * (1 / 2)) +
                (pt.2 0 ^ (m - 1 - ((k + 1 : ℕ) : ℤ)) * pt.2 0) * (pt.1 0 * qCoeff (k + 1) pt.1) := by ring
            _ = pt.2 0 ^ (m - ((k + 1 : ℕ) : ℤ)) *
                  (pt.1 0 * qCoeff (k + 1) pt.1 +
                    (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) * qCoeff k pt.1) := by
                rw [hp1, hp3]; ring
      -- (c) Telescope qCoeff with g1DivRemForm using sg1TaylorRemQuot_recurrence and sg1OreCoeff_rec!
      have hTele :
          pt.1 0 * qCoeff k pt.1 +
            (if k = 0 then 0 else (((m - (k : ℤ) : ℤ) : ℂ) + 1 / 2) * qCoeff (k - 1) pt.1) +
            ∑ l ∈ Finset.range (k + 1), g1OreCoeff (k - l) (m - (l : ℤ)) *
              g1SymTaylorCoeff m P l (k - l) ![0, 0] ![pt.1 1, pt.1 2] =
          P (m - (k : ℤ)) pt.1 ![1, 0, 0] := by
        have hq_mem : ![pt.1 1, pt.1 2] ∈ V := hpt.2.1
        have hz_lt : ‖pt.1 0‖ < rZ := hpt.2.2.1
        cases k with
        | zero =>
          simp only [↓reduceIte, add_zero, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
            Int.natCast_zero, sub_zero, qCoeff, g1OreCoeff, g1FallingFact, pow_zero, mul_one,
            one_mul, g1SymTaylorCoeff, Function.iterate_zero, id_eq, Nat.factorial_zero,
            Nat.cast_one]
          have hP0_ana : AnalyticOnNhd ℂ (f1ZPiece P m) U := by
            convert (hP.2.2.2.1 0).1 using 1; ext x; simp [f1Piece, f1ToDrop, f1ZPiece]
          have hrec := (sg1TaylorRemQuot_recurrence hV hrZ hrTheta hP0_ana hq_mem hz_lt).1
          rw [hrec]; simp [f1ZPiece]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, qCoeff]
          rw [Finset.sum_range_succ (fun l => g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
            g1TaylorRemQuot (k + 1 - l) (f1ZPiece P (m - (l : ℤ))) pt.1) (k + 1)]
          rw [Finset.sum_range_succ (fun l => g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
            g1SymTaylorCoeff m P l (k + 1 - l) ![0, 0] ![pt.1 1, pt.1 2]) (k + 1)]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          -- Top term l = k + 1:
          have htop : pt.1 0 * (g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
              g1TaylorRemQuot 0 (f1ZPiece P (m - ((k + 1 : ℕ) : ℤ))) pt.1) +
              g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
              g1SymTaylorCoeff m P (k + 1) 0 ![0, 0] ![pt.1 1, pt.1 2] =
              P (m - ((k + 1 : ℕ) : ℤ)) pt.1 ![1, 0, 0] := by
            have hc0 := (hG1a.2.2.1.2.1 0 (m - ((k + 1 : ℕ) : ℤ))).1
            rw [hc0, one_mul, one_mul]
            have hPk1_ana : AnalyticOnNhd ℂ (f1ZPiece P (m - ((k + 1 : ℕ) : ℤ))) U := (hP.2.2.2.1 (k + 1)).1
            have hrec := (sg1TaylorRemQuot_recurrence hV hrZ hrTheta hPk1_ana hq_mem hz_lt).1
            rw [hrec]
            simp [g1SymTaylorCoeff, f1ZPiece]
          -- Lower terms l ≤ k cancel identically!
          have hlow : ∑ l ∈ Finset.range (k + 1),
              (pt.1 0 * (g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (k + 1 - l) (f1ZPiece P (m - (l : ℤ))) pt.1) +
               (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                (g1OreCoeff (k - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (k - l) (f1ZPiece P (m - (l : ℤ))) pt.1) +
               g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                g1SymTaylorCoeff m P l (k + 1 - l) ![0, 0] ![pt.1 1, pt.1 2]) = 0 := by
            refine Finset.sum_eq_zero fun l hl => ?_
            have hlle : l ≤ k := by have := Finset.mem_range.mp hl; omega
            let v := k - l
            have hv1 : k + 1 - l = v + 1 := by omega
            rw [hv1]
            have hPl_ana : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) U := (hP.2.2.2.1 l).1
            have hrec := (sg1TaylorRemQuot_recurrence hV hrZ hrTheta hPl_ana hq_mem hz_lt).2 v
            have hore := (hG1a.2.2.1.2.1 v (m - (l : ℤ))).2
            have hsign : ((1 / 2 : ℂ) - (((m - (l : ℤ) - (v : ℤ) : ℤ) : ℂ))) =
                -((((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2)) := by
              have hkl : (l : ℂ) + (v : ℂ) = (k : ℂ) := by exact_mod_cast (by omega : l + v = k)
              push_cast; linear_combination hkl
            rw [hsign] at hore
            have hsym : g1SymTaylorCoeff m P l (v + 1) ![0, 0] ![pt.1 1, pt.1 2] =
                (((v + 1).factorial : ℂ))⁻¹ *
                  ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (![0, pt.1 1, pt.1 2], ![1, 0, 0]) := by
              simp [g1SymTaylorCoeff]
            rw [hsym]
            calc pt.1 0 * (g1OreCoeff (v + 1) (m - (l : ℤ)) *
                    g1TaylorRemQuot (v + 1) (f1ZPiece P (m - (l : ℤ))) pt.1) +
                  (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                    (g1OreCoeff v (m - (l : ℤ)) *
                    g1TaylorRemQuot v (f1ZPiece P (m - (l : ℤ))) pt.1) +
                  g1OreCoeff (v + 1) (m - (l : ℤ)) *
                    ((((v + 1).factorial : ℂ))⁻¹ *
                      ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (![0, pt.1 1, pt.1 2], ![1, 0, 0]))
                = g1OreCoeff (v + 1) (m - (l : ℤ)) *
                    (pt.1 0 * g1TaylorRemQuot (v + 1) (f1ZPiece P (m - (l : ℤ))) pt.1 +
                      (((v + 1).factorial : ℂ))⁻¹ *
                        ((f1DY 0)^[v + 1] (f1ZPiece P (m - (l : ℤ)))) (![0, pt.1 1, pt.1 2], ![1, 0, 0])) +
                  (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                    g1OreCoeff v (m - (l : ℤ)) *
                    g1TaylorRemQuot v (f1ZPiece P (m - (l : ℤ))) pt.1 := by ring
              _ = g1OreCoeff (v + 1) (m - (l : ℤ)) *
                    g1TaylorRemQuot v (f1ZPiece P (m - (l : ℤ))) pt.1 +
                  (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                    g1OreCoeff v (m - (l : ℤ)) *
                    g1TaylorRemQuot v (f1ZPiece P (m - (l : ℤ))) pt.1 := by
                  rw [hrec]; ring
              _ = 0 := by rw [hore]; ring
          simp only [Nat.sub_self]
          have hre : (∑ l ∈ Finset.range (k + 1), pt.1 0 * (g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (k + 1 - l) (f1ZPiece P (m - (l : ℤ))) pt.1)) +
              pt.1 0 * (g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
                g1TaylorRemQuot 0 (f1ZPiece P (m - ((k + 1 : ℕ) : ℤ))) pt.1) +
              (∑ l ∈ Finset.range (k + 1), (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                (g1OreCoeff (k - l) (m - (l : ℤ)) *
                g1TaylorRemQuot (k - l) (f1ZPiece P (m - (l : ℤ))) pt.1)) +
              ((∑ l ∈ Finset.range (k + 1), g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                g1SymTaylorCoeff m P l (k + 1 - l) ![0, 0] ![pt.1 1, pt.1 2]) +
               g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
                g1SymTaylorCoeff m P (k + 1) 0 ![0, 0] ![pt.1 1, pt.1 2]) =
              (∑ l ∈ Finset.range (k + 1),
                (pt.1 0 * (g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                  g1TaylorRemQuot (k + 1 - l) (f1ZPiece P (m - (l : ℤ))) pt.1) +
                 (((m - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1 / 2) *
                  (g1OreCoeff (k - l) (m - (l : ℤ)) *
                  g1TaylorRemQuot (k - l) (f1ZPiece P (m - (l : ℤ))) pt.1) +
                 g1OreCoeff (k + 1 - l) (m - (l : ℤ)) *
                  g1SymTaylorCoeff m P l (k + 1 - l) ![0, 0] ![pt.1 1, pt.1 2])) +
              (pt.1 0 * (g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
                g1TaylorRemQuot 0 (f1ZPiece P (m - ((k + 1 : ℕ) : ℤ))) pt.1) +
               g1OreCoeff 0 (m - ((k + 1 : ℕ) : ℤ)) *
                g1SymTaylorCoeff m P (k + 1) 0 ![0, 0] ![pt.1 1, pt.1 2]) := by
            simp_rw [Finset.sum_add_distrib]; ring
          rw [hre, hlow, zero_add, htop]
      -- Combine (a) and (b)+(c)!
      unfold f1ZAdd
      rw [hTheta_FTC, hQ0_prod]
      have hfm : g1FormToSym m (g1DivRemForm m P) (m - (k : ℤ)) pt.1 pt.2 =
          (pt.2 0) ^ (m - (k : ℤ)) *
            ∑ l ∈ Finset.range (k + 1), g1OreCoeff (k - l) (m - (l : ℤ)) *
              g1SymTaylorCoeff m P l (k - l) ![0, 0] ![pt.1 1, pt.1 2] := by
        have hle' : m - (k : ℤ) ≤ m := by omega
        simp [g1FormToSym, f1OfDrop, hle', g1DivRemForm]
      rw [hfm]
      linear_combination -(pt.2 0 ^ (m - (k : ℤ))) * hTele
    · have hgt : m < deg := by omega
      have hgt1 : m - 1 + 1 < deg := by omega
      have hP0_z := hP.1 deg hgt pt hpt
      have h1_z : f1ZProd (m - 1) 1 (g1DivQP0 m P) g1OpP0 deg pt.1 pt.2 = 0 := by
        simp only [f1ZProd, f1OfDrop, show ¬ deg ≤ m - 1 + 1 by omega, ↓reduceIte]
      have h2_z : f1ZProd (m - 1) 1 (g1DivQTheta m P 0) (g1OpDq 0) deg pt.1 pt.2 = 0 := by
        simp only [f1ZProd, f1OfDrop, show ¬ deg ≤ m - 1 + 1 by omega, ↓reduceIte]
      have h3_z : f1ZProd (m - 1) 1 (g1DivQTheta m P 1) (g1OpDq 1) deg pt.1 pt.2 = 0 := by
        simp only [f1ZProd, f1OfDrop, show ¬ deg ≤ m - 1 + 1 by omega, ↓reduceIte]
      have h4_z : g1FormToSym m (g1DivRemForm m P) deg pt.1 pt.2 = 0 := by
        simp only [g1FormToSym, f1OfDrop, show ¬ deg ≤ m by omega, ↓reduceIte]
      unfold f1ZAdd
      rw [hP0_z, h1_z, h2_z, h3_z, h4_z]; ring
  -- 4. Deduce g1Act m P g1ModGen = f and the finite left ideal kernel iff via associativity!
  have hPres := hG1b.2 V hV
  have hGenA := hPres.1
  have hP0_tube := sg1OpP0_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV
  have hDq0_tube := sg1OpDq_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV 0
  have hDq1_tube := sg1OpDq_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hIdeal_kills : ∀ (R0 R1 R2 : F1ZSym),
      f1ZIsAnalytic (m - 1) U R0 → f1ZIsAnalytic (m - 1) U R1 → f1ZIsAnalytic (m - 1) U R2 →
      g1ModEqOn W
        (g1Act m (f1ZAdd (f1ZProd (m - 1) 1 R0 g1OpP0)
          (f1ZAdd (f1ZProd (m - 1) 1 R1 (g1OpDq 0)) (f1ZProd (m - 1) 1 R2 (g1OpDq 1)))) g1ModGen)
        g1ModZero := by
    intro R0 R1 R2 hR0 hR1 hR2
    have hsubm : m - 1 + 1 = m := sub_add_cancel m 1
    have hA0 : f1ZIsAnalytic m U (f1ZProd (m - 1) 1 R0 g1OpP0) := by
      simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 R0 g1OpP0 hR0 hP0_tube
    have hA1 : f1ZIsAnalytic m U (f1ZProd (m - 1) 1 R1 (g1OpDq 0)) := by
      simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 R1 (g1OpDq 0) hR1 hDq0_tube
    have hA2 : f1ZIsAnalytic m U (f1ZProd (m - 1) 1 R2 (g1OpDq 1)) := by
      simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 R2 (g1OpDq 1) hR2 hDq1_tube
    have hActZeroR : ∀ (S : F1ZSym), g1ModEqOn W (g1Act (m - 1) S g1ModZero) g1ModZero := by
      intro S r qt _
      change g1Act (m - 1) S g1ModZero r qt.1 qt.2 = 0
      unfold g1Act
      dsimp only
      refine Finset.sum_eq_zero fun r0 _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
      have hq0 : g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece g1ModZero r0) = fun _ => 0 := by
        ext x; unfold g1ModIterQ g1ModPiece g1ModZero; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (g1ModDq 0)^[b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
          change (sg1DirD (sg1DirQ 0))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
        rw [h1]; change (sg1DirD (sg1DirQ 1))^[r - r0 - l - h - b0] (fun _ => 0) x = 0
        rw [sg1DirD_iter_const]; simp
      rw [hq0]
      have hz : (fun x : G1ModPt => x.2 ^ (m - 1 - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) * 0) =
          fun _ => 0 := funext fun _ => mul_zero _
      rw [hz, sg1WeylZ_iter_zero, mul_zero]
    intro r qt hqt
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 _ _ _ _ _ hA0 (hF1_6.2.2.2.1 U m _ _ hA1 hA2) hGenA r qt hqt]
    unfold g1ModAdd
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 _ _ _ _ _ hA1 hA2 hGenA r qt hqt]
    unfold g1ModAdd
    have hk0 : g1Act m (f1ZProd (m - 1) 1 R0 g1OpP0) g1ModGen r qt.1 qt.2 = 0 := by
      have ha := hG1c V rZ rTheta hV hrZ hrTheta _ _ _ _ _ _ hR0 hP0_tube hGenA r qt hqt
      rw [hsubm] at ha
      rw [ha, (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m - 1) R0 R0 _ _ (fun _ _ _ => rfl) hPres.2.1 r qt hqt,
        hActZeroR R0 r qt hqt]; rfl
    have hk1 : g1Act m (f1ZProd (m - 1) 1 R1 (g1OpDq 0)) g1ModGen r qt.1 qt.2 = 0 := by
      have ha := hG1c V rZ rTheta hV hrZ hrTheta _ _ _ _ _ _ hR1 hDq0_tube hGenA r qt hqt
      rw [hsubm] at ha
      rw [ha, (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m - 1) R1 R1 _ _ (fun _ _ _ => rfl) (hPres.2.2.1 0) r qt hqt,
        hActZeroR R1 r qt hqt]; rfl
    have hk2 : g1Act m (f1ZProd (m - 1) 1 R2 (g1OpDq 1)) g1ModGen r qt.1 qt.2 = 0 := by
      have ha := hG1c V rZ rTheta hV hrZ hrTheta _ _ _ _ _ _ hR2 hDq1_tube hGenA r qt hqt
      rw [hsubm] at ha
      rw [ha, (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m - 1) R2 R2 _ _ (fun _ _ _ => rfl) (hPres.2.2.1 1) r qt hqt,
        hActZeroR R2 r qt hqt]; rfl
    rw [hk0, hk1, hk2]; simp [g1ModZero]
  have hAct_rem : g1ModEqOn W (g1Act m P g1ModGen) (g1DivRemForm m P) := by
    have hsubm : m - 1 + 1 = m := sub_add_cancel m 1
    have hIdA : f1ZIsAnalytic m U
        (f1ZAdd (f1ZProd (m - 1) 1 (g1DivQP0 m P) g1OpP0)
          (f1ZAdd (f1ZProd (m - 1) 1 (g1DivQTheta m P 0) (g1OpDq 0))
            (f1ZProd (m - 1) 1 (g1DivQTheta m P 1) (g1OpDq 1)))) :=
      hF1_6.2.2.2.1 U m _ _
        (by simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 _ _ hQ0_ana hP0_tube)
        (hF1_6.2.2.2.1 U m _ _
          (by simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 _ _ (hQi_ana 0) hDq0_tube)
          (by simpa [hsubm] using hF1_6.2.2.2.2.2.2.2.1 U (m - 1) 1 _ _ (hQi_ana 1) hDq1_tube))
    have hFsym := sg1FormToSym_props hV hrZ hrTheta m hf_ana
    intro r qt hqt
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m _ _ g1ModGen g1ModGen hDivEq (fun _ _ _ => rfl) r qt hqt,
      (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 _ _ _ _ _ hIdA hFsym.1 hGenA r qt hqt]
    unfold g1ModAdd
    rw [hIdeal_kills _ _ _ hQ0_ana (hQi_ana 0) (hQi_ana 1) r qt hqt,
      hFsym.2 r qt hqt]
    simp [g1ModZero]
  have hKer : g1ModEqOn W (g1Act m P g1ModGen) g1ModZero ↔
      ∃ R0 R1 R2 : F1ZSym,
        f1ZIsAnalytic (m - 1) U R0 ∧ f1ZIsAnalytic (m - 1) U R1 ∧ f1ZIsAnalytic (m - 1) U R2 ∧
        f1ZEqOn U P
          (f1ZAdd (f1ZProd (m - 1) 1 R0 g1OpP0)
            (f1ZAdd (f1ZProd (m - 1) 1 R1 (g1OpDq 0))
              (f1ZProd (m - 1) 1 R2 (g1OpDq 1)))) := by
    constructor
    · intro hzero
      refine ⟨g1DivQP0 m P, g1DivQTheta m P 0, g1DivQTheta m P 1, hQ0_ana, hQi_ana 0, hQi_ana 1, ?_⟩
      intro deg pt hpt
      have hf0 : g1FormToSym m (g1DivRemForm m P) deg pt.1 pt.2 = 0 := by
        unfold g1FormToSym f1OfDrop
        split_ifs with hle
        · have hmemW : (![pt.1 1, pt.1 2], pt.2 0) ∈ W := ⟨hpt.2.1, hpt.1⟩
          have h1 := hAct_rem (m - deg).toNat (![pt.1 1, pt.1 2], pt.2 0) hmemW
          have h2 := hzero (m - deg).toNat (![pt.1 1, pt.1 2], pt.2 0) hmemW
          exact h1.symm.trans h2
        · rfl
      have hd := hDivEq deg pt hpt
      unfold f1ZAdd at hd
      rw [hf0, add_zero] at hd
      exact hd
    · rintro ⟨R0, R1, R2, hR0, hR1, hR2, hPeq⟩
      intro r qt hqt
      rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m _ _ g1ModGen g1ModGen hPeq (fun _ _ _ => rfl) r qt hqt]
      exact hIdeal_kills R0 R1 R2 hR0 hR1 hR2 r qt hqt
  exact ⟨hQ0_ana, hQi_ana 0, hQi_ana 1, hf_ana, hDivEq, hAct_rem,
    fun g hg => sg1FormToSym_props hV hrZ hrTheta m hg, hKer⟩


private theorem sg1HalfForm_invariance (qt : G1ModPt) (ht : qt.2 ≠ 0) :
    g1VolDiv (fun _ => 0) (fun x => -x.2) qt = 0 ∧
    g1HalfFormLie (fun _ => 0) (fun x => -x.2) (fun _ => 1) qt = 0 := by
  have hdt : g1ModDt (fun x : G1ModPt => -x.2) qt = -1 := by
    change sg1DirD sg1DirT (fun x : G1ModPt => -x.2) qt = -1
    rw [sg1DirD_neg]
    change -g1ModDt (fun x : G1ModPt => x.2) qt = -1
    rw [sg1ModDt_snd]
  have hdiv : g1VolDiv (fun _ => 0) (fun x => -x.2) qt = 0 := by
    unfold g1VolDiv; simp only [Pi.zero_apply]
    have h0 : g1ModDq 0 (fun _ : G1ModPt => (0 : ℂ)) qt = 0 := sg1DirD_const _ 0 qt
    have h1 : g1ModDq 1 (fun _ : G1ModPt => (0 : ℂ)) qt = 0 := sg1DirD_const _ 0 qt
    rw [h0, h1, hdt]
    field_simp [ht]
    ring
  refine ⟨hdiv, ?_⟩
  unfold g1HalfFormLie
  rw [hdiv]
  have hdt1 : g1ModDt (fun _ : G1ModPt => (1 : ℂ)) qt = 0 := sg1DirD_const _ 1 qt
  rw [hdt1]
  simp


private theorem sg1Const_on_preconnected {V : Set G1Q} (hV : IsOpen V) (hVpc : IsPreconnected V)
    {φ : G1Q → ℂ} (hφ : AnalyticOnNhd ℂ φ V)
    (hD0 : ∀ q ∈ V, ∀ i : Fin 2, fderiv ℂ φ q (Pi.single i 1) = 0) :
    ∀ q₁ ∈ V, ∀ q₂ ∈ V, φ q₁ = φ q₂ := by
  have hfderiv0 : ∀ q ∈ V, fderiv ℂ φ q = 0 := by
    intro q hq
    ext v
    have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
      ext j; fin_cases j <;> simp
    rw [hv, map_add, map_smul, map_smul, hD0 q hq 0, hD0 q hq 1]
    simp
  have hloc_const : ∀ q ∈ V, ∃ ε > 0, Metric.ball q ε ⊆ V ∧ ∀ x ∈ Metric.ball q ε, φ x = φ q := by
    intro q hq
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV q hq
    refine ⟨ε, hε, hsub, fun x hx => ?_⟩
    have hdiff : DifferentiableOn ℂ φ (Metric.ball q ε) :=
      fun y hy => (hφ y (hsub hy)).differentiableAt.differentiableWithinAt
    have hfw : ∀ y ∈ Metric.ball q ε, fderivWithin ℂ φ (Metric.ball q ε) y = 0 := by
      intro y hy
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      exact hfderiv0 y (hsub hy)
    exact (convex_ball q ε).is_const_of_fderivWithin_eq_zero
      (hdiff.restrictScalars ℝ)
      (fun y hy => by
        have := hfw y hy
        have hres : DifferentiableWithinAt ℂ φ (Metric.ball q ε) y := hdiff y hy
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy] at this ⊢
        rw [(hφ y (hsub hy)).differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv, hfderiv0 y (hsub hy)]
        rfl)
      hx (Metric.mem_ball_self hε)
  intro q₁ hq₁ q₂ hq₂
  let A : Set G1Q := {q ∈ V | φ q = φ q₁}
  let B : Set G1Q := {q ∈ V | φ q ≠ φ q₁}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨ε, hε, hsub, hconst⟩ := hloc_const q hq.1
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hε) fun x hx =>
      ⟨hsub hx, (hconst x hx).trans hq.2⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨ε, hε, hsub, hconst⟩ := hloc_const q hq.1
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hε) fun x hx =>
      ⟨hsub hx, by rw [hconst x hx]; exact hq.2⟩
  have hcov : V ⊆ A ∪ B := fun q hq => by
    by_cases h : φ q = φ q₁
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  by_contra hne
  have hAne : (V ∩ A).Nonempty := ⟨q₁, hq₁, hq₁, rfl⟩
  have hBne : (V ∩ B).Nonempty := ⟨q₂, hq₂, hq₂, Ne.symm hne⟩
  obtain ⟨q, _, hqA, hqB⟩ := hVpc A B hAopen hBopen hcov hAne hBne
  exact hqB.2 hqA.2


private theorem sg1End_scalar
    (hF1 : T_f_1_local_model_v1)
    (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hVpc : IsPreconnected V) (hVne : V.Nonempty)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) :
    let U := g1Tube V rZ rTheta
    let W := g1ConeDom V
    (∀ c : ℂ, g1IsModEndOn U W (g1ModSmul c)) ∧
    (∀ T : G1ModForm → G1ModForm, g1IsModEndOn U W T →
      ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d W f → g1ModEqOn W (T f) (g1ModSmul c f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ h => h.2
  have hSmulEnd : ∀ c : ℂ, g1IsModEndOn U W (g1ModSmul c) := by
    intro c
    refine ⟨fun f g hfg r qt hqt => by simp [g1ModSmul, hfg r qt hqt],
      fun f g r qt _ => by simp [g1ModSmul, g1ModAdd, mul_add],
      fun c' f r qt _ => by simp [g1ModSmul]; ring,
      fun d f hf => ⟨hf.1, hf.2.1, hf.2.2.1, fun r =>
        ⟨fun qt hqt => analyticAt_const.mul ((hf.2.2.2.1 r).1 qt hqt),
         fun qt hqt u hu => by
           change c * g1ModPiece f r (qt.1, u * qt.2) = u ^ (d - (r : ℤ)) * (c * g1ModPiece f r qt)
           rw [(hf.2.2.2.1 r).2 qt hqt u hu]; ring⟩,
        fun K hK hKW => by
          obtain ⟨M, A, hM, hA, hfb⟩ := hf.2.2.2.2 K hK hKW
          refine ⟨‖c‖ * M, A, by positivity, hA, fun r qt hqt => ?_⟩
          unfold g1ModSmul; rw [norm_mul]
          calc ‖c‖ * ‖f r qt.1 qt.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left (hfb r qt hqt) (norm_nonneg _)
            _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩,
      fun m d P f hP hf r qt hqt => ((hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.2.2.1 m d c P f hP hf r qt hqt).symm⟩
  refine ⟨hSmulEnd, ?_⟩
  intro T hT
  have hPres := hG1b.2 V hV
  have hGenA := hPres.1
  let h : G1ModForm := T g1ModGen
  have hhA : g1ModIsAnalytic 0 W h := hT.2.2.2.1 0 g1ModGen hGenA
  have hTzero : g1ModEqOn W (T g1ModZero) g1ModZero := by
    have h0eq : g1ModEqOn W (g1ModSmul 0 g1ModGen) g1ModZero := fun _ _ _ => by simp [g1ModSmul, g1ModZero]
    intro r qt hqt
    have h1 := hT.1 _ _ h0eq r qt hqt
    have h2 := hT.2.2.1 0 g1ModGen r qt hqt
    rw [← h1, h2]; simp [g1ModSmul, g1ModZero]
  -- 1. D_{q^i} h = 0 ⇒ g1ModDq i (h r) = 0 on W
  have hDq_h : ∀ (i : Fin 2) (r : ℕ), ∀ qt ∈ W, g1ModDq i (g1ModPiece h r) qt = 0 := by
    intro i r qt hqt
    have hDq_tube := sg1OpDq_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV i
    have h1 := hT.2.2.2.2 1 0 (g1OpDq i) g1ModGen hDq_tube hGenA (r + 1) qt hqt
    have h2 := hT.1 _ _ (hPres.2.2.1 i) (r + 1) qt hqt
    have h3 := hTzero (r + 1) qt hqt
    have hzero : g1Act 1 (g1OpDq i) h (r + 1) qt.1 qt.2 = 0 :=
      (h1.symm.trans h2).trans h3
    have hActDq_h : g1Act 1 (g1OpDq i) h (r + 1) qt.1 qt.2 = g1ModDq i (g1ModPiece h r) qt := by
      have hcoeff : ∀ l k b0 b1 : ℕ,
          g1SymTaylorCoeff 1 (g1OpDq i) l k ![b0, b1] qt.1 =
            if l = 0 ∧ k = 0 ∧ ![b0, b1] = Pi.single i 1 then 1 else 0 := by
        intro l k b0 b1
        unfold g1SymTaylorCoeff
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        cases l with
        | zero =>
          have hp : f1ZPiece (g1OpDq i) (1 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.2 i.succ := by
            ext x; simp [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [hp]
          have hstepP : ∀ (j : Fin 3) (n : ℕ),
              (f1DP j)^[n] (fun x : F1PhasePt => x.2 i.succ) =
                if n = 0 then fun x => x.2 i.succ
                else if n = 1 ∧ j = i.succ then fun _ => 1 else fun _ => 0 := by
            intro j n; cases n with
            | zero => simp
            | succ n => cases n with
              | zero => ext x; simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte, true_and]; rw [sg1DP_coordP]; split_ifs <;> rfl
              | succ n =>
                ext x; rw [Function.iterate_succ_apply]
                have h0 : f1DP j (fun y : F1PhasePt => y.2 i.succ) = fun _ => if j = i.succ then (1 : ℂ) else 0 :=
                  funext (sg1DP_coordP j i.succ)
                rw [h0]; change (sg1DirD (sg1DirP j))^[n + 1] (fun _ => _) x = _; rw [sg1DirD_iter_const]; simp
          rcases sg1Fin2_cases i with rfl | rfl
          · rw [hstepP 2 b1]
            by_cases hb1 : b1 = 0
            · subst hb1; simp only [↓reduceIte]
              rw [hstepP 1 b0]; simp only [Fin.succ_zero_eq_one]; cases b0 with
              | zero =>
                simp only [↓reduceIte, Nat.factorial_zero]
                cases k with
                | zero => simp [funext_iff, Fin.forall_fin_succ]
                | succ k =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 1) = fun _ => 0 := funext (sg1DY_coordP 0 1)
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
              | succ b0 => cases b0 with
                | zero =>
                  simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, and_self]
                  change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => (1 : ℂ)) _ = _; rw [sg1DirD_iter_const]
                  by_cases hk : k = 0
                  · subst hk; simp [funext_iff, Fin.forall_fin_succ]
                  · simp [hk]
                | succ b0 =>
                  simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff, false_and]
                  change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => (0 : ℂ)) _ = _; rw [sg1DirD_iter_const]
                  simp [funext_iff, Fin.forall_fin_succ]
            · have hne21 : (2 : Fin 3) ≠ (0 : Fin 2).succ := by decide
              simp only [hb1, hne21, and_false, ↓reduceIte]
              have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
                change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
              rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
              have hne : ![b0, b1] ≠ Pi.single (0 : Fin 2) 1 := by
                intro heq; have := congrFun heq 1; simp [hb1] at this
              simp [hne]
          · rw [hstepP 2 b1]; cases b1 with
            | zero =>
              simp only [↓reduceIte]
              rw [hstepP 1 b0]; simp only [Fin.succ_one_eq_two]
              have hne12 : (1 : Fin 3) ≠ 2 := by decide
              by_cases hb0 : b0 = 0
              · subst hb0; simp only [↓reduceIte, Nat.factorial_zero]
                cases k with
                | zero => simp [funext_iff, Fin.forall_fin_succ]
                | succ k =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 2) = fun _ => 0 := funext (sg1DY_coordP 0 2)
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
              · simp only [hb0, hne12, and_false, ↓reduceIte]
                change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
                have hne : ![b0, 0] ≠ Pi.single (1 : Fin 2) 1 := by
                  intro heq; have := congrFun heq 1; simp at this
                simp [hne]
            | succ b1 => cases b1 with
              | zero =>
                simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, Fin.succ_one_eq_two, and_self]
                have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => if b0 = 0 then (1 : ℂ) else 0 :=
                  funext (sg1DirD_iter_const (sg1DirP 1) b0 1)
                rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => _) _ = _; rw [sg1DirD_iter_const]
                by_cases hb0 : b0 = 0 <;> by_cases hk : k = 0
                · subst hb0; subst hk; simp [funext_iff, Fin.forall_fin_succ]
                · simp [hb0, hk]
                · have hne : ![b0, 1] ≠ Pi.single (1 : Fin 2) 1 := by
                    intro heq; have := congrFun heq 0; simp [hb0] at this
                  simp [hb0, hk, hne]
                · simp [hk]
              | succ b1 =>
                simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff, false_and]
                have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
                  change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
                rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
                have hne : ![b0, b1 + 2] ≠ Pi.single (1 : Fin 2) 1 := by
                  intro heq; have := congrFun heq 1; simp at this
                simp [hne]
        | succ l =>
          have hp : f1ZPiece (g1OpDq i) (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
            ext x; simp only [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [hp]
          have h01 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          have h02 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h01, h02]; simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
          change _ * (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
      unfold g1Act
      dsimp only
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · have h1' : r + 1 + 1 - r - 0 - 0 = 2 := by omega
            have h2' : r + 1 - r - 0 - 0 = 1 := by omega
            rw [h1', h2', Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.sub_zero, Nat.sub_self, hcoeff, true_and, Function.iterate_zero, id_eq,
              Int.natCast_zero, sub_zero, zero_add, Nat.reduceAdd, Int.natCast_one]
            fin_cases i
            · have h01 : ![(0 : ℕ), 1] ≠ Pi.single (0 : Fin 2) 1 := by decide
              have h10 : ![(1 : ℕ), 0] = Pi.single (0 : Fin 2) 1 := by decide
              simp [h01, h10, g1ModIterQ]
            · have h01 : ![(0 : ℕ), 1] = Pi.single (1 : Fin 2) 1 := by decide
              have h10 : ![(1 : ℕ), 0] ≠ Pi.single (1 : Fin 2) 1 := by decide
              simp [h01, h10, g1ModIterQ]
          · intro k hk hne
            have hk1 : k = 1 := by have := Finset.mem_range.mp hk; omega
            exact Finset.sum_eq_zero fun b0 _ => by rw [hcoeff]; simp [hk1]
          · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
        · intro l _ hlne
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b0 _ => by rw [hcoeff]; simp [hlne]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · intro r0 hr0 hr0ne
        refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k hk =>
          Finset.sum_eq_zero fun b0 hb0 => ?_
        rw [hcoeff]
        have hnot : ¬ (l = 0 ∧ k = 0 ∧ ![b0, r + 1 - r0 - l - k - b0] = Pi.single i 1) := by
          rintro ⟨rfl, rfl, heq⟩
          have hsum : b0 + (r + 1 - r0 - 0 - 0 - b0) = 1 := by
            have h0 := congrFun heq 0; have h1' := congrFun heq 1
            fin_cases i <;> simp_all
          have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
          have hb0le : b0 ≤ r + 1 - r0 := by have := Finset.mem_range.mp hb0; omega
          omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
    rw [← hActDq_h]; exact hzero
  -- 2. P_0 h = 0 ⇒ -t ∂_t (h r) = 0 ⇒ ∂_t (h r) = 0 on W ⇒ h r = 0 for r ≥ 1!
  have hDt_h : ∀ (r : ℕ), ∀ qt ∈ W, g1ModDt (g1ModPiece h r) qt = 0 := by
    intro r qt hqt
    have hP0_tube := sg1OpP0_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV
    have h1 := hT.2.2.2.2 1 0 g1OpP0 g1ModGen hP0_tube hGenA (r + 1) qt hqt
    have h2 := hT.1 _ _ hPres.2.1 (r + 1) qt hqt
    have h3 := hTzero (r + 1) qt hqt
    have hzero : g1Act 1 g1OpP0 h (r + 1) qt.1 qt.2 = 0 := (h1.symm.trans h2).trans h3
    -- Compute g1Act 1 g1OpP0 h (r + 1) = g1WeylP0 (h r) = -t * g1ModDt (h r)
    have hZDzA : f1ZIsAnalytic 1 U (f1ZProd 0 1 g1OpZ g1OpDz) := by
      have hDzA := sg1OpDzPow_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
      have hDzEq : f1ZEqOn U (sg1OpDzPow 1) g1OpDz := fun deg x _ => by
        simp [sg1OpDzPow, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
      have hDzA' := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U 1 _ _ hDzA hDzEq
      simpa using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 1 g1OpZ g1OpDz (sg1OpZ_analytic hV) hDzA'
    have hOneA : f1ZIsAnalytic 0 U f1ZOne :=
      hF1.2.2.2.2.2.2.2.2.2.2.1.2.1 U (sg1IsOpen_g1Tube hV rZ rTheta) (sg1IsConic_g1Tube V rZ rTheta)
    have hHalf0A : f1ZIsAnalytic 0 U (f1ZSmul (1 / 2 : ℂ) f1ZOne) :=
      hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 U 0 (1 / 2 : ℂ) f1ZOne hOneA
    have hHalf1A : f1ZIsAnalytic 1 U (f1ZSmul (1 / 2 : ℂ) f1ZOne) :=
      hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U 0 1 (by decide) _ hHalf0A
    unfold g1OpP0 at hzero
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 _ _ _ _ _ hZDzA hHalf1A hhA (r + 1) qt hqt] at hzero
    unfold g1ModAdd at hzero
    have hsh := ((hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.2.2.2 0 1 0 _ h (by decide : (0 : ℤ) ≤ 1) hHalf0A hhA).2 r qt hqt
    simp only [sub_zero, Int.toNat_one] at hsh
    rw [hsh, (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.1 0 0 (1 / 2 : ℂ) f1ZOne h hOneA hhA r qt hqt] at hzero
    unfold g1ModSmul at hzero
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.1 0 h hhA r qt hqt] at hzero
    -- Evaluate g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) h (r + 1) = g1WeylZ (g1WeylDz (h r)) via assoc!
    have hDzA' : f1ZIsAnalytic 1 U g1OpDz := by
      have h0 := sg1OpDzPow_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
      have heq : f1ZEqOn U (sg1OpDzPow 1) g1OpDz := fun deg x _ => by
        simp [sg1OpDzPow, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
      exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U 1 _ _ h0 heq
    have hZDz_eval : g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) h (r + 1) qt.1 qt.2 =
        g1WeylZ (g1WeylDz (g1ModPiece h r)) qt := by
      have hassoc := (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.1 1 0 g1OpDz h hDzA' hhA (r + 1) qt hqt
      simp only [zero_add] at hassoc
      rw [hassoc]
      -- Compute g1Act 0 g1OpZ (g1Act 1 g1OpDz h) (r + 1)
      have hActDz_h : g1ModEqOn W (g1Act 1 g1OpDz h) (fun k q t => t * h k q t) := by
        intro k x _
        have hcoeffDz : ∀ l j b0 b1 : ℕ,
            g1SymTaylorCoeff 1 g1OpDz l j ![b0, b1] x.1 =
              if l = 0 ∧ j = 0 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
          intro l j b0 b1; unfold g1SymTaylorCoeff; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          cases l with
          | zero =>
            have hp : f1ZPiece g1OpDz (1 - ((0 : ℕ) : ℤ)) = fun y : F1PhasePt => y.2 0 := by
              ext y; simp [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
            rw [hp]
            have hstepP : ∀ (idx : Fin 3) (hidx : idx ≠ 0) (n : ℕ),
                (f1DP idx)^[n] (fun y : F1PhasePt => y.2 0) = if n = 0 then fun y => y.2 0 else fun _ => 0 := by
              intro idx hidx n; cases n with
              | zero => simp
              | succ n =>
                ext y; rw [Function.iterate_succ_apply]
                have h0 : f1DP idx (fun z : F1PhasePt => z.2 0) = fun _ => 0 := funext fun z => by
                  rw [sg1DP_coordP]; simp [hidx]
                rw [h0]; change (sg1DirD (sg1DirP idx))^[n] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
            rw [hstepP 2 (by decide) b1]; by_cases hb1 : b1 = 0
            · subst hb1; simp only [↓reduceIte, and_true]; rw [hstepP 1 (by decide) b0]
              by_cases hb0 : b0 = 0
              · subst hb0; simp only [↓reduceIte, and_true]; cases j with
                | zero => simp
                | succ j =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun y : F1PhasePt => y.2 0) = fun _ => 0 := funext (sg1DY_coordP 0 0)
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
              · simp only [hb0, ↓reduceIte, and_false]
                change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
            · simp only [hb1, ↓reduceIte, and_false]
              have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
                change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
              rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
          | succ l =>
            have hp : f1ZPiece g1OpDz (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
              ext y; simp only [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
              split_ifs with h1'' h2''
              · omega
              · rfl
              · rfl
            rw [hp]
            have h01 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
              change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
            have h02 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
              change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
            rw [h01, h02]; simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
            change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
        unfold g1Act
        dsimp only
        rw [Finset.sum_eq_single k]
        · simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
            hcoeffDz, and_self, ↓reduceIte, one_mul, Function.iterate_zero, id_eq, Int.natCast_zero,
            zero_add, sub_zero, zpow_one, g1ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one]
          rfl
        · intro r0 hr0 hr0ne
          have hr0lt : r0 < k := by have := Finset.mem_range.mp hr0; omega
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ =>
            Finset.sum_eq_zero fun b0 _ => ?_
          rw [hcoeffDz]
          have hnot : ¬ (l = 0 ∧ j = 0 ∧ b0 = 0 ∧ k - r0 - l - j - b0 = 0) := by omega
          simp [hnot]
        · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 0 g1OpZ g1OpZ _ _ (fun _ _ _ => rfl) hActDz_h (r + 1) qt hqt]
      -- Now evaluate g1Act 0 g1OpZ (fun k q t => t * h k q t) (r + 1)
      have hcoeffZ : ∀ l j b0 b1 : ℕ,
          g1SymTaylorCoeff 0 g1OpZ l j ![b0, b1] qt.1 =
            if l = 0 ∧ j = 1 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
        intro l j b0 b1; unfold g1SymTaylorCoeff; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        cases l with
        | zero =>
          have hp : f1ZPiece g1OpZ (0 - ((0 : ℕ) : ℤ)) = fun y : F1PhasePt => y.1 0 := by
            ext y; simp [f1ZPiece, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [hp]
          have hstepP : ∀ (idx : Fin 3) (n : ℕ),
              (f1DP idx)^[n] (fun y : F1PhasePt => y.1 0) = if n = 0 then fun y => y.1 0 else fun _ => 0 := by
            intro idx n; cases n with
            | zero => simp
            | succ n =>
              ext y; rw [Function.iterate_succ_apply]
              have h0 : f1DP idx (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext (sg1DP_coordY idx 0)
              rw [h0]; change (sg1DirD (sg1DirP idx))^[n] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
          rw [hstepP 2 b1]; by_cases hb1 : b1 = 0
          · subst hb1; simp only [↓reduceIte, and_true]; rw [hstepP 1 b0]
            by_cases hb0 : b0 = 0
            · subst hb0; simp only [↓reduceIte, and_true]; cases j with
              | zero => simp
              | succ j => cases j with
                | zero =>
                  simp only [Nat.reduceAdd, Function.iterate_one, Nat.factorial_one, Nat.factorial_zero,
                    mul_one, Nat.cast_one, inv_one, one_mul, ↓reduceIte, and_self]
                  rw [sg1DY_coordY]; simp
                | succ j =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun y : F1PhasePt => y.1 0) = fun _ => 1 := funext fun y => by
                    rw [sg1DY_coordY]; simp
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[j + 1] (fun _ => 1) _ = _; rw [sg1DirD_iter_const]; simp
            · simp only [hb0, ↓reduceIte, and_false]
              change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
          · simp only [hb1, ↓reduceIte, and_false]
            have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
              change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
            rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
        | succ l =>
          have hp : f1ZPiece g1OpZ (0 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
            ext y; simp only [f1ZPiece, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
            split_ifs with h1'' h2''
            · omega
            · rfl
            · rfl
          rw [hp]
          have h01 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
            change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
          have h02 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun y => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) y = 0; rw [sg1DirD_iter_const]; simp
          rw [h01, h02]; simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
          change _ * (sg1DirD (sg1DirY 0))^[j] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
      unfold g1Act
      dsimp only
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · have h1' : r + 1 + 1 - r - 0 - 1 = 1 := by omega
            have h2' : r + 1 - r - 0 - 1 = 0 := by omega
            rw [h1', h2']
            simp only [Finset.sum_range_one, Nat.sub_zero, hcoeffZ, and_self, ↓reduceIte,
              one_mul, Int.natCast_zero, zero_add, sub_self, zpow_zero, Function.iterate_one,
              g1ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero, id_eq]
            rfl
          · intro j hj hne
            have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
            exact Finset.sum_eq_zero fun b0 _ => by rw [hcoeffZ]; simp [hj0]
          · intro h1'; exact False.elim (h1' (Finset.mem_range.mpr (by omega)))
        · intro l _ hlne
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b0 _ => by rw [hcoeffZ]; simp [hlne]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · intro r0 hr0 hr0ne
        refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun j hj =>
          Finset.sum_eq_zero fun b0 hb0 => ?_
        rw [hcoeffZ]
        have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
        have hlle : l ≤ r + 1 - r0 := by have := Finset.mem_range.mp hl; omega
        have hjle : j ≤ r + 1 - r0 - l := by have := Finset.mem_range.mp hj; omega
        have hb0le : b0 ≤ r + 1 - r0 - l - j := by have := Finset.mem_range.mp hb0; omega
        have hnot : ¬ (l = 0 ∧ j = 1 ∧ b0 = 0 ∧ r + 1 - r0 - l - j - b0 = 0) := by omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
    rw [hZDz_eval] at hzero
    have hrel := (hG1a.1 W (g1ModPiece h r) hW hW0 (hhA.2.2.2.1 r).1 qt hqt).2.2.2.2
    unfold g1WeylP0 at hrel
    change g1WeylZ (g1WeylDz (g1ModPiece h r)) qt + (1 / 2 : ℂ) * g1ModPiece h r qt = 0 at hzero
    rw [hrel] at hzero
    have hne : -qt.2 ≠ 0 := neg_ne_zero.mpr hqt.2
    exact (mul_eq_zero.mp hzero).resolve_left hne
  -- 3. By Euler homogeneity in t, h r = 0 for all r ≥ 1!
  have hh_higher : ∀ r : ℕ, 1 ≤ r → ∀ qt ∈ W, h r qt.1 qt.2 = 0 := by
    intro r hr qt hqt
    have hL : HasDerivAt (fun c : ℂ => (qt.1, c * qt.2)) (qt.2 • sg1DirT) 1 := by
      let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (qt.2 • sg1DirT)
      have hM : HasDerivAt (fun c : ℂ => (qt.1, (0 : ℂ)) + M c) (M 1) 1 :=
        ((M.hasFDerivAt (x := 1)).const_add _).hasDerivAt
      have hMeq : (fun c : ℂ => (qt.1, (0 : ℂ)) + M c) = fun c : ℂ => (qt.1, c * qt.2) := by
        ext c <;> simp [M, sg1DirT]
      have hM1 : M 1 = qt.2 • sg1DirT := by simp [M]
      rwa [hMeq, hM1] at hM
    have h1 := sg1Deriv_comp (by simp) ((hhA.2.2.2.1 r).1 qt hqt).differentiableAt hL
    have hev : (fun c : ℂ => g1ModPiece h r (qt.1, c * qt.2)) =ᶠ[𝓝 (1 : ℂ)]
        fun c : ℂ => c ^ ((0 : ℤ) - (r : ℤ)) * g1ModPiece h r qt := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with c hc
      exact (hhA.2.2.2.1 r).2 qt hqt c hc
    have h2 : HasDerivAt (fun c : ℂ => c ^ ((0 : ℤ) - (r : ℤ)) * g1ModPiece h r qt)
        ((((0 : ℤ) - (r : ℤ) : ℤ) : ℂ) * (1 : ℂ) ^ (((0 : ℤ) - (r : ℤ)) - 1) * g1ModPiece h r qt) 1 :=
      (hasDerivAt_zpow ((0 : ℤ) - (r : ℤ)) 1 (Or.inl one_ne_zero)).mul_const _
    have heq : qt.2 * g1ModDt (g1ModPiece h r) qt =
        ((((0 : ℤ) - (r : ℤ) : ℤ) : ℂ)) * g1ModPiece h r qt := by
      have hLval : fderiv ℂ (g1ModPiece h r) qt (qt.2 • sg1DirT) =
          qt.2 * g1ModDt (g1ModPiece h r) qt := by
        rw [map_smul, smul_eq_mul]; rfl
      rw [hLval] at h1
      have h2d := h2.deriv
      rw [one_zpow, mul_one] at h2d
      rw [← h1, hev.deriv_eq, h2d]
    rw [hDt_h r qt hqt, mul_zero] at heq
    have hne : ((((0 : ℤ) - (r : ℤ) : ℤ) : ℂ)) ≠ 0 := by
      simp only [zero_sub, Int.cast_neg, Int.cast_natCast, neg_ne_zero]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp heq.symm).resolve_left hne
  -- 4. For r = 0, q ↦ h 0 q 1 is constant c on preconnected V, and h 0 q t = c!
  obtain ⟨q0, hq0⟩ := hVne
  let c : ℂ := h 0 q0 1
  have hφA : AnalyticOnNhd ℂ (fun q : G1Q => h 0 q 1) V := fun q hq =>
    AnalyticAt.comp (g := g1ModPiece h 0) (f := fun x : G1Q => (x, (1 : ℂ)))
      ((hhA.2.2.2.1 0).1 (q, 1) ⟨hq, one_ne_zero⟩) (analyticAt_id.prod analyticAt_const)
  have hφD0 : ∀ q ∈ V, ∀ i : Fin 2, fderiv ℂ (fun x : G1Q => h 0 x 1) q (Pi.single i 1) = 0 := by
    intro q hq i
    have hL : HasFDerivAt (fun x : G1Q => (x, (1 : ℂ)))
        ((ContinuousLinearMap.id ℂ G1Q).prod 0) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const 1 q)
    have hcomp := ((hhA.2.2.2.1 0).1 (q, 1) ⟨hq, one_ne_zero⟩).differentiableAt.hasFDerivAt.comp q hL
    have := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single i 1)) hcomp.fderiv
    change fderiv ℂ (g1ModPiece h 0 ∘ fun x : G1Q => (x, (1 : ℂ))) q (Pi.single i 1) = 0
    rw [this]
    simpa [g1ModDq, sg1DirQ] using hDq_h i 0 (q, 1) ⟨hq, one_ne_zero⟩
  have hh0_eq : ∀ qt ∈ W, h 0 qt.1 qt.2 = c := by
    intro qt hqt
    have hhom := (hhA.2.2.2.1 0).2 (qt.1, 1) ⟨hqt.1, one_ne_zero⟩ qt.2 hqt.2
    simp only [Int.natCast_zero, sub_zero, zpow_zero, one_mul, mul_one, g1ModPiece] at hhom
    rw [hhom]
    exact sg1Const_on_preconnected hV hVpc hφA hφD0 qt.1 hqt.1 q0 hq0
  have hh_eq : g1ModEqOn W h (g1ModSmul c g1ModGen) := by
    intro r qt hqt
    cases r with
    | zero => simp [hh0_eq qt hqt, g1ModSmul, g1ModGen]
    | succ r => simp [hh_higher (r + 1) (Nat.succ_pos r) qt hqt, g1ModSmul, g1ModGen]
  -- 5. Deduce T f = g1ModSmul c f for all analytic f via g1FormToSym!
  refine ⟨c, ?_, ?_⟩
  · intro d f hf
    have hfs := sg1FormToSym_props hV hrZ hrTheta d hf
    intro r qt hqt
    have h1 := hT.1 _ _ hfs.2 r qt hqt
    have h2 := hT.2.2.2.2 d 0 (g1FormToSym d f) g1ModGen hfs.1 hGenA r qt hqt
    have h3 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 d (g1FormToSym d f) (g1FormToSym d f) _ _ (fun _ _ _ => rfl) hh_eq r qt hqt
    have h4 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.2.2.1 d 0 c (g1FormToSym d f) g1ModGen hfs.1 hGenA r qt hqt
    have h5 : g1ModSmul c (g1Act d (g1FormToSym d f) g1ModGen) r qt.1 qt.2 =
        g1ModSmul c f r qt.1 qt.2 := by
      unfold g1ModSmul; rw [hfs.2 r qt hqt]
    exact ((h1.symm.trans h2).trans h3).trans (h4.trans h5)
  · intro c' hc'
    have h1 := hc' 0 g1ModGen hGenA 0 (q0, 1) ⟨hq0, one_ne_zero⟩
    simpa [c, h, g1ModSmul, g1ModGen] using h1.symm


/-- Constructive Stage-1d proof of `T_g_1d_division_and_end_v1`. -/
theorem S_g_1d_division_and_end_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hOsgood : T_holo_osgood)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    (hG1c : T_g_1c_action_assoc_v1) :
    T_g_1d_division_and_end_v1 := by
  refine ⟨?_, ?_⟩
  · intro V rZ rTheta m P hV hrZ hrTheta _ _ hP
    exact sg1Exact_division hF1 hOsgood hIntFDeriv hG1a hG1b hG1c hV hrZ hrTheta m P hP
  · refine ⟨sg1HalfForm_invariance,
      fun V rZ rTheta hV hVpc hVne hrZ hrTheta =>
        sg1End_scalar hF1 hG1a hG1b hV hVpc hVne hrZ hrTheta, ?_⟩
    intro E_S _ _ _ S V rZ rTheta T _ hV hVpc hVne hrZ hrTheta _ _ hTend hTana
    obtain ⟨q0, hq0⟩ := hVne
    let c : E_S → ℂ := fun s => T s g1ModGen 0 q0 1
    have hGenA := (hG1b.2 V hV).1
    refine ⟨c, hTana 0 (q0, 1) ⟨hq0, one_ne_zero⟩, ?_, ?_⟩
    · intro s hs d f hf
      obtain ⟨cs, hcs, _⟩ := (sg1End_scalar hF1 hG1a hG1b hV hVpc ⟨q0, hq0⟩ hrZ hrTheta).2
        (T s) (hTend s hs)
      have hcs_eq : cs = c s := by
        have h1 := hcs 0 g1ModGen hGenA 0 (q0, 1) ⟨hq0, one_ne_zero⟩
        simpa [c, g1ModSmul, g1ModGen] using h1.symm
      rw [← hcs_eq]
      exact hcs d f hf
    · intro c' hc' s hs
      have h1 := hc' s hs 0 g1ModGen hGenA 0 (q0, 1) ⟨hq0, one_ne_zero⟩
      simpa [c, g1ModSmul, g1ModGen] using h1.symm

end ProjectiveTwistorEinsteinGerms.Cards
