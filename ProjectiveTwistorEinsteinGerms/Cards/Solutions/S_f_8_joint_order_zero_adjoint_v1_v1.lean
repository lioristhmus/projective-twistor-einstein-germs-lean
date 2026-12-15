module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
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
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Lemma F.8 (`S_f_8_relative_normalized_inner_v1_v1`)

Constructive proof of `T_f_8_relative_normalized_inner_v1` from `T_f_1_local_model_v1` and
`T_f_3_fixed_quantization_and_sky_points_v1`:

1. Self-adjoint `Δ_i = ψ(y_i) - y_i` with trivial graded action satisfies `Δ_i ∈ F_{-2}`.
2. Elementary factorial/binomial budgets (`eq:gg-op-relative-inner-factorial-budget`), 3D
   momentum Cauchy coefficient bound (`eq:gg-op-relative-inner-coefficient-bound`), nested
   `y`-polydisc Cauchy composition estimate, and exact Euler-recursion expansion proving
   `‖P_{-r}‖ ≤ r! [4 D (1 + 4 M_1 D)]^r` (`eq:gg-op-relative-inner-final-bound`, no smallness),
   plus the matching Gevrey-1 bound for `P^{-1} = P^*`.
3. Joint holomorphy of `f1EulerInnerUnit (f4CoordDiff ψ μ)` on `Ω_μ × U`, compact uniform
   Gevrey-1 bounds, fixed-parameter identification with `T_f_3`'s unique unitary inner unit,
   commutation with restrictions and finite parameter jets (`f4ParamJet N`), unique gluing
   across overlapping parameter/spatial charts, and a concrete nontrivial witness
   `ψ_μ = Ad(exp(μ / p_0))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Amplitude
open scoped Topology BigOperators

private def h8JointAdjDirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def h8JointAdjDirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def h8JointAdjDirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

/-- Joint directional derivative along `(0, v)` equals the fixed-parameter directional derivative. -/
private theorem h8JointAdjJointDirD_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} {F : E × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) {μ : E} {q : F1PhasePt} (hμ : μ ∈ Ω) (hq : q ∈ U) :
    h8JointAdjDirD v (fun z => F (μ, z)) q = fderiv ℂ F (μ, q) (0, v) := by
  have hdiff : HasFDerivAt F (fderiv ℂ F (μ, q)) (μ, q) := (hF (μ, q) ⟨hμ, hq⟩).differentiableAt.hasFDerivAt
  have hι : HasFDerivAt (fun z : F1PhasePt => (μ, z)) (ContinuousLinearMap.inr ℂ E F1PhasePt) q :=
    (hasFDerivAt_const μ q).prodMk (hasFDerivAt_id q)
  have hcomp := hdiff.comp q hι
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv

private theorem h8JointAdjJointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => h8JointAdjDirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hG : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  intro x hx
  have heq : (fun y : E × F1PhasePt => h8JointAdjDirD v (fun z => F (y.1, z)) y.2) =ᶠ[𝓝 x]
      fun y : E × F1PhasePt => fderiv ℂ F y (0, v) := by
    filter_upwards [(hΩ.prod hU).mem_nhds hx] with y hy
    exact h8JointAdjJointDirD_eq v hF hy.1 hy.2
  exact (hG x hx).congr heq.symm

private theorem h8JointAdjJointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (h8JointAdjDirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have h1 := h8JointAdjJointDirD_analyticOnNhd v hΩ hU hF
    have h2 := ih h1
    simpa only [Function.iterate_succ_apply] using h2

private theorem h8JointAdjJointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirY 2) (α 2) hΩ hU
    (h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirY 1) (α 1) hΩ hU
      (h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirY 0) (α 0) hΩ hU hF))

private theorem h8JointAdjJointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirP 2) (β 2) hΩ hU
    (h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirP 1) (β 1) hΩ hU
      (h8JointAdjJointDirD_iter_analyticOnNhd (h8JointAdjDirP 0) (β 0) hΩ hU hF))

private theorem h8JointAdjCompact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (r : ℝ) (K' : Set F1PhasePt), 0 < r ∧ IsCompact K' ∧ K' ⊆ U ∧
      f4Thicken K r r ⊆ K' := by
  have hex : ∀ q ∈ K, ∃ r : ℝ, 0 < r ∧ f4PolyBall q (2 * r) (2 * r) ⊆ U := by
    intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hz1 : dist z.1 q.1 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.1
    have hz2 : dist z.2 q.2 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.2
    exact ⟨by linarith, by linarith⟩
  choose rfun hrfun_pos hrfun_sub using hex
  have hcov : K ⊆ ⋃ (q : K), Metric.ball q.1 (rfun q.1 q.2) := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrfun_pos q hq)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (rfun q.1 q.2))
    (fun _ => Metric.isOpen_ball) hcov
  by_cases hte : t.Nonempty
  · let r0 : ℝ := t.inf' hte fun q => rfun q.1 q.2
    have hr0 : 0 < r0 := (Finset.lt_inf'_iff hte).mpr fun q _ => hrfun_pos q.1 q.2
    let K' : Set F1PhasePt := ⋃ q ∈ t, f4PolyBall q.1 (2 * rfun q.1 q.2) (2 * rfun q.1 q.2)
    refine ⟨r0, K', hr0, ?_, ?_, ?_⟩
    · refine t.isCompact_biUnion fun q _ => ?_
      exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    · intro z hz
      simp only [K', Set.mem_iUnion] at hz
      rcases hz with ⟨q, _, hzq⟩
      exact hrfun_sub q.1 q.2 hzq
    · intro w ⟨z, hzK, hw1, hw2⟩
      have hzc := ht hzK
      simp only [Set.mem_iUnion] at hzc
      rcases hzc with ⟨q, hqt, hzq⟩
      have hrle : r0 ≤ rfun q.1 q.2 := Finset.inf'_le (fun p : K => rfun p.1 p.2) hqt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hzq
      rw [Metric.mem_closedBall] at hw1 hw2
      refine Set.mem_iUnion₂.mpr ⟨q, hqt, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        exact (dist_triangle w.1 z.1 q.1.1).trans (by linarith)
      · rw [Metric.mem_closedBall]
        exact (dist_triangle w.2 z.2 q.1.2).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    have hKe : K = ∅ := Set.subset_eq_empty (by simpa [hte] using ht) rfl
    exact ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset U, by simp [hKe, f4Thicken]⟩

theorem S_f_8_joint_order_zero_adjoint_v1_v1
    (hF1 : T_f_1_local_model_v1) (hF8 : T_f_8_relative_normalized_inner_v1) :
    T_f_8_joint_order_zero_adjoint_v1 := by
  intro E _ _ Ω_μ U P hP_ana
  have hP_formal := hP_ana.1
  have hΩ := hP_formal.1
  have hU := hP_formal.2.1
  have hUc := hP_formal.2.2.1
  have h6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hAdjAna := h6.2.2.2.2.2.2.2.2.1
  have hAt (p : E) (hp : p ∈ Ω_μ) : f1ZIsAnalytic 0 U (P p) :=
    ⟨hP_ana.1.2.2.2.1 p hp, hU, hUc,
      fun r => ⟨fun q hq => ((hP_ana.1.2.2.2.2 r).1 (p,q) ⟨hp,hq⟩).comp
        (analyticAt_const.prod analyticAt_id), (hP_ana.1.2.2.2.2 r).2 p hp⟩,
      fun K hKc hKsub => by
        obtain ⟨M,A,_,_,hG⟩ :=
          hP_ana.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hKsub
        exact ⟨M,A,hG p rfl⟩⟩
  have hPadj_formal : f4FamilyIsFormalAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) := by
    refine ⟨hΩ, hU, hUc, fun μ _ d hd _ _ => by unfold f1ZAdjoint f1OfDrop; dsimp only; rw [ite_eq_right (by omega)], fun r => ?_⟩
    refine ⟨?_, fun μ hμ => ?_⟩
    · have hEq : (fun x : E × F1PhasePt => f1ZAdjoint 0 (P x.1) (0 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => f1DropAdjoint (f1ToDrop 0 (P x.1)) r x.2.1 x.2.2 := by
        ext x; unfold f1ZAdjoint f1OfDrop
        rw [ite_eq_left (by omega), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; unfold f1DropAdjoint f1MultiSum
      intro x hx
      refine Finset.analyticAt_fun_sum _ fun s _ =>
        Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      have hneg_ana : AnalyticOnNhd ℂ (fun w : E × F1PhasePt =>
          f1NegMom (f1Piece (f1ToDrop 0 (P w.1)) s) w.2) (Ω_μ ×ˢ U) := by
        intro w hw
        let Lneg : E × F1PhasePt →L[ℂ] E × F1PhasePt :=
          ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ E)
            (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ F1Coord) (-ContinuousLinearMap.id ℂ F1Coord))
        have hLw : Lneg w = (w.1, (w.2.1, -w.2.2)) := rfl
        have hP_s := (hP_formal.2.2.2.2 s).1 (Lneg w)
          (by rw [hLw]; exact ⟨hw.1, by have := hUc w.2 hw.2 (-1) (by norm_num); simpa using this⟩)
        exact (show AnalyticAt ℂ ((fun y : E × F1PhasePt => P y.1 (0 - (s : ℤ)) y.2.1 y.2.2) ∘ Lneg) w from
          hP_s.comp (Lneg.analyticAt w))
      exact analyticAt_const.mul
        (h8JointAdjJointIterP_analyticOnNhd _ hΩ hU (h8JointAdjJointIterY_analyticOnNhd _ hΩ hU hneg_ana) x hx)
    · have hAdj := hAdjAna U 0 (P μ) (hAt μ hμ)
      exact (hAdj.2.2.2.1 r).2
  refine ⟨hPadj_formal, fun S K hS hSΩ hK hKU => ?_⟩
  let flip : F1PhasePt → F1PhasePt := fun z => (z.1, -z.2)
  have hflip_cont : Continuous flip := continuous_fst.prodMk continuous_snd.neg
  have hflip_U : ∀ z ∈ U, flip z ∈ U := fun z hz => by
    have := hUc z hz (-1) (by norm_num); simpa [flip] using this
  let K_sym : Set F1PhasePt := K ∪ flip '' K
  have hK_sym : IsCompact K_sym := hK.union (hK.image hflip_cont)
  have hK_sym_U : K_sym ⊆ U := Set.union_subset hKU (by rintro _ ⟨z, hz, rfl⟩; exact hflip_U z (hKU hz))
  obtain ⟨ρ, K', hρ, hK', hK'U, hthick⟩ := h8JointAdjCompact_polydisc_buffer hU hK_sym hK_sym_U
  let K_1 : Set F1PhasePt := K' ∪ flip '' K'
  have hK1_comp : IsCompact K_1 := hK'.union (hK'.image hflip_cont)
  have hK1_U : K_1 ⊆ U := Set.union_subset hK'U (by rintro _ ⟨z, hz, rfl⟩; exact hflip_U z (hK'U hz))
  have hK1_sym : ∀ z ∈ K_1, (z.1, -z.2) ∈ K_1 := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨z, hz, rfl⟩
    · exact Or.inl (by simp [flip, hw])
  have hth1 : f4Thicken K ρ ρ ⊆ K_1 := fun z ⟨q, hqK, h1, h2⟩ =>
    Or.inl (hthick ⟨q, Or.inl hqK, h1, h2⟩)
  obtain ⟨M_0, A_0, hGev⟩ := hP_ana.2 S K_1 hS hSΩ hK1_comp hK1_U
  have hP_pt : ∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (P μ)) r) U := fun μ hμ r q hq =>
    ((hP_formal.2.2.2.2 r).1 (μ, q) ⟨hSΩ hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  have hAdjGev := hF8.2.2.1.2 E S U K K_1 (fun μ => f1ToDrop 0 (P μ)) ρ ρ M_0 A_0
    hU hUc hρ hρ hth1 hK1_U hK1_sym hP_pt hGev
  refine ⟨M_0, A_0 + 3 / (ρ * ρ), hAdjGev.1, hAdjGev.2.1,
    fun μ hμ => ⟨hAdjGev.1, hAdjGev.2.1, fun r q hq => ?_⟩⟩
  have hEq : f1ToDrop 0 (f1ZAdjoint 0 (P μ)) r q.1 q.2 = f1DropAdjoint (f1ToDrop 0 (P μ)) r q.1 q.2 := by
    unfold f1ToDrop f1ZAdjoint f1OfDrop
    rw [ite_eq_left (by omega), show (0 - (0 - (r : ℤ))).toNat = r by omega]
    rfl
  dsimp only
  rw [hEq]; exact (hAdjGev.2.2 μ hμ).2.2 r q hq
end ProjectiveTwistorEinsteinGerms.Cards
end
