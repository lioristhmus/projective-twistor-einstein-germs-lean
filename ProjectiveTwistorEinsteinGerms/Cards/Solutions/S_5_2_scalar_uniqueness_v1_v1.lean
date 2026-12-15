module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_scalar_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_lifted_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_point_top_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_collar_support_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_2_scalar_uniqueness_v1` (Proposition 5.2, Plan 5.2-B helper)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Amplitude Metric Filter Set
open scoped Topology

private class ScalarUniqHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_jet_coeff_basic [h : ScalarUniqHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := h.out
private abbrev C_5_jet_coeff_truncate [h : ScalarUniqHyp T_5_jet_coeff_truncate] : T_5_jet_coeff_truncate := h.out
private abbrev C_5_moser_adjacent_point_restriction_v1 [h : ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] : T_5_moser_adjacent_point_restriction_v1 := h.out
private abbrev C_5_moser_flat_reference_cover_v1 [h : ScalarUniqHyp T_5_moser_flat_reference_cover_v1] : T_5_moser_flat_reference_cover_v1 := h.out
private abbrev C_5_moser_lifted_correction_v1 [h : ScalarUniqHyp T_5_moser_lifted_correction_v1] : T_5_moser_lifted_correction_v1 := h.out
private abbrev C_5_moser_point_top_scalar_v1 [h : ScalarUniqHyp T_5_moser_point_top_scalar_v1] : T_5_moser_point_top_scalar_v1 := h.out
private abbrev C_5_moser_scalar_collar_support_v1 [h : ScalarUniqHyp T_5_moser_scalar_collar_support_v1] : T_5_moser_scalar_collar_support_v1 := h.out
private abbrev C_5_moser_scalar_family_v1 [h : ScalarUniqHyp T_5_moser_scalar_family_v1] : T_5_moser_scalar_family_v1 := h.out
private abbrev C_5_moser_scalar_residue_v1 [h : ScalarUniqHyp T_5_moser_scalar_residue_v1] : T_5_moser_scalar_residue_v1 := h.out
private abbrev C_5_moser_stage_moving_point_v1 [h : ScalarUniqHyp T_5_moser_stage_moving_point_v1] : T_5_moser_stage_moving_point_v1 := h.out
private abbrev C_5_moser_trial_scalar_cech_v1 [h : ScalarUniqHyp T_5_moser_trial_scalar_cech_v1] : T_5_moser_trial_scalar_cech_v1 := h.out
private abbrev C_6_jet_trunc_lift [h : ScalarUniqHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := h.out
private abbrev C_6_jet_trunc_residue [h : ScalarUniqHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out
private abbrev C_6_jet_trunc_truncate [h : ScalarUniqHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := h.out





/-- Truncate only the point atlas of `C : GenerationStage (n + 1)` to `A_n`. -/
private def prop52LowerContact {n : ℕ} (C : GenerationStage (n + 1)) : GenerationStage n where
  chart := C.chart
  overlap := C.overlap
  point := fun i j z d => restriction n (C.point i j z d)
  logCoeff := C.logCoeff
  graph := 0
  trialCauchy := 0
  cauchy := 0
  density := 0
  trialDefect := 0
  trialSchouten := 0
  opticalClass := 0
  trialRecord := 0
  scalarBeforeConstantCorrection := 0
  densityBeforeConstantCorrection := 0

private theorem p52_reduced_body [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] (n : ℕ) (Z : Fin 5 → JetAlgebra (n + 1)) :
    stagePointJetBody n (fun d => restriction n (Z d)) = stagePointJetBody (n + 1) Z :=
  funext fun d => C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n (Z d)

/-- The `A_n`-truncation of a finite contact stage over `A_{n+1}` is again a finite contact
stage. -/
private theorem prop52_lowerContact_isFiniteContactStage [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] {n : ℕ} (C : GenerationStage (n + 1))
    (hc : IsFiniteContactStage C) : IsFiniteContactStage (prop52LowerContact C) := by
  obtain ⟨chart, op, diag, sky, hol, inv, comp⟩ := hc
  let B := prop52LowerContact C
  have low (i j : K5Chart) (d : Fin 5) :
      JetHolomorphicOn n (fun z => B.point i j z d) (C.overlap i j) := by
    intro k
    have eq : (fun z => jetCoeff n (B.point i j z d) k) =
        fun z => if k ≤ n then jetCoeff (n + 1) (C.point i j z d) k else 0 :=
      funext fun z => C_5_jet_coeff_truncate n (n + 1) (Nat.le_succ n) _ _
    rw [eq]
    by_cases hk : k ≤ n
    · simpa only [ite_eq_left hk] using hol i j d k
    · simpa only [ite_eq_right hk] using differentiableOn_const (0 : ℂ)
  have eval (i j l : K5Chart) (z : P9Pt)
      (mem : stagePointJetBody (n + 1) (C.point i j z) ∈ C.overlap j l) (d : Fin 5) :
      restriction n (generationPointComp (n + 1) (C.point j l) (C.point i j) z d) =
        generationPointComp n (B.point j l) (B.point i j) z d :=
    congrFun (C_5_moser_adjacent_point_restriction_v1.2.2.2.1 n (C.point j l) (B.point j l)
      (op j l).1 (hol j l) (low j l) (fun _ _ _ => rfl) (C.point i j z) mem) d
  refine ⟨chart, op, ?_, sky, low, ?_, ?_⟩
  · intro i
    exact ⟨(diag i).1, fun z hz d =>
      (congrArg (restriction n) ((diag i).2 z hz d)).trans ((restriction n).commutes _)⟩
  · intro i j z hz
    obtain ⟨target, eq⟩ := inv i j z hz
    have body := p52_reduced_body n (C.point i j z)
    have mem : stagePointJetBody n (fun d => restriction n (C.point i j z d)) ∈ C.overlap j i := by
      rw [body]; exact target
    refine ⟨mem, fun d => ?_⟩
    exact (eval i j i z target d).symm.trans
      ((congrArg (restriction n) (eq d)).trans ((restriction n).commutes _))
  · intro i j l z hz mem
    have target : stagePointJetBody (n + 1) (C.point i j z) ∈ C.overlap j l := by
      rw [← p52_reduced_body n]; exact mem
    obtain ⟨ok, eq⟩ := comp i j l z hz target
    exact ⟨ok, fun d => (eval i j l z target d).symm.trans (congrArg (restriction n) (eq d))⟩

private theorem p52_restrict_hol [ScalarUniqHyp T_5_jet_coeff_truncate] {n : ℕ} (f : K5Dir → JetAlgebra (n + 1)) (U : Set K5Dir)
    (hol : JetHolomorphicOn (n + 1) f U) :
    JetHolomorphicOn n (fun q => restriction n (f q)) U := by
  intro j
  have formula : (fun q => jetCoeff n (restriction n (f q)) j) =
      fun q => if j ≤ n then jetCoeff (n + 1) (f q) j else 0 :=
    funext fun q => C_5_jet_coeff_truncate n (n + 1) (Nat.le_succ n) (f q) j
  rw [formula]
  by_cases low : j ≤ n
  · simpa only [ite_eq_left low] using hol j
  · simpa only [ite_eq_right low] using differentiableOn_const (0 : ℂ)

private theorem p52_graphPoint_restrict [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (n : ℕ) (f : K5Dir → JetAlgebra (n + 1)) (p : ℂ × ℂ)
    {U : Set K5Dir} (op : IsOpen U) (mem : ![p.1, p.2] ∈ U)
    (hol : JetHolomorphicOn (n + 1) f U) :
    (fun d => restriction n (finiteScalarFamilyGraphPoint f p d)) =
      finiteScalarFamilyGraphPoint (fun q => restriction n (f q)) p := by
  let q : K5Dir := ![p.1, p.2]
  let F : ℂ × K5Dir → ℂ := fun w => jetLift (n + 1) (f w.2) w.1
  let G : ℂ × K5Dir → ℂ := fun w => jetLift n (restriction n (f w.2)) w.1
  have stationary : ∀ᶠ u in 𝓝 q,
      jetTrunc n (fun ε => F (ε, u)) = jetTrunc n (fun ε => G (ε, u)) := by
    filter_upwards with u
    calc
      jetTrunc n (fun ε => F (ε, u))
          = restriction n (jetTrunc (n + 1) (jetLift (n + 1) (f u))) :=
        (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm
      _ = jetTrunc n (fun ε => G (ε, u)) :=
        (congrArg (restriction n) (C_6_jet_trunc_lift (n + 1) (f u))).trans
          (C_6_jet_trunc_lift n (restriction n (f u))).symm
  have same := C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.2.2.2 n F G
    (fun _ => q) (fun _ => q) analyticAt_const analyticAt_const
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 f op hol q mem)
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 _ op (p52_restrict_hol f U hol) q mem)
    rfl stationary
  funext d
  exact (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).trans (congrFun same d)

private theorem p52_graphPoint_lower [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (n : ℕ) (f g : K5Dir → JetAlgebra (n + 1)) (p : ℂ × ℂ)
    {U : Set K5Dir} (op : IsOpen U) (mem : ![p.1, p.2] ∈ U)
    (holF : JetHolomorphicOn (n + 1) f U) (holG : JetHolomorphicOn (n + 1) g U)
    (lower : ∀ u ∈ U, restriction n (f u) = restriction n (g u)) (d : Fin 5) :
    restriction n (finiteScalarFamilyGraphPoint f p d) =
      restriction n (finiteScalarFamilyGraphPoint g p d) := by
  let q : K5Dir := ![p.1, p.2]
  let F : ℂ × K5Dir → ℂ := fun w => jetLift (n + 1) (f w.2) w.1
  let G : ℂ × K5Dir → ℂ := fun w => jetLift (n + 1) (g w.2) w.1
  have stationary : ∀ᶠ u in 𝓝 q,
      jetTrunc n (fun ε => F (ε, u)) = jetTrunc n (fun ε => G (ε, u)) := by
    filter_upwards [op.mem_nhds mem] with u hu
    calc
      jetTrunc n (fun ε => F (ε, u))
          = restriction n (jetTrunc (n + 1) (jetLift (n + 1) (f u))) :=
        (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm
      _ = restriction n (f u) := congrArg (restriction n) (C_6_jet_trunc_lift (n + 1) (f u))
      _ = restriction n (g u) := lower u hu
      _ = restriction n (jetTrunc (n + 1) (jetLift (n + 1) (g u))) :=
        (congrArg (restriction n) (C_6_jet_trunc_lift (n + 1) (g u))).symm
      _ = jetTrunc n (fun ε => G (ε, u)) := C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _
  have same := C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.2.2.2 n F G
    (fun _ => q) (fun _ => q) analyticAt_const analyticAt_const
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 f op holF q mem)
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 g op holG q mem)
    rfl stationary
  exact (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).trans
    ((congrFun same d).trans (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm)

/-- Restriction of a normalized finite scalar family from `A_{n+1}` to `A_n`. -/
private theorem prop52_normalized_scalar_restrict [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_scalar_family_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (n : ℕ) (C : GenerationStage (n + 1))
    (B : GenerationStage n) (high : IsFiniteContactStage C) (old : IsFiniteContactStage B)
    (nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (point : ∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (f : FiniteScalarFamily (n + 1)) (x : MPt) (R : ℝ) (hr : 1 < R)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R) :
    IsNormalizedFiniteScalarFamilyOn B (fun i q => restriction n (f i q)) x R := by
  let g : FiniteScalarFamily n := fun i q => restriction n (f i q)
  refine ⟨fun i => p52_restrict_hol (f i) _ (hF.hol i), ?_, ?_⟩
  · intro σ τ p hp
    let i := σ.swap
    let j := τ.swap
    let Z := finiteScalarFamilyGraphPoint (f i) p
    let W := stagePointJetEval (n + 1) (C.point i j) Z
    let Z' := finiteScalarFamilyGraphPoint (g i) p
    let W' := stagePointJetEval n (B.point i j) Z'
    have action := hF.action σ τ p hp
    have domains := C_5_moser_scalar_family_v1.2.2.2.2.2.1 C f R hr flat σ τ p hp action
    have op := C_5_moser_scalar_residue_v1.1 R
    have zi : (fun d => restriction n (Z d)) = Z' :=
      p52_graphPoint_restrict n (f i) p op (C_5_moser_scalar_family_v1.2.2.1 hp) (hF.hol i)
    have body : stagePointJetBody n Z' = stagePointJetBody (n + 1) Z :=
      (congrArg (stagePointJetBody n) zi).symm.trans (p52_reduced_body n Z)
    have oldHol (d : Fin 5) : JetHolomorphicOn n (fun z => B.point i j z d) (C.overlap i j) :=
      fun m => (old.2.2.2.2.1 i j d m).mono (nested i j)
    have wi : (fun d => restriction n (W d)) = W' := by
      change (fun d => restriction n (W d)) = stagePointJetEval n (B.point i j) Z'
      rw [← zi]
      exact C_5_moser_adjacent_point_restriction_v1.2.2.2.1 n (C.point i j) (B.point i j)
        (high.2.1 i j).1 (high.2.2.2.2.1 i j) oldHol (point i j) Z action.1
    have eval := C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.2.1 n (f j) op (hF.hol j)
      (W 2) (W 4) domains.2.2.2
    have law := eval.symm.trans (congrArg (restriction n) action.2)
    change finiteScalarEval (g j) (restriction n (W 2)) (restriction n (W 4)) =
      restriction n (W 0 + W 2 * W 1) at law
    have eqAt (d : Fin 5) : restriction n (W d) = W' d := congrFun wi d
    rw [map_add, map_mul, eqAt 0, eqAt 1, eqAt 2, eqAt 4] at law
    exact ⟨body.symm ▸ nested i j action.1, law⟩
  · change finiteScalarFourEvaluation (fun q => restriction n (f (false, false) q)) =
      fun u => algebraMap ℂ (JetAlgebra n) (x u)
    rw [← C_5_moser_scalar_residue_v1.2.2.2.2.2.1 n (f (false, false)), hF.four]
    exact funext fun u => (restriction n).commutes (x u)

private theorem p52_jetLift_analyticAt (N : ℕ) (a : JetAlgebra N) (z₀ : ℂ) :
    AnalyticAt ℂ (jetLift N a) z₀ := by
  have eq : jetLift N a = fun ε =>
      ∑ k ∈ Finset.range ((coefficientPolynomial N a).natDegree + 1),
        (coefficientPolynomial N a).coeff k * ε ^ k := by
    funext ε
    exact (coefficientPolynomial N a).eval_eq_sum_range ε
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.fun_mul (analyticAt_id.pow k)

private theorem p52_mult_cancel (σ τ : P1P1Chart) (z : P9Pt)
    (hz : z ∈ k5Overlap σ.swap τ.swap) :
    p1p1Mult 1 1 σ τ (z 2, z 4) * k5Multiplier σ.swap τ.swap z = 1 := by
  have h1 : σ.1 ≠ τ.1 → z 2 ≠ 0 := hz.2
  have h2 : σ.2 ≠ τ.2 → z 4 ≠ 0 := hz.1
  unfold p1p1Mult p1FactorMult k5Multiplier
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  by_cases e1 : σ.1 = τ.1 <;> by_cases e2 : σ.2 = τ.2
  · simp [e1, e2]
  · simp [e1, e2, mul_inv_cancel₀ (h2 e2)]
  · simp [e1, e2, mul_inv_cancel₀ (h1 e1)]
  · simp only [ite_eq_right e1, ite_eq_right e2, zpow_one]
    have ha := h1 e1
    have hb := h2 e2
    calc
      z 2 * z 4 * ((z 4)⁻¹ * (z 2)⁻¹) = (z 2 * (z 2)⁻¹) * (z 4 * (z 4)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]

private theorem p52_highest_overlap [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_point_top_scalar_v1] [ScalarUniqHyp T_5_moser_scalar_family_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] [ScalarUniqHyp T_5_moser_trial_scalar_cech_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (n : ℕ) (C : GenerationStage (n + 1))
    (stage : IsFiniteContactStage C) (f g : FiniteScalarFamily (n + 1)) (x : MPt)
    (R : ℝ) (hr : 1 < R)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R)
    (hG : IsNormalizedFiniteScalarFamilyOn C g x R)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (lower : ∀ i q, q ∈ finiteScalarDirectionDomain R →
      restriction n (f i q) = restriction n (g i q))
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
    let q : K5Dir := ![p.1, p.2]
    let p' := p1p1Coord σ τ p
    let v : K5Dir := ![p'.1, p'.2]
    p1p1Mult 1 1 σ τ p • (f τ.swap v - g τ.swap v) = f σ.swap q - g σ.swap q := by
  intro q p' v
  let N := n + 1
  let i := σ.swap
  let j := τ.swap
  let Z := finiteScalarFamilyGraphPoint (f i) p
  let W := finiteScalarFamilyGraphPoint (g i) p
  let A := stagePointJetEval N (C.point i j) Z
  let B := stagePointJetEval N (C.point i j) W
  let z := stagePointJetBody N Z
  have op := C_5_moser_scalar_residue_v1.1 R
  have source : q ∈ finiteScalarDirectionDomain R := C_5_moser_scalar_family_v1.2.2.1 hp
  have actF := hF.action σ τ p hp
  have actG := hG.action σ τ p hp
  have domF := C_5_moser_scalar_family_v1.2.2.2.2.2.1 C f R hr flat σ τ p hp actF
  have same (d : Fin 5) : restriction n (Z d) = restriction n (W d) :=
    p52_graphPoint_lower n (f i) (g i) p op source (hF.hol i) (hG.hol i) (lower i) d
  have inZ := C_5_moser_scalar_family_v1.2.2.2.1 (f i) p
  have inW := C_5_moser_scalar_family_v1.2.2.2.1 (g i) p
  have angle (d : Fin 5) (hd : d = 2 ∨ d = 4) : A d = B d :=
    C_5_moser_point_top_scalar_v1.1 n (C.point i j) i j d hd (stage.2.1 i j).1
      (stage.2.2.2.2.1 i j d) (fun y hy => congrFun (flat i j y hy) d) Z W actF.1 same
      (inZ.1.trans inW.1.symm) (inZ.2.trans inW.2.symm)
  have left := C_5_moser_point_top_scalar_v1.2.2.1 n (C.point i j) i j (stage.2.1 i j).1
    (stage.2.2.2.2.1 i j) (flat i j) Z W p actF.1 domF.1 same inZ inW
  let Y : ℂ → K5Dir := fun ε => ![jetLift N (A 2) ε, jetLift N (A 4) ε]
  have hYA : AnalyticAt ℂ Y 0 := by
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k
    · exact p52_jetLift_analyticAt N (A 2) 0
    · exact p52_jetLift_analyticAt N (A 4) 0
  have hY0 : Y 0 = v := by
    funext k
    fin_cases k
    · exact (C_5_moser_stage_moving_point_v1.1 N (A 2)).trans (congrArg Prod.fst domF.2.2.1)
    · exact (C_5_moser_stage_moving_point_v1.1 N (A 4)).trans (congrArg Prod.snd domF.2.2.1)
  have hYmem : Y 0 ∈ finiteScalarDirectionDomain R := by
    rw [hY0]
    have hmem : (![residue N (A 2), residue N (A 4)] : K5Dir) ∈ finiteScalarDirectionDomain R :=
      domF.2.2.2
    have h2 : residue N (A 2) = p'.1 := congrArg Prod.fst domF.2.2.1
    have h4 : residue N (A 4) = p'.2 := congrArg Prod.snd domF.2.2.1
    rw [h2, h4] at hmem
    exact hmem
  have right := C_5_moser_trial_scalar_cech_v1.1 n (f j) (g j) op (hF.hol j) (hG.hol j)
    (lower j) Y hYA hYmem
  rw [hY0] at right
  have valF := C_5_moser_scalar_family_v1.2.2.2.2.1 (f i) p
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 (f i) op (hF.hol i) q source)
  have valG := C_5_moser_scalar_family_v1.2.2.2.2.1 (g i) p
    (C_5_moser_scalar_residue_v1.2.2.2.2.2.2.2.1 (g i) op (hG.hol i) q source)
  have gEval : finiteScalarEval (g j) (A 2) (A 4) = B 0 + B 2 * B 1 :=
    (congrArg₂ (finiteScalarEval (g j)) (angle 2 (Or.inl rfl)) (angle 4 (Or.inr rfl))).trans actG.2
  have image : (A 0 + A 2 * A 1) - (B 0 + B 2 * B 1) = f j v - g j v :=
    (congrArg₂ (· - ·) actF.2.symm gEval.symm).trans right
  have scalar : f j v - g j v =
      algebraMap ℂ (JetAlgebra N) (k5Multiplier i j z) * (f i q - g i q) := by
    apply image.symm.trans
    have transfer := left
    change (A 0 + A 2 * A 1) - (B 0 + B 2 * B 1) =
      algebraMap ℂ (JetAlgebra N) (k5Multiplier i j z) *
        ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1)) at transfer
    rw [valF, valG] at transfer
    exact transfer
  have unit : p1p1Mult 1 1 σ τ p * k5Multiplier i j z = 1 := by
    have h := p52_mult_cancel σ τ z domF.1
    rw [domF.2.1] at h
    exact h
  change p1p1Mult 1 1 σ τ p • (f j v - g j v) = f i q - g i q
  rw [scalar, Algebra.smul_def, ← mul_assoc, ← map_mul, unit, map_one, one_mul]

private theorem p52_highest_unique [ScalarUniqHyp T_5_jet_coeff_basic] [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_flat_reference_cover_v1] [ScalarUniqHyp T_5_moser_point_top_scalar_v1] [ScalarUniqHyp T_5_moser_scalar_family_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] [ScalarUniqHyp T_5_moser_trial_scalar_cech_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (n : ℕ) (C : GenerationStage (n + 1))
    (stage : IsFiniteContactStage C) (f g : FiniteScalarFamily (n + 1)) (x : MPt)
    (R : ℝ) (hr : 1 < R)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R)
    (hG : IsNormalizedFiniteScalarFamilyOn C g x R)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (lower : ∀ i q, q ∈ finiteScalarDirectionDomain R →
      restriction n (f i q) = restriction n (g i q)) :
    ∀ i q, q ∈ finiteScalarDirectionDomain R → f i q = g i q := by
  let N := n + 1
  let Q : ℂ × ℂ → K5Dir := fun p => ![p.1, p.2]
  let δ : P1P1Chart → ℂ × ℂ → ℂ := fun σ p => jetCoeff N (f σ.swap (Q p) - g σ.swap (Q p)) N
  have dQ : Differentiable ℂ Q := by
    apply differentiable_pi.mpr
    intro d
    fin_cases d
    · exact differentiable_fst
    · exact differentiable_snd
  have hol : IsP1P1Cochain0 R δ := by
    intro σ
    have localHol : DifferentiableOn ℂ (fun q => jetCoeff N (f σ.swap q - g σ.swap q) N)
        (finiteScalarDirectionDomain R) := by
      have eq : (fun q => jetCoeff N (f σ.swap q - g σ.swap q) N) =
          fun q => jetCoeff N (f σ.swap q) N - jetCoeff N (g σ.swap q) N := by
        funext q
        simp only [jetCoeff, map_sub, Polynomial.coeff_sub]
      rw [eq]
      exact (hF.hol σ.swap N).sub (hG.hol σ.swap N)
    exact localHol.comp dQ.differentiableOn (fun _ hp => C_5_moser_scalar_family_v1.2.1 hp)
  have sameDelta (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
      p1p1CechDelta0 1 1 δ σ τ p = p1p1CechDelta0 1 1 (fun _ _ => 0) σ τ p := by
    have eq := p52_highest_overlap n C stage f g x R hr hF hG flat lower σ τ p hp
    have h := congrArg (fun a => jetCoeff N a N) eq
    change jetCoeff N (p1p1Mult 1 1 σ τ p •
      (f τ.swap (Q (p1p1Coord σ τ p)) - g τ.swap (Q (p1p1Coord σ τ p)))) N = δ σ p at h
    rw [(C_5_jet_coeff_basic N).2.1] at h
    simp only [p1p1CechDelta0, p1p1Read, mul_zero, sub_zero]
    exact sub_eq_zero.mpr h
  have four := C_5_moser_scalar_family_v1.2.2.2.2.2.2 (hF.four.trans hG.four.symm)
  have zeroFour (a b : Bool) :
      δ (false, false) ((if a then 1 else 0), (if b then 1 else 0)) = 0 := by
    have same : f (false, false) (Q ((if a then 1 else 0), (if b then 1 else 0))) =
        g (false, false) (Q ((if a then 1 else 0), (if b then 1 else 0))) := four a b
    change jetCoeff N (f (false, false) _ - g (false, false) _) N = 0
    rw [same, sub_self]
    simp [jetCoeff]
  have shiftZero : scalarBaseShift (fun p => δ (false, false) p - 0) = 0 := by
    have h00 := zeroFour false false
    have h10 := zeroFour true false
    have h01 := zeroFour false true
    have h11 := zeroFour true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h10 h01 h11
    funext l
    rcases l with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [scalarBaseShift, generationEvaluation, h00, h10, h01, h11]
  have vanish (σ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1ChartDomain R) : δ σ p = 0 := by
    have h := C_5_moser_flat_reference_cover_v1.2.2.2.1 R hr δ (fun _ _ => 0) hol
      (fun _ => differentiableOn_const 0) sameDelta σ p hp
    rw [shiftZero] at h
    simpa [sourceFlatScalar] using h
  intro i q hq
  let p : ℂ × ℂ := (q 0, q 1)
  have pq : Q p = q := by funext d; fin_cases d <;> rfl
  have hp : p ∈ p1p1ChartDomain R := ⟨⟨hq.1, False.elim⟩, ⟨hq.2, False.elim⟩⟩
  have topSub : jetCoeff N (f i q - g i q) N = 0 := by
    have h := vanish i.swap p hp
    change jetCoeff N (f i.swap.swap (Q p) - g i.swap.swap (Q p)) N = 0 at h
    simpa only [pq, Prod.swap_swap] using h
  apply (C_5_jet_coeff_basic N).2.2.2.2.2
  intro k hk
  by_cases hkn : k ≤ n
  · have h1 := C_5_jet_coeff_truncate n N (Nat.le_succ n) (f i q) k
    have h2 := C_5_jet_coeff_truncate n N (Nat.le_succ n) (g i q) k
    simp only [ite_eq_left hkn] at h1 h2
    exact h1.symm.trans ((congrArg (fun a => jetCoeff n a k) (lower i q hq)).trans h2)
  · have hkN : k = N := by omega
    subst hkN
    have hsub : jetCoeff N (f i q - g i q) N = jetCoeff N (f i q) N - jetCoeff N (g i q) N := by
      simp only [jetCoeff, map_sub, Polynomial.coeff_sub]
    exact sub_eq_zero.mp (hsub.symm.trans topSub)

private theorem p52_unique_zero [ScalarUniqHyp T_5_jet_coeff_basic] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] (C : GenerationStage 0) (f g : FiniteScalarFamily 0)
    (x : MPt) (R : ℝ) (hr : 1 < R)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R)
    (hG : IsNormalizedFiniteScalarFamilyOn C g x R)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody 0 (C.point i j z) = k5Transition i j z) :
    ∀ i q, q ∈ finiteScalarDirectionDomain R → f i q = g i q := by
  let Cf : GenerationStage 0 := { C with graph := fun i _ => f i }
  let Cg : GenerationStage 0 := { C with graph := fun i _ => g i }
  have normalized (h : FiniteScalarFamily 0) (cert : IsNormalizedFiniteScalarFamilyOn C h x R) :
      generationEvaluation (fun q => residue 0 (h (false, false) q)) = x := by
    rw [← C_5_moser_scalar_residue_v1.2.2.2.2.2.2.1 0 (h (false, false)), cert.four]
    exact funext fun i => (residue 0).commutes (x i)
  have same := C_5_moser_scalar_residue_v1.2.2.2.2.1 Cf Cg x R hr
    (fun σ => hF.hol σ.swap) (fun σ => hG.hol σ.swap) flat flat hF.action hG.action
    (normalized f hF) (normalized g hG)
  intro i q hq
  let p : ℂ × ℂ := (q 0, q 1)
  have pq : (![q 0, q 1] : K5Dir) = q := by funext d; fin_cases d <;> rfl
  have inside : p ∈ p1p1ChartDomain R := ⟨⟨hq.1, False.elim⟩, ⟨hq.2, False.elim⟩⟩
  have eq := same i.swap p inside
  change residue 0 (f i.swap.swap ![q 0, q 1]) = residue 0 (g i.swap.swap ![q 0, q 1]) at eq
  rw [Prod.swap_swap, pq] at eq
  apply (C_5_jet_coeff_basic 0).2.2.2.2.2
  intro j hj
  have zero : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  have coeff (y : JetAlgebra 0) : jetCoeff 0 y 0 = residue 0 y := by
    rw [← C_5_moser_stage_moving_point_v1.1 0 y, jetCoeff, jetLift, Polynomial.coeff_zero_eq_eval_zero]
  rw [coeff, coeff, eq]

/-- Proposition 5.2 (Uniqueness on a single finite contact stage over `A_N`): given one finite
contact stage `C : GenerationStage N` with flat `ε = 0` residue and a point `x : MPt`, any two
normalized scalar families `f, g` on a direction cover of radius `R > 1` coincide identically
on `finiteScalarDirectionDomain R`. -/
private theorem prop52_normalized_scalar_unique [ScalarUniqHyp T_5_jet_coeff_basic] [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_flat_reference_cover_v1] [ScalarUniqHyp T_5_moser_point_top_scalar_v1] [ScalarUniqHyp T_5_moser_scalar_family_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] [ScalarUniqHyp T_5_moser_trial_scalar_cech_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (N : ℕ) (C : GenerationStage N)
    (good : IsFiniteContactStage C)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (x : MPt) (R : ℝ) (hr : 1 < R) (f g : FiniteScalarFamily N)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R)
    (hG : IsNormalizedFiniteScalarFamilyOn C g x R) :
    ∀ i q, q ∈ finiteScalarDirectionDomain R → f i q = g i q := by
  induction N with
  | zero => exact p52_unique_zero C f g x R hr hF hG flat
  | succ n ih =>
    let B := prop52LowerContact C
    have goodB := prop52_lowerContact_isFiniteContactStage C good
    have fb (i j : K5Chart) (z : P9Pt) (hz : z ∈ B.overlap i j) :
        stagePointJetBody n (B.point i j z) = k5Transition i j z :=
      (p52_reduced_body n (C.point i j z)).trans (flat i j z hz)
    have descend (u : FiniteScalarFamily (n + 1)) (hU : IsNormalizedFiniteScalarFamilyOn C u x R) :
        IsNormalizedFiniteScalarFamilyOn B (fun i q => restriction n (u i q)) x R :=
      prop52_normalized_scalar_restrict n C B good goodB (fun _ _ => Set.Subset.rfl)
        (fun _ _ _ _ _ => rfl) flat u x R hr hU
    have same := ih B goodB fb _ _ (descend f hF) (descend g hG)
    exact p52_highest_unique n C good f g x R hr hF hG flat same

/-- Uniqueness on the common direction domain `min R₁ R₂` for two normalized scalar families
defined on possibly different direction covers `R₁ > 1` and `R₂ > 1`. -/
private theorem prop52_normalized_scalar_unique_common [ScalarUniqHyp T_5_jet_coeff_basic] [ScalarUniqHyp T_5_jet_coeff_truncate] [ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1] [ScalarUniqHyp T_5_moser_flat_reference_cover_v1] [ScalarUniqHyp T_5_moser_lifted_correction_v1] [ScalarUniqHyp T_5_moser_point_top_scalar_v1] [ScalarUniqHyp T_5_moser_scalar_family_v1] [ScalarUniqHyp T_5_moser_scalar_residue_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] [ScalarUniqHyp T_5_moser_trial_scalar_cech_v1] [ScalarUniqHyp T_6_jet_trunc_lift] [ScalarUniqHyp T_6_jet_trunc_truncate] (N : ℕ) (C : GenerationStage N)
    (good : IsFiniteContactStage C)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (x : MPt) (R₁ R₂ : ℝ) (hR₁ : 1 < R₁) (hR₂ : 1 < R₂)
    (f g : FiniteScalarFamily N)
    (hF : IsNormalizedFiniteScalarFamilyOn C f x R₁)
    (hG : IsNormalizedFiniteScalarFamilyOn C g x R₂) :
    ∀ i q, q ∈ finiteScalarDirectionDomain (min R₁ R₂) → f i q = g i q := by
  let r := min R₁ R₂
  have hr : 1 < r := lt_min hR₁ hR₂
  have shrink {u : FiniteScalarFamily N} {W : ℝ} (hw : r ≤ W)
      (hU : IsNormalizedFiniteScalarFamilyOn C u x W) :
      IsNormalizedFiniteScalarFamilyOn C u x r := by
    rcases lt_or_eq_of_le hw with h | h
    · exact ⟨fun i m => (hU.hol i m).mono (C_5_moser_lifted_correction_v1.1 h.le),
        fun σ τ p hp => hU.action σ τ p (C_5_moser_lifted_correction_v1.2.1 hr h hp), hU.four⟩
    · exact h.symm ▸ hU
  exact prop52_normalized_scalar_unique N C good flat x r hr f g
    (shrink (min_le_left _ _) hF) (shrink (min_le_right _ _) hG)

private theorem p52_jetLift_algebraMap [ScalarUniqHyp T_5_jet_coeff_basic] (N : ℕ) (c ε : ℂ) :
    jetLift N (algebraMap ℂ (JetAlgebra N) c) ε = c := by
  have poly : coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c) = Polynomial.C c := by
    ext k
    change jetCoeff N (algebraMap ℂ (JetAlgebra N) c) k = _
    rw [(C_5_jet_coeff_basic N).2.2.2.1]
    simp [Polynomial.coeff_C]
  change (coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c)).eval ε = c
  rw [poly, Polynomial.eval_C]

/-- Base `A_0` flat seed on any finite contact stage `C : GenerationStage 0` whose transitions
are the flat `k5Transition`: gives joint holomorphy, four-evaluation normalization, and the
full five-coordinate graph action `HasFiniteScalarGraphAction`. -/
private theorem prop52_flat_normalized_seed [ScalarUniqHyp T_5_jet_coeff_basic] [ScalarUniqHyp T_5_moser_flat_reference_cover_v1] [ScalarUniqHyp T_5_moser_scalar_collar_support_v1] [ScalarUniqHyp T_5_moser_stage_moving_point_v1] [ScalarUniqHyp T_6_jet_trunc_residue] (C : GenerationStage 0) (good : IsFiniteContactStage C)
    (points : ∀ i j z, z ∈ C.overlap i j → ∀ q,
      C.point i j z q = algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q)) :
    let g : SpatialFiniteScalarFamily 0 :=
      fun i x q => algebraMap ℂ (JetAlgebra 0) (sourceFlatScalar i x q)
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      IsJointNormalizedFiniteScalarFamilyOn C g (ball (0 : MPt) δ) R ∧
      ∀ x ∈ ball (0 : MPt) δ, HasFiniteScalarGraphAction C (fun i => g i x) R := by
  intro g
  obtain ⟨δ, R, pos, big, keep⟩ := C_5_moser_scalar_collar_support_v1.2.1 C good
  have jhol : ∀ i, JetHolomorphicOn 0 (fun y : MPt × K5Dir => g i y.1 y.2)
      (ball (0 : MPt) δ ×ˢ finiteScalarDirectionDomain R) := by
    intro i m
    change DifferentiableOn ℂ (fun y : MPt × K5Dir =>
      jetCoeff 0 (algebraMap ℂ _ (sourceFlatScalar i y.1 y.2)) m) _
    simp only [(C_5_jet_coeff_basic 0).2.2.2.1]
    by_cases hm : m = 0
    · simp only [ite_eq_left hm]
      apply Differentiable.differentiableOn
      unfold sourceFlatScalar
      fun_prop
    · simp only [ite_eq_right hm]
      exact differentiableOn_const (0 : ℂ)
  have rv (v : JetAlgebra 0) : jetCoeff 0 v 0 = residue 0 v := by
    rw [← C_5_moser_stage_moving_point_v1.1 0 v, jetCoeff, jetLift, Polynomial.coeff_zero_eq_eval_zero]
  have inj : Function.Injective (residue 0) := by
    intro v w eq
    apply (C_5_jet_coeff_basic 0).2.2.2.2.2
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simpa only [rv] using eq
  have norm (x : MPt) (hx : x ∈ ball (0 : MPt) δ) :
      IsNormalizedFiniteScalarFamilyOn C (fun i => g i x) x R := by
    let f : FiniteScalarFamily 0 := fun i q => g i x q
    refine ⟨?_, ?_, ?_⟩
    · intro i m
      change DifferentiableOn ℂ (fun q =>
        jetCoeff 0 (algebraMap ℂ _ (sourceFlatScalar i x q)) m) _
      simp only [(C_5_jet_coeff_basic 0).2.2.2.1]
      by_cases hm : m = 0
      · simp only [ite_eq_left hm]
        apply Differentiable.differentiableOn
        unfold sourceFlatScalar
        fun_prop
      · simp only [ite_eq_right hm]
        exact differentiableOn_const (0 : ℂ)
    · intro σ τ u hu
      let v := p1p1Coord σ τ u
      let z := flatScalarReferencePoint σ x u
      let Z := finiteScalarFamilyGraphPoint (f σ.swap) u
      let W := stagePointJetEval 0 (C.point σ.swap τ.swap) Z
      have src : stagePointJetBody 0 Z = z := by
        funext d
        change residue 0 (jetTrunc 0 _) = _
        rw [C_6_jet_trunc_residue]
        simp only [f, g, C_5_moser_stage_moving_point_v1.1, AlgHom.commutes]
        rfl
      have hz := (keep σ τ x hx u hu).1
      have target : stagePointJetBody 0 W = flatScalarReferencePoint τ x v := by
        rw [C_5_moser_stage_moving_point_v1.2.2.1, src]
        refine Eq.trans ?_ (C_5_moser_flat_reference_cover_v1.2.2.1 σ τ x u
          (C_5_moser_flat_reference_cover_v1.2.1 big σ τ x u hu))
        funext d
        change residue 0 (C.point σ.swap τ.swap z d) = _
        rw [points σ.swap τ.swap z hz d]
        exact (residue 0).commutes _
      refine ⟨src.symm ▸ hz, inj ?_⟩
      change residue 0 (finiteScalarEval (f τ.swap) (W 2) (W 4)) = residue 0 (W 0 + W 2 * W 1)
      unfold finiteScalarEval
      rw [C_6_jet_trunc_residue]
      simp only [C_5_moser_stage_moving_point_v1.1, f, g, AlgHom.commutes, map_add, map_mul]
      change sourceFlatScalar τ.swap x ![stagePointJetBody 0 W 2, stagePointJetBody 0 W 4] =
        stagePointJetBody 0 W 0 + stagePointJetBody 0 W 2 * stagePointJetBody 0 W 1
      rw [target]
      simp [flatScalarReferencePoint, k5Jet1]
    · funext l
      obtain ⟨b, c⟩ := l
      fin_cases b <;> fin_cases c <;>
        simp [g, finiteScalarFourEvaluation, sourceFlatScalar, p1Hat, p1Other, map_add, map_mul]
      all_goals ring
  refine ⟨δ, R, pos, big, ⟨jhol, norm⟩, ?_⟩
  intro x hx σ τ u hu
  let F := finiteTrialScalarOfLower (fun i => g i x)
  have hF (i : K5Chart) (e : ℂ) (q : K5Dir) : F i (e, q) = sourceFlatScalar i x q :=
    p52_jetLift_algebraMap 0 (sourceFlatScalar i x q) e
  have hG (e : ℂ) : finiteTrialScalarGraph F σ.swap (e, trialDirection u) =
      flatScalarReferencePoint σ x u := by
    unfold finiteTrialScalarGraph flatScalarReferencePoint trialDirection
    simp only [hF]
  have hz : flatScalarReferencePoint σ x u ∈ C.overlap σ.swap τ.swap := (keep σ τ x hx u hu).1
  have hImg (e : ℂ) : finiteTrialScalarImage C F σ.swap τ.swap (e, trialDirection u) =
      flatScalarReferencePoint τ x (p1p1Coord σ τ u) := by
    funext d
    unfold finiteTrialScalarImage finiteProjectionPolynomial
    rw [hG e, points σ.swap τ.swap _ hz d, p52_jetLift_algebraMap]
    exact congrFun (C_5_moser_flat_reference_cover_v1.2.2.1 σ τ x u
      (C_5_moser_flat_reference_cover_v1.2.1 big σ τ x u hu)) d
  have hTgt (e : ℂ) : finiteTrialScalarTarget C F σ.swap τ.swap (e, trialDirection u) =
      flatScalarReferencePoint τ x (p1p1Coord σ τ u) := by
    unfold finiteTrialScalarTarget finiteTrialScalarGraph
    rw [hImg e]
    have hq : k5GraphQ (flatScalarReferencePoint τ x (p1p1Coord σ τ u)) =
        ![(p1p1Coord σ τ u).1, (p1p1Coord σ τ u).2] := by
      unfold k5GraphQ flatScalarReferencePoint k5Jet1
      funext k
      fin_cases k <;> rfl
    rw [hq]
    simp only [hF]
    rfl
  funext d
  change jetTrunc 0 (fun ε => finiteTrialScalarImage C F σ.swap τ.swap (ε, trialDirection u) d) =
    jetTrunc 0 (fun ε => finiteTrialScalarTarget C F σ.swap τ.swap (ε, trialDirection u) d)
  simp_rw [hImg, hTgt]



@[expose] public section

theorem S_5_2_scalar_uniqueness_v1_v1
    (h_1 : T_5_jet_coeff_basic)
    (h_2 : T_5_jet_coeff_truncate)
    (h_3 : T_5_moser_adjacent_point_restriction_v1)
    (h_4 : T_5_moser_flat_reference_cover_v1)
    (h_5 : T_5_moser_lifted_correction_v1)
    (h_6 : T_5_moser_point_top_scalar_v1)
    (h_7 : T_5_moser_scalar_collar_support_v1)
    (h_8 : T_5_moser_scalar_family_v1)
    (h_9 : T_5_moser_scalar_residue_v1)
    (h_10 : T_5_moser_stage_moving_point_v1)
    (h_11 : T_5_moser_trial_scalar_cech_v1)
    (h_12 : T_6_jet_trunc_lift)
    (h_13 : T_6_jet_trunc_residue)
    (h_14 : T_6_jet_trunc_truncate) :
    T_5_2_scalar_uniqueness_v1 := by
  have : ScalarUniqHyp T_5_jet_coeff_basic := ⟨h_1⟩
  have : ScalarUniqHyp T_5_jet_coeff_truncate := ⟨h_2⟩
  have : ScalarUniqHyp T_5_moser_adjacent_point_restriction_v1 := ⟨h_3⟩
  have : ScalarUniqHyp T_5_moser_flat_reference_cover_v1 := ⟨h_4⟩
  have : ScalarUniqHyp T_5_moser_lifted_correction_v1 := ⟨h_5⟩
  have : ScalarUniqHyp T_5_moser_point_top_scalar_v1 := ⟨h_6⟩
  have : ScalarUniqHyp T_5_moser_scalar_collar_support_v1 := ⟨h_7⟩
  have : ScalarUniqHyp T_5_moser_scalar_family_v1 := ⟨h_8⟩
  have : ScalarUniqHyp T_5_moser_scalar_residue_v1 := ⟨h_9⟩
  have : ScalarUniqHyp T_5_moser_stage_moving_point_v1 := ⟨h_10⟩
  have : ScalarUniqHyp T_5_moser_trial_scalar_cech_v1 := ⟨h_11⟩
  have : ScalarUniqHyp T_6_jet_trunc_lift := ⟨h_12⟩
  have : ScalarUniqHyp T_6_jet_trunc_residue := ⟨h_13⟩
  have : ScalarUniqHyp T_6_jet_trunc_truncate := ⟨h_14⟩
  exact ⟨prop52_lowerContact_isFiniteContactStage, prop52_normalized_scalar_unique_common,
    prop52_flat_normalized_seed⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
