module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_point_top_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_highest_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

private theorem moserPointTop_liftSum (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), jetCoeff N a k * ε ^ k := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserPointTop_curve_analytic (N : ℕ) (Z : Fin 5 → JetAlgebra N) :
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 := by
  apply analyticAt_pi_iff.mpr
  intro d
  unfold jetLift
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem moserPointTop_trunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private theorem moserPointTop_coeff_zero (movingPt : T_5_moser_stage_moving_point_v1)
    (N : ℕ) (a : JetAlgebra N) :
    jetCoeff N a 0 = residue N a := by
  rw [← movingPt.1 N a, jetCoeff, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem moserPointTop_truncSub (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (a b : ℂ → ℂ) (aA : AnalyticAt ℂ a 0) (aB : AnalyticAt ℂ b 0) :
    jetTrunc N (fun ε => a ε - b ε) = jetTrunc N a - jetTrunc N b := by
  have minus := ringJet N (fun _ => (-1 : ℂ)) b analyticAt_const aB
  have neg : jetTrunc N (fun ε => -b ε) = -jetTrunc N b := by
    simpa only [minus.2.2, map_neg, map_one, neg_one_mul] using minus.2.1
  simp only [sub_eq_add_neg]
  rw [(ringJet N a (fun ε => -b ε) aA aB.fun_neg).1, neg]

private theorem moserPointTop_projPoly_analytic
    (osgood : T_holo_osgood) (N : ℕ) (f : P9Pt → JetAlgebra N)
    {U : Set P9Pt} (openU : IsOpen U) (hol : JetHolomorphicOn N f U)
    (z₀ : P9Pt) (hz : z₀ ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × P9Pt => jetLift N (f w.2) w.1) (0, z₀) := by
  have eq : (fun w : ℂ × P9Pt => jetLift N (f w.2) w.1) =
      fun w => ∑ k ∈ Finset.range (N + 1), jetCoeff N (f w.2) k * w.1 ^ k :=
    funext fun w => moserPointTop_liftSum N (f w.2) w.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  have ac : AnalyticAt ℂ (fun z => jetCoeff N (f z) k) z₀ :=
    osgood P9Pt U (fun z => jetCoeff N (f z) k) openU (hol k) z₀ hz
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × P9Pt → P9Pt)) ac analyticAt_snd rfl).fun_mul
    (analyticAt_fst.pow k)

private theorem moserPointTop_difference_at_top
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (highestMul : T_5_jet_highest_mul) (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1))
    (d : Fin 5) {U : Set P9Pt} (openU : IsOpen U)
    (hol : JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (Z W : Fin 5 → JetAlgebra (n + 1)) (retained : stagePointJetBody (n + 1) Z ∈ U)
    (lower : ∀ s, restriction n (Z s) = restriction n (W s)) :
    stagePointJetEval (n + 1) f Z d - stagePointJetEval (n + 1) f W d =
      jetTrunc (n + 1) (fun ε =>
        residue (n + 1) (f (fun s => jetLift (n + 1) (Z s) ε) d) -
          residue (n + 1) (f (fun s => jetLift (n + 1) (W s) ε) d)) := by
  let X := fun ε : ℂ => fun s => jetLift (n + 1) (Z s) ε
  let Y := fun ε : ℂ => fun s => jetLift (n + 1) (W s) ε
  let c := fun (k : ℕ) (w : P9Pt) => jetCoeff (n + 1) (f w d) k
  let T := fun w : ℂ × P9Pt => ∑ k ∈ Finset.range (n + 1), c (k + 1) w.2 * w.1 ^ k
  have split (w : ℂ × P9Pt) : jetLift (n + 1) (f w.2 d) w.1 = c 0 w.2 + w.1 * T w := by
    rw [moserPointTop_liftSum, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, T, Finset.mul_sum]
    rw [add_comm]
    apply congrArg (fun b : ℂ => c 0 w.2 + b)
    apply Finset.sum_congr rfl
    intro k _
    change c (k + 1) w.2 * w.1 ^ (k + 1) = w.1 * (c (k + 1) w.2 * w.1 ^ k)
    rw [pow_succ]
    ac_rfl
  have aX : AnalyticAt ℂ X 0 := moserPointTop_curve_analytic (n + 1) Z
  have aY : AnalyticAt ℂ Y 0 := moserPointTop_curve_analytic (n + 1) W
  have jX (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a :=
    (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))
  have jXY : jetTruncVec n X = jetTruncVec n Y := by
    funext s
    exact (jX (Z s)).trans ((lower s).trans (jX (W s)).symm)
  have xy0 : X 0 = Y 0 := by
    funext s
    exact (res n (fun ε => X ε s)).symm.trans
      ((congrArg (residue n) (congrFun jXY s)).trans (res n (fun ε => Y ε s)))
  have x0 : X 0 = stagePointJetBody (n + 1) Z :=
    funext fun s => movingPt.1 (n + 1) (Z s)
  have xU : X 0 ∈ U := x0.symm ▸ retained
  have aC (k : ℕ) : AnalyticAt ℂ (c k) (X 0) := osgood P9Pt U (c k) openU (hol k) _ xU
  have aT : AnalyticAt ℂ T (0, X 0) := by
    apply Finset.analyticAt_fun_sum
    intro k _
    have projected : AnalyticAt ℂ (fun w : ℂ × P9Pt => c (k + 1) w.2) (0, X 0) :=
      AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × P9Pt → P9Pt)) (aC (k + 1)) analyticAt_snd rfl
    exact projected.fun_mul (analyticAt_fst.pow k)
  have aTX : AnalyticAt ℂ (fun ε => T (ε, X ε)) 0 :=
    AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, X ε)) aT (analyticAt_id.prod aX) rfl
  have aTY : AnalyticAt ℂ (fun ε => T (ε, Y ε)) 0 :=
    AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, Y ε)) aT (analyticAt_id.prod aY)
      (congrArg (fun v : P9Pt => ((0 : ℂ), v)) xy0.symm)
  have positive := compInner (Fin 5) n T X Y aX aY aT jXY
  let A := jetTrunc (n + 1) (fun ε => T (ε, X ε))
  let B := jetTrunc (n + 1) (fun ε => T (ε, Y ε))
  let E := jetTrunc (n + 1) (fun ε => ε)
  have top : A - B ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (A - B) = 0
    rw [map_sub, reduce n (n + 1) (Nat.le_succ n), reduce n (n + 1) (Nat.le_succ n), positive, sub_self]
  have samePositive : E * A = E * B := by
    have h := (highestMul n).2.1 E (A - B) top
    have e0 : residue (n + 1) E = 0 := res (n + 1) (fun ε => ε)
    rw [e0, zero_smul, mul_sub] at h
    exact sub_eq_zero.mp h
  have aCX : AnalyticAt ℂ (fun ε => c 0 (X ε)) 0 :=
    AnalyticAt.comp_of_eq (f := X) (aC 0) aX rfl
  have aCY : AnalyticAt ℂ (fun ε => c 0 (Y ε)) 0 :=
    AnalyticAt.comp_of_eq (f := Y) (aC 0) aY xy0.symm
  have eval (V : ℂ → P9Pt) (aCV : AnalyticAt ℂ (fun ε => c 0 (V ε)) 0)
      (aTV : AnalyticAt ℂ (fun ε => T (ε, V ε)) 0) :
      jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (V ε) d) ε) =
        jetTrunc (n + 1) (fun ε => c 0 (V ε)) + E * jetTrunc (n + 1) (fun ε => T (ε, V ε)) := by
    have splitV : (fun ε => jetLift (n + 1) (f (V ε) d) ε) =
        (fun ε => c 0 (V ε) + ε * T (ε, V ε)) :=
      funext fun ε => split (ε, V ε)
    have product : AnalyticAt ℂ (fun ε => ε * T (ε, V ε)) 0 := analyticAt_id.fun_mul aTV
    rw [splitV, (ringJet (n + 1) _ _ aCV product).1,
      (ringJet (n + 1) (fun ε => ε) _ analyticAt_id aTV).2.1]
  change jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (X ε) d) ε) -
      jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (Y ε) d) ε) = _
  rw [eval X aCX aTX, eval Y aCY aTY]
  change (jetTrunc (n + 1) (fun ε => c 0 (X ε)) + E * A) -
      (jetTrunc (n + 1) (fun ε => c 0 (Y ε)) + E * B) = _
  rw [samePositive]
  calc
    _ = jetTrunc (n + 1) (fun ε => c 0 (X ε)) - jetTrunc (n + 1) (fun ε => c 0 (Y ε)) := by abel
    _ = _ := by
      simpa only [c, moserPointTop_coeff_zero movingPt] using (moserPointTop_truncSub ringJet (n + 1)
        (fun ε => c 0 (X ε)) (fun ε => c 0 (Y ε)) aCX aCY).symm

private theorem moserPointTop_lower_eq
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (d : Fin 5)
    {U : Set P9Pt} (openU : IsOpen U) (hol : JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (Z W : Fin 5 → JetAlgebra (n + 1)) (retained : stagePointJetBody (n + 1) Z ∈ U)
    (lower : ∀ s, restriction n (Z s) = restriction n (W s)) :
    restriction n (stagePointJetEval (n + 1) f Z d) = restriction n (stagePointJetEval (n + 1) f W d) := by
  let X := fun ε : ℂ => fun s => jetLift (n + 1) (Z s) ε
  let Y := fun ε : ℂ => fun s => jetLift (n + 1) (W s) ε
  let F := fun w : ℂ × P9Pt => jetLift (n + 1) (f w.2 d) w.1
  have aX : AnalyticAt ℂ X 0 := moserPointTop_curve_analytic (n + 1) Z
  have aY : AnalyticAt ℂ Y 0 := moserPointTop_curve_analytic (n + 1) W
  have x0 : X 0 = stagePointJetBody (n + 1) Z :=
    funext fun s => movingPt.1 (n + 1) (Z s)
  have aF : AnalyticAt ℂ F (0, X 0) :=
    moserPointTop_projPoly_analytic osgood (n + 1) (fun z => f z d) openU hol (X 0) (x0.symm ▸ retained)
  have jX (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a :=
    (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))
  have jXY : jetTruncVec n X = jetTruncVec n Y := by
    funext s
    exact (jX (Z s)).trans ((lower s).trans (jX (W s)).symm)
  have eq := compInner (Fin 5) n F X Y aX aY aF jXY
  exact (reduce n (n + 1) (Nat.le_succ n) _).trans (eq.trans (reduce n (n + 1) (Nat.le_succ n) _).symm)

private theorem moserPointTop_angleFlat_congr (i j : K5Chart) (v w : P9Pt)
    (angle2 : v 2 = w 2) (angle4 : v 4 = w 4) (d : Fin 5) (angle : d = 2 ∨ d = 4) :
    k5Transition i j v d = k5Transition i j w d := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, e⟩
  rcases angle with rfl | rfl <;> by_cases hπ : a = c <;> by_cases hκ : b = e <;>
    simp [k5Transition, k5FlipPi, k5FlipKappa, hπ, hκ, angle2, angle4]

private theorem moserPointTop_angle_of_low_and_flat
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (highestMul : T_5_jet_highest_mul) (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1))
    (i j : K5Chart) (d : Fin 5) (angle : d = 2 ∨ d = 4) {U : Set P9Pt} (openU : IsOpen U)
    (hol : JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (flatRead : ∀ z ∈ U, residue (n + 1) (f z d) = k5Transition i j z d)
    (Z W : Fin 5 → JetAlgebra (n + 1)) (retained : stagePointJetBody (n + 1) Z ∈ U)
    (lower : ∀ s, restriction n (Z s) = restriction n (W s))
    (angle2 : Z 2 = W 2) (angle4 : Z 4 = W 4) :
    stagePointJetEval (n + 1) f Z d = stagePointJetEval (n + 1) f W d := by
  let X := fun ε : ℂ => fun s => jetLift (n + 1) (Z s) ε
  let Y := fun ε : ℂ => fun s => jetLift (n + 1) (W s) ε
  let c := fun (k : ℕ) (w : P9Pt) => jetCoeff (n + 1) (f w d) k
  let T := fun w : ℂ × P9Pt => ∑ k ∈ Finset.range (n + 1), c (k + 1) w.2 * w.1 ^ k
  have split (w : ℂ × P9Pt) : jetLift (n + 1) (f w.2 d) w.1 = c 0 w.2 + w.1 * T w := by
    rw [moserPointTop_liftSum, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, T, Finset.mul_sum]
    rw [add_comm]
    apply congrArg (fun b : ℂ => c 0 w.2 + b)
    apply Finset.sum_congr rfl
    intro k _
    change c (k + 1) w.2 * w.1 ^ (k + 1) = w.1 * (c (k + 1) w.2 * w.1 ^ k)
    rw [pow_succ]
    ac_rfl
  have aX : AnalyticAt ℂ X 0 := moserPointTop_curve_analytic (n + 1) Z
  have aY : AnalyticAt ℂ Y 0 := moserPointTop_curve_analytic (n + 1) W
  have jX (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a :=
    (reduce n (n + 1) (Nat.le_succ n) _).symm.trans (congrArg (restriction n) (liftJet (n + 1) a))
  have jXY : jetTruncVec n X = jetTruncVec n Y := by
    funext s
    exact (jX (Z s)).trans ((lower s).trans (jX (W s)).symm)
  have xy0 : X 0 = Y 0 := by
    funext s
    exact (res n (fun ε => X ε s)).symm.trans
      ((congrArg (residue n) (congrFun jXY s)).trans (res n (fun ε => Y ε s)))
  have x0 : X 0 = stagePointJetBody (n + 1) Z :=
    funext fun s => movingPt.1 (n + 1) (Z s)
  have xU : X 0 ∈ U := x0.symm ▸ retained
  have yU : Y 0 ∈ U := xy0 ▸ xU
  have aC (k : ℕ) : AnalyticAt ℂ (c k) (X 0) := osgood P9Pt U (c k) openU (hol k) _ xU
  have aT : AnalyticAt ℂ T (0, X 0) := by
    apply Finset.analyticAt_fun_sum
    intro k _
    have projected : AnalyticAt ℂ (fun w : ℂ × P9Pt => c (k + 1) w.2) (0, X 0) :=
      AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × P9Pt → P9Pt)) (aC (k + 1)) analyticAt_snd rfl
    exact projected.fun_mul (analyticAt_fst.pow k)
  have aTX : AnalyticAt ℂ (fun ε => T (ε, X ε)) 0 :=
    AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, X ε)) aT (analyticAt_id.prod aX) rfl
  have aTY : AnalyticAt ℂ (fun ε => T (ε, Y ε)) 0 :=
    AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, Y ε)) aT (analyticAt_id.prod aY)
      (congrArg (fun v : P9Pt => ((0 : ℂ), v)) xy0.symm)
  have positive := compInner (Fin 5) n T X Y aX aY aT jXY
  let A := jetTrunc (n + 1) (fun ε => T (ε, X ε))
  let B := jetTrunc (n + 1) (fun ε => T (ε, Y ε))
  let E := jetTrunc (n + 1) (fun ε => ε)
  have top : A - B ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (A - B) = 0
    rw [map_sub, reduce n (n + 1) (Nat.le_succ n), reduce n (n + 1) (Nat.le_succ n), positive, sub_self]
  have samePositive : E * A = E * B := by
    have h := (highestMul n).2.1 E (A - B) top
    have e0 : residue (n + 1) E = 0 := res (n + 1) (fun ε => ε)
    rw [e0, zero_smul, mul_sub] at h
    exact sub_eq_zero.mp h
  have nearX : ∀ᶠ ε in 𝓝 0, X ε ∈ U :=
    aX.continuousAt.tendsto.eventually (openU.mem_nhds xU)
  have nearY : ∀ᶠ ε in 𝓝 0, Y ε ∈ U :=
    aY.continuousAt.tendsto.eventually (openU.mem_nhds yU)
  have sameZero : jetTrunc (n + 1) (fun ε => c 0 (X ε)) = jetTrunc (n + 1) (fun ε => c 0 (Y ε)) := by
    apply moserPointTop_trunc_congr
    filter_upwards [nearX, nearY] with ε hx hy
    have read (w : P9Pt) (hw : w ∈ U) : c 0 w = k5Transition i j w d :=
      (moserPointTop_coeff_zero movingPt (n + 1) (f w d)).trans (flatRead w hw)
    rw [read _ hx, read _ hy]
    exact moserPointTop_angleFlat_congr i j (X ε) (Y ε)
      (congrArg (fun u => jetLift (n + 1) u ε) angle2)
      (congrArg (fun u => jetLift (n + 1) u ε) angle4) d angle
  have aCX : AnalyticAt ℂ (fun ε => c 0 (X ε)) 0 :=
    AnalyticAt.comp_of_eq (f := X) (aC 0) aX rfl
  have aCY : AnalyticAt ℂ (fun ε => c 0 (Y ε)) 0 :=
    AnalyticAt.comp_of_eq (f := Y) (aC 0) aY xy0.symm
  have eval (V : ℂ → P9Pt) (aCV : AnalyticAt ℂ (fun ε => c 0 (V ε)) 0)
      (aTV : AnalyticAt ℂ (fun ε => T (ε, V ε)) 0) :
      jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (V ε) d) ε) =
        jetTrunc (n + 1) (fun ε => c 0 (V ε)) + E * jetTrunc (n + 1) (fun ε => T (ε, V ε)) := by
    have splitV : (fun ε => jetLift (n + 1) (f (V ε) d) ε) =
        (fun ε => c 0 (V ε) + ε * T (ε, V ε)) :=
      funext fun ε => split (ε, V ε)
    have product : AnalyticAt ℂ (fun ε => ε * T (ε, V ε)) 0 := analyticAt_id.fun_mul aTV
    rw [splitV, (ringJet (n + 1) _ _ aCV product).1,
      (ringJet (n + 1) (fun ε => ε) _ analyticAt_id aTV).2.1]
  change jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (X ε) d) ε) =
    jetTrunc (n + 1) (fun ε => jetLift (n + 1) (f (Y ε) d) ε)
  exact (eval X aCX aTX).trans ((congrArg₂ (· + ·) sameZero samePositive).trans (eval Y aCY aTY).symm)

private theorem moserPointTop_flatRows (i j : K5Chart) (z : P9Pt) (ok : z ∈ k5Overlap i j) :
    let w := k5Transition i j z
    w 2 = (if i.2 = j.2 then z 2 else (z 2)⁻¹) ∧
      k5GraphU w = k5Multiplier i j z * k5GraphU z := by
  intro w
  obtain ⟨a, b⟩ := ok
  by_cases a₀ : i.1 = j.1 <;> by_cases b₀ : i.2 = j.2 <;>
    simp [w, k5Transition, k5FlipPi, k5FlipKappa, k5GraphU, k5Multiplier, a₀, b₀] at *
  all_goals field_simp [*]
  all_goals ring

private theorem moserPointTop_moving_highest_transfer
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (highestMul : T_5_jet_highest_mul) (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (i j : K5Chart)
    {U : Set P9Pt} (openU : IsOpen U)
    (hol : ∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (flat : ∀ z ∈ U, stagePointJetBody (n + 1) (f z) = k5Transition i j z)
    (Z W : Fin 5 → JetAlgebra (n + 1))
    (retained : stagePointJetBody (n + 1) Z ∈ U)
    (regular : stagePointJetBody (n + 1) Z ∈ k5Overlap i j)
    (lower : ∀ s, restriction n (Z s) = restriction n (W s))
    (same₂ : Z 2 = W 2) (same₄ : Z 4 = W 4) :
    let Y := stagePointJetEval (n + 1) f Z
    let Y' := stagePointJetEval (n + 1) f W
    (Y 0 + Y 2 * Y 1) - (Y' 0 + Y' 2 * Y' 1) =
      algebraMap ℂ (JetAlgebra (n + 1))
          (k5Multiplier i j (stagePointJetBody (n + 1) Z)) *
        ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1)) := by
  intro M M'
  let N := n + 1
  let X := fun ε : ℂ => fun d => jetLift N (Z d) ε
  let Y := fun ε : ℂ => fun d => jetLift N (W d) ε
  let z := stagePointJetBody N Z
  let m := fun ε => k5Multiplier i j (X ε)
  let ρ := fun ε => if i.2 = j.2 then X ε 2 else (X ε 2)⁻¹
  have xZero : X 0 = z := funext fun d => movingPt.1 N (Z d)
  have x2 (ε : ℂ) : X ε 2 = Y ε 2 := congrArg (fun v => jetLift N v ε) same₂
  have x4 (ε : ℂ) : X ε 4 = Y ε 4 := congrArg (fun v => jetLift N v ε) same₄
  have lowResidue (a : JetAlgebra N) : residue n (restriction n a) = residue N a := by
    have eq : (residue n).comp (restriction n) = residue N := by
      apply AdjoinRoot.algHom_ext
      change residue n (restriction n (parameter N)) = residue N (parameter N)
      simp only [N, restriction_parameter, residue_parameter]
    exact DFunLike.congr_fun eq a
  have yZero : Y 0 = z := by
    funext d
    exact (movingPt.1 N (W d)).trans ((lowResidue _).symm.trans
      ((congrArg (residue n) (lower d).symm).trans (lowResidue (Z d))))
  have aX : AnalyticAt ℂ X 0 := moserPointTop_curve_analytic N Z
  have aY : AnalyticAt ℂ Y 0 := moserPointTop_curve_analytic N W
  have nearX : ∀ᶠ ε in 𝓝 0, X ε ∈ U :=
    aX.continuousAt.tendsto.eventually (openU.mem_nhds (xZero.symm ▸ retained))
  have nearY : ∀ᶠ ε in 𝓝 0, Y ε ∈ U :=
    aY.continuousAt.tendsto.eventually (openU.mem_nhds (yZero.symm ▸ retained))
  have nonzeroAtBody (d : Fin 5) (hd : z d ≠ 0) : X 0 d ≠ 0 := by rwa [xZero]
  have nearNonzero (d : Fin 5) (hd : z d ≠ 0) : ∀ᶠ ε in 𝓝 0, X ε d ≠ 0 :=
    ((analyticAt_pi_iff.mp aX) d).continuousAt.eventually_ne (nonzeroAtBody d hd)
  have nearFlip (d : Fin 5) (a b : Bool) (h : a ≠ b → z d ≠ 0) :
      ∀ᶠ ε in 𝓝 0, a ≠ b → X ε d ≠ 0 := by
    by_cases ab : a = b
    · exact Filter.Eventually.of_forall (fun _ hab => (hab ab).elim)
    · filter_upwards [nearNonzero d (h ab)] with ε he _
      exact he
  have nearRegular : ∀ᶠ ε in 𝓝 0, X ε ∈ k5Overlap i j := by
    filter_upwards [nearFlip 4 i.1 j.1 regular.1, nearFlip 2 i.2 j.2 regular.2] with ε h4 h2
    exact ⟨h4, h2⟩
  have analyticFactor (d : Fin 5) (a b : Bool) (c : ℂ) (h : a ≠ b → z d ≠ 0) :
      AnalyticAt ℂ (fun ε => if a = b then c else (X ε d)⁻¹) 0 := by
    by_cases ab : a = b
    · simp only [ite_eq_left ab]
      exact analyticAt_const
    · simp only [ite_eq_right ab]
      exact ((analyticAt_pi_iff.mp aX) d).inv (nonzeroAtBody d (h ab))
  have arho : AnalyticAt ℂ ρ 0 := by
    by_cases same : i.2 = j.2
    · simpa only [ρ, ite_eq_left same] using (analyticAt_pi_iff.mp aX) 2
    · simp only [ρ, ite_eq_right same]
      exact ((analyticAt_pi_iff.mp aX) 2).inv (nonzeroAtBody 2 (regular.2 same))
  have am : AnalyticAt ℂ m 0 := (analyticFactor 4 i.1 j.1 1 regular.1).fun_mul
    (analyticFactor 2 i.2 j.2 1 regular.2)
  have angleRead : M 2 = M' 2 :=
    moserPointTop_angle_of_low_and_flat osgood compInner liftJet reduce res ringJet highestMul movingPt
      n f i j 2 (Or.inl rfl) openU (hol 2) (fun v hv => congrFun (flat v hv) 2) Z W retained lower
      same₂ same₄
  have moved := movingPt.2.2.1 N f Z
  have rho : residue N (M 2) = ρ 0 := by
    have read := congrFun (moved.trans (flat z retained)) 2
    change residue N (M 2) = k5Transition i j z 2 at read
    exact read.trans ((moserPointTop_flatRows i j z regular).1.trans (by simp only [ρ, xZero]))
  let D := fun (d : Fin 5) (ε : ℂ) => residue N (f (X ε) d) - residue N (f (Y ε) d)
  have diff (d : Fin 5) := moserPointTop_difference_at_top osgood compInner liftJet reduce res ringJet
      highestMul movingPt n f d openU (hol d) Z W retained lower
  have agree := moserPointTop_lower_eq osgood compInner liftJet reduce movingPt n f 1 openU
    (hol 1) Z W retained lower
  have top : M 1 - M' 1 ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (M 1 - M' 1) = 0
    rw [map_sub, agree, sub_self]
  have eval (d : Fin 5) : M d - M' d = jetTrunc N (D d) := diff d
  have analyticD (d : Fin 5) : AnalyticAt ℂ (D d) 0 := by
    have an : AnalyticAt ℂ (fun v => residue N (f v d)) z := by
      simpa only [moserPointTop_coeff_zero movingPt] using
        osgood P9Pt U (fun v => jetCoeff N (f v d) 0) openU (hol d 0) z retained
    exact (AnalyticAt.comp_of_eq (f := X) an aX xZero).fun_sub
      (AnalyticAt.comp_of_eq (f := Y) an aY yZero)
  let s := fun ε => k5GraphU (X ε)
  let t := fun ε => k5GraphU (Y ε)
  have fixed : (fun ε => D 0 ε + ρ ε * D 1 ε) =ᶠ[𝓝 0] (fun ε => m ε * (s ε - t ε)) := by
    filter_upwards [nearX, nearY, nearRegular] with ε hX hY regularX
    have regularY : Y ε ∈ k5Overlap i j :=
      ⟨fun h => x4 ε ▸ regularX.1 h, fun h => x2 ε ▸ regularX.2 h⟩
    have value (v : P9Pt) (hv : v ∈ U) (d : Fin 5) :
        residue N (f v d) = k5Transition i j v d := congrFun (flat v hv) d
    change (residue N (f (X ε) 0) - residue N (f (Y ε) 0)) +
      ρ ε * (residue N (f (X ε) 1) - residue N (f (Y ε) 1)) = _
    rw [value (X ε) hX 0, value (Y ε) hY 0, value (X ε) hX 1, value (Y ε) hY 1]
    obtain ⟨angleX, scalarX⟩ := moserPointTop_flatRows i j (X ε) regularX
    obtain ⟨angleY, scalarY⟩ := moserPointTop_flatRows i j (Y ε) regularY
    have yAngle : k5Transition i j (Y ε) 2 = ρ ε :=
      angleY.trans (by simp only [ρ, x2 ε])
    have yFactor : k5Multiplier i j (Y ε) = m ε := by simp only [m, k5Multiplier, x2 ε, x4 ε]
    change k5Transition i j (X ε) 0 + k5Transition i j (X ε) 2 * k5Transition i j (X ε) 1 =
      _ at scalarX
    change k5Transition i j (Y ε) 0 + k5Transition i j (Y ε) 2 * k5Transition i j (Y ε) 1 =
      _ at scalarY
    change k5Transition i j (X ε) 2 = ρ ε at angleX
    rw [angleX] at scalarX
    rw [yAngle, yFactor] at scalarY
    change _ = m ε * (k5GraphU (X ε) - k5GraphU (Y ε))
    linear_combination scalarX - scalarY
  have top1 : jetTrunc N (D 1) ∈ highestIdeal n := eval 1 ▸ top
  have sameFactor : M 2 * jetTrunc N (D 1) = jetTrunc N ρ * jetTrunc N (D 1) := by
    rw [(highestMul n).2.1 (M 2) _ top1, (highestMul n).2.1 (jetTrunc N ρ) _ top1, rho, res N ρ]
  have resultJet : (M 0 + M 2 * M 1) - (M' 0 + M' 2 * M' 1) =
      jetTrunc N (fun ε => D 0 ε + ρ ε * D 1 ε) := by
    have product := arho.fun_mul (analyticD 1)
    calc
      _ = (M 0 - M' 0) + M 2 * (M 1 - M' 1) := by rw [angleRead]; ring
      _ = jetTrunc N (D 0) + jetTrunc N ρ * jetTrunc N (D 1) := by rw [eval 0, eval 1, sameFactor]
      _ = _ := by rw [(ringJet N (D 0) _ (analyticD 0) product).1,
        (ringJet N ρ (D 1) arho (analyticD 1)).2.1]
  have aS : AnalyticAt ℂ s 0 := ((analyticAt_pi_iff.mp aX) 0).fun_add
    (((analyticAt_pi_iff.mp aX) 2).fun_mul ((analyticAt_pi_iff.mp aX) 1))
  have aT : AnalyticAt ℂ t 0 := ((analyticAt_pi_iff.mp aY) 0).fun_add
    (((analyticAt_pi_iff.mp aY) 2).fun_mul ((analyticAt_pi_iff.mp aY) 1))
  have value (V : ℂ → P9Pt) (aV : AnalyticAt ℂ V 0) (K : Fin 5 → JetAlgebra N)
      (jet : jetTruncVec N V = K) :
      jetTrunc N (fun ε => k5GraphU (V ε)) = K 0 + K 2 * K 1 := by
    have a := analyticAt_pi_iff.mp aV
    change jetTrunc N (fun ε => V ε 0 + V ε 2 * V ε 1) = _
    rw [(ringJet N _ _ (a 0) ((a 2).fun_mul (a 1))).1, (ringJet N _ _ (a 2) (a 1)).2.1]
    exact congrArg₂ (· + ·) (congrFun jet 0) (congrArg₂ (· * ·) (congrFun jet 2) (congrFun jet 1))
  have sJet := value X aX Z (funext fun d => liftJet N (Z d))
  have tJet := value Y aY W (funext fun d => liftJet N (W d))
  have sDiff := moserPointTop_truncSub ringJet N s t aS aT
  have small : jetTrunc N (fun ε => s ε - t ε) ∈ highestIdeal n := by
    rw [sDiff, sJet, tJet, ← restriction_kernel]
    change restriction n ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1)) = 0
    simp only [map_sub, map_add, map_mul, lower, sub_self]
  have mul := ringJet N m (fun ε => s ε - t ε) am (aS.fun_sub aT)
  refine resultJet.trans ((moserPointTop_trunc_congr N fixed).trans ?_)
  rw [mul.2.1, (highestMul n).2.1 _ _ small, res N m, Algebra.smul_def, sDiff, sJet, tJet]
  simp only [m, xZero, z, N]

private theorem moserPointTop_highest_transfer
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (highestMul : T_5_jet_highest_mul) (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (i j : K5Chart)
    {U : Set P9Pt} (openU : IsOpen U)
    (hol : ∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (flat : ∀ z ∈ U, stagePointJetBody (n + 1) (f z) = k5Transition i j z)
    (Z W : Fin 5 → JetAlgebra (n + 1)) (p : ℂ × ℂ)
    (retained : stagePointJetBody (n + 1) Z ∈ U)
    (regular : stagePointJetBody (n + 1) Z ∈ k5Overlap i j)
    (lower : ∀ s, restriction n (Z s) = restriction n (W s))
    (inZ : Z 2 = algebraMap ℂ _ p.1 ∧ Z 4 = algebraMap ℂ _ p.2)
    (inW : W 2 = algebraMap ℂ _ p.1 ∧ W 4 = algebraMap ℂ _ p.2) :
    let Y := stagePointJetEval (n + 1) f Z
    let Y' := stagePointJetEval (n + 1) f W
    (Y 0 + Y 2 * Y 1) - (Y' 0 + Y' 2 * Y' 1) =
      algebraMap ℂ (JetAlgebra (n + 1))
          (k5Multiplier i j (stagePointJetBody (n + 1) Z)) *
        ((Z 0 + Z 2 * Z 1) - (W 0 + W 2 * W 1)) :=
  moserPointTop_moving_highest_transfer osgood compInner liftJet reduce res ringJet highestMul movingPt
    n f i j openU hol flat Z W retained regular lower (inZ.1.trans inW.1.symm) (inZ.2.trans inW.2.symm)

private theorem moserPointTop_residual_telescope
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (mulTop : T_5_jet_highest_mul) (movingPt : T_5_moser_stage_moving_point_v1)
    (n : ℕ) (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (i j l : K5Chart) (Z W T : Fin 5 → JetAlgebra (n + 1))
    (flat : ∀ z ∈ C.overlap j l, stagePointJetBody (n + 1) (C.point j l z) = k5Transition j l z)
    (source : stagePointJetBody (n + 1) Z ∈ C.overlap i j)
    (middle : stagePointJetBody (n + 1) (stagePointJetEval (n + 1) (C.point i j) Z) ∈ C.overlap j l)
    (regular : stagePointJetBody (n + 1) (stagePointJetEval (n + 1) (C.point i j) Z) ∈ k5Overlap j l)
    (lower : ∀ d, restriction n (stagePointJetEval (n + 1) (C.point i j) Z d) = restriction n (W d))
    (same₂ : stagePointJetEval (n + 1) (C.point i j) Z 2 = W 2)
    (same₄ : stagePointJetEval (n + 1) (C.point i j) Z 4 = W 4) :
    let B := stagePointJetEval (n + 1) (C.point i j) Z
    let A := stagePointJetEval (n + 1) (C.point i l) Z
    let K := stagePointJetEval (n + 1) (C.point j l) W
    A 2 = K 2 ∧ A 4 = K 4 ∧
    finitePointU A - finitePointU T =
      algebraMap ℂ (JetAlgebra (n + 1)) (k5Multiplier j l (stagePointJetBody (n + 1) B)) *
        (finitePointU B - finitePointU W) + (finitePointU K - finitePointU T) := by
  intro B A K
  let N := n + 1
  have comp := (movingPt.2.2.2.2.1 C stage i j l Z source middle).2
  have angle (d : Fin 5) (hd : d = 2 ∨ d = 4) : A d = K d :=
    (congrFun comp d).symm.trans
      (moserPointTop_angle_of_low_and_flat osgood compInner liftJet reduce res ringJet mulTop movingPt
        n (C.point j l) j l d hd (stage.2.1 j l).1 (stage.2.2.2.2.1 j l d)
        (fun z hz => congrFun (flat z hz) d) B W middle lower same₂ same₄)
  refine ⟨angle 2 (Or.inl rfl), angle 4 (Or.inr rfl), ?_⟩
  have h := moserPointTop_moving_highest_transfer osgood compInner liftJet reduce res ringJet mulTop movingPt
    n (C.point j l) j l (stage.2.1 j l).1 (stage.2.2.2.2.1 j l) flat B W middle regular lower same₂ same₄
  change finitePointU (stagePointJetEval N (C.point j l) B) - finitePointU K = _ at h
  rw [comp] at h
  change finitePointU A - finitePointU K =
    algebraMap ℂ (JetAlgebra N) (k5Multiplier j l (stagePointJetBody N B)) *
      (finitePointU B - finitePointU W) at h
  calc
    _ = (finitePointU A - finitePointU K) + (finitePointU K - finitePointU T) := by ring
    _ = _ := congrArg (fun u => u + (finitePointU K - finitePointU T)) h

theorem S_5_moser_point_top_scalar_v1_v1
    (osgood : T_holo_osgood)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom)
    (highestMul : T_5_jet_highest_mul)
    (movingPt : T_5_moser_stage_moving_point_v1) :
    T_5_moser_point_top_scalar_v1 :=
  ⟨moserPointTop_angle_of_low_and_flat osgood compInner liftJet reduce res ringJet highestMul movingPt,
   moserPointTop_moving_highest_transfer osgood compInner liftJet reduce res ringJet highestMul movingPt,
   moserPointTop_highest_transfer osgood compInner liftJet reduce res ringJet highestMul movingPt,
   moserPointTop_residual_telescope osgood compInner liftJet reduce res ringJet highestMul movingPt⟩

end ProjectiveTwistorEinsteinGerms.Cards
