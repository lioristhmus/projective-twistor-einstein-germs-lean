module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_mixed_bracket_nonclosure
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_bracket_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_explicit_bracket
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_sum_annihilated
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_obstruction_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_obstruction_nonzero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_negative_self_bracket
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_1_mixed_bracket_nonclosure_v1.witness_analytic :
    AnalyticOnNhd ℂ (fun y : P9Base => y 0 ^ 4 / y 2) {y : P9Base | y 2 ≠ 0} := by
  intro y hy
  have h0 : AnalyticAt ℂ (fun y : P9Base => y 0) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt y
  have h2 : AnalyticAt ℂ (fun y : P9Base => y 2) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).analyticAt y
  exact (h0.pow 4).div h2 hy

theorem S_9_1_mixed_bracket_nonclosure_v1.witness_open : IsOpen {y : P9Base | y 2 ≠ 0} :=
  isOpen_ne_fun (continuous_apply 2) continuous_const

theorem S_9_1_mixed_bracket_nonclosure_v1 (hloc : T_9_1_bracket_local)
    (hexp : T_9_1_explicit_bracket) (hsum : T_9_1_sum_annihilated)
    (hval : T_9_1_obstruction_value) (hnz : T_9_1_obstruction_nonzero)
    (hneg : T_9_1_negative_self_bracket) : T_9_1_mixed_bracket_nonclosure := by
  unfold T_9_1_mixed_bracket_nonclosure
  unfold T_9_1_bracket_local at hloc
  unfold T_9_1_explicit_bracket at hexp
  unfold T_9_1_sum_annihilated at hsum
  unfold T_9_1_obstruction_value at hval
  unfold T_9_1_obstruction_nonzero at hnz
  unfold T_9_1_negative_self_bracket at hneg
  refine ⟨fun U hU hne hsub => ?_, fun U hU h hh k hk => ?_, hneg⟩
  · refine ⟨⟨_, _, S_9_1_mixed_bracket_nonclosure_v1.witness_open, fun x hx => (hsub hx).2,
        S_9_1_mixed_bracket_nonclosure_v1.witness_analytic, fun _ _ => rfl⟩,
      ⟨_, _, S_9_1_mixed_bracket_nonclosure_v1.witness_open, fun x hx => (hsub hx).1,
        S_9_1_mixed_bracket_nonclosure_v1.witness_analytic, fun _ _ => rfl⟩, ?_⟩
    intro hmem
    obtain ⟨x, hxU, hx⟩ := hnz U hU hne hsub
    apply hx
    have h0 := hsum U hU _ hmem x hxU
    have hEq : Set.EqOn
        (p9Bracket (p9PosLift (fun y => y 0 ^ 4 / y 2)) (p9NegLift (fun y => y 0 ^ 4 / y 2)))
        (fun y => 48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2)
        U := fun y hy => (hexp y (hsub hy)).2.2
    have h1 := (hloc U _ _ (fun _ => 0) (fun _ => 0) hU hEq (fun _ _ => rfl)).2 hxU
    have h3 := (h1.trans (hval x)).symm.trans h0
    linear_combination (-1 / 288 : ℂ) * h3
  · obtain ⟨G, V, hV, hmapV, hG, hhG⟩ := hh
    obtain ⟨K, V', hV', hmapV', hK, hkK⟩ := hk
    have hGK := hneg (V ∩ V') G K (hV.inter hV') (hG.mono Set.inter_subset_left)
      (hK.mono Set.inter_subset_right)
    refine ⟨p9NegSelfBracket G K, V ∩ V', hV.inter hV', fun x hx => ⟨hmapV hx, hmapV' hx⟩,
      hGK.1, fun x hx => ?_⟩
    rw [(hloc U h (p9NegLift G) k (p9NegLift K) hU hhG hkK).1 hx]
    exact hGK.2 x ⟨hmapV hx, hmapV' hx⟩

end ProjectiveTwistorEinsteinGerms.Cards
