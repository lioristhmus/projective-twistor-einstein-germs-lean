module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_affine_first_unit_analytic_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private def affineUnit_base (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def affineUnit_momentum (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def affineUnit_tube (U : Set P9Pt) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}

private theorem affineUnit_projection_analytic {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) fun j => ?_
  fin_cases j
  · exact (affineUnit_base 0).analyticAt q
  · exact (affineUnit_base 1).analyticAt q
  · exact ((affineUnit_momentum 1).analyticAt q).fun_div ((affineUnit_momentum 0).analyticAt q) hq
  · exact ((affineUnit_momentum 2).analyticAt q).fun_div ((affineUnit_momentum 0).analyticAt q) hq
  · exact (affineUnit_base 2).analyticAt q

private theorem affineUnit_proj_scale {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]


theorem S_9_7_affine_first_unit_analytic_v1_v1 : T_9_7_affine_first_unit_analytic_v1 := by
  intro U b hU hC hSector hB G
  have hlog : AnalyticOnNhd ℂ (f1InvHomLift b) U ∧ f1IsHomog (-1) U (f1InvHomLift b) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      have hp := ((affineUnit_momentum 0).analyticAt q).fun_inv (hSector hq)
      have hba := (hB q hq).comp (affineUnit_projection_analytic (hSector hq))
      exact hp.fun_mul hba
    · intro q _ c hc
      simp only [f1InvHomLift, affineUnit_proj_scale hc, Pi.smul_apply, smul_eq_mul, zpow_neg_one, mul_inv]
      ring
  have hF : f1InFiltration 0 U G := fun d hd _ _ => by
    simp [G, f1UnitOfNeg1, show d ≠ 0 by omega, show d ≠ -1 by omega]
  refine ⟨?_, ⟨hF, fun q _ => by simp [G, f1UnitOfNeg1]⟩,
    fun q _ => by simp [G, f1UnitLog, f1Principal, f1UnitOfNeg1]⟩
  refine ⟨hF, hU, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · match r with
    | 0 =>
        have h0 : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (f1InvHomLift b))) 0 = fun _ => 1 := by
          funext w; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [h0]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | 1 =>
        have h1 : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (f1InvHomLift b))) 1 = f1InvHomLift b := by
          funext w; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [h1]; exact hlog
    | r + 2 =>
        have hz : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (f1InvHomLift b))) (r + 2) = fun _ => 0 := by
          funext w
          simp only [f1Piece, f1ToDrop, f1UnitOfNeg1, Nat.cast_add, Nat.cast_ofNat,
            show (0 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega,
            show (0 : ℤ) - ((r : ℤ) + 2) ≠ -1 by omega, ↓reduceIte]
        rw [hz]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hlog.1.continuousOn.mono hKs)
    refine ⟨max M 1, 1, by positivity, zero_lt_one, fun r q hq => ?_⟩
    match r with
    | 0 => simp [G, f1ToDrop, f1UnitOfNeg1]
    | 1 => simpa [G, f1ToDrop, f1UnitOfNeg1] using le_trans (hM q hq) (le_max_left M 1)
    | r + 2 =>
        have hz : f1ToDrop 0 (f1UnitOfNeg1 (f1InvHomLift b)) (r + 2) q.1 q.2 = 0 := by
          simp only [f1ToDrop, f1UnitOfNeg1, Nat.cast_add, Nat.cast_ofNat,
            show (0 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega,
            show (0 : ℤ) - ((r : ℤ) + 2) ≠ -1 by omega, ↓reduceIte]
        rw [hz, norm_zero]; positivity

end ProjectiveTwistorEinsteinGerms.Cards

end
