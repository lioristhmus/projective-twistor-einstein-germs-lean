module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualIndependentDegreeField
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Analytic.ConvergenceRadius

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualJointDegreeSeries

open FixedTangent Spinor NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualIndependentDegreeField ActualRecordNonlinearMajorantSum
open scoped BigOperators ENNReal NNReal

section Generic
variable {𝕜 E A F J : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup J] [NormedSpace 𝕜 J]

def joinDirection {d : ℕ} (u : J →L[𝕜] E) (v : J →L[𝕜] A)
    (M : A →L[𝕜] BanachCML 𝕜 E F d) : BanachCML 𝕜 J F (d+1) :=
  (((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin d => u)).comp M).comp v).uncurryLeft

theorem joinDirection_apply {d : ℕ} (u : J →L[𝕜] E) (v : J →L[𝕜] A)
    (M : A →L[𝕜] BanachCML 𝕜 E F d) (z : Fin (d+1) → J) :
    joinDirection u v M z = M (v (z 0)) (fun i => u (z i.succ)) := rfl

/-- Projection and uncurrying lose NO degree-dependent constant. -/
theorem joinDirection_norm_le {d : ℕ} (u : J →L[𝕜] E) (v : J →L[𝕜] A)
    (M : A →L[𝕜] BanachCML 𝕜 E F d) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖joinDirection u v M‖ ≤ ‖M‖ := by
  let P : BanachCML 𝕜 E F d →L[𝕜] BanachCML 𝕜 J F d :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin d => u)
  have hP : ‖P‖ ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin d, ‖u‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F (fun _ : Fin d => u)
      _ = ‖u‖^d := by simp
      _ ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  have hPM : ‖P.comp M‖ ≤ ‖M‖ :=
    (P.opNorm_comp_le M).trans
      ((mul_le_mul_of_nonneg_right hP (norm_nonneg M)).trans_eq (one_mul ‖M‖))
  change ‖((P.comp M).comp v).uncurryLeft (Ei := fun _ : Fin (d+1) => J)‖ ≤ ‖M‖
  rw [ContinuousLinearMap.uncurryLeft_norm]
  exact ((P.comp M).opNorm_comp_le v).trans
    ((mul_le_mul hPM hv (norm_nonneg v) (norm_nonneg M)).trans_eq (mul_one ‖M‖))
end Generic

/-- Only an alias for the existing standard max product norm. -/
abbrev Parameter (R : ℝ) := Record R × EuclideanSpace ℂ Index

def jointCoefficient {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (hd : 2 ≤ d) :
    BanachCML ℂ (Parameter R) (Record s) (d+1) :=
  joinDirection (ContinuousLinearMap.fst ℂ (Record R) (EuclideanSpace ℂ Index))
    (ContinuousLinearMap.snd ℂ (Record R) (EuclideanSpace ℂ Index))
    (degreeDirection s R hs hR hsR hd)

theorem jointCoefficient_apply {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (z : Fin (d+1) → Parameter R) :
    jointCoefficient s R hs hR hsR hd z =
      degreeField s R (z 0).2 (fun i => (z i.succ).1) := rfl

theorem jointCoefficient_diagonal {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (p : Parameter R) :
    jointCoefficient s R hs hR hsR hd (fun _ => p) = degreeField (d := d) s R p.2 (fun _ => p.1) := rfl

theorem jointCoefficient_norm_bound {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) : ‖jointCoefficient s R hs hR hsR hd‖ ≤ degreeConstant s R d := by
  refine (joinDirection_norm_le _ _ _ ?_ ?_).trans (degreeDirection_norm_bound s R hs hR hsR hd)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun ⟨X,a⟩ => by simpa only [one_mul] using! (le_max_left ‖X‖ ‖a‖))
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun ⟨X,a⟩ => by simpa only [one_mul] using! (le_max_right ‖X‖ ‖a‖))

def scaledJointCoefficient {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (c : ℂ) : BanachCML ℂ (Parameter R) (Record s) (d+1) :=
  c • jointCoefficient s R hs hR hsR hd

theorem scaledJointCoefficient_norm_bound {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (hsR : s < R) (hd : 2 ≤ d) (c : ℂ) :
    ‖scaledJointCoefficient s R hs hR hsR hd c‖ ≤ ‖c‖*degreeConstant s R d := by
  rw [scaledJointCoefficient,norm_smul]
  exact mul_le_mul_of_nonneg_left (jointCoefficient_norm_bound s R hs hR hsR hd) (norm_nonneg c)

theorem scaledJointCoefficient_diagonal {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (hsR : s < R) (hd : 2 ≤ d) (c : ℂ) (p : Parameter R) :
    scaledJointCoefficient s R hs hR hsR hd c (fun _ => p) =
      degreeField (d := d) s R (c • p.2) (fun _ => p.1) := by
  change c • jointCoefficient s R hs hR hsR hd (fun _ => p) = _
  rw [jointCoefficient_diagonal,degreeField_direction_smul s R hs hR hsR hd c p.2 (fun _ => p.1)]

/-- Joint degree d+1 has exactly one tangent slot and d ordered input slots. -/
def formalSeries (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (c : ℂ) :
    FormalMultilinearSeries ℂ (Parameter R) (Record s)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n+3 => scaledJointCoefficient (d := n+2) s R hs hR hsR (by omega) c

theorem formalSeries_zero (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (c : ℂ) :
    formalSeries s R hs hR hsR c 0 = 0 := rfl

theorem formalSeries_one (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (c : ℂ) :
    formalSeries s R hs hR hsR c 1 = 0 := rfl

theorem formalSeries_two (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (c : ℂ) :
    formalSeries s R hs hR hsR c 2 = 0 := rfl

theorem formalSeries_add_three (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (n : ℕ) :
    formalSeries s R hs hR hsR c (n+3) =
      scaledJointCoefficient (d := n+2) s R hs hR hsR (by omega) c := rfl

theorem formalSeries_diagonal_add_three (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (n : ℕ) (p : Parameter R) :
    formalSeries s R hs hR hsR c (n+3) (fun _ => p) =
      degreeField (d := n+2) s R (c • p.2) (fun _ => p.1) :=
  scaledJointCoefficient_diagonal s R hs hR hsR (by omega) c p

/-- Exact original degree budget,with only the extra joint tangent power. -/
theorem formalSeries_norm_mul_pow_le (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ‖formalSeries s R hs hR hsR c (n+3)‖*ρ^(n+3) ≤
      ‖c‖*ρ*degreeCost groupedA groupedB s R ρ n := by
  refine (mul_le_mul_of_nonneg_right
    (scaledJointCoefficient_norm_bound s R hs hR hsR (by omega : 2 ≤ n+2) c)
    (pow_nonneg hρ (n+3))).trans_eq ?_
  unfold degreeConstant ActualIndependentWeightedCoefficient.rankConstant degreeCost
  simp only [Nat.add_sub_cancel]
  rw [show n+3=(n+2)+1 by omega,pow_succ ρ (n+2)]
  ring

theorem formalSeries_radius_ge (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (ρ : ℝ≥0) (ht : theta groupedB s (ρ : ℝ) < 1) :
    (ρ : ℝ≥0∞) ≤ (formalSeries s R hs hR hsR c).radius := by
  have ht0 : 0 ≤ theta groupedB s (ρ : ℝ) :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) ρ.coe_nonneg
  have hsum := degreeCost_hasSum groupedA groupedB s R (ρ : ℝ) hR hsR ht0 ht
  have hcost0 (n : ℕ) : 0 ≤ degreeCost groupedA groupedB s R (ρ : ℝ) n := by
    have hA := groupedA_pos
    have hB := groupedB_pos
    have hq : 0 ≤ s/R := div_nonneg hs hR.le
    have hd : 0 < 1-s/R := sub_pos.mpr ((div_lt_one hR).mpr hsR)
    unfold degreeCost
    positivity
  have hbound (n : ℕ) : degreeCost groupedA groupedB s R (ρ : ℝ) n ≤
      nonlinearBudget groupedA groupedB s R (ρ : ℝ) :=
    (hsum.summable.le_tsum n (fun k _ => hcost0 k)).trans_eq hsum.tsum_eq
  have hbudget0 : 0 ≤ ‖c‖*(ρ : ℝ)*nonlinearBudget groupedA groupedB s R (ρ : ℝ) :=
    mul_nonneg (mul_nonneg (norm_nonneg c) ρ.coe_nonneg)
      (by rw [← hsum.tsum_eq]; exact tsum_nonneg hcost0)
  apply (formalSeries s R hs hR hsR c).le_radius_of_bound
    (‖c‖*(ρ : ℝ)*nonlinearBudget groupedA groupedB s R (ρ : ℝ))
  intro n
  rcases n with _ | (_ | (_ | n))
  · simpa only [formalSeries,norm_zero,zero_mul] using hbudget0
  · simpa only [formalSeries,norm_zero,zero_mul] using hbudget0
  · simpa only [formalSeries,norm_zero,zero_mul] using hbudget0
  · exact (formalSeries_norm_mul_pow_le s R hs hR hsR c ρ ρ.coe_nonneg n).trans
      (mul_le_mul_of_nonneg_left (hbound n) (mul_nonneg (norm_nonneg c) ρ.coe_nonneg))

end ProjectiveTwistorEinsteinGerms.ActualJointDegreeSeries
end
