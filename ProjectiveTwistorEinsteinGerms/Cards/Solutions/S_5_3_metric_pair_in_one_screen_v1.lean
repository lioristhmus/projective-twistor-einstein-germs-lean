module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_pair_in_one_screen
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_tidal_frame_full
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

theorem S_5_3_metric_pair_in_one_screen_v1.main (full : T_5_3_tidal_frame_full) (g : MetricField) (x : Point) (H : Matrix Index Index ℂ) (det : H.det ≠ 0)
    (gram : H.transpose * g x * H =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0))
    (p n : Point) (pContact : metricPair (g x) (H.col (0,0)) p = 0)
    (nContact : metricPair (g x) (H.col (0,0)) n = 0) :
    metricPair (g x) p n =
      ∑ j : Fin 2, (H⁻¹.mulVec p) (1,j) * (H⁻¹.mulVec n) (1,j) := by
  let u := H⁻¹.mulVec p
  let v := H⁻¹.mulVec n
  have row₁ : u (0,1) = 0 := ((full g x H det gram p).1).symm.trans pContact
  have row₂ : v (0,1) = 0 := ((full g x H det gram n).1).symm.trans nContact
  have read (w : Point) : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),Matrix.one_mulVec]
  have pull : metricPair (g x) (H.mulVec u) (H.mulVec v) =
      metricPair (H.transpose * g x * H) u v := by
    symm
    unfold metricPair
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  rw [show H.mulVec u = p from read p,show H.mulVec v = n from read n] at pull
  -- Use the displayed Gram matrix only after the two frame coordinates
  -- have been read in the same null frame.
  have value : metricPair (H.transpose * g x * H) u v =
      ∑ j : Fin 2, u (1,j) * v (1,j) := by
    rw [gram]
    simp [metricPair,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_two,
      Equiv.swap_apply_def,row₁,row₂]
  exact pull.trans value

theorem S_5_3_metric_pair_in_one_screen_v1 (h1 : T_5_3_tidal_frame_full) : T_5_3_metric_pair_in_one_screen :=
  @S_5_3_metric_pair_in_one_screen_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
