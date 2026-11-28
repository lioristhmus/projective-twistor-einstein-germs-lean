module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_screen_ricci
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_null_terms
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private abbrev Mat := Matrix Index Index ℂ
private abbrev mate := Equiv.swap ((0,0) : Index) (0,1)
private abbrev J : Mat := Matrix.of fun i j : Index => if j = mate i then 1 else 0

private theorem nullGramSquare : J*J=1 := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mate,
      Equiv.swap_apply_def]

private theorem inverseResolution (F G : Mat) (hf : IsUnit F.det) (hg : IsUnit G.det)
    (h : F.transpose*G*F=J) : G⁻¹ = F*J*F.transpose := by
  have e : (F*J*F.transpose)*G*F = F := by
    calc _ = F*(J*(F.transpose*G*F)) := by simp only [Matrix.mul_assoc]
         _ = F := by rw [h,nullGramSquare,mul_one]
  have e' := congrArg (· * F⁻¹) e
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hf, Matrix.mul_nonsing_inv _ hf] at e'
  have e'' := congrArg (· * G⁻¹) e'
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hg, one_mul] at e''
  exact e''.symm

private theorem component (F : Mat) (a d : Index) :
    (F*J*F.transpose) a d =
      F a (0,0)*F d (0,1) + F a (0,1)*F d (0,0) +
      (F a (1,0)*F d (1,0) + F a (1,1)*F d (1,1)) := by
  simp [Matrix.mul_apply,J,Fintype.sum_prod_type,Fin.sum_univ_two,mate,Equiv.swap_apply_def,
    add_comm]

private theorem reorder (f : Index → Index → Index → Index → ℂ) :
    (∑ b, ∑ c, ∑ a, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem S_5_3_metric_screen_ricci_v1 (nullTerms : T_5_3_metric_null_terms) :
    T_5_3_metric_screen_ricci := by
  intro g x F hg hd hs hf hframe k E
  let n := F.col ((0,1) : Index)
  let C := curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x
  have hv := inverseResolution F (g x) (isUnit_iff_ne_zero.mpr hf)
    (isUnit_iff_ne_zero.mpr hd) hframe
  have hi (a d : Index) : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x a d =
      k a*n d + n a*k d + (E 0 a*E 0 d + E 1 a*E 1 d) :=
    (congrArg (fun M : Mat => M a d) hv).trans (component F a d)
  have hsum :
      metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x)) k k =
      opticalMetricRiemann g x k k k n + opticalMetricRiemann g x n k k k +
      (opticalMetricRiemann g x (E 0) k k (E 0) + opticalMetricRiemann g x (E 1) k k (E 1)) := by
    simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.of_apply, WaveMetricGeometry.ricci,
      Finset.mul_sum, Finset.sum_mul, opticalMetricRiemann, ← Finset.sum_add_distrib]
    rw [reorder (fun a b c d => k b * (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x a d *
      C a b c d * k c))]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [hi]
    dsimp only [C]
    ring
  have hn := nullTerms g x k n hg hd hs
  rw [hn.1,hn.2,zero_add,zero_add] at hsum
  simpa only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,opticalScreenCurvature,Matrix.of_apply]
    using hsum.symm

end ProjectiveTwistorEinsteinGerms.Cards
