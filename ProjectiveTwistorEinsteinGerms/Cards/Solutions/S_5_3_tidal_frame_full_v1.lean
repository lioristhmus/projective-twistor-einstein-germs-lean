module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_tidal_frame_full
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

private abbrev Mat := Matrix Index Index ℂ
private abbrev mate := Equiv.swap ((0,0) : Index) (0,1)
private abbrev N : Mat := Matrix.of fun i j : Index => if j=mate i then 1 else 0

private theorem dual (M H : Mat) (hh : IsUnit H.det) (gram : H.transpose*M*H=N)
    (u : Point) (i : Index) : metricPair M (H.col i) u = (H⁻¹.mulVec u) (mate i) := by
  have h := congrArg (· * H⁻¹) gram
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hh] at h
  have z := congrArg (fun A : Mat => A.mulVec u i) h
  simp only [← Matrix.mulVec_mulVec] at z
  change (H.transpose.mulVec (M.mulVec u)) i = N.mulVec (H⁻¹.mulVec u) i at z
  simpa only [N,Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.transpose_apply,Matrix.col_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,metricPair] using z

private theorem reorder (f : Index → Index → Index → Index → Index → ℂ) :
    (∑ d, ∑ m, ∑ a, ∑ b, ∑ c, f d m a b c) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, f d m a b c := by
  let P := Index × Index
  let Q := Index × Index × Index
  have h := Finset.sum_comm (s := (Finset.univ : Finset P)) (t := (Finset.univ : Finset Q))
    (f := fun d q => f d.1 d.2 q.1 q.2.1 q.2.2)
  simpa only [P,Q,Fintype.sum_prod_type] using h

private theorem lower (g : MetricField) (x u k e : Point) :
    metricPair (g x) e (fun m => ∑ a, ∑ b, ∑ c, u a*k b*k c*
      raisedCurvature g (ordinaryMetricInverse g) x a b c m) = opticalMetricRiemann g x u k k e := by
  simp only [metricPair,Matrix.mulVec,dotProduct,Finset.mul_sum,opticalMetricRiemann,curvature]
  rw [reorder]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem expand (g : MetricField) (x k e : Point) (H : Mat) (c : Point) :
    opticalMetricRiemann g x (H.mulVec c) k k e =
      ∑ l, c l * opticalMetricRiemann g x (H.col l) k k e := by
  let L := fun a => ∑ b, ∑ n, ∑ d, k b*k n*e d*curvature g (ordinaryMetricInverse g) x a b n d
  have eq (v : Point) : opticalMetricRiemann g x v k k e = v ⬝ᵥ L := by
    simp only [opticalMetricRiemann,dotProduct,L,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [eq,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [Matrix.col_apply]; ring

theorem S_5_3_tidal_frame_full_v1 : T_5_3_tidal_frame_full := by
  intro g x H hH gram k u
  have hh := isUnit_iff_ne_zero.mpr hH
  let c := H⁻¹.mulVec u
  have hrec : H.mulVec c = u := by
    simp only [c,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hh,Matrix.one_mulVec]
  refine ⟨dual (g x) H hh gram u (0,0),?_⟩
  intro i
  let K := fun m => ∑ a, ∑ b, ∑ n, u a*k b*k n*raisedCurvature g (ordinaryMetricInverse g) x a b n m
  have he := dual (g x) H hh gram K (1,i)
  have hmate : mate (1,i) = (1,i) := by simp [mate,Equiv.swap_apply_def]
  rw [hmate] at he
  change (H⁻¹.mulVec K) (1,i) = _
  rw [← he,lower]
  exact (congrArg (fun a => opticalMetricRiemann g x a k k (H.col (1,i))) hrec.symm).trans
    (expand g x k (H.col (1,i)) H c)

end ProjectiveTwistorEinsteinGerms.Cards
