module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_initial_sky_null_frame
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private abbrev Mat := Matrix Index Index ℂ
private abbrev J : Mat :=
  Matrix.of fun i j : Index => if j = Equiv.swap ((0,0) : Index) (0,1) i then 1 else 0

private def spinBasis (c : Bool) (z : ℂ) : FullSpinGroup.Factor :=
  if c then ⟨!![z, -1; 1, 0],by simp [Matrix.det_fin_two]⟩
       else ⟨!![1, 0; z, 1],by simp [Matrix.det_fin_two]⟩

private theorem spin0 (b : Bool) (z : ℂ) (i : SpinIndex) :
    spinBasis b z i 0 = p1Spinor b z i := by
  cases b <;> fin_cases i <;> rfl

private def coord (i p : Index) : ℂ := if p=i then 1 else 0

private def base : Mat := Matrix.of fun p j =>
  if j = (0,0) then coord (0,0) p
  else if j = (0,1) then coord (1,1) p
  else if j = (1,0) then coord (0,1) p - (1/2:ℂ)*coord (1,0) p
  else Complex.I * (coord (0,1) p + (1/2:ℂ)*coord (1,0) p)

private theorem baseGram : base.transpose * metric * base = J := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J,base,metric,epsilonLower,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Equiv.swap_apply_def,coord,Complex.I_mul_I] <;>
    ring_nf
  norm_num [Complex.I_sq]

private theorem gramDet : J.det ≠ 0 := by
  suffices h : J*J = 1 from (Matrix.isUnit_det_of_right_inverse h).ne_zero
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Equiv.swap_apply_def]

theorem S_5_3_initial_sky_null_frame_v1 : T_5_3_initial_sky_null_frame := by
  intro M A hm c z
  let s : FullSpinGroup.Spin := (spinBasis c.1 z.1,spinBasis c.2 z.2)
  let L := FullSpinGroup.vectorMatrix s
  have hs : L.transpose*metric*L = metric := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    convert FullSpinGroup.metric_columns_preserved s i j using 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hg : (A*(L*base)).transpose*M*(A*(L*base)) = J := by
    calc _ = base.transpose*(L.transpose*(A.transpose*M*A)*L)*base := by
                simp only [Matrix.transpose_mul,Matrix.mul_assoc]
         _ = J := by rw [hm,hs,baseGram]
  refine ⟨A*(L*base),?_,?_,hg⟩
  · rw [Matrix.col_mul_eq_mulVec_col,Matrix.col_mul_eq_mulVec_col]
    have h0 : base.col ((0,0):Index) = Pi.single ((0,0):Index) 1 := by
      funext i
      by_cases e : i = (0,0) <;> simp [base,coord,e]
    rw [h0,Matrix.mulVec_single_one]
    congr 1
    funext i
    simp only [Matrix.col_apply,L,s,FullSpinGroup.vectorMatrix,spin0,nullDir]
  · intro h0
    apply gramDet
    rw [← hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h0,zero_mul,zero_mul]

end ProjectiveTwistorEinsteinGerms.Cards
