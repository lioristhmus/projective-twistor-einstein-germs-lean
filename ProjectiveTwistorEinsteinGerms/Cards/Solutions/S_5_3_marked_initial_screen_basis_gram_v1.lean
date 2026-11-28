module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_gram
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

abbrev S_5_3_marked_initial_screen_basis_gram_v1.Mat := Matrix Index Index ℂ
abbrev S_5_3_marked_initial_screen_basis_gram_v1.J : Mat :=
  Matrix.of fun i j : Index => if j = Equiv.swap ((0,0) : Index) (0,1) i then 1 else 0

theorem S_5_3_marked_initial_screen_basis_gram_v1.spin0 (b : Bool) (z : ℂ) (i : SpinIndex) :
    markedScreenSpinBasis b z i 0 = p1Spinor b z i := by
  cases b <;> fin_cases i <;> rfl

theorem S_5_3_marked_initial_screen_basis_gram_v1.baseGram : markedScreenReferenceBasis.transpose * metric * markedScreenReferenceBasis = J := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J,markedScreenReferenceBasis,metric,epsilonLower,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Equiv.swap_apply_def,markedScreenCoordinate,Complex.I_mul_I] <;>
    ring_nf
  norm_num [Complex.I_sq]

theorem S_5_3_marked_initial_screen_basis_gram_v1.gramDet : J.det ≠ 0 := by
  suffices h : J*J = 1 from (Matrix.isUnit_det_of_right_inverse h).ne_zero
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Equiv.swap_apply_def]

theorem S_5_3_marked_initial_screen_basis_gram_v1.main (M A : Matrix Index Index ℂ) (hm : A.transpose*M*A = metric)
    (c : Bool × Bool) (z : ℂ × ℂ) :
    let B := markedInitialScreenBasis A c z
    B.col (0,0) = A.mulVec (nullDir c z) ∧ B.det ≠ 0 ∧
      B.transpose * M * B = Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) := by
  intro B
  let s : FullSpinGroup.Spin := (markedScreenSpinBasis c.1 z.1,markedScreenSpinBasis c.2 z.2)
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
  have hg : (A*(L*markedScreenReferenceBasis)).transpose*M*(A*(L*markedScreenReferenceBasis)) = J := by
    calc _ = markedScreenReferenceBasis.transpose*(L.transpose*(A.transpose*M*A)*L)*markedScreenReferenceBasis := by
                simp only [Matrix.transpose_mul,Matrix.mul_assoc]
         _ = J := by rw [hm,hs,baseGram]
  change (A*(L*markedScreenReferenceBasis)).col (0,0) = _ ∧ (A*(L*markedScreenReferenceBasis)).det ≠ 0 ∧ _
  refine ⟨?_,?_,hg⟩
  · rw [Matrix.col_mul_eq_mulVec_col,Matrix.col_mul_eq_mulVec_col]
    have h0 : markedScreenReferenceBasis.col ((0,0):Index) = Pi.single ((0,0):Index) 1 := by
      funext i
      by_cases e : i = (0,0) <;> simp [markedScreenReferenceBasis,markedScreenCoordinate,e]
    rw [h0,Matrix.mulVec_single_one]
    congr 1
    funext i
    simp only [Matrix.col_apply,L,s,FullSpinGroup.vectorMatrix,spin0,nullDir]
  · intro h0
    apply gramDet
    rw [← hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h0,zero_mul,zero_mul]

theorem S_5_3_marked_initial_screen_basis_gram_v1 : T_5_3_marked_initial_screen_basis_gram := by
  unfold T_5_3_marked_initial_screen_basis_gram
  exact S_5_3_marked_initial_screen_basis_gram_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
