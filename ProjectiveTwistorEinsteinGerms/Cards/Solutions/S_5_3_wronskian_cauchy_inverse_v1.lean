module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_wronskian_cauchy_inverse
public import Mathlib.Data.Matrix.Block

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_wronskian_cauchy_inverse_v1 : T_5_3_wronskian_cauchy_inverse := by
  intro Y V Z W h1 h2 h3 j p a b e1 e2
  let M := Matrix.fromBlocks Y Z V W
  let N := Matrix.fromBlocks W.transpose (-Z.transpose) (-V.transpose) Y.transpose
  have h1t := congrArg Matrix.transpose h1
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at h1t
  have inv : N*M=1 := by
    have a₁ : W.transpose*Y + (-Z.transpose)*V = 1 := by rw [Matrix.neg_mul,← sub_eq_add_neg,h1t]
    have a₂ : W.transpose*Z + (-Z.transpose)*W = 0 := by rw [Matrix.neg_mul,← sub_eq_add_neg,h3,sub_self]
    have a₃ : (-V.transpose)*Y + Y.transpose*V = 0 := by rw [Matrix.neg_mul,h2,neg_add_cancel]
    have a₄ : (-V.transpose)*Z + Y.transpose*W = 1 := by rw [Matrix.neg_mul,add_comm,← sub_eq_add_neg,h1]
    simp only [M,N,Matrix.fromBlocks_multiply,a₁,a₂,a₃,a₄,Matrix.fromBlocks_one]
  have inv' : M*N=1 := mul_eq_one_comm.mp inv
  let X := Sum.elim j p
  have Nval : N.mulVec X = Sum.elim a b := by
    simp only [N,Matrix.fromBlocks_mulVec]
    change Sum.elim (W.transpose.mulVec j + (-Z.transpose).mulVec p)
      ((-V.transpose).mulVec j + Y.transpose.mulVec p) = _
    simp only [Matrix.neg_mulVec]
    have ea := congrArg Neg.neg e2
    rw [neg_sub,neg_neg] at ea
    rw [← sub_eq_add_neg,ea,add_comm,← sub_eq_add_neg,e1]
  have all := congrArg (M.mulVec ·) Nval
  rw [Matrix.mulVec_mulVec,inv',Matrix.one_mulVec] at all
  simp only [M,Matrix.fromBlocks_mulVec] at all
  exact ⟨funext fun i => congrFun all (Sum.inl i),funext fun i => congrFun all (Sum.inr i)⟩

end ProjectiveTwistorEinsteinGerms.Cards
