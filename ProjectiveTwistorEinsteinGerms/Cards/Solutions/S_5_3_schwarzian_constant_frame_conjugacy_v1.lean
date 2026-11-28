module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_schwarzian_constant_frame_conjugacy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiLinearity
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiSpatial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiPolynomial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.Jacobi
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import ProjectiveTwistorEinsteinGerms.Amplitude.SmallExtension
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation
public import ProjectiveTwistorEinsteinGerms.Amplitude.Algebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_schwarzian_constant_frame_conjugacy_v1.opticalFrameCancellation (U V H : OpticalFrameMatrix) :
    let J := U-(H+H)
    let R := V-((J*H+J*H+J*H)+(H*U+H*U+H*U))
    (1/2 : ℂ) • R - (3/4 : ℂ) • (J*J) =
      (1/2 : ℂ) • V - (3/4 : ℂ) • (U*U) := by
  dsimp only
  simp only [mul_sub,sub_mul,mul_add,add_mul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem S_5_3_schwarzian_constant_frame_conjugacy_v1.main
    (X Y Z P Q R M L B : OpticalFrameMatrix)
    (xUnit : IsUnit X.det) (pUnit : IsUnit P.det) (mUnit : IsUnit M.det)
    (h₁ : P*M = L*X)
    (h₂ : Q*M + ((P*(B*X))+(P*(B*X))) = L*Y)
    (h₃ : R*M + (((Q*(B*X))+(Q*(B*X))+(Q*(B*X))) +
      ((P*(B*Y))+(P*(B*Y))+(P*(B*Y)))) = L*Z) :
    opticalSchwarzianFromDerivatives P Q R =
      M * opticalSchwarzianFromDerivatives X Y Z * M⁻¹ := by
  let U := X⁻¹*Y
  let V := X⁻¹*Z
  let H := M⁻¹*(B*X)
  let J := U-(H+H)
  have BX : B*X = M*H :=
    (Matrix.mul_nonsing_inv_cancel_left M (B*X) mUnit).symm
  have BY : B*Y = M*(H*U) := by
    calc
      B*Y = (B*X)*U := by
        change B*Y = (B*X)*(X⁻¹*Y)
        rw [← mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ xUnit]
      _ = M*(H*U) := by rw [BX,mul_assoc]
  have PL : P⁻¹*L = M*X⁻¹ := by
    calc
      P⁻¹*L = P⁻¹*((L*X)*X⁻¹) := by rw [Matrix.mul_nonsing_inv_cancel_right _ _ xUnit]
      _ = M*X⁻¹ := by rw [← h₁,← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ pUnit,one_mul]
  have solve (A C : OpticalFrameMatrix) (eq : A*M = C) : A = C*M⁻¹ := by
    rw [← eq,Matrix.mul_nonsing_inv_cancel_right _ _ mUnit]
  have q : P⁻¹*Q = M*J*M⁻¹ := by
    apply solve
    calc
      P⁻¹*Q*M = P⁻¹*(Q*M) := mul_assoc _ _ _
      _ = P⁻¹*(L*Y-((P*(B*X))+(P*(B*X)))) := by rw [eq_sub_of_add_eq h₂]
      _ = M*J := by
        simp only [mul_sub,mul_add,← mul_assoc,PL,Matrix.nonsing_inv_mul _ pUnit,one_mul,BX,J,U]
  have qBX : (P⁻¹*Q)*(B*X) = M*(J*H) := by
    rw [q,BX]
    simp only [mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ mUnit]
  have pBY : (P⁻¹*P)*(B*Y) = M*(H*U) := by
    rw [Matrix.nonsing_inv_mul _ pUnit,one_mul,BY]
  have qBX' : P⁻¹*Q*B*X = M*(J*H) := by simpa only [← mul_assoc] using qBX
  have pBY' : P⁻¹*P*B*Y = M*(H*U) := by simpa only [← mul_assoc] using pBY
  let W := V-((J*H+J*H+J*H)+(H*U+H*U+H*U))
  have r : P⁻¹*R = M*W*M⁻¹ := by
    apply solve
    calc
      P⁻¹*R*M = P⁻¹*(R*M) := mul_assoc _ _ _
      _ = P⁻¹*(L*Z-(((Q*(B*X))+(Q*(B*X))+(Q*(B*X))) +
          ((P*(B*Y))+(P*(B*Y))+(P*(B*Y))))) := by rw [eq_sub_of_add_eq h₃]
      _ = M*V - ((M*(J*H)+M*(J*H)+M*(J*H))+(M*(H*U)+M*(H*U)+M*(H*U))) := by
        simp only [mul_sub,mul_add,← mul_assoc,PL,qBX',pBY',V]
      _ = M*W := by simp only [W,mul_sub,mul_add]
  have square : (P⁻¹*Q)*(P⁻¹*Q) = M*(J*J)*M⁻¹ := by
    rw [q]
    simp only [mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ mUnit]
  have scale (a : ℂ) (K : OpticalFrameMatrix) :
      a • (M*K*M⁻¹) = M*(a • K)*M⁻¹ := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  unfold opticalSchwarzianFromDerivatives
  rw [r,square,scale,scale,← sub_mul,← mul_sub]
  rw [show (1/2 : ℂ) • W - (3/4 : ℂ) • (J*J) =
    (1/2 : ℂ) • V - (3/4 : ℂ) • (U*U) from opticalFrameCancellation U V H]

theorem S_5_3_schwarzian_constant_frame_conjugacy_v1 : T_5_3_schwarzian_constant_frame_conjugacy :=
  @S_5_3_schwarzian_constant_frame_conjugacy_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
