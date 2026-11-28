module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_7_affine_transition_cocycle_v1 (h : T_5_7_affine_transition_matrix) :
    T_5_7_affine_transition_cocycle := by
  intro R Zi Zj Zk _ φ ψ si sj sk Bij Bjk Bik cij cjk z w U V W _ hB hsU hsV hdU hdV
  let c := cij w
  let d := cjk z
  have hU := h R Zi Zj φ si sj Bij w
  have hV := h R Zj Zk ψ sj sk Bjk z
  have htU : U = p57Triangle (U 0 1) c := (hU.2.2.2.2.2 c hsU hdU).1
  have htV : V = p57Triangle (V 0 1) d := (hV.2.2.2.2.2 d hsV hdV).1
  have hj : IsUnit (p57Frame (sj w)).det := hU.2.1 ▸ isUnit_one
  have hprod : W = U * V := by
    dsimp only [W, U, V, p57Adapt, Function.comp_apply]
    rw [hB]
    let Gi := p57Frame (si (φ w))
    let Gj := p57Frame (sj w)
    let Gk := p57Frame (sk z)
    change Gi⁻¹ * (Bij w * Bjk z) * Gk = (Gi⁻¹ * Bij w * Gj) * (Gj⁻¹ * Bjk z * Gk)
    calc
      _ = Gi⁻¹ * Bij w * (Gj * Gj⁻¹) * Bjk z * Gk := by
        rw [Gj.mul_nonsing_inv hj]
        simp only [mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have he : W = p57Triangle (V 0 1 + U 0 1 * (d : R)) (c * d) := by
    calc
      W = U * V := hprod
      _ = p57Triangle (U 0 1) c * p57Triangle (V 0 1) d := congrArg₂ (· * ·) htU htV
      _ = _ := by simp [p57Triangle]
  have hb : W 0 1 = V 0 1 + U 0 1 * (d : R) := congrArg (fun M : P57Matrix R => M 0 1) he
  refine ⟨hprod, ?_, hb, ?_⟩
  · exact he.trans (congrArg (fun b => p57Triangle b (c * d)) hb.symm)
  · change p57Translation (W 0 1) (c * d) = p57Translation (U 0 1) c +
      (↑c⁻¹ : R) * p57Translation (V 0 1) d
    rw [hb]
    let b := U 0 1
    let b' := V 0 1
    change -((↑((c * d)⁻¹) : R)) * (b' + b * (d : R)) =
      -(↑c⁻¹ : R) * b + (↑c⁻¹ : R) * (-(↑d⁻¹ : R) * b')
    rw [mul_inv_rev, Units.val_mul]
    calc
      _ = -(↑c⁻¹ : R) * b * ((↑d⁻¹ : R) * d) + (↑c⁻¹ : R) * (-(↑d⁻¹ : R) * b') := by ring
      _ = _ := by simp

end ProjectiveTwistorEinsteinGerms.Cards
