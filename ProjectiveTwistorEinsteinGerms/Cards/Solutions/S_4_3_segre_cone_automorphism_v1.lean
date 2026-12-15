module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_cone_automorphism
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_segre_cone_automorphism_v1 : T_4_3_segre_cone_automorphism := by
  intro L q hnull
  let E := fun a b : Bool => nullDir (a,b) (0,0)
  let A := L (E false false)
  let B := L (E false true)
  let C := L (E true false)
  let D := L (E true true)
  let pol := fun X Y : MPt => X (0,0) * Y (1,1) + Y (0,0) * X (1,1) -
    X (0,1) * Y (1,0) - Y (0,1) * X (1,0)
  have expand (u : MPt) : L u =
      u (0,0) • A + u (0,1) • B + u (1,0) • C + u (1,1) • D := by
    have he : u = u (0,0) • E false false + u (0,1) • E false true +
        u (1,0) • E true false + u (1,1) • E true true := by
      funext p
      obtain ⟨i,j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [E,nullDir,p1Spinor,p1Hat]
    calc
      L u = L (u (0,0) • E false false + u (0,1) • E false true +
          u (1,0) • E true false + u (1,1) • E true true) := congrArg L he
      _ = _ := by simp only [A,B,C,D,map_add,map_smul]
  have formula (a b c d : ℂ) :
      q (a • A + b • B + c • C + d • D) =
        a^2 * q A + b^2 * q B + c^2 * q C + d^2 * q D +
        a*b*pol A B + a*c*pol A C + a*d*pol A D + b*c*pol B C +
        b*d*pol B D + c*d*pol C D := by
    dsimp only [q,pol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have probe (a b : Bool) (z : ℂ × ℂ) := hnull a b z
  have qa : q A = 0 := probe false false (0,0)
  have qb : q B = 0 := probe false true (0,0)
  have qc : q C = 0 := probe true false (0,0)
  have qd : q D = 0 := probe true true (0,0)
  have ab := probe false false (0,1)
  have ac := probe false false (1,0)
  have bd := probe false true (1,0)
  have cd := probe true false (0,1)
  have allc := probe false false (1,1)
  rw [expand,formula] at ab ac bd cd allc
  simp [nullDir,p1Spinor,p1Hat,qa,qb,qc,qd] at ab ac bd cd allc
  have hbc : pol B C = -pol A D := by linear_combination allc - ab - ac - bd - cd
  have hscale (v : MPt) : q (L v) = pol A D * q v := by
    rw [expand,formula,qa,qb,qc,qd,ab,ac,bd,cd,hbc]
    dsimp only [q]
    ring
  have hne : pol A D ≠ 0 := by
    intro hzero
    let idv : MPt := E false false + E true true
    have hid : q idv = 1 := by simp [q,idv,E,nullDir,p1Spinor,p1Hat]
    have h := hscale (L.symm idv)
    rw [L.apply_symm_apply,hzero,zero_mul,hid] at h
    exact one_ne_zero h
  refine ⟨pol A D,hne,hscale,?_⟩
  intro v
  have h := hscale (L.symm v)
  rw [L.apply_symm_apply] at h
  rw [h,mul_eq_zero]
  exact or_iff_right hne

end ProjectiveTwistorEinsteinGerms.Cards
