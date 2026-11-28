module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_native_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_ordered_laurent_faces
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_contact_repair_native_faces_v1.main
    (contactRepairOrderedLaurentFaces : T_5_contact_repair_ordered_laurent_faces)    (r R : ℝ) (hr : 1 < r) (hR : r < R)
    (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (closed : IsP1P1Cocycle2 1 1 R c)
    (x y : ℂ) (hx : R⁻¹ < ‖x‖ ∧ ‖x‖ < R)
    (hy : r⁻¹ < ‖y‖ ∧ ‖y‖ < r)
    (hol : DifferentiableOn ℂ (fun w => c contactRepairNN contactRepairNS contactRepairSS (x,w) - c contactRepairNN contactRepairSN contactRepairSS (x,w))
      {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) :
    let a := contactRepairNativeEdges r c
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairSN contactRepairNS (x,y) = c contactRepairNN contactRepairSN contactRepairNS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairSN contactRepairSS (x,y) = c contactRepairNN contactRepairSN contactRepairSS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairNN contactRepairNS contactRepairSS (x,y) = c contactRepairNN contactRepairNS contactRepairSS (x,y) ∧
    p1p1CechDelta1 1 1 a contactRepairSN contactRepairNS contactRepairSS (x⁻¹,y) = c contactRepairSN contactRepairNS contactRepairSS (x⁻¹,y) := by
  unfold T_5_contact_repair_ordered_laurent_faces at contactRepairOrderedLaurentFaces
  have pos := zero_lt_one.trans hr
  have xn : x ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (pos.trans hR)).trans hx.1)
  have membership : (x,y) ∈ p1p1Overlap4 R contactRepairNN contactRepairSN contactRepairNS contactRepairSS :=
    ⟨⟨hx.2,fun _ => hx.1⟩,hy.2.trans hR,fun _ => (inv_anti₀ pos hR.le).trans_lt hy.1⟩
  have h := closed contactRepairNN contactRepairSN contactRepairNS contactRepairSS (x,y) membership
  simp [contactRepairNN,contactRepairSN,contactRepairNS,contactRepairSS,p1p1CechDelta2,p1p1Read,p1p1Mult,p1FactorMult,p1p1Coord,p1FactorCoord] at h
  have dec := contactRepairOrderedLaurentFaces 1 r R hr hR
    (fun w => c contactRepairNN contactRepairSN contactRepairNS (x,w)) (fun w => c contactRepairNN contactRepairSN contactRepairSS (x,w))
    (fun w => c contactRepairNN contactRepairNS contactRepairSS (x,w)) (fun w => x * c contactRepairSN contactRepairNS contactRepairSS (x⁻¹,w)) hol y hy.1 hy.2 h
  dsimp only at dec
  obtain ⟨_,_,third,last⟩ := dec
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp [contactRepairNN,contactRepairSN,contactRepairNS,contactRepairSS,contactRepairNativeEdges,p1p1CechDelta1,p1p1Read,p1p1Mult,p1FactorMult,
      p1p1Coord,p1FactorCoord,xn]
  · simp [contactRepairNN,contactRepairSN,contactRepairNS,contactRepairSS,contactRepairNativeEdges,p1p1CechDelta1,p1p1Read,p1p1Mult,p1FactorMult,
      p1p1Coord,p1FactorCoord]
  · simpa [contactRepairNN,contactRepairSN,contactRepairNS,contactRepairSS,contactRepairNativeEdges,p1p1CechDelta1,p1p1Read,p1p1Mult,p1FactorMult,
      p1p1Coord,p1FactorCoord] using third
  · apply mul_left_cancel₀ xn
    simpa [contactRepairNN,contactRepairSN,contactRepairNS,contactRepairSS,contactRepairNativeEdges,p1p1CechDelta1,p1p1Read,p1p1Mult,p1FactorMult,
      p1p1Coord,p1FactorCoord,mul_add,← mul_assoc,xn] using last

theorem S_5_contact_repair_native_faces_v1 (h1 : T_5_contact_repair_ordered_laurent_faces) : T_5_contact_repair_native_faces :=
  @S_5_contact_repair_native_faces_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
