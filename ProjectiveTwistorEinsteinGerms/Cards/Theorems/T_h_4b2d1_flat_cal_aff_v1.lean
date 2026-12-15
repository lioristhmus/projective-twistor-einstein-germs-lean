module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2d1: Flat `Λ = 0` Calibrated Affine Object, Moving Comparison,
and Lorentz Reality Involution (`T_h_4b2d1_flat_cal_aff_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
classical calibrated-affine geometry of the flat `Λ = 0` witness `flatCalAff` from Block B2d:
- `IsCalibratedAffineObject 0 flatCalAff` and `h4IsDarbouxCalibratedAffine flatCalAff`;
- atlas overlap/cocycle and exact sky coordinate formulas (`flatQ_inChart_iff`, `flatQ_atlasCoord`);
- `IsCalibratedAffinePhysicalArrow` for `(id, 1)`, `(id, central)`, and the moving point-displacing
  translation arrow `flatMovAffHom` (`base x = x + flatV0`);
- `IsCalibratedAffineRealityInvolution flatCalAff flatRealAffHom`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2d1: complete classical calibrated-affine witness geometry for the flat
`Λ = 0` twistor model (`flatCalAff`, `flatMovAffHom`, `flatRealAffHom`). -/
def T_h_4b2d1_flat_cal_aff_v1 : Prop :=
  let p9Proj : Fin 5 → (P9Pt →L[ℂ] ℂ) :=
    fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k
  let flatUY : P1P1Chart → Set P9Pt :=
    fun _ => {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}
  let flatOY : P1P1Chart → P1P1Chart → Set P9Pt :=
    fun σ τ =>
      {y ∈ flatUY σ |
        (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧
        (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}
  let flatSwapContact : P9Pt → P9Pt :=
    fun y => ![y 0, y 4, y 3, y 2, y 1]
  let flatPhi1 : P9Pt → P9Pt :=
    fun y => ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]
  let flatPhi2 : P9Pt → P9Pt :=
    fun y => ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]
  let flatPhiY : P1P1Chart → P1P1Chart → P9Pt → P9Pt :=
    fun σ τ y => (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)
  let flatCY : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
    fun σ τ y => (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)
  let flatAlphaY : P1P1Chart → P9Pt → (P9Pt →L[ℂ] ℂ) :=
    fun _ y => p9Proj 0 + y 2 • p9Proj 1 + y 3 • p9Proj 4
  let flatSgn : P1P1Chart → ℂ :=
    fun σ => (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)
  let flatA : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
    fun σ τ y =>
      if σ.1 = τ.1 then
        if σ.2 = τ.2 then 0 else flatSgn σ * y 2
      else
        if σ.2 = τ.2 then flatSgn σ * y 3 else flatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3)
  let flatSpin : Bool → ℂ → Fin 2 → ℂ :=
    fun a z => if a then ![z, 1] else ![1, z]
  let flatSpinDeriv : Bool → Fin 2 → ℂ :=
    fun a => if a then ![1, 0] else ![0, 1]
  let flatSkyF : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x
  let flatSkyD1 : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x
  let flatSkyD2 : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x
  let flatSkyPt : MPt → P1P1Chart → ℂ × ℂ → P9Pt :=
    fun x σ q => ![flatSkyF x σ q, q.1, -flatSkyD1 x σ q, -flatSkyD2 x σ q, q.2]
  let flatQ : MPt → Bool → Bool → ℂ × ℂ → P1P1Chart × P9Pt :=
    fun x a b z =>
      let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
      let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
      let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
      let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
      ((a', b'), flatSkyPt x (a', b') (q1, q2))
  let flatTau : MPt → Bool → Bool → ℂ × ℂ → P1P1Chart → ℂ :=
    fun x _ _ _ σ => x (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let flatCalAff : CalibratedAffineTuple P1P1Chart :=
    { U := flatUY
      O := flatOY
      phi := flatPhiY
      alpha := flatAlphaY
      c := flatCY
      Q := flatQ
      a := flatA
      tau := flatTau
      e0 := 1
      beta0 := 1 }
  let flatV0 : MPt := Pi.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)
  let flatShiftContact : MPt → P1P1Chart → P9Pt → P9Pt :=
    fun x σ y =>
      ![y 0 + flatSkyF x σ (y 1, y 4), y 1,
        y 2 - flatSkyD1 x σ (y 1, y 4), y 3 - flatSkyD2 x σ (y 1, y 4), y 4]
  let flatMovAffHom : CalibratedAffineHom P1P1Chart P1P1Chart :=
    { base := fun x => x + flatV0
      Vsrc := flatUY
      Vtgt := flatUY
      f := fun p => (p.1, flatShiftContact flatV0 p.1 p.2)
      fInv := fun p => (p.1, flatShiftContact (-flatV0) p.1 p.2)
      unit := flatCY
      shift := fun σ τ y => flatA σ τ y + flatTau flatV0 false false (0, 0) τ }
  let flatRealAffHom : CalibratedAffineHom P1P1Chart P1P1Chart :=
    { base := id
      Vsrc := flatUY
      Vtgt := flatUY
      f := fun p => ((p.1.2, p.1.1), flatSwapContact p.2)
      fInv := fun p => ((p.1.2, p.1.1), flatSwapContact p.2)
      unit := fun σ τ y => flatCY σ (τ.2, τ.1) y
      shift := fun σ τ y => flatA σ (τ.2, τ.1) y }
  -- (1) Flat calibrated affine object (Λ = 0) and exact Darboux normalization.
  IsCalibratedAffineObject 0 flatCalAff ∧
  h4IsDarbouxCalibratedAffine flatCalAff ∧
  -- (2) Contact overlap maps, involution, and triple cocycle.
  (∀ σ τ : P1P1Chart, Set.MapsTo (flatPhiY σ τ) (flatOY σ τ) (flatOY τ σ)) ∧
  (∀ (σ τ : P1P1Chart) (y : P9Pt), y ∈ flatOY σ τ → flatPhiY τ σ (flatPhiY σ τ y) = y) ∧
  (∀ (σ τ υ : P1P1Chart) (y : P9Pt),
    y ∈ flatOY σ τ → flatPhiY σ τ y ∈ flatOY τ υ →
    y ∈ flatOY σ υ ∧ flatPhiY τ υ (flatPhiY σ τ y) = flatPhiY σ υ y) ∧
  -- (3) Exact chart membership and atlas coordinates of all flat skies `flatQ x`.
  (∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
    AtlasInChart flatOY (flatQ x a b z) σ ↔
      (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
      (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2)) ∧
  (∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
    AtlasInChart flatOY (flatQ x a b z) σ →
    atlasCoord flatPhiY (flatQ x a b z) σ = flatSkyPt x σ (p1p1Coord (a, b) σ z)) ∧
  -- (4) Physical full-spin arrows for `id` with `1` and `central`, and moving arrow `flatMovAffHom`.
  IsCalibratedAffinePhysicalArrow flatCalAff flatCalAff (2 : ℝ) (fun _ => 1) id id
    (idCalibratedAffineHom flatCalAff) 1 ∧
  IsCalibratedAffinePhysicalArrow flatCalAff flatCalAff (2 : ℝ) (fun _ => 1) id id
    (idCalibratedAffineHom flatCalAff) FullSpinGroup.central ∧
  IsCalibratedAffinePhysicalArrow flatCalAff flatCalAff (2 : ℝ) (fun _ => 1) id id
    flatMovAffHom 1 ∧
  -- (5) Calibrated affine reality involution `flatRealAffHom`.
  IsCalibratedAffineRealityInvolution flatCalAff flatRealAffHom

end ProjectiveTwistorEinsteinGerms.Cards

end
