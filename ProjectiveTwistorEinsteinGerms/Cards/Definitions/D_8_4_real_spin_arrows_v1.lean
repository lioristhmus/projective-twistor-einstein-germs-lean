module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinLorentz

/-!
# Section 8.4 Block LR4 Definitions: Real Lorentz Spin Subgroup, Conjugated Records, and Real Physical Spin-Isometries

Pure definition card (zero `T_*` / `C_*` / `S_*` imports, zero proof terms) for the real spin-arrow
part of Proposition 8.4 (manuscript §8.4, L1687–1695):

1. **Real Lorentz spin subgroup and spin conjugation:**
   - `spinConj A := (conjugateFactor A.2, conjugateFactor A.1)`: the antilinear involution on
     `SL_2(ℂ) × SL_2(ℂ)`.
   - `IsRealLorentzSpin A`: diagonal real Lorentz spin subgroup `A.2 = conjugateFactor A.1` inside
     `SL_2(ℂ) × SL_2(ℂ)`, retaining the central element `(-1, -1) ≠ (1, 1)`.
   - `realFrameOfComplex`, `realLorentzMatrix`, `IsSOPlus13`: induced `4 × 4` real matrix in
     `PhysicalFrame` and the proper orthochronous Lorentz condition `SO⁺(1, 3)`.
2. **Free-list conjugation and real coordinate conversions:**
   - `recordConjFreeLists`, `IsLorentzRealFreeLists`: the antilinear record involution `𝔠` on
     `Spinor.FreeLists ℂ` and its fixed-point condition.
   - `realToPoint`, `pointToReal`, `realifyMap`, `realBall`: conversion between `ℝ⁴`
     (`RealPoint`) and the Hermitian slice `{x : Point | sigma x = x}` via `PhysicalFrame`.
3. **Independent real physical spin-isometries and germ equivalence:**
   - `IsRealPhysicalSpinIsometry`, `RealPhysicalSpinArrowGermEq`: purely real-analytic physical
     isometry `(F_R, A)` carrying an explicit real Lorentz spin lift `IsRealLorentzSpin A` and
     retaining `(id, (-1, -1)) ≠ (id, (1, 1))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Antilinear involution on `SL_2(ℂ) × SL_2(ℂ)` conjugating entries and swapping spin factors. -/
def spinConj (A : FullSpinGroup.Spin) : FullSpinGroup.Spin :=
  (FullSpinLorentz.conjugateFactor A.2, FullSpinLorentz.conjugateFactor A.1)

/-- The real Lorentz spin subgroup `SL(2, ℂ) ↪ SL_2(ℂ) × SL_2(ℂ)` consisting of pairs
`(u, conj u)`, retaining the nontrivial central element `(-1, -1) ≠ (1, 1)`. -/
def IsRealLorentzSpin (A : FullSpinGroup.Spin) : Prop :=
  A.2 = FullSpinLorentz.conjugateFactor A.1

/-- Antilinear involution `𝔠` on complete free record lists `Spinor.FreeLists ℂ`. -/
def recordConjFreeLists (U : Spinor.FreeLists ℂ) : Spinor.FreeLists ℂ :=
  fun r => (recordConjPlus r (U r).2, recordConjMinus r (U r).1)

/-- The `𝔠`-fixed Lorentz reality predicate on a complete free record list `(Λ, U)`. -/
def IsLorentzRealFreeLists (Λ : ℂ) (U : Spinor.FreeLists ℂ) : Prop :=
  IsLorentzRealRecordPair Λ (fun r => (U r).1) (fun r => (U r).2)

/-- Inclusion `ℝ⁴ ↪ Point` onto the Hermitian slice via `PhysicalFrame.coordinatesToPoint`. -/
def realToPoint (u : RealPoint) : Point :=
  PhysicalFrame.coordinatesToPoint (ofRealVec u)

/-- Real coordinate readout `Point → ℝ⁴` via `PhysicalFrame.pointToCoordinates`. -/
def pointToReal (x : Point) : RealPoint :=
  fun j => (PhysicalFrame.pointToCoordinates x j).re

/-- Restriction of a map `F : Point → Point` to `ℝ⁴` in `PhysicalFrame`. -/
def realifyMap (F : Point → Point) : RealPoint → RealPoint :=
  fun u => pointToReal (F (realToPoint u))

/-- Real `4 × 4` matrix readout of a complex `Point`-endomorphism matrix in `PhysicalFrame`. -/
def realFrameOfComplex (M : Matrix Index Index ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ((physFrameInvMatrix * M * physFrameMatrix) i j).re

/-- Induced real `4 × 4` Lorentz matrix of `A ∈ SL_2(ℂ) × SL_2(ℂ)` in `PhysicalFrame`. -/
def realLorentzMatrix (A : FullSpinGroup.Spin) : Matrix (Fin 4) (Fin 4) ℝ :=
  realFrameOfComplex (FullSpinGroup.vectorMatrix A)

/-- Proper orthochronous Lorentz group `SO⁺(1, 3)` predicate for signature `(+,-,-,-)`. -/
def IsSOPlus13 (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Lᵀ * minkowskiMatrix * L = minkowskiMatrix ∧ L.det = 1 ∧ 0 < L 0 0

/-- Preimage in `ℝ⁴` of the complex open ball `Metric.ball (0 : Point) ρ`. -/
def realBall (ρ : ℝ) : Set RealPoint :=
  {u : RealPoint | realToPoint u ∈ Metric.ball (0 : Point) ρ}

/-- Real physical spin-isometry `(F_R, A)` from `gR` to `(hR, U, EhR)`:
`F_R` is real-analytic at `0`, maps `0` into `U`, carries an explicit real Lorentz spin lift
`IsRealLorentzSpin A` (retaining `(-1, -1) ≠ (1, 1)`), satisfies
`DF_R(0) = EhR (F_R 0) * realLorentzMatrix A`, and pulls back `hR` to `gR` near `0`. -/
def IsRealPhysicalSpinIsometry (gR hR : RealMetricField) (U : Set RealPoint)
    (EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ)
    (FR : RealPoint → RealPoint) (A : FullSpinGroup.Spin) : Prop :=
  IsRealLorentzSpin A ∧
  AnalyticAt ℝ FR 0 ∧
  FR 0 ∈ U ∧
  HasFDerivAt FR (Matrix.toLin' (EhR (FR 0) * realLorentzMatrix A)).toContinuousLinearMap 0 ∧
  realPullback FR hR =ᶠ[𝓝 (0 : RealPoint)] gR

/-- Germ equivalence of real physical spin-isometries: base maps agree as real germs at `0`
and full real spin lifts in `SL_2(ℂ) × SL_2(ℂ)` are literally equal. -/
def RealPhysicalSpinArrowGermEq (p₁ p₂ : (RealPoint → RealPoint) × FullSpinGroup.Spin) : Prop :=
  p₁.1 =ᶠ[𝓝 (0 : RealPoint)] p₂.1 ∧ p₁.2 = p₂.2

end ProjectiveTwistorEinsteinGerms.Cards
