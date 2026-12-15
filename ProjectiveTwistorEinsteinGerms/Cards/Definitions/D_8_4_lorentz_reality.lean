module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_lorentz_germ
public import ProjectiveTwistorEinsteinGerms.Curvature.LorentzWavePair
public import ProjectiveTwistorEinsteinGerms.Curvature.PhysicalFrame
public import ProjectiveTwistorEinsteinGerms.Spinor.MixedRecords

/-!
# Lorentzian reality definitions for Proposition 8.4 (Blocks RB and LR1–LR3)

Connects the existing spin-index conjugation `LorentzWavePair.sigma`,
`LorentzWavePair.sigmaMatrix`, orthonormal Hermitian soldering frame `PhysicalFrame.frame`,
and free-record conjugation (`recordConjPlus` / `recordConjMinus`, definitionally equal to
`OriginalGroupedInvolution.mixedKappa`) to:
- `IsLorentzRealGerm` (`σ`-invariant holomorphic metric germs) and `conjMetric`;
- `recordConjPlus` / `recordConjMinus` (the antilinear involution `𝔠` on free records)
  and its transfer `IsInputConj` / `IsLorentzRealInput` to original Čech classes via
  Theorem 3.1;
- `toPhysMetric` / `fromPhysMetric` / `restrictToRealMetric` / `IsComplexificationOf`
  bridging `RealMetricField` on `ℝ⁴` with `MetricField` on `Point`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix ComplexConjugate

/-- A holomorphic metric germ on `Point` is Lorentz-real when it is invariant under the
spin-index antiholomorphic involution `σ`. -/
def IsLorentzRealGerm (g : MetricField) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Point), g (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (g x)

/-- Conjugate metric field `x ↦ σ_mat (g (σ x))` associated with `g`. -/
def conjMetric (g : MetricField) : MetricField :=
  fun x => LorentzWavePair.sigmaMatrix (g (LorentzWavePair.sigma x))

/-- Antilinear involution `𝔠` sending a negative free record at order `r` to a positive one
(definitionally equal to `OriginalGroupedInvolution.mixedKappa r (r + 4)`). -/
def recordConjPlus (r : ℕ) (U : Spinor.FreeMinus ℂ r) : Spinor.FreePlus ℂ r :=
  (Spinor.mixedRecordLinearEquiv ℂ (r + 4) r).symm
    (fun k => conj (Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 U))

/-- Antilinear involution `𝔠` sending a positive free record at order `r` to a negative one
(definitionally equal to `OriginalGroupedInvolution.mixedKappa (r + 4) r`). -/
def recordConjMinus (r : ℕ) (U : Spinor.FreePlus ℂ r) : Spinor.FreeMinus ℂ r :=
  (Spinor.mixedRecordLinearEquiv ℂ r (r + 4)).symm
    (fun k => conj (Spinor.mixedComponent ℂ (r + 4) r k.2 k.1 U))

/-- The `𝔠`-fixed condition on `(Λ, U⁺, U⁻)`: real `Λ` and `U⁻ = 𝔠(U⁺)` at all orders. -/
def IsLorentzRealRecordPair (Λ : ℂ)
    (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) : Prop :=
  star Λ = Λ ∧ ∀ r : ℕ, Um r = recordConjMinus r (Up r)

/-- Transfer of the antilinear record involution `𝔠` to original Čech input pairs via the
exact residue dictionaries `F₂` and `F₋₆` of Theorem 3.1. -/
def IsInputConj (a b : OriginalInputRep) : Prop :=
  IsOriginalInput a ∧ IsOriginalInput b ∧
  ∃ (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) (δ ρ : ℝ),
    ResidueFactorialPlus Up ∧ ResidueFactorialMinus Um ∧
    IsOriginalInput ((δ, ρ, residueEncoderPlus Up), (δ, ρ, residueEncoderMinus Um)) ∧
    IsOriginalInput
      ((δ, ρ, residueEncoderPlus (fun r => recordConjPlus r (Um r))),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r)))) ∧
    OriginalInputEquiv a ((δ, ρ, residueEncoderPlus Up), (δ, ρ, residueEncoderMinus Um)) ∧
    OriginalInputEquiv b
      ((δ, ρ, residueEncoderPlus (fun r => recordConjPlus r (Um r))),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r))))

/-- An original Čech input pair is Lorentz-real (`𝔠`-fixed) when it is cohomologous to the
pair `(F₂[U⁺], F₋₆[𝔠(U⁺)])` for a factorially bounded positive list `U⁺`. -/
def IsLorentzRealInput (a : OriginalInputRep) : Prop :=
  IsOriginalInput a ∧
  ∃ (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (δ ρ : ℝ),
    ResidueFactorialPlus Up ∧
    IsOriginalInput
      ((δ, ρ, residueEncoderPlus Up),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r)))) ∧
    OriginalInputEquiv a
      ((δ, ρ, residueEncoderPlus Up),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r))))

/-- Complexified physical coordinates `ℂ⁴`. -/
abbrev PhysPoint := Fin 4 → ℂ

/-- A complex metric field expressed in the orthonormal Hermitian physical frame `ℂ⁴`. -/
abbrev PhysMetricField := PhysPoint → Matrix (Fin 4) (Fin 4) ℂ

/-- Real-to-complex coordinate inclusion `ℝ^N ↪ ℂ^N`. -/
def ofRealVec {N : ℕ} (u : Fin N → ℝ) : Fin N → ℂ := fun i => (u i : ℂ)

/-- Componentwise complex conjugation on `ℂ^N`. -/
def conjVec {N : ℕ} (z : Fin N → ℂ) : Fin N → ℂ := fun i => star (z i)

/-- Entrywise complex conjugation on complex matrices. -/
def conjMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => star (M i j)

/-- Column matrix of the orthonormal Hermitian soldering frame `PhysicalFrame.frame`. -/
def physFrameMatrix : Matrix Index (Fin 4) ℂ :=
  fun a j => PhysicalFrame.frame j a

/-- Inverse frame matrix sending spin-index coordinates `Point` to `PhysPoint`. -/
def physFrameInvMatrix : Matrix (Fin 4) Index ℂ :=
  LinearMap.toMatrix' PhysicalFrame.complexFrameEquiv.symm.toLinearMap

/-- Express a complex metric field on `Point` in the Hermitian physical frame `ℂ⁴`. -/
def toPhysMetric (g : MetricField) : PhysMetricField :=
  fun y => physFrameMatrixᵀ * g (PhysicalFrame.coordinatesToPoint y) * physFrameMatrix

/-- Transport a complex metric field in the physical frame `ℂ⁴` back to `Point`. -/
def fromPhysMetric (G : PhysMetricField) : MetricField :=
  fun x => physFrameInvMatrixᵀ * G (PhysicalFrame.pointToCoordinates x) * physFrameInvMatrix

/-- Real-slice restriction of a metric field on `Point`, read in `PhysicalFrame.realFrameEquiv`. -/
def restrictToRealMetric (g : MetricField) : RealMetricField :=
  fun u i j => (toPhysMetric g (ofRealVec u) i j).re

/-- `g` is a holomorphic Lorentz-real complexification of the real metric field `gR`. -/
def IsComplexificationOf (g : MetricField) (gR : RealMetricField) : Prop :=
  (∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
  IsLorentzRealGerm g ∧
  (∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j,
    toPhysMetric g (ofRealVec u) i j = (gR u i j : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards
