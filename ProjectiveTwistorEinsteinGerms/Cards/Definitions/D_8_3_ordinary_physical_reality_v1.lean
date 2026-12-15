module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1

/-!
# Section 8.3–8.4 Ordinary Layer Definitions: Physical Spin Arrows, Definition 2.3 Moving Calibration `j_B`, and Coupled Lorentz Reality `Γ ∘ 𝔠 ∘ d_rec`

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) for the ordinary-object
layer `𝔚_Λ` of:
- Definition 2.3 moving calibration `j_B : 𝒪_s(1) → 𝒪_t(1)` (manuscript L215–216);
- Theorem 8.3 ordinary physical spin arrows and representative action `Γ ∘ R_{a,A} ∘ d_rec`
  (manuscript §8.3 L1668–1676, Theorem 2.4 L242–245);
- Proposition 8.4 coupled Lorentzian reality `Γ ∘ 𝔠 ∘ d_rec` and real ordinary spin arrows
  (manuscript §8.4 L1687–1696, Theorem 2.4 L244–245).

### Arrow-orientation convention (manuscript L1653, L1671)
For metric pullbacks `F : g_s → g_t` (`F^* g_t = g_s`), moving ray/affine arrows `S_s → S_t`, and
ordinary physical arrows `W_s → W_t`, `IsOrdinaryPhysicalArrow Λ W_s a A W_t` is defined as
`IsSourceArrow Λ (ordinaryRecordPair Λ W_t) a A (ordinaryRecordPair Λ W_s)`, matching
`T_8_3_general_germ_physical_hom_v1` and `T_8_3_ray_affine_physical_hom_v1` identically
(`d_rec W_s = R_{a, A}(d_rec W_t)`). Covariantly on source records, `ordinaryPushforward Λ a A W`
computes `Γ(R_{a, A}(d_rec W))`, so `IsOrdinaryPhysicalArrow Λ (ordinaryPushforward Λ a A W) a A W`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix Classical

/-! ### 1. Independent Ordinary Free-Record Pair, Physical Spin Arrows, and Representative Action (§8.3) -/

/-- The independently decoded complete free curvature record pair `(U⁺(W), U⁻(W))` of an ordinary
twistor object `W : OrdinaryTuple ι` (`Spinor.FreeLists ℂ`). -/
def ordinaryRecordPair {ι : Type} (Λ : ℂ) (W : OrdinaryTuple ι) : Spinor.FreeLists ℂ :=
  fun r =>
    (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ r,
     ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ r)

/-- Independent physical spin-arrow admission `W_s → W_t` on `𝔚_Λ` (manuscript L1653, L1671):
`d_rec W_s = R_{a, A}(d_rec W_t)`, matching the metric/ray/affine pullback arrow convention
`IsSourceArrow Λ U_target a A U_source` of `D_8_3_physical_spin_arrows_v1` and
`D_8_3_ray_affine_physical_hom_v1`. -/
def IsOrdinaryPhysicalArrow {ι₁ ι₂ : Type} (Λ : ℂ)
    (W_s : OrdinaryTuple ι₁) (a : Point) (A : FullSpinGroup.Spin)
    (W_t : OrdinaryTuple ι₂) : Prop :=
  IsSourceArrow Λ (ordinaryRecordPair Λ W_t) a A (ordinaryRecordPair Λ W_s)

/-- Original Čech input representative `(F₂[U⁺], F₋₆[U⁻])` encoded from a complete free record
list `U : Spinor.FreeLists ℂ`. -/
def ordinaryRecordInput (U : Spinor.FreeLists ℂ) : OriginalInputRep :=
  (ordinaryEncodePlusRep (fun r => (U r).1),
   ordinaryEncodeMinusRep (fun r => (U r).2))

/-- The unique target record `R_{a, A} U` of an admissible source instruction `(a, A)` on `U`,
defaulting to the zero list when no horizontal record flow curve exists. -/
def ordinarySourceTarget (Λ : ℂ) (U : Spinor.FreeLists ℂ)
    (a : Point) (A : FullSpinGroup.Spin) : Spinor.FreeLists ℂ :=
  if h : ∃ V : Spinor.FreeLists ℂ, IsSourceArrow Λ U a A V then
    Classical.choose h
  else
    fun _ => (0, 0)

/-- Covariant representative action `Γ(R_{a, A}(d_rec W))` on ordinary objects (manuscript L1675),
returning a registered two-chart ordinary representative whose decoded record is `R_{a, A}(d_rec W)`. -/
def ordinaryPushforward {ι : Type} (Λ : ℂ) (a : Point) (A : FullSpinGroup.Spin)
    (W : OrdinaryTuple ι) : OrdinaryTuple Bool :=
  ordinaryRegister Λ (ordinaryRecordInput (ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A))

/-- Relational characterization of the covariant representative action `W' ≃ Γ(R_{a, A}(d_rec W))`:
there exists `V = R_{a, A}(d_rec W)` such that `W'` is fixed-mark comparable to `Γ(V)`. -/
def IsOrdinaryRepresentativeAction {ι₁ ι₂ : Type} (Λ : ℂ)
    (W : OrdinaryTuple ι₁) (a : Point) (A : FullSpinGroup.Spin)
    (W' : OrdinaryTuple ι₂) : Prop :=
  ∃ V : Spinor.FreeLists ℂ,
    IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V ∧
    OrdinaryTupleComparable W' (ordinaryRegister Λ (ordinaryRecordInput V))

/-! ### 2. Definition 2.3 Moving Calibration `j_B : 𝒪_s(1) → 𝒪_t(1)` (Manuscript L215–216) -/

/-- Chart-pair `𝒪(-1)` scaling multiplier `μ` in `B · alphaPiUp a ζ = μ • alphaPiUp b w` for any
primed spin matrix `B : SpinConnectionAlgebra.SpinMatrix` and `ℙ¹` charts `a, b : Bool`.
When `b = a`, this coincides with `spinMobiusMult B a ζ` of `D_7_1_spin_gauge_lift`. -/
def spinMobiusChartMult (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ : ℂ) : ℂ :=
  if b then -(B.mulVec (alphaPiUp a ζ) 0) else B.mulVec (alphaPiUp a ζ) 1

/-- Induced Möbius coordinate `w = ℙ(B)(a, ζ)` read in target `ℙ¹` chart `b`.
When `b = a`, this coincides with `spinMobius B a ζ` of `D_7_1_spin_gauge_lift`. -/
def spinMobiusChartCoord (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ : ℂ) : ℂ :=
  (if b then B.mulVec (alphaPiUp a ζ) 1 else -(B.mulVec (alphaPiUp a ζ) 0)) /
    spinMobiusChartMult B a b ζ

/-- Induced degree-one bundle map `j_B : 𝒪_s(1) → 𝒪_t(1)` over `ℙ(B)` (manuscript L215–216)
acting on `𝒪(1)` fiber coordinates from source chart `(a, ζ)` to target chart
`(b, spinMobiusChartCoord B a b ζ)` as `c ↦ (spinMobiusChartMult B a b ζ)⁻¹ * c`. -/
def ordinaryDegOneMap (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ : ℂ) (c : ℂ) : ℂ :=
  (spinMobiusChartMult B a b ζ)⁻¹ * c

/-- Same-chart specialization of `j_B : 𝒪_s(1) → 𝒪_t(1)` written directly with `spinMobiusMult`. -/
def ordinaryDegOneMapSame (B : SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ : ℂ) (c : ℂ) : ℂ :=
  (spinMobiusMult B a ζ)⁻¹ * c

/-- Definition 2.3 moving degree-one calibration condition `κ_t ∘ f_L|_{ℓ_s} = j_B ∘ κ_s`
(manuscript L215–216) for a moving line comparison `(V, f, E)` with specified primed spin map
`B : SpinConnectionAlgebra.SpinMatrix`: at every central-line representative `(i, coord)` in `V`
and every target chart pair `(b, i')` where `spinMobiusChartMult B a b ζ ≠ 0`,
`E i i' coord * κ₂ b (spinMobiusChartCoord B a b ζ) i' = ordinaryDegOneMap B a b ζ (κ₁ a ζ i)`.
At `B = 1` this reduces to fixed-mark calibration `κ₁ = E * κ₂`; at `B = -1` it yields
`E * κ₂ = -κ₁`. -/
def IsOrdinaryMovingCalibration {ι₁ ι₂ : Type}
    (O₁ : ι₁ → ι₁ → Set (Fin 3 → ℂ)) (φ₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ₁ : MPt → Bool → ℂ → ι₁ × (Fin 3 → ℂ)) (κ₁ : Bool → ℂ → ι₁ → ℂ)
    (O₂ : ι₂ → ι₂ → Set (Fin 3 → ℂ)) (_φ₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ₂ : MPt → Bool → ℂ → ι₂ × (Fin 3 → ℂ)) (κ₂ : Bool → ℂ → ι₂ → ℂ)
    (V : ι₁ → Set (Fin 3 → ℂ)) (f : ι₁ × (Fin 3 → ℂ) → ι₂ × (Fin 3 → ℂ))
    (E : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ) (B : SpinConnectionAlgebra.SpinMatrix) : Prop :=
  ∀ (a b : Bool) (ζ : ℂ) (i : ι₁) (i' : ι₂),
    spinMobiusChartMult B a b ζ ≠ 0 →
    AtlasInChart O₁ (ℓ₁ 0 a ζ) i →
    atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ V i →
    AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' →
    AtlasInChart O₂ (ℓ₂ 0 b (spinMobiusChartCoord B a b ζ)) i' →
    E i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ b (spinMobiusChartCoord B a b ζ) i' =
      ordinaryDegOneMap B a b ζ (κ₁ a ζ i)

/-- Bundled form of `IsOrdinaryMovingCalibration` on `OrdinaryTuple` objects. -/
def IsOrdinaryTupleMovingCalibration {ι₁ ι₂ : Type}
    (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂)
    (V : ι₁ → Set (Fin 3 → ℂ)) (f : ι₁ × (Fin 3 → ℂ) → ι₂ × (Fin 3 → ℂ))
    (E : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ) (B : SpinConnectionAlgebra.SpinMatrix) : Prop :=
  IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ V f E B

/-! ### 3. Proposition 8.4 Coupled Lorentzian Reality `Γ ∘ 𝔠 ∘ d_rec` and Real Ordinary Spin Arrows -/

/-- Explicit antilinear involution `𝔠 : 𝒜_Λ → 𝒜_{star Λ}` on original Čech input representatives,
transferring `recordConjFreeLists` through the Theorem 3.1 flat-contour records and residue
encoders `F₂` and `F₋₆`. -/
def conjInputRep (a : OriginalInputRep) : OriginalInputRep :=
  ordinaryRecordInput
    (recordConjFreeLists fun r =>
      (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) r,
       residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) r))

/-- Proposition 8.4 coupled reality operator `Γ_{star Λ} ∘ 𝔠 ∘ d_rec_Λ : 𝔚_Λ → 𝔚_{star Λ}`
(manuscript L1689–1696) on arbitrary independent ordinary twistor objects `W : OrdinaryTuple ι`. -/
def ordinaryCoupledReality {ι : Type} (Λ : ℂ) (W : OrdinaryTuple ι) : OrdinaryTuple Bool :=
  ordinaryRegister (star Λ) (conjInputRep (ordinaryTupleDecodeInput Λ W))

/-- Real Lorentz physical spin arrow `W_s → W_t` on ordinary objects for real `Λ : ℝ`
(manuscript L1689–1696): `A ∈ SL_2(ℂ) ↪ SL_2(ℂ) × SL_2(ℂ)` (`IsRealLorentzSpin A`, retaining
`(-1, -1) ≠ (1, 1)`), real displacement `σ(a) = a`, and `IsOrdinaryPhysicalArrow (Λ : ℂ) W_s a A W_t`. -/
def IsOrdinaryRealPhysicalArrow {ι₁ ι₂ : Type} (Λ : ℝ)
    (W_s : OrdinaryTuple ι₁) (a : Point) (A : FullSpinGroup.Spin)
    (W_t : OrdinaryTuple ι₂) : Prop :=
  IsRealLorentzSpin A ∧
  LorentzWavePair.sigma a = a ∧
  IsOrdinaryPhysicalArrow (Λ : ℂ) W_s a A W_t

end ProjectiveTwistorEinsteinGerms.Cards

end
