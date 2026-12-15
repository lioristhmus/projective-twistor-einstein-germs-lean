module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_original_input
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

/-!
# Proposition 7.3 & Theorem 7.4 Definitions: Massless Free Records, Ordinary Registration `Γ`, and Independent Decoder `d_rec`

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports) for Paper v1.1 §§7.2–7.3
(L1408–1509) and Theorem 2.4 (L227–243):

1. `negMasslessArray`, `negMasslessFreeRecord`, and `linearizedNegWeyl`:
   the ordered partial derivatives and separately averaged free-record readout `U_r⁻ ∈ W_r⁻`
   of a curved negative-chirality massless spin-2 field `ψ`, together with the 1-parameter
   linearized negative Weyl spinor `∂_t|_{t=0} Ψ⁻(g_t, E_t)`.
2. `OrdinaryTuple`, `IsOrdinaryTuple`, `OrdinaryTupleComparable`, and `IsNormalizedQuotientOrdinary`:
   bundled ordinary twistor data over an arbitrary chart index type `ι : Type`, and the normalized
   two-chart short alpha-leaf quotient predicate over a marked normal self-dual Einstein background.
3. `IsOrdinaryDecodedRecords`, `ordinaryFreePlus`, `ordinaryFreeMinus`, `ordinaryDecodeInput`,
   and `ordinaryTupleDecodeInput`:
   the actual independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` defined on ALL independently admitted
   ordinary twistor objects (with no generated-image assumption and no contactness assumption on `τ`).
4. `IsOrdinaryRegisteredObj` and `ordinaryRegister`:
   the registration map `Γ : 𝒜_Λ → 𝔚_Λ` assigning to `(Λ, a)` a normalized two-chart short-leaf
   quotient `(Z(g_+), K_Z(ψ))` carrying the exact free records `(U⁺(a), U⁻(a))`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix Classical

/-- Ordered partial derivatives `∂_{A₁A'₁}⋯∂_{A_rA'_r} ψ_{A'_{r+1}⋯A'_{r+4}}(0)` at the mark,
with primed slots `u : Fin r ⊕ Fin 4 → SpinIndex` (derivative primed slots `inl k`, field slots
`inr i`) and unprimed derivative slots `p : Fin r → SpinIndex`. -/
def negMasslessArray (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (r : ℕ) :
    HighestSpinor.Array r := fun u p =>
  iteratedFDeriv ℂ r (fun x => ψ x (fun i => u (Sum.inr i))) 0
    (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))

/-- Complete negative-chirality free record `r ↦ U_r⁻ ∈ W_r⁻` read at the mark from a curved
negative massless spin-2 field `ψ` via the separately averaged projection
`HighestSpinor.minusProjection`. -/
def negMasslessFreeRecord (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (r : ℕ) :
    Spinor.FreeMinus ℂ r :=
  HighestSpinor.minusProjection (negMasslessArray ψ r)

/-- Linearized negative Weyl spinor `ψ_ε(x) = ∂_t|_{t=0} Ψ⁻(g_t, E_t)(x)` along a 1-parameter
deformation `(g_t, E_t)` of a marked normal Einstein background. -/
def linearizedNegWeyl (Λ : ℂ) (g : ℂ → MetricField)
    (E : ℂ → Point → Matrix Index Index ℂ) (x : Point) (B : Fin 4 → SpinIndex) : ℂ :=
  deriv (fun t : ℂ => negativeWeylSpinor Λ (g t) (E t) x (B 0) (B 1) (B 2) (B 3)) 0

/-- Bundled ordinary twistor object over an arbitrary chart index type `ι : Type`. -/
structure OrdinaryTuple (ι : Type) where
  U : ι → Set (Fin 3 → ℂ)
  O : ι → ι → Set (Fin 3 → ℂ)
  φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  ℓ : Point → Bool → ℂ → ι × (Fin 3 → ℂ)
  lam : ι → ι → (Fin 3 → ℂ) → ℂ
  aK : ι → (Fin 3 → ℂ) → ℂ
  τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)
  β : ι → ι → (Fin 3 → ℂ) → ℂ
  κ : Bool → ℂ → ι → ℂ

/-- Fallback dummy `OrdinaryTuple Bool` for the default branch of `Classical.choose`. -/
def defaultOrdinaryTuple : OrdinaryTuple Bool where
  U := fun _ => ∅
  O := fun _ _ => ∅
  φ := fun _ _ => id
  ℓ := fun _ a _ => (a, 0)
  lam := fun _ _ _ => 1
  aK := fun _ _ => 1
  τ := fun _ _ => 0
  β := fun _ _ _ => 0
  κ := fun _ ζ _ => ζ

/-- Bundled admission predicate `W ∈ 𝔚_Λ` (`IsOrdinaryObject Λ`). -/
def IsOrdinaryTuple {ι : Type} (Λ : ℂ) (W : OrdinaryTuple ι) : Prop :=
  IsOrdinaryObject Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ

/-- Bundled fixed-mark ordinary comparison `W₁ ≃ W₂` (`OrdinaryComparable`). -/
def OrdinaryTupleComparable {ι₁ ι₂ : Type} (W₁ : OrdinaryTuple ι₁)
    (W₂ : OrdinaryTuple ι₂) : Prop :=
  OrdinaryComparable W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ
    W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ

/-- A two-chart (`Bool`) ordinary twistor object over a marked normal self-dual Einstein
background `(h, ρ, E_q)` normalized in §E.2 short alpha-leaf quotient form with
`ℓ = e1QuotientSkyLine H_q`, `lam = e1TwoChartBundleTrans h E_q φ_q Γ_q`, and
`τ_q ∘ dH_q = alphaThetaForm` along `e1AlphaSection`. -/
def IsNormalizedQuotientOrdinary (Λ : ℂ)
    (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (κ_q : Bool → ℂ → Bool → ℂ) : Prop :=
  IsMarkedNormalEinsteinOn Λ h ρ ∧
  IsRadialFrameOn h ρ E_q ∧
  (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
    negativeWeylSpinor Λ h E_q x A B C D = 0) ∧
  R₀ ≤ ρ ∧
  IsE2ShortLeafData h E_q R₀ r ε U_q O_q φ_q H_q Γ_q ∧
  IsOrdinaryObject Λ U_q O_q φ_q (e1QuotientSkyLine H_q)
    (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_q κ_q ∧
  IsOrdinaryPhysicalScale O_q φ_q (e1QuotientSkyLine H_q)
    (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h ∧
  (∀ a : Bool, ∀ z ∈ U_q a, ∀ W : Point × ℂ,
    alphaThetaForm h E_q a (e1AlphaSection a z) W =
      τ_q a z (fderiv ℂ (H_q a) (e1AlphaSection a z) W))

/-- Decoded free curvature records `(Uplus, Uminus)` of an arbitrary independent ordinary
twistor object `W`, witnessed via any fixed-mark comparable normalized short-leaf quotient
`(Z(h), β_q)` and its curved Penrose contour `P_Z(β_q false true)`. -/
def IsOrdinaryDecodedRecords {ι : Type} (Λ : ℂ)
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : Point → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ)
    (Uplus : (r : ℕ) → Spinor.FreePlus ℂ r)
    (Uminus : (r : ℕ) → Spinor.FreeMinus ℂ r) : Prop :=
  ∃ (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (κ_q : Bool → ℂ → Bool → ℂ),
    IsNormalizedQuotientOrdinary Λ h ρ E_q R₀ r ε U_q O_q φ_q H_q Γ_q aK_q τ_q β_q κ_q ∧
    OrdinaryComparable U O φ ℓ lam aK τ β κ
      U_q O_q φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_q κ_q ∧
    Uplus = germPlusRecord Λ h ∧
    Uminus = negMasslessFreeRecord (e1CurvedContour2Chart h E_q H_q Γ_q (β_q false true))

/-- Decoded positive free curvature record `U⁺(W)` of an independent ordinary twistor object `W`. -/
def ordinaryFreePlus {ι : Type} (Λ : ℂ)
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : Point → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ) : (r : ℕ) → Spinor.FreePlus ℂ r :=
  if h : ∃ Uplus Uminus, IsOrdinaryDecodedRecords Λ U O φ ℓ lam aK τ β κ Uplus Uminus then
    Classical.choose h
  else
    fun _ => 0

/-- Decoded negative free curvature record `U⁻(W)` of an independent ordinary twistor object `W`. -/
def ordinaryFreeMinus {ι : Type} (Λ : ℂ)
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : Point → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ) : (r : ℕ) → Spinor.FreeMinus ℂ r :=
  if h : ∃ Uplus Uminus, IsOrdinaryDecodedRecords Λ U O φ ℓ lam aK τ β κ Uplus Uminus then
    Classical.choose (Classical.choose_spec h)
  else
    fun _ => 0

/-- Choose a valid standard neighborhood `(δ, ρ)` for the weight-`2` residue encoder `F₂[U⁺]`. -/
def ordinaryEncodePlusRep (Uplus : (r : ℕ) → Spinor.FreePlus ℂ r) : CechClassRep :=
  if h : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderPlus Uplus) then
    ((Classical.choose h).1, (Classical.choose h).2, residueEncoderPlus Uplus)
  else
    (1, 2, residueEncoderPlus Uplus)

/-- Choose a valid standard neighborhood `(δ, ρ)` for the weight-`-6` residue encoder `F₋₆[U⁻]`. -/
def ordinaryEncodeMinusRep (Uminus : (r : ℕ) → Spinor.FreeMinus ℂ r) : CechClassRep :=
  if h : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus Uminus) then
    ((Classical.choose h).1, (Classical.choose h).2, residueEncoderMinus Uminus)
  else
    (1, 2, residueEncoderMinus Uminus)

/-- The independent ordinary decoder `d_rec : 𝔚_Λ → 𝒜_Λ` returning an actual `OriginalInputRep`
built from the residue encoders of `ordinaryFreePlus` and `ordinaryFreeMinus`. -/
def ordinaryDecodeInput {ι : Type} (Λ : ℂ)
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : Point → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ) : OriginalInputRep :=
  (ordinaryEncodePlusRep (ordinaryFreePlus Λ U O φ ℓ lam aK τ β κ),
   ordinaryEncodeMinusRep (ordinaryFreeMinus Λ U O φ ℓ lam aK τ β κ))

/-- Bundled form of the independent ordinary decoder `d_rec : 𝔚_Λ → 𝒜_Λ`. -/
def ordinaryTupleDecodeInput {ι : Type} (Λ : ℂ) (W : OrdinaryTuple ι) : OriginalInputRep :=
  ordinaryDecodeInput Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ

/-- Characterization of a Proposition 7.3 registered ordinary object `Γ(a)` for `(Λ, a)`:
a normalized two-chart short-leaf quotient `(Z(g_+), K_Z(ψ))` over a marked normal self-dual
Einstein background `(g_+, E_+)` whose positive free record equals `generationPlus a` and whose
curved negative massless field `ψ` has free record equal to `generationMinus a`, with
cocycle `β = e1TwoChartCocycle (e1PenroseInverse g_+ E_+ φ Γ ψ)`. -/
def IsOrdinaryRegisteredObj (Λ : ℂ) (a : OriginalInputRep) (W : OrdinaryTuple Bool) : Prop :=
  ∃ (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
    IsNormalizedQuotientOrdinary Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q W.aK W.τ W.β W.κ ∧
    W.ℓ = e1QuotientSkyLine H_q ∧
    W.lam = e1TwoChartBundleTrans h E_q W.φ Γ_q ∧
    IsNegMasslessOn h E_q ρ ψ ∧
    (∀ i j, W.β i j = e1TwoChartCocycle h E_q W.φ Γ_q (e1PenroseInverse h E_q W.φ Γ_q ψ) i j) ∧
    germPlusRecord Λ h = residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) ∧
    negMasslessFreeRecord ψ = residueFlatRecordMinus (residueFlatContourMinus a.2.2.2)

/-- The Proposition 7.3 registration rule `Γ : 𝒜_Λ → 𝔚_Λ`, assigning to each `(Λ, a)` a
registered two-chart normalized short-leaf ordinary twistor object. -/
def ordinaryRegister (Λ : ℂ) (a : OriginalInputRep) : OrdinaryTuple Bool :=
  if h : ∃ W : OrdinaryTuple Bool, IsOrdinaryRegisteredObj Λ a W then
    Classical.choose h
  else
    defaultOrdinaryTuple

end ProjectiveTwistorEinsteinGerms.Cards
