module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Theorem 7.4 & Theorem 2.4 Cross-Inverses (§7.3, manuscript L1471–1509, L227–243):
# Independent Decoder `d_rec : 𝔚_Λ → 𝒜_Λ`, Both Counits on All Independent `𝔚_Λ`,
# and Mutual Cross-Inverses `𝒢 ∘ d_rec : 𝔚_Λ → 𝔖_Λ` and `Γ ∘ ℰ : 𝔖_Λ → 𝔚_Λ`

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) completing Branch W3b and uniting
all three sides `(𝒜_Λ, 𝔖_Λ, 𝔚_Λ)` of Theorem 2.4 for every `Λ : ℂ` (including `Λ = 0`) and
arbitrary Weyl type, with NO generated-image assumption on `W ∈ 𝔚_Λ` and NO contactness
assumption on `τ`:

1. **Independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` on ALL independent `W ∈ 𝔚_Λ`** (arbitrary chart
   index type `{ι : Type}`): unique decoded free records `(U⁺(W), U⁻(W))`, valid original input
   `d_rec(W) = ordinaryTupleDecodeInput Λ W`, and exact recovery of `(ordinaryFreePlus, ordinaryFreeMinus)`.
2. **Both counits (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`) and full equivalence classification**:
   - `d_rec(Γ(a)) = a` (`OriginalInputEquiv` both ways) on all `IsOriginalInput a`;
   - `Γ(d_rec(W)) ≃ W` (`OrdinaryTupleComparable` both ways) on ALL independently admitted `W ∈ 𝔚_Λ`;
   - `OrdinaryTupleComparable W₁ W₂ ↔ OriginalInputEquiv (d_rec W₁) (d_rec W₂)` on ALL independent
     `W₁, W₂ ∈ 𝔚_Λ`.
3. **Theorem 2.4 cross-inverses `𝒢 ∘ d_rec` and `Γ ∘ ℰ` for any fixed presentation `P`
   (`IsP59RepairPresentation P ∧ HasSinglePRoundTrip P`)**:
   - `(Γ ∘ ℰ) ∘ (𝒢 ∘ d_rec) ≃ id_{𝔚_Λ}` on every independent `W ∈ 𝔚_Λ`;
   - `(𝒢 ∘ d_rec) ∘ (Γ ∘ ℰ) ≃ id_{𝔖_Λ}` (with two-sided faithfulness `RayComparisonGermEqT` and
     fixed-mark isometries `IsFixedMarkIsometryVia`) on every independently admitted ray object
     `S ∈ 𝔖_Λ`;
   - mutual preservation of equivalences between `OrdinaryTupleComparable` on `𝔚_Λ` and
     `RayComparableT` on `𝔖_Λ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology

/-- Theorem 7.4 (§7.3) and Theorem 2.4 cross-inverses milestone: on ALL independently admitted
ordinary twistor objects `W ∈ 𝔚_Λ` (arbitrary `Λ : ℂ` including `Λ = 0`, arbitrary index type
`ι : Type`, no generated-image assumption, no contactness assumption on `τ`), the decoder
`d_rec := ordinaryTupleDecodeInput Λ` and registration `Γ := ordinaryRegister Λ` are mutual
inverses (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`), classify `OrdinaryTupleComparable`, and for any fixed
presentation `P` satisfying `IsP59RepairPresentation P` and `HasSinglePRoundTrip P` compose with
the single-`P` ray generator `𝒢` and ray decoder `ℰ` to yield mutual cross-inverses `𝒢 ∘ d_rec`
and `Γ ∘ ℰ` between `𝔚_Λ` and `𝔖_Λ`. -/
def T_7_4_ordinary_counits_and_cross_inverses : Prop :=
  -- (1) Independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` on ALL independent `W ∈ 𝔚_Λ`
  (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    (∃! p : ((r : ℕ) → Spinor.FreePlus ℂ r) × ((r : ℕ) → Spinor.FreeMinus ℂ r),
      IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ p.1 p.2) ∧
    IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)
      (ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ W) ∧
    generationPlus (ordinaryTupleDecodeInput Λ W) =
      ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
    generationMinus (ordinaryTupleDecodeInput Λ W) =
      ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) ∧
  -- (2) Both counits (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`) and full equivalence classification
  (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
    IsOrdinaryTuple Λ (ordinaryRegister Λ a) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) ∧
    OriginalInputEquiv (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) a ∧
    OriginalInputEquiv a (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a))) ∧
  (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    OrdinaryTupleComparable (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W)) W ∧
    OrdinaryTupleComparable W (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W))) ∧
  (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
    IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
    (OrdinaryTupleComparable W₁ W₂ ↔
      OriginalInputEquiv (ordinaryTupleDecodeInput Λ W₁) (ordinaryTupleDecodeInput Λ W₂))) ∧
  -- (3) Theorem 2.4 cross-inverses `𝒢 ∘ d_rec : 𝔚_Λ → 𝔖_Λ` and `Γ ∘ ℰ : 𝔖_Λ → 𝔚_Λ` for any fixed `P`
  (∀ P : GenerationPresentation, IsP59RepairPresentation P → HasSinglePRoundTrip P →
    -- (3a) `𝔚_Λ → 𝔖_Λ → 𝔚_Λ`: `(Γ ∘ ℰ) ∘ (𝒢 ∘ d_rec) ≃ id_{𝔚_Λ}` on ALL independent `W ∈ 𝔚_Λ`
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      let aW := ordinaryTupleDecodeInput Λ W
      HasSinglePUnifiedGeneration P (singleGenerationInput Λ aW) ∧
      ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
        IsGeneratedRayAtOne (singleGenerationInput Λ aW) Wc B 0 →
        ∃ gW : MetricField,
          RayRecoversT (B.ray 0 1) gW ∧
          IsMarkedEinsteinGerm Λ gW ∧
          germPlusRecord Λ gW = ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
          germMinusRecord Λ gW = ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
          (∃ δ ρ : ℝ, IsOriginalInput (germInput Λ gW δ ρ) ∧
            OriginalInputEquiv (germInput Λ gW δ ρ) aW) ∧
          (∀ δ ρ : ℝ, IsOriginalInput (germInput Λ gW δ ρ) →
            OriginalInputEquiv (germInput Λ gW δ ρ) aW ∧
            OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ gW δ ρ)) W ∧
            OrdinaryTupleComparable W (ordinaryRegister Λ (germInput Λ gW δ ρ)))) ∧
    -- (3b) `𝔖_Λ → 𝔚_Λ → 𝔖_Λ`: `(𝒢 ∘ d_rec) ∘ (Γ ∘ ℰ) ≃ id_{𝔖_Λ}` on ALL independent `S ∈ 𝔖_Λ`
    (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      (∃ gS : MetricField, RayRecoversT S gS ∧ IsMarkedEinsteinGerm Λ gS) ∧
      ∀ gS : MetricField, RayRecoversT S gS →
        IsMarkedEinsteinGerm Λ gS ∧
        (∃ δ ρ : ℝ, IsOriginalInput (germInput Λ gS δ ρ)) ∧
        ∀ δ ρ : ℝ, IsOriginalInput (germInput Λ gS δ ρ) →
          let WS := ordinaryRegister Λ (germInput Λ gS δ ρ)
          let aDec := ordinaryTupleDecodeInput Λ WS
          IsOrdinaryTuple Λ WS ∧
          IsOriginalInput aDec ∧
          OriginalInputEquiv aDec (germInput Λ gS δ ρ) ∧
          HasSinglePUnifiedGeneration P (singleGenerationInput Λ aDec) ∧
          ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
            IsGeneratedRayAtOne (singleGenerationInput Λ aDec) Wc B 0 →
            ∃ g' : MetricField,
              RayRecoversT (B.ray 0 1) g' ∧
              IsMarkedEinsteinGerm Λ g' ∧
              FixedMarkIsometric g' gS ∧
              FixedMarkIsometric gS g' ∧
              (∃ h₁ : RayHom K5Chart ι,
                IsRayComparisonT (B.ray 0 1) S h₁ ∧ IsFixedMarkIsometryVia (RayHom.base h₁) g' gS) ∧
              (∃ h₂ : RayHom ι K5Chart,
                IsRayComparisonT S (B.ray 0 1) h₂ ∧ IsFixedMarkIsometryVia (RayHom.base h₂) gS g') ∧
              RayComparableT (B.ray 0 1) S ∧
              RayComparableT S (B.ray 0 1) ∧
              (∀ h h' : RayHom K5Chart ι,
                IsRayComparisonT (B.ray 0 1) S h → IsRayComparisonT (B.ray 0 1) S h' →
                (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
                RayComparisonGermEqT (B.ray 0 1) S h h') ∧
              (∀ h h' : RayHom ι K5Chart,
                IsRayComparisonT S (B.ray 0 1) h → IsRayComparisonT S (B.ray 0 1) h' →
                (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
                RayComparisonGermEqT S (B.ray 0 1) h h')) ∧
    -- (3c) Mutual equivalence preservation between `𝔚_Λ` and `𝔖_Λ`
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ → OrdinaryTupleComparable W₁ W₂ →
      ∀ (Wc₁ Wc₂ : CartanGenerationWitness 0)
        (B₁ B₂ : AnalyticGenerationNormalization 0),
        IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0 →
        IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0 →
        RayComparableT (B₁.ray 0 1) (B₂.ray 0 1) ∧ RayComparableT (B₂.ray 0 1) (B₁.ray 0 1)) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type), Fintype ι₁ → Fintype ι₂ →
      ∀ (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂) (g₁ g₂ : MetricField),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        RayComparableT S₁ S₂ →
        ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
          IsOriginalInput (germInput Λ g₁ δ₁ ρ₁) →
          IsOriginalInput (germInput Λ g₂ δ₂ ρ₂) →
          OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ g₁ δ₁ ρ₁))
            (ordinaryRegister Λ (germInput Λ g₂ δ₂ ρ₂)) ∧
          OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ g₂ δ₂ ρ₂))
            (ordinaryRegister Λ (germInput Λ g₁ δ₁ ρ₁))))

end ProjectiveTwistorEinsteinGerms.Cards
