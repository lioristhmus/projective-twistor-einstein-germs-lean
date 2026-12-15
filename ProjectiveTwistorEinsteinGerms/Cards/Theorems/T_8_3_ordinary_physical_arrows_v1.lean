module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ordinary_physical_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Section 8.3 Block OA: Ordinary-Object Physical Spin Arrows, 4-Layer Hom Bijections, Groupoid Coherence, and Definition 2.3 Moving Calibration `j_B`

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) completing the ordinary-object layer
`𝔚_Λ` of Theorem 8.3 (manuscript §8.3, L1668–1676; Theorem 2.4, L242–245) and Definition 2.3
moving calibration `j_B : 𝒪_s(1) → 𝒪_t(1)` (manuscript L215–216) for ALL `Λ : ℂ` (including
`Λ = 0`), arbitrary Weyl type, arbitrary chart index types `{ι : Type}`, with no generated-image
or contactness assumption on `W ∈ 𝔚_Λ` and zero dependence on `T_6_3`:

1. **Independent physical arrow admissibility, `OrdinaryTupleComparable` invariance, and
   representative action `Γ ∘ R_{a,A} ∘ d_rec` (L1668–1676):**
   - `OrdinaryTupleComparable W₁ W₂ ↔ ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂`, hence
     `IsOrdinaryPhysicalArrow` is invariant under `OrdinaryTupleComparable` in both source and target;
   - every independent `W ∈ 𝔚_Λ` admits a marked normal Einstein realization `(h, ρh, Eh)`;
   - on every admissible `(a, A)` (including the entire normal ball `a ∈ ball 0 ρh` for all
     `A ∈ SL_2 × SL_2`), the representative action `W_rep := ordinaryPushforward Λ a A W = Γ(R_{a,A}(d_rec W))`
     lies in `𝔚_Λ`, recovers `V = R_{a,A}(d_rec W)`, and satisfies the Theorem 7.4 counit
     equivalence `IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep`.
2. **4-Layer Physical Spin-Isometry Hom Bijections (`Equiv`) and Nontrivial Central Spin Arrow
   (L242–243, L1641–1676):**
   - For arbitrary independent `W₁, W₂ ∈ 𝔚_Λ`, matching marked Einstein germs `g₁, g₂`, and
     matching ray objects `S₁, S₂ ∈ 𝔖_Λ` (both arbitrary `Fintype` ray tuples AND `𝒢 ∘ d_rec`
     generated ray objects `B₁.ray 0 1, B₂.ray 0 1` for any `P` with
     `IsP59RepairPresentation P ∧ HasSinglePRoundTrip P`), short ordinary physical arrows `Ord`
     are in mutually commuting explicit `Equiv` bijections with `Src`, `QMet`, `QRay`, and `QAff`,
     all preserving the full spin element `A ∈ SL_2 × SL_2`;
   - `(0, (-1, -1)) ≠ (0, (1, 1))` is an admissible self-arrow on every independent `W ∈ 𝔚_Λ`.
3. **Source-Dependent Groupoid Composition `(h_U(a, A b), K_U(a, A b) A B)`, Inverse `(-A⁻¹ a, A⁻¹)`,
   Exact `SL_2 × SL_2` Associativity, and Theorem 7.4 Counit Commutative Diagrams (L1655–1676).**
4. **Definition 2.3 Moving Calibration `j_B : 𝒪_s(1) → 𝒪_t(1)` and `B = -1` Action (L215–216):**
   - Algebraic spin-homomorphism laws (`j_1 = id`, `j_{-1} = -1`, `j_{B₁ B₂} = j_{B₁} ∘ j_{B₂}`);
   - Explicit central `B = -1` automorphism `(id, -lam)` on every independent `W ∈ 𝔚_Λ`
     (`(-lam)^2 = lam^2` preserving `τ`, `(-lam)^4 = lam^4` preserving `aK`, `(-lam)^6 = lam^6`
     preserving `β`, satisfying `IsOrdinaryMovingCalibration ... (-1)` and strictly separated from
     fixed-mark `B = 1` calibration since `κ ≠ 0`), plus central flip `-E` on any fixed-mark comparison;
   - General `B ∈ SL_2(ℂ)` (`B.det = 1`) germ uniqueness of the bundle lift `f_L` under
     `IsOrdinaryMovingCalibration`, uniquely determining the sign of `f_L`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_ordinary_physical_arrows_v1 : Prop :=
  -- (1) Independent admissibility, OrdinaryTupleComparable invariance, and representative action Γ R_{a,A} d_rec
  ((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔ ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂)) ∧
    (∀ (Λ : ℂ) (ι₁ ι₁' ι₂ ι₂' : Type)
        (W₁ : OrdinaryTuple ι₁) (W₁' : OrdinaryTuple ι₁')
        (W₂ : OrdinaryTuple ι₂) (W₂' : OrdinaryTuple ι₂'),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₁' →
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₂' →
      OrdinaryTupleComparable W₁ W₁' → OrdinaryTupleComparable W₂ W₂' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔ IsOrdinaryPhysicalArrow Λ W₁' a A W₂') ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
        IsMarkedEinsteinGerm Λ h ∧
        IsMarkedNormalEinsteinOn Λ h ρ ∧
        IsRadialFrameOn h ρ E ∧
        germRecordPair Λ h = ordinaryRecordPair Λ W) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (a : Point) (A : FullSpinGroup.Spin) (V : Spinor.FreeLists ℂ),
        IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V →
        ResidueFactorialPlus (fun r => (V r).1) →
        ResidueFactorialMinus (fun r => (V r).2) →
        let W_rep := ordinaryRegister Λ (ordinaryRecordInput V)
        W_rep = ordinaryPushforward Λ a A W ∧
        IsOriginalInput (ordinaryRecordInput V) ∧
        IsOrdinaryTuple Λ W_rep ∧
        ordinaryRecordPair Λ W_rep = V ∧
        IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
        IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
        ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
          (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          let V := ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A
          let W_rep := ordinaryPushforward Λ a A W
          IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V ∧
          V = germRecordPairAt Λ h Eh a A ∧
          ResidueFactorialPlus (fun r => (V r).1) ∧
          ResidueFactorialMinus (fun r => (V r).2) ∧
          IsOriginalInput (ordinaryRecordInput V) ∧
          IsOrdinaryTuple Λ W_rep ∧
          ordinaryRecordPair Λ W_rep = V ∧
          IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
          IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
          ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
            (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W : OrdinaryTuple ι₁) (W' : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W → IsOrdinaryTuple Λ W' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W' a A W →
        IsOriginalInput (ordinaryRecordInput (ordinaryRecordPair Λ W')) ∧
        IsOrdinaryTuple Λ (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable W' (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ a A W) W' ∧
        IsOrdinaryRepresentativeAction Λ W a A W')) ∧
  -- (2) 4-layer physical spin-isometry Hom bijections (Equiv) and nontrivial central arrow
  ((∀ (Λ : ℂ) (ιW₁ ιW₂ ιS₁ ιS₂ : Type), Fintype ιS₁ → Fintype ιS₂ →
      ∀ (W₁ : OrdinaryTuple ιW₁) (W₂ : OrdinaryTuple ιW₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (S₁ : RayTuple ιS₁) (S₂ : RayTuple ιS₂),
          IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
          ∀ (g₁ g₂ : MetricField),
            RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
            germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ →
            germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ →
            ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
              IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
                let Ord := {p : Point × FullSpinGroup.Spin //
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
                let Src := {p : Point × FullSpinGroup.Spin //
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                  IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
                let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                  IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Ray := {q : RayHom ιS₁ ιS₂ × FullSpinGroup.Spin //
                  IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Aff := {D : AffinePhysicalArrowData ιS₁ ιS₂ //
                  IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
                let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
                let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
                let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
                ∃ (eOrdSrc : Ord ≃ Src) (eOrdMet : Ord ≃ QMet)
                  (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
                  (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
                  (∀ p : Ord, (eOrdSrc p).1 = p.1) ∧
                  (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                  (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                  (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                  (∀ D : Aff, eRayAff.symm (Quot.mk _ D) =
                    Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩) ∧
                  (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
                  (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p)) ∧
    (∀ (P : GenerationPresentation), IsP59RepairPresentation P → HasSinglePRoundTrip P →
      ∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        (∃ (Wc₁ : CartanGenerationWitness 0) (B₁ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0) ∧
        (∃ (Wc₂ : CartanGenerationWitness 0) (B₂ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0) ∧
        ∀ (Wc₁ Wc₂ : CartanGenerationWitness 0)
          (B₁ B₂ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0 →
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0 →
          ∃ (g₁ g₂ hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            RayRecoversT (B₁.ray 0 1) g₁ ∧
            RayRecoversT (B₂.ray 0 1) g₂ ∧
            germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ ∧
            germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ ∧
            IsRayPullbackAdmissible Λ (B₂.ray 0 1) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ ∧
            ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
              let Ord := {p : Point × FullSpinGroup.Spin //
                p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
              let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
              let Ray := {q : RayHom K5Chart K5Chart × FullSpinGroup.Spin //
                IsRayPhysicalComparison (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ q.1 q.2}
              let Aff := {D : AffinePhysicalArrowData K5Chart K5Chart //
                IsAffinePhysicalSpinArrow (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ D}
              let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
              let QRay := Quot (fun q₁ q₂ : Ray =>
                RayPhysicalComparisonGermEq (B₁.ray 0 1) (B₂.ray 0 1) q₁.1 q₂.1)
              let QAff := Quot (fun D₁ D₂ : Aff =>
                AffinePhysicalArrowGermEq (B₁.ray 0 1) (B₂.ray 0 1) D₁.1 D₂.1)
              ∃ (eOrdMet : Ord ≃ QMet) (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
                (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
                (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
                (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p)) ∧
    (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
      ∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
        IsOrdinaryPhysicalArrow Λ W 0 1 W ∧
        IsOrdinaryPhysicalArrow Λ W 0 FullSpinGroup.central W ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ 0 1 W) W ∧
        OrdinaryTupleComparable W (ordinaryPushforward Λ 0 1 W) ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ 0 FullSpinGroup.central W) W ∧
        OrdinaryTupleComparable W (ordinaryPushforward Λ 0 FullSpinGroup.central W))) ∧
  -- (3) Source-dependent composition, inverse, exact SL_2 × SL_2 associativity, and Theorem 7.4 counit diagrams
  ((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
          IsOrdinaryPhysicalArrow Λ W₂ (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          IsArrowComposite h ρh Eh a A (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
          IsArrowComposite h ρh Eh a A 0 1 a A ∧
          IsArrowComposite h ρh Eh a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
          IsArrowComposite h ρh Eh 0 1 a A a A ∧
          IsArrowComposite h ρh Eh 0 FullSpinGroup.central a A a (FullSpinGroup.central * A) ∧
          IsOrdinaryPhysicalArrow Λ W
            (inverseInstruction a A).1 (inverseInstruction a A).2
            (ordinaryPushforward Λ a A W) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W)) W ∧
          OrdinaryTupleComparable W
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (b : Point) (B : FullSpinGroup.Spin),
                b ∈ Metric.ball (0 : Point) δ →
                IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                ∃! p : Point × FullSpinGroup.Spin,
                  IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                  p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                  IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ B : FullSpinGroup.Spin,
              ∃! p : Point × FullSpinGroup.Spin,
                IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃))
                  (ordinaryPushforward Λ p.1 p.2 W₃) ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ p.1 p.2 W₃)
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A B C : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
              ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                dL = dR ∧ LL = LR) ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (h₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ),
                IsMarkedNormalEinsteinOn Λ h₁ ρ₁ →
                IsRadialFrameOn h₁ ρ₁ E₁ →
                germRecordPair Λ h₁ = ordinaryRecordPair Λ W₁ →
                ∀ b ∈ Metric.ball (0 : Point) δ,
                  IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                  ∃ δ₂ > 0, δ₂ ≤ min δ ρ₁ ∧
                    ∀ c ∈ Metric.ball (0 : Point) δ₂,
                      ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                        IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                        IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                        IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                        IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                        dL = dR ∧ LL = LR ∧
                        dL ∈ Metric.ball (0 : Point) ρ₃ ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))
                          (ordinaryPushforward Λ dL LL W₃) ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ dL LL W₃)
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))))) ∧
  -- (4) Definition 2.3 moving calibration j_B : 𝒪_s(1) → 𝒪_t(1), B = -1 action, and f_L sign uniqueness
  (((∀ (B : SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult B a a ζ = spinMobiusMult B a ζ ∧
        spinMobiusChartCoord B a a ζ = spinMobius B a ζ ∧
        ordinaryDegOneMap B a a ζ c = ordinaryDegOneMapSame B a ζ c) ∧
      (∀ (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = 1 ∧
        spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
        ordinaryDegOneMap (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = c) ∧
      (∀ (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = -1 ∧
        spinMobiusChartCoord (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
        ordinaryDegOneMap (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = -c) ∧
      (∀ (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ c : ℂ),
        spinMobiusChartMult (-B) a b ζ = -spinMobiusChartMult B a b ζ ∧
        spinMobiusChartCoord (-B) a b ζ = spinMobiusChartCoord B a b ζ ∧
        ordinaryDegOneMap (-B) a b ζ c = -ordinaryDegOneMap B a b ζ c) ∧
      (∀ (B₁ B₂ : SpinConnectionAlgebra.SpinMatrix) (a b d : Bool) (ζ c : ℂ),
        spinMobiusChartMult B₂ a b ζ ≠ 0 →
        spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) ≠ 0 →
        spinMobiusChartMult (B₁ * B₂) a d ζ =
          spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) *
            spinMobiusChartMult B₂ a b ζ ∧
        spinMobiusChartCoord (B₁ * B₂) a d ζ =
          spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ) ∧
        ordinaryDegOneMap (B₁ * B₂) a d ζ c =
          ordinaryDegOneMap B₁ b d (spinMobiusChartCoord B₂ a b ζ)
            (ordinaryDegOneMap B₂ a b ζ c)) ∧
      (∀ (B : SpinConnectionAlgebra.SpinMatrix), B.det = 1 →
        ∀ (a : Bool) (ζ : ℂ), ∃ b : Bool, spinMobiusChartMult B a b ζ ≠ 0)) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      let E_neg : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.lam i i' y
      let b_id : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.β i i' y
      (∀ i, ∀ y ∈ W.U i, E_neg i i y = -1 ∧ W.lam i i y = 1) ∧
      (∀ i i', DifferentiableOn ℂ (fun y => E_neg i i' y)
        {y | y ∈ W.U i ∧ AtlasInChart W.O (id (i, y)) i'}) ∧
      (∀ i i₂ i' i₂' y y₂, y ∈ W.U i → y₂ ∈ W.U i₂ →
        AtlasSame W.O W.φ (i, y) (i₂, y₂) →
        AtlasInChart W.O (id (i, y)) i' →
        AtlasInChart W.O (id (i₂, y₂)) i₂' →
        E_neg i₂ i₂' y₂ * W.lam i i₂ y =
          W.lam i' i₂' (atlasCoord W.φ (id (i, y)) i') * E_neg i i' y) ∧
      (∀ i i' y, y ∈ W.U i → AtlasInChart W.O (id (i, y)) i' →
        E_neg i i' y ≠ 0 ∧
        W.aK i' (atlasCoord W.φ (id (i, y)) i') *
            (transJac (fun y' => atlasCoord W.φ (id (i, y')) i') y).det =
          E_neg i i' y ^ 4 * W.aK i y ∧
        ∀ w, W.τ i' (atlasCoord W.φ (id (i, y)) i')
            (fderiv ℂ (fun y' => atlasCoord W.φ (id (i, y')) i') y w) =
          E_neg i i' y ^ 2 * W.τ i y w) ∧
      (∀ i j i' j' y, y ∈ W.O i j → y ∈ W.U i → W.φ i j y ∈ W.U j →
        AtlasInChart W.O (id (i, y)) i' → AtlasInChart W.O (id (j, W.φ i j y)) j' →
        W.β i j y - E_neg i i' y ^ 6 * W.β i' j' (atlasCoord W.φ (id (i, y)) i') =
          W.lam i j y ^ 6 * b_id j j' (W.φ i j y) - b_id i i' y) ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        (-1 : SpinConnectionAlgebra.SpinMatrix) ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        FullSpinGroup.central.2.val ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
        (1 : SpinConnectionAlgebra.SpinMatrix) ∧
      ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        (1 : SpinConnectionAlgebra.SpinMatrix) ∧
      ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
        (-1 : SpinConnectionAlgebra.SpinMatrix)) ∧
    (∀ (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryDataPartial W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ →
      IsOrdinaryDataPartial W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ →
      ∀ (B : SpinConnectionAlgebra.SpinMatrix), B.det = 1 →
        ∀ (V : ι₁ → Set (Fin 3 → ℂ)) (f : ι₁ × (Fin 3 → ℂ) → ι₂ × (Fin 3 → ℂ)),
          IsAtlasNbhd W₁.U W₁.O W₁.φ V {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
          IsAtlasMapOn W₁.O W₁.φ W₂.O W₂.φ V f →
          (∀ (a b : Bool) (ζ : ℂ), spinMobiusChartMult B a b ζ ≠ 0 →
            AtlasMapsTo W₁.O W₁.φ W₂.O W₂.φ V f (W₁.ℓ 0 a ζ)
              (W₂.ℓ 0 b (spinMobiusChartCoord B a b ζ))) →
          (∀ (W₁' W₂' : ι₁ → Set (Fin 3 → ℂ)) (E₁ E₂ : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₂' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            (∀ i, W₁' i ⊆ V i) → (∀ i, W₂' i ⊆ V i) →
            (∀ i i', DifferentiableOn ℂ (E₁ i i')
              {y | y ∈ W₁' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
            (∀ i i', DifferentiableOn ℂ (E₂ i i')
              {y | y ∈ W₂' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
            (∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₁' i₂ →
              AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
              AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
              E₁ i₂ i₂' y₂ * W₁.lam i i₂ y =
                W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) →
            (∀ i i₂ i' i₂' y y₂, y ∈ W₂' i → y₂ ∈ W₂' i₂ →
              AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
              AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
              E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
                W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₂ i i' y) →
            (∀ i i' y, y ∈ W₁' i → AtlasInChart W₂.O (f (i, y)) i' →
              E₁ i i' y ≠ 0 ∧
              W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
                  (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
                E₁ i i' y ^ 4 * W₁.aK i y) →
            (∀ i i' y, y ∈ W₂' i → AtlasInChart W₂.O (f (i, y)) i' →
              E₂ i i' y ≠ 0 ∧
              W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
                  (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
                E₂ i i' y ^ 4 * W₁.aK i y) →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E₁ B →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₂' f E₂ B →
            ∃ W₀ : ι₁ → Set (Fin 3 → ℂ),
              IsAtlasNbhd W₁.U W₁.O W₁.φ W₀ {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} ∧
              (∀ i, W₀ i ⊆ W₁' i) ∧
              ∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₂' i₂ →
                AtlasIn W₁.O W₁.φ W₀ (i, y) → AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
                AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
                E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
                  W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) ∧
          (∀ (W₁' : ι₁ → Set (Fin 3 → ℂ)) (E : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            (∀ i, W₁' i ⊆ V i) →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E B →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
              (fun i i' y => -E i i' y) (-B) ∧
            ¬ IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
              (fun i i' y => -E i i' y) B)))

end ProjectiveTwistorEinsteinGerms.Cards

end
