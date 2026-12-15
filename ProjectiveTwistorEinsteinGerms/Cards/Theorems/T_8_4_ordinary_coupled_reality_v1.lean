module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ordinary_physical_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Section 8.4 Block LR7: Coupled Lorentzian Reality `Γ ∘ 𝔠 ∘ d_rec` and Real Spin Arrows on Ordinary Objects

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) completing the ordinary-object layer
`𝔚_Λ` of Proposition 8.4 (manuscript §8.4, L1687–1696; Theorem 2.4, L244–245) for ALL `Λ : ℂ` /
real `Λ : ℝ` (including `Λ = 0`), arbitrary Weyl type, arbitrary chart index types `{ι : Type}`,
with no generated-image or contactness assumption on `W ∈ 𝔚_Λ` and zero dependence on `T_6_3`:

1. **Basic properties of `conjInputRep` and `ordinaryCoupledReality Λ W = Γ_{star Λ}(𝔠(d_rec_Λ(W)))`
   for arbitrary `Λ : ℂ` and arbitrary independent `W ∈ 𝔚_Λ`:**
   - `IsOrdinaryTuple (star Λ) (ordinaryCoupledReality Λ W)`;
   - exact record conjugation `ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W) = recordConjFreeLists (ordinaryRecordPair Λ W)`
     and Čech conjugation `IsInputConj (d_rec W) (d_rec (ordinaryCoupledReality Λ W))`;
   - full `OrdinaryTupleComparable` invariance (both directions);
   - **involutivity modulo Theorem 7.4 counit**:
     `OrdinaryTupleComparable (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) W` (both ways);
   - intertwining of `Γ ∘ ℰ` with `conjRayTuple` on arbitrary independent ray objects `S ∈ 𝔖_Λ`.
2. **Grand Lorentzian Reality Classification Equivalence for real `Λ : ℝ` on ALL independent `W ∈ 𝔚_{(Λ:ℂ)}`:**
   The following are all equivalent:
   - (i) `IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W)`;
   - (ii) `IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W)`;
   - (iii) `OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W` (coupled reality fixed point);
   - (iv) `∃ gR, IsMarkedRealLorentzEinsteinGerm Λ gR ∧ ∃ g, IsComplexificationOf g gR` matching
     `(ordinaryFreePlus, ordinaryFreeMinus)`;
   - (v) for any `P` (`IsP59RepairPresentation P ∧ HasSinglePRoundTrip P`), the `𝒢 ∘ d_rec` generated
     ray object `B.ray 0 1` admits an involutive ray reality comparison `IsRayRealityInvolution`;
   together with surjectivity and `RealFixedMarkIsometric ↔ OrdinaryTupleComparable` classification.
3. **Full Compatibility with Theorem 8.3 Point/Frame Operations and Real Lorentz Spin Arrows
   (`T_8_4_real_spin_arrows_v1`):**
   - conjugation equivariance of `IsOrdinaryPhysicalArrow` under `(sigma, spinConj)` and
     `ordinaryCoupledReality`;
   - preservation of the `𝔠`-real ordinary locus under `IsOrdinaryRealPhysicalArrow` and
     `Γ ∘ R_{a,A} ∘ d_rec`;
   - explicit `Equiv` Hom bijection between real ordinary physical arrows `RealOrd` and real
     physical spin-isometry germs `QRealMet`, together with real source-dependent composition,
     inverse `(-A⁻¹ a, A⁻¹)`, exact `SL_2 × SL_2` associativity, and the nontrivial real central
     arrow `(0, (-1, -1)) ≠ (0, (1, 1))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_4_ordinary_coupled_reality_v1 : Prop :=
  -- (1) Basic properties of conjInputRep and ordinaryCoupledReality = Γ ∘ 𝔠 ∘ d_rec (arbitrary Λ : ℂ)
  (((∀ a : OriginalInputRep, IsOriginalInput a →
        IsOriginalInput (conjInputRep a) ∧
        IsInputConj a (conjInputRep a) ∧
        OriginalInputEquiv (conjInputRep (conjInputRep a)) a ∧
        OriginalInputEquiv a (conjInputRep (conjInputRep a))) ∧
      (∀ a₁ a₂ : OriginalInputRep, IsOriginalInput a₁ → IsOriginalInput a₂ →
        OriginalInputEquiv a₁ a₂ →
        OriginalInputEquiv (conjInputRep a₁) (conjInputRep a₂)) ∧
      (∀ a : OriginalInputRep, IsOriginalInput a →
        (IsLorentzRealInput a ↔ OriginalInputEquiv (conjInputRep a) a))) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ordinaryCoupledReality Λ W =
        ordinaryRegister (star Λ) (ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W))) ∧
      IsOrdinaryTuple (star Λ) (ordinaryCoupledReality Λ W) ∧
      ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W) =
        recordConjFreeLists (ordinaryRecordPair Λ W) ∧
      IsOriginalInput (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      IsInputConj (ordinaryTupleDecodeInput Λ W)
        (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      OriginalInputEquiv (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W))
        (conjInputRep (ordinaryTupleDecodeInput Λ W)) ∧
      OrdinaryTupleComparable (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) W ∧
      OrdinaryTupleComparable W (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W))) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₁) (ordinaryCoupledReality Λ W₂)) ∧
      (OrdinaryTupleComparable W₁ W₂ →
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₂) (ordinaryCoupledReality Λ W₁))) ∧
    (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (gS : MetricField), RayRecoversT S gS →
        IsRayObjectT (star Λ) (conjRayTuple S) ∧
        RayRecoversT (conjRayTuple S) (conjMetric gS) ∧
        ∀ (δ₁ ρ₁ δ₂ ρ₂ : ℝ),
          IsOriginalInput (germInput Λ gS δ₁ ρ₁) →
          IsOriginalInput (germInput (star Λ) (conjMetric gS) δ₂ ρ₂) →
          OrdinaryTupleComparable
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂))
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁))) ∧
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁)))
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂)))) ∧
  -- (2) Grand Lorentzian reality classification equivalence on independent ordinary objects (real Λ : ℝ)
  ((∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
      (IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W) ↔
        IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W)) ∧
      (IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W) ↔
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W)) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        ∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ g : MetricField, IsComplexificationOf g gR ∧
            germPlusRecord (Λ : ℂ) g =
              ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
            germMinusRecord (Λ : ℂ) g =
              ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)) ∧
    (∀ (P : GenerationPresentation), IsP59RepairPresentation P → HasSinglePRoundTrip P →
      ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
        ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput (Λ : ℂ) (ordinaryTupleDecodeInput (Λ : ℂ) W))
            Wc B 0 →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            ∃ h : RayHom K5Chart K5Chart, IsRayRealityInvolution (B.ray 0 1) h) ∧
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            RayComparableT (B.ray 0 1) (conjRayTuple (B.ray 0 1)))) ∧
    (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR →
      ∃ (W : OrdinaryTuple Bool) (g : MetricField),
        IsOrdinaryTuple (Λ : ℂ) W ∧
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ∧
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W) ∧
        IsComplexificationOf g gR ∧
        germRecordPair (Λ : ℂ) g = ordinaryRecordPair (Λ : ℂ) W) ∧
    (∀ (Λ : ℝ) (ι₁ ι₂ : Type) (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField)
        (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
      IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
      IsComplexificationOf g₁ gR₁ →
      IsComplexificationOf g₂ gR₂ →
      IsOrdinaryTuple (Λ : ℂ) W₁ →
      IsOrdinaryTuple (Λ : ℂ) W₂ →
      germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
      germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
      (RealFixedMarkIsometric gR₁ gR₂ ↔ OrdinaryTupleComparable W₁ W₂))) ∧
  -- (3) Compatibility with Theorem 8.3 point/frame operations and real Lorentz spin arrows
  (((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
            IsOrdinaryPhysicalArrow (star Λ)
              (ordinaryCoupledReality Λ W₁) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
      (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ →
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂))
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂))
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂)))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryRealPhysicalArrow Λ W₁ a A W₂ →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₂) W₂ ↔
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₁) W₁) ∧
          IsOrdinaryRealPhysicalArrow Λ W₂
            (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
      (∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι),
        IsOrdinaryTuple (Λ : ℂ) W →
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W →
        ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h ρh →
          IsLorentzRealGerm h →
          IsRadialFrameOn h ρh Eh →
          germRecordPair (Λ : ℂ) h = ordinaryRecordPair (Λ : ℂ) W →
          ∀ a ∈ Metric.ball (0 : Point) ρh, LorentzWavePair.sigma a = a →
          ∀ A : FullSpinGroup.Spin, IsRealLorentzSpin A →
            let W_rep := ordinaryPushforward (Λ : ℂ) a A W
            IsOrdinaryTuple (Λ : ℂ) W_rep ∧
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W_rep) W_rep ∧
            OrdinaryTupleComparable W_rep (ordinaryCoupledReality (Λ : ℂ) W_rep) ∧
            IsOrdinaryRealPhysicalArrow Λ W_rep a A W ∧
            IsOrdinaryRealPhysicalArrow Λ W
              (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep ∧
            OrdinaryTupleComparable
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep)
              W ∧
            OrdinaryTupleComparable W
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField),
          IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
          IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
          IsComplexificationOf g₁ gR₁ →
          IsComplexificationOf g₂ gR₂ →
          germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
          germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            IsMarkedNormalEinsteinOn (Λ : ℂ) hN₂ ρ₂ →
            IsLorentzRealGerm hN₂ →
            IsRadialFrameOn hN₂ ρ₂ E₂ →
            AnalyticAt ℂ φ₂ 0 → φ₂ 0 = 0 → HasFDerivAt φ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            AnalyticAt ℂ ψ₂ 0 → ψ₂ 0 = 0 → HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (fun x => φ₂ (ψ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (∀ x ∈ Metric.ball (0 : Point) ρ₂,
              AnalyticAt ℂ φ₂ x ∧ AnalyticAt ℂ ψ₂ (φ₂ x) ∧ ψ₂ (φ₂ x) = x ∧
              ActualNonlinearMetricPullback.pullback φ₂ g₂ =ᶠ[𝓝 x] hN₂ ∧
              ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (φ₂ x)] g₂ ∧
              φ₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φ₂ x) ∧
              E₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (E₂ x)) →
            (∀ u ∈ realBall ρ₂,
              ∀ᶠ v in 𝓝 (realifyMap φ₂ u), ∀ i j,
                toPhysMetric g₂ (ofRealVec v) i j = (gR₂ v i j : ℂ)) →
            let U_hR : Set RealPoint :=
              {u : RealPoint | realifyMap ψ₂ u ∈ realBall ρ₂ ∧ realifyMap φ₂ (realifyMap ψ₂ u) = u}
            let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
              fun u => realJacobian (realifyMap φ₂) (realifyMap ψ₂ u) *
                realFrameOfComplex (E₂ (realToPoint (realifyMap ψ₂ u)))
            let RealOrd := {p : Point × FullSpinGroup.Spin //
              p.1 ∈ Metric.ball (0 : Point) ρ₂ ∧ IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₂}
            let RealMet := {q : (RealPoint → RealPoint) × FullSpinGroup.Spin //
              IsRealPhysicalSpinIsometry gR₁ gR₂ U_hR EhR q.1 q.2}
            let QRealMet := Quot (fun q₁ q₂ : RealMet => RealPhysicalSpinArrowGermEq q₁.1 q₂.1)
            ∃ eRealOrdMet : RealOrd ≃ QRealMet,
              ∀ q : RealMet,
                (eRealOrdMet.symm (Quot.mk _ q)).1 =
                  (realToPoint (realifyMap ψ₂ (q.1.1 0)), q.1.2)) ∧
      (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
        ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
          IsOrdinaryRealPhysicalArrow Λ W 0 1 W ∧
          IsOrdinaryRealPhysicalArrow Λ W 0 FullSpinGroup.central W) ∧
      (∀ (Λ : ℝ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
        IsOrdinaryTuple (Λ : ℂ) W₂ → IsOrdinaryTuple (Λ : ℂ) W₃ →
        ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
          (E₃ E₂ : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₃ ρ₃ →
          IsLorentzRealGerm h₃ →
          IsRadialFrameOn h₃ ρ₃ E₃ →
          germRecordPair (Λ : ℂ) h₃ = ordinaryRecordPair (Λ : ℂ) W₃ →
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₂ ρ₂ →
          IsLorentzRealGerm h₂ →
          IsRadialFrameOn h₂ ρ₂ E₂ →
          germRecordPair (Λ : ℂ) h₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (a : Point) (A : FullSpinGroup.Spin),
            a ∈ Metric.ball (0 : Point) ρ₃ →
            IsOrdinaryRealPhysicalArrow Λ W₂ a A W₃ →
            (IsArrowComposite h₃ ρ₃ E₃ a A
                (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
              LorentzWavePair.sigma (inverseInstruction a A).1 = (inverseInstruction a A).1 ∧
              IsRealLorentzSpin (inverseInstruction a A).2) ∧
            (∃ δ > 0, δ ≤ ρ₂ ∧
              (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple (Λ : ℂ) W₁ →
                ∀ (b : Point) (B : FullSpinGroup.Spin),
                  b ∈ Metric.ball (0 : Point) δ →
                  IsOrdinaryRealPhysicalArrow Λ W₁ b B W₂ →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
              (∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ B : FullSpinGroup.Spin, IsRealLorentzSpin B →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    LorentzWavePair.sigma p.1 = p.1 ∧
                    IsRealLorentzSpin p.2 ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃))
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃) ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃)
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃)))) ∧
            (∀ B C : FullSpinGroup.Spin, IsRealLorentzSpin B → IsRealLorentzSpin C →
              ∃ δ > 0, δ ≤ ρ₂ ∧
                ∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ c ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma c = c →
                  ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                    IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                    IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                    IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                    IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                    LorentzWavePair.sigma ab = ab ∧ IsRealLorentzSpin AB ∧
                    LorentzWavePair.sigma bc = bc ∧ IsRealLorentzSpin BC ∧
                    LorentzWavePair.sigma dL = dL ∧ IsRealLorentzSpin LL ∧
                    dL = dR ∧ LL = LR))))

end ProjectiveTwistorEinsteinGerms.Cards

end
