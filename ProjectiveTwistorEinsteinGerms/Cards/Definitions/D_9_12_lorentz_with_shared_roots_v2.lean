module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_every_retained_root_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v3

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- For both paired and real-slice data, fix the frame, recovered metric
and transport before the precision of the finite cover. Use that metric
at every retained pair of original endpoint roots for the comparisons
with the fixed source selection and the fixed objectwise beta. The real
branch derives the paired neighborhood and keeps the very same charts
for its real compatibility. -/
def Thm912LorentzWithSharedRootsAtV2
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites) : Prop :=
  (∀ (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1 F K Ω₀ →
    ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1 F K F.param ε ∧
      IsH4PrescribedFineRealDescentV1 F K ε ∧
      ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        (∀ p ∈ K, p ∈ F.param ∧ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
          (p, (0 : MPt)) ∈ F.base.pointCore ∧
          IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
          IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p,x)) ∧
          CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p,x))) ∧
        Thm912PairedRetainedRootsAtV2 P pick Can β F K G ∧
        let lift := fun δ : ℝ =>
          ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
            (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
            (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
            (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
            (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
            IsH4OriginalFineLiftV1 F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
              δ M paramSwap Ω n A W_gl P_gl
        (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε) ∧
  ∀ (realBase realRetained : Set (Fin k → ℝ)),
    IsRealSliceLorentzCompatibleOpFamilyV1 F realBase realRetained →
    let K_R := h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
    ∃ Ω₀ : Set (H1PassiveParameterV1 k), IsPairedLorentzCompatibleOpFamilyV1 F K_R Ω₀ ∧
      ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1 F K_R F.param ε ∧
        IsH4PrescribedFineRealDescentV1 F K_R ε ∧
        ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
          (r_G ρ_N r_N K_N Tm_N : ℝ)
          (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
          (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
          (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
          (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
          (∀ p ∈ K_R, p ∈ F.param ∧ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad ∧
            (p, (0 : MPt)) ∈ F.base.pointCore ∧
            IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
            IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p,x)) ∧
            CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p,x))) ∧
          Thm912PairedRetainedRootsAtV2 P pick Can β F K_R G ∧
          let lift := fun δ : ℝ =>
            ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
              (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
              IsH4OriginalFineLiftV1 F K_R Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
                δ M paramSwap Ω n A W_gl P_gl ∧
              IsH4OriginalFineRealCompatV1 D L realBase realRetained Rrad ρ_N r_N K_N Tm_N
                gN F_N γ_N P_LT M paramSwap Ω n A
          (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε

end ProjectiveTwistorEinsteinGerms.Cards

end
