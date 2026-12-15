module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_prescribed_fine_real_descent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- For the original bounded family, both the paired and real-slice inputs
give a tolerance for simultaneous descent on the entire retained set. At
this tolerance any finite list of original lifts with one cone flat admits
comparison preserving its prescribed gluing windows and units. Fix the
flat, recovered metric and transport once and obtain actual lifts at every
positive precision, including the descent tolerance. The real branch
derives its paired neighborhood and keeps the same charts for the real
analytic conclusions. -/
def H4OriginalLorentzWithDescentAtV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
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
