module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_real_chart_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- A single paired lift of the original family at precision ε. Both sides
are fine in the original parameter space, including induced membership for
all complex angles. On the closed unit bidisks every active pair of cores
lands in the actual gluing windows. The entire paired lift, including the
root, module, square, triple equations, duality and jets, uses precisely
these charts, windows and units on the given paired neighborhood. -/
def IsH4OriginalFineLiftV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (r_G ρ_N r_N K_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (ε : ℝ) (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
    (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
    (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
    (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym) : Prop :=
  (∀ m : Fin M,
    let m' := paramSwap m
    (A m').center = h4ConjParamV1 (A m).center ∧
    IsH4FineRealSideV1 F f₁ K F.param ε (Ω m) (A m) (A m') ∧
    IsH4FineRealSideV1 F f₁ K F.param ε (h4ConjParamV1 ⁻¹' Ω m) (A m') (A m)) ∧
  (∀ m₁ m₂ : Fin M,
    ∀ p ∈ Ω m₁ ∩ Ω m₂, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
      ∀ j₁ j₂ : Fin n, (A m₁).InCore p j₁ ab1 ab2 z → (A m₂).InCore p j₂ ab1 ab2 z →
        AtlasInChart ((A m₁).R p).OY (((A m₁).R p).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart ((A m₂).R p).OY (((A m₂).R p).Q 0 ab1 ab2 z) j₂ ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase (atlasCoord ((A m₁).R p).phiY (((A m₁).R p).Q 0 ab1 ab2 z) j₁) t ∈
            W_gl m₁ m₂ ((A (paramSwap m₁)).chartSwap j₁) ((A (paramSwap m₂)).chartSwap j₂)) ∧
  0 < n ∧
  IsPairedLorentzRealFamilyLiftV1 F K Ω₀ f₁ M paramSwap Ω (fun m => (A m).ρ_base) n
    (fun m => (A m).ref) (fun m => (A m).chartSwap) (fun m => (A m).R)
    (fun m => (A m).h_to) (fun m => (A m).h_from) (fun m => (A m).J_aff_orig)
    (fun m => (A m).J_aff) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
    (fun m => (A m).U_ov) (fun m => (A m).JOp) (fun m => (A m).TOp)
    (fun m => (A m).ZOp) (fun m => (A m).jMod) (fun m => (A m).comp)
    (fun m => (A m).V_mod) (fun m => (A m).V_mid) (fun m => (A m).V_sq)
    (fun m => (A m).q0) (fun m => (A m).rZ) (fun m => (A m).rTh)
    (fun m => (A m).phi_st) (fun m => (A m).straight) (fun m => (A m).iso)
    (fun m => (A m).isoInv) (fun m => (A m).τ_J) W_gl P_gl
    r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT

/-- Joint real analyticity, real Einstein family and diagram compatibility
for the chart operators and standardized module maps of the same lift. -/
def IsH4OriginalFineRealCompatV1 {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (D : ConditionedDiagramData k V E U C) (L : GenerationParam k → ℂ → ℂ)
    (realBase realRetained : Set (Fin k → ℝ)) (Rrad ρ_N r_N K_N Tm_N : ℝ)
    (gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
    (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n) : Prop :=
  IsRealSliceDiagramAndRealAnalyticCompatV1 D L realBase realRetained Rrad M paramSwap Ω n
    (fun m => (A m).chartSwap) (fun m => (A m).U_tgt) (fun m => (A m).U_sq)
    (fun m => (A m).U_ov) (fun m => (A m).V_mod) (fun m => (A m).V_sq)
    (fun m => (A m).JOp) (fun m => (A m).TOp) (fun m => (A m).ZOp)
    (fun m => (A m).straight) (fun m => (A m).τ_J)
    ρ_N r_N K_N Tm_N gN F_N γ_N P_LT

end ProjectiveTwistorEinsteinGerms.Cards

end
