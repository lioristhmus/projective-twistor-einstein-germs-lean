module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Every retained parameter has an endpoint root over the original atlas.
For any marked metric recovered there and any such root, use the prescribed
root for beta and both counit squares, and that metric for alpha. -/
def Thm912EveryRetainedFibreAtV2
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites) : Prop :=
  ∀ (u : H1PassiveParameterV1 k) (hu : u ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad),
    let Q := O u.1 u.2
    let Λ := L u.1 u.2
    let hO := F.base.fibre u (F.param_subset (F.param_retained hu))
    (∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (u, 0) root) ∧
    ∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g →
    ∀ (hg : IsMarkedEinsteinGerm Λ g) (root : H4OriginalRootAtEndpointV1 (α := α) Q 0),
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (u, 0) root →
      thm912RetainedAtV2 P pick Can β Λ Q root hO g hg

/-- At conjugate parameters take the two original endpoint roots as given.
Both comparisons use the same decoded family G. Its scalar labels and the
two beta metrics obey the conjugate record equations at every order. -/
def Thm912PairedRetainedRootsAtV2
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites)
    (K_sym : Set (H1PassiveParameterV1 k))
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ) : Prop :=
  ∀ p ∈ K_sym,
    let pbar := h4ConjParamV1 p
    let Λ := L p.1 p.2
    let Λbar := L pbar.1 pbar.2
    let Q := O p.1 p.2
    let Qbar := O pbar.1 pbar.2
    let g : MetricField := fun x => G (p, x)
    let gbar : MetricField := fun x => G (pbar, x)
    ∀ (K_ep : H4OriginalRootAtEndpointV1 (α := α) Q 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) Qbar 0),
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) K_ep →
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, 0) K_epBar →
      ∃ (hO : IsIndependentOperatorObjectV2 Λ Q) (hObar : IsIndependentOperatorObjectV2 Λbar Qbar)
        (hg : IsMarkedEinsteinGerm Λ g) (hgbar : IsMarkedEinsteinGerm Λbar gbar),
        let B := β Λ Q K_ep hO
        let Bbar := β Λbar Qbar K_epBar hObar
        CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧
        CalibratedAffineRecovers (opToCalibratedAffine Qbar) gbar ∧
        thm912RetainedAtV2 P pick Can β Λ Q K_ep hO g hg ∧
        thm912RetainedAtV2 P pick Can β Λbar Qbar K_epBar hObar gbar hgbar ∧
        Λbar = star Λ ∧
        ∀ r : ℕ,
          germPlusRecord Λbar Bbar.gE r = recordConjPlus r (germMinusRecord Λ B.gE r) ∧
          germMinusRecord Λbar Bbar.gE r = recordConjMinus r (germPlusRecord Λ B.gE r)

/-- The unrestricted retained comparison and its specialization to any
paired lift. Only K_sym, not its open neighborhood, must be retained.
The chart data are implicit so that the original paired lift can be
passed directly, without choosing another cover or another metric. -/
def Thm912EveryRetainedRootAtV2
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites),
    Thm912EveryRetainedFibreAtV2 P pick Can β F ∧
    ∀ {K_sym Ω₀ : Set (H1PassiveParameterV1 k)}
      {f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ}
      {M : ℕ} {paramSwap : Fin M → Fin M}
      {Ω : Fin M → Set (H1PassiveParameterV1 k)} {ρ_base : Fin M → ℝ}
      {n : ℕ} {ref : Fin M → Fin n → ι} {chartSwap : Fin M → Fin n → Fin n}
      {R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
      {h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n)}
      {h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι}
      {J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι}
      {J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
      {U_tgt U_sq : Fin M → Fin n → Set F1PhasePt}
      {U_ov : Fin M → Fin n → Fin n → Set F1PhasePt}
      {JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym}
      {TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym}
      {ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym}
      {jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec}
      {comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n)}
      {V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ}
      {q0 : Fin M → Fin n → ℂ × ℂ} {rZ rTh : Fin M → ℝ}
      {phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt}
      {straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym}
      {iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec}
      {W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt}
      {P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym}
      {r_G ρ_N r_N K_N Tm_N : ℝ}
      {G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
      {φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point}
      {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
      {P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ},
      IsPairedLorentzCompatibleOpFamilyV1 F K_sym Ω₀ →
      IsPairedLorentzRealFamilyLiftV1 F K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
        h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
        q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
        G gN F_N φ_exp ψ_exp γ_N P_LT →
      Thm912PairedRetainedRootsAtV2 P pick Can β F K_sym G

end ProjectiveTwistorEinsteinGerms.Cards
end
