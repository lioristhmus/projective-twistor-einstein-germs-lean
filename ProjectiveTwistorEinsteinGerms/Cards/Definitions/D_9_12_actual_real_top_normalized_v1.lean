module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_real_beta_on_paired_family_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- At the fixed mark, the upper representative of the isomorphism is the
given real chart comparison. The lower representative is any valid upper
leg of the mixed square, oriented from the conjugated partner to the object
at p. The common refinement uses the specified original roots. -/
def Thm912RealTopIsoV1 {k n : ℕ} {ι α : Type} [Fintype α]
    {Λ : ℂ} {Q Qbar : IndependentOperatorTuple ι}
    (p : H1PassiveParameterV1 k) (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n)
    (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Qbar) 0)
    (root : H4OriginalRootAtEndpointV1 (α := α) Q 0) : Prop :=
  let pbar := h4ConjParamV1 p
  let J := conjCalibratedAffineHom (Abar.J_aff_orig pbar)
  ∀ L_top : J6eFixedMarkLegData Λ (conjOpTuple Qbar) Q,
    IsValidJ6eFixedMarkLegData Λ (conjOpTuple Qbar) Q J (A.J_aff_orig p) rc root L_top →
    J6eNormalizedRefinementIso Λ (conjOpTuple Qbar) Q
      (conjOpTuple (Abar.R pbar)) (A.R p) L_top.srcObj L_top.tgtObj
      Abar.ref A.ref L_top.srcRef L_top.tgtRef
      1 (fun _ => 1) id id 1 (A.comp p) L_top.cTo 0 rc root

/-- For any two roots retaining the given family atlas, use the very same
beta assignment on both. Its two metrics recover the given germs, and its
mixed squares use the actual comparison on top up to normalized rooted
isomorphism. This works for every compatible choice of conjugate roots. -/
def Thm912RealTopAtFinePointV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := δ) a Tin Rrad D L O sites)
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (p : H1PassiveParameterV1 k) {n : ℕ}
    (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n) : Prop :=
  let pbar := h4ConjParamV1 p
  let Λ := L p.1 p.2
  let Λbar := L pbar.1 pbar.2
  let Q := O p.1 p.2
  let Qbar := O pbar.1 pbar.2
  let g : MetricField := fun x => G (p, x)
  let gbar : MetricField := fun x => G (pbar, x)
  Λbar = star Λ ∧
  ∀ (root : H4OriginalRootAtEndpointV1 (α := α) Q 0)
    (rootbar : H4OriginalRootAtEndpointV1 (α := α) Qbar 0),
    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) root →
    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) rootbar →
    ∃ (hQ : IsIndependentOperatorObjectV2 Λ Q) (hb : IsIndependentOperatorObjectV2 Λbar Qbar)
      (hg : IsMarkedEinsteinGerm Λ g) (hgb : IsMarkedEinsteinGerm Λbar gbar),
      let B := β Λ Q root hQ
      let Bbar := β Λbar Qbar rootbar hb
      let Mbar := Can Λbar Bbar.gE Bbar.hgE
      let identified := fun (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Qbar) 0)
          (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0) =>
        Thm912RealBetaFixedSquareAtV1 B Bbar rc rcQ (A.J_aff_orig p) (Abar.J_aff_orig pbar) ∧
        Thm912RealTopIsoV1 (Λ := Λ) p A Abar rc root
      g =ᶠ[𝓝 (0 : Point)] B.gE ∧ gbar =ᶠ[𝓝 (0 : Point)] Bbar.gE ∧
      Can Λ g hg = Can Λ B.gE B.hgE ∧ Can Λbar gbar hgb = Mbar ∧
      ∃ (h0bar : (0 : MPt) ∈ Mbar.W_can)
        (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Qbar) 0)
        (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0),
        IsConjugateOriginalRootV1 rootbar rc ∧
        IsConjugateOriginalRootV1 (Mbar.oldQ_can 0 h0bar) rcQ ∧
        identified rc rcQ ∧
        ∀ rc' rcQ', IsConjugateOriginalRootV1 rootbar rc' →
          IsConjugateOriginalRootV1 (Mbar.oldQ_can 0 h0bar) rcQ' → identified rc' rcQ'

/-- Keep the paired-family comparison with its chart witnesses and, for
every retained parameter in every chart of the supplied lift, normalize
the actual operator and module comparison at arbitrary retained roots. -/
def Thm912ActualRealTopNormalizedAtV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  Thm912RealBetaOnPairedFamilyAtV1 Can β ∧
  ∀ {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := δ) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1 F K Ω₀ →
    ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (ε : ℝ) (M : ℕ) (paramSwap : Fin M → Fin M)
      (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
      (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
      (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
      (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
      IsH4OriginalFineLiftV1 F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
        ε M paramSwap Ω n A W_gl P_gl →
      ∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ K ∩ Ω m →
        h4ConjParamV1 p ∈ K ∩ Ω (paramSwap m) ∧
        Thm912RealTopAtFinePointV1 Can β F G p (A m) (A (paramSwap m))

end ProjectiveTwistorEinsteinGerms.Cards

end
