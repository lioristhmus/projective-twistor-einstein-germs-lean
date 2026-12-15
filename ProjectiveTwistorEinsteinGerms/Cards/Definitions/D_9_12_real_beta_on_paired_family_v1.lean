module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_fine_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_real_beta_fixed_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- The actual root witnesses in the chart clause of the fine real lift.
The source is the conjugated partner. Both endpoint roots, the readings
on the two refined atlases and the chart entries of the physical comparison
refer to this single choice. -/
def Thm912FineRealRootPairV1 {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := δ) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) {n : ℕ}
    (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n)
    (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar : H4OriginalRootAtEndpointV1 (α := α)
      (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0) : Prop :=
  let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
  let keepP : MPt → Fin n → H3ModQ → Prop :=
    fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (A.R p).modDom 0 c
  let keepPBar : MPt → Fin n → H3ModQ → Prop :=
    fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (Abar.R pbar)).modDom 0 c
  ∃ (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
    letI := fγ
    letI := fγBar
    ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => A.R p)
        (fun _ : MPt => (conjCalibratedAffineHom (Abar.J_aff (h4ConjParamV1 p))).base 0) keepP)
      (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
        (fun _ : MPt => conjOpTuple (Abar.R (h4ConjParamV1 p)))
        (fun _ : MPt => (0 : MPt)) keepPBar)
      (old_p : γ → α) (oldBar_p : γBar → α),
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
      h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
      (∀ c : γ, F.base.rootAtlas.index (old_p c) = A.ref (C_p.index c) ∧
        (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
      h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
      (∀ (c : γ) (s : MPt) (q : H3ModQ),
        (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
      (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = Abar.ref (Cbar_p.index c) ∧
        (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
        (0 : MPt) ∈ Cbar_p.X c ∧
        Cbar_p.V c ⊆
          {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
      (∀ (c : γBar) (q : H3ModQ),
        (Cbar_p.line c).frame.line (0, q) 1 =
          star ((K_epBar.atlas.line (oldBar_p c)).frame.line
            (0, ![star (q 1), star (q 0)]) 1)) ∧
      (∀ (c : γBar) (s : MPt) (v : OpModSec),
        Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
      (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
        (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
        (v : H1RootGermRepV1 (conjOpTuple (Abar.R pbar)) 0 (Cbar_p.index c) pt),
        v.W ⊆ h1SymbolCone (Cbar_p.V c) →
        h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
          star ((K_epBar.atlas.line (oldBar_p c)).frame.line
            (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
            opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
              (conjAngular pt.1) (star pt.2))) ∧
      (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
        C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
        Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      (A.comp p).affHom = conjCalibratedAffineHom (Abar.J_aff pbar) ∧ (A.comp p).spin = 1 ∧
      (∀ i : Fin n, (A.comp p).kOp i (A.chartSwap i) = A.JOp p i ∧ (A.comp p).FMod i (A.chartSwap i) = A.jMod p i) ∧
      (∀ i₁ i₂ : Fin n, (A.comp p).TOp i₁ i₂ (A.chartSwap i₁) (A.chartSwap i₂) = A.TOp p i₁ i₂) ∧
      (∀ h_eq : (A.comp p).affHom.base 0 = (conjCalibratedAffineHom (Abar.J_aff (h4ConjParamV1 p))).base 0,
        let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => A.R p)
            (fun _ : MPt => (A.comp p).affHom.base 0) keepP :=
          Eq.rec (motive := fun (x0 : MPt) _ =>
            H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => A.R p)
              (fun _ : MPt => x0) keepP)
            C_p h_eq.symm
        IsRootedOpPhysicalComparisonV1 (conjOpTuple (Abar.R (h4ConjParamV1 p))) (A.R p) 1
          (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (A.comp p) Cbar_p C_comp)

/-- A physical comparison on specified refined objects has the prescribed
full calibrated affine germ. The assertion holds for every valid change
of presentation over the identity, including a fresh choice of charts on
a common refinement. -/
def Thm912RefinedRealGermV1 {ι κ μ ν : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (R₁ : IndependentOperatorTuple μ) (R₂ : IndependentOperatorTuple ν)
    (J : CalibratedAffineHom ι κ) (c : OpPhysicalComparison μ ν) : Prop :=
  let C₁ := opToCalibratedAffine O₁
  let C₂ := opToCalibratedAffine O₂
  let D₁ := opToCalibratedAffine R₁
  let D₂ := opToCalibratedAffine R₂
  c.spin = 1 ∧ c.affHom.base 0 = 0 ∧ c.affHom.base =ᶠ[𝓝 (0 : MPt)] J.base ∧
  IsCalibratedAffineComparison D₁ D₂ c.affHom ∧
  ∀ (u : CalibratedAffineHom μ ι) (v : CalibratedAffineHom κ ν),
    u.base = id → v.base = id →
    IsCalibratedAffineComparison D₁ C₁ u → IsCalibratedAffineComparison C₂ D₂ v →
    CalibratedAffinePhysicalArrowGermEq D₁ D₂
      (c.affHom, c.spin) (h4CompAffHom C₂ (h4CompAffHom C₁ u J) v, c.spin)

/-- On the very refinements of the family and any valid top leg, compare
the full physical affine germs on the original objects. This applies in
particular to the witness extracted from the two mixed squares. -/
def Thm912SameRealTopV1 {k n : ℕ} {ι α : Type} [Fintype α]
    {Λ : ℂ} {O Obar : IndependentOperatorTuple ι}
    (p : H1PassiveParameterV1 k) (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n)
    (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Obar) 0)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0) : Prop :=
  let pbar := h4ConjParamV1 p
  let O₁ := conjOpTuple Obar
  let R₁ := conjOpTuple (Abar.R pbar)
  let R₂ := A.R p
  let J := conjCalibratedAffineHom (Abar.J_aff_orig pbar)
  let c := A.comp p
  let c₀ := h4CompAffHom (opToCalibratedAffine R₂)
    (h4CompAffHom (opToCalibratedAffine R₁) (conjCalibratedAffineHom (Abar.h_to pbar))
      c.affHom) (A.h_from p)
  let C₁ := opToCalibratedAffine O₁
  let C₂ := opToCalibratedAffine O
  IsCalibratedAffineComparison C₁ C₂ J ∧
  Thm912RefinedRealGermV1 O₁ O R₁ R₂ J c ∧
  IsCalibratedAffineComparison C₁ C₂ c₀ ∧
  CalibratedAffinePhysicalArrowGermEq C₁ C₂ (c₀, c.spin) (J, 1) ∧
  ∀ L_top : J6eFixedMarkLegData Λ O₁ O,
    IsValidJ6eFixedMarkLegData Λ O₁ O J (A.J_aff_orig p) rc root L_top →
    let t₀ := h4CompAffHom (opToCalibratedAffine L_top.tgtObj)
      (h4CompAffHom (opToCalibratedAffine L_top.srcObj) L_top.h_to_src L_top.cTo.affHom)
      L_top.h_from_tgt
    c.spin = L_top.cTo.spin ∧
    c.affHom.base =ᶠ[𝓝 (0 : MPt)] L_top.cTo.affHom.base ∧
    Thm912RefinedRealGermV1 O₁ O L_top.srcObj L_top.tgtObj J L_top.cTo ∧
    IsCalibratedAffineComparison C₁ C₂ t₀ ∧
    CalibratedAffinePhysicalArrowGermEq C₁ C₂ (c₀, c.spin) (t₀, L_top.cTo.spin)

/-- Apply the preassigned beta on both actual endpoint roots of the chart.
The partner's original and canonical roots are conjugated before using
the same original real comparison in the two horizontal directions. The
metric germs of the given lift select these same canonical models. -/
def Thm912RealBetaAtFinePointV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := δ) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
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
  ∃ (hQ : IsIndependentOperatorObjectV2 Λ Q) (hb : IsIndependentOperatorObjectV2 Λbar Qbar)
    (hg : IsMarkedEinsteinGerm Λ g) (hgb : IsMarkedEinsteinGerm Λbar gbar)
    (root : H4OriginalRootAtEndpointV1 (α := α) Q 0)
    (rootbar : H4OriginalRootAtEndpointV1 (α := α) Qbar 0),
    let B := β Λ Q root hQ
    let Bbar := β Λbar Qbar rootbar hb
    let Mbar := Can Λbar Bbar.gE Bbar.hgE
    Thm912FineRealRootPairV1 F f₁ p A Abar root rootbar ∧
    g =ᶠ[𝓝 (0 : Point)] B.gE ∧ gbar =ᶠ[𝓝 (0 : Point)] Bbar.gE ∧
    Can Λ g hg = Can Λ B.gE B.hgE ∧ Can Λbar gbar hgb = Mbar ∧
    ∃ (h0bar : (0 : MPt) ∈ Mbar.W_can)
      (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Qbar) 0)
      (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0),
      IsConjugateOriginalRootV1 rootbar rc ∧
      IsConjugateOriginalRootV1 (Mbar.oldQ_can 0 h0bar) rcQ ∧
      Thm912RealBetaFixedSquareAtV1 B Bbar rc rcQ (A.J_aff_orig p) (Abar.J_aff_orig pbar) ∧
      Thm912SameRealTopV1 (Λ := Λ) p A Abar rc root

/-- Every retained parameter of every chart of any supplied paired fine
lift, with its specified frame, metric, operators and partner chart.
The partner is again in the domain of this same assertion. -/
def Thm912RealBetaOnPairedFamilyAtV1
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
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
        Thm912RealBetaAtFinePointV1 Can β F f₁ G p (A m) (A (paramSwap m))

end ProjectiveTwistorEinsteinGerms.Cards

end
