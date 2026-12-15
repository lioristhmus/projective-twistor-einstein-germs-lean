module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_real_top_normalized_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_every_retained_root_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joint_beta_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_lorentz_with_shared_roots_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_real_beta_on_paired_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_sky_module_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_varying_beta_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

/-! Family predicates on actual projective intersections. The fields and
quantifier order are carried over without adding generation assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section

-- Source declarations from D_9_12_old_module_overlap_v1
open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology Matrix

structure H912OldModuleOverlapV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (b : β) (σ τ : P1P1Chart)
    (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ) : Prop where
  label_i : (F.base.opParent b).i = F.base.rootAtlas.index c
  label_j : (F.base.opParent b).j = F.base.rootAtlas.index d
  open_base : IsOpen Ω
  open_target : IsOpen W
  open_source : IsOpen Z
  sky : Ω ⊆ F.skyParent
  root_i : Ω ⊆ F.base.rootAtlas.X c
  root_j : Ω ⊆ F.base.rootAtlas.X d
  angles_i : W ⊆ F.base.rootAtlas.V c
  angles_j : Z ⊆ F.base.rootAtlas.V d
  old_param : ∀ s ∈ Ω, s.1 ∈ (F.base.opParent b).param
  patch_i : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch (F.base.rootAtlas.index c) = σ
  patch_j : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch (F.base.rootAtlas.index d) = τ
  forward : ∀ s ∈ Ω, OpModOvPair (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index c) (F.base.rootAtlas.index d) (h1SymbolCone Z) (h1SymbolCone W)
  backward : ∀ s ∈ Ω, OpModOvPair (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index d) (F.base.rootAtlas.index c) (h1SymbolCone W) (h1SymbolCone Z)
  lift_i : ∀ s ∈ Ω, OpModDomLiftsInto (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index c) (F.base.opParent b).U_i (h1SymbolCone W)
  lift_j : ∀ s ∈ Ω, OpModDomLiftsInto (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index d) (F.base.opParent b).U_j (h1SymbolCone Z)

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)

def h912OldLineV1Projective (c : α) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  (F.base.rootAtlas.line c).frame.line p 1

def h912OldRootV1Projective (c d : α) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  let Q := O p.1.1.1 p.1.1.2
  let i := F.base.rootAtlas.index c
  let σ := Q.modPatch i
  Q.rootTrans i (F.base.rootAtlas.index d) p.1.2 σ.1 σ.2 (p.2 0,p.2 1)

def h912OldMarkV1Projective (c d : α) (σ τ : P1P1Chart) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  h912OldRootV1Projective F c d p * h912OldLineV1Projective F d (p.1,h912OldAngleV1 σ τ p.2) /
    h912OldLineV1Projective F c p

end

section

-- Source declarations from D_9_12_moving_module_chart_v1
open FixedTangent PlaneWaves CoordinateFields Filter Set

open scoped Topology BigOperators Matrix Classical

structure Thm912MovingModuleChartV1Projective {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt) where
  Ω : Set (H1PassivePointV1 k)
  rV : ℝ
  rZ : ℝ
  rTh : ℝ
  U_rev : Set F1PhasePt
  phi : H1PassivePointV1 k → F1PhasePt → F1PhasePt
  phiInv : H1PassivePointV1 k → F1PhasePt → F1PhasePt
  straight : H1PassivePointV1 k → F1ZSym → F1ZSym
  straightInv : H1PassivePointV1 k → F1ZSym → F1ZSym
  iso : H1PassivePointV1 k → OpModSec → OpModSec
  isoInv : H1PassivePointV1 k → OpModSec → OpModSec
  open_base : IsOpen Ω
  mem_base : p₀ ∈ Ω
  inside : Ω ⊆ Ω_in
  sky : Ω ⊆ F.skyParent
  root : Ω ⊆ F.base.rootAtlas.X c
  pos_V : 0 < rV
  angles : Metric.ball q₀ rV ⊆ F.base.rootAtlas.V c
  pos_Z : 0 < rZ
  pos_Th : 0 < rTh
  open_rev : IsOpen U_rev
  conic_rev : f1IsConic U_rev
  rev_inside : U_rev ⊆ U_parent
  rev_op : ∀ p ∈ Ω, U_rev ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c)
  phase_an : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phi x.1 x.2)
    (Ω ×ˢ h3Tube (Metric.ball q₀ rV) rZ rTh)
  inverse_an : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phiInv x.1 x.2)
    (Ω ×ˢ U_rev)
  maps : ∀ p ∈ Ω, Set.MapsTo (phi p) (h3Tube (Metric.ball q₀ rV) rZ rTh) U_rev
  right : ∀ p ∈ Ω, ∀ z ∈ U_rev, phi p (phiInv p z) = z
  hom_inv : ∀ p ∈ Ω, ∀ z ∈ U_rev, ∀ t : ℂ, t ≠ 0 →
    phiInv p (z.1, t • z.2) = ((phiInv p z).1, t • (phiInv p z).2)
  chosen : ∀ p ∈ Ω,
    H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q₀ 0,q₀ 1)
      (Metric.ball q₀ rV) rZ rTh (phi p) (straight p) (iso p) (isoInv p)
  subchart : ∀ p ∈ Ω, ∀ (W : Set H3ModQ) (q : H3ModQ) (z h : ℝ),
    IsOpen W → IsPreconnected W → q ∈ W → W ⊆ Metric.ball q₀ rV →
    0 < z → z ≤ rZ → 0 < h → h ≤ rTh →
    H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q 0,q 1)
      W z h (phi p) (straight p) (iso p) (isoInv p)
  inverse : ∀ p ∈ Ω, ∀ (W : Set H3ModQ) (z h : ℝ),
    IsOpen W → W ⊆ Metric.ball q₀ rV → 0 < z → z ≤ rZ → 0 < h → h ≤ rTh →
    ∃ P : H1ChosenStraighteningPhaseInverseV1 W z h (phi p),
      P.U = U_rev ∩ phiInv p ⁻¹' h3Tube W z h ∧ P.inv = phiInv p ∧
      ∃ A : H1ChosenStraighteningOperatorInverseV1 P (straight p), A.inv = straightInv p
  gr_forward : ∀ p ∈ Ω, ∀ W : Set H3ModQ, IsOpen W → W ⊆ Metric.ball q₀ rV →
    ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone W) v →
      ∀ pt ∈ h1SymbolCone W, opModPrincipal 0 (iso p v) pt.1 pt.2 =
        opModPrincipal 0 (F.base.rootAtlas.standard c p v) pt.1 pt.2
  gr_backward : ∀ p ∈ Ω, ∀ W : Set H3ModQ, IsOpen W → W ⊆ Metric.ball q₀ rV →
    ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone W) w →
      ∀ pt ∈ h1SymbolCone W,
        opModPrincipal 0 (F.base.rootAtlas.standard c p (isoInv p w)) pt.1 pt.2 =
          opModPrincipal 0 w pt.1 pt.2
  forward : ∀ (B : Set (H1PassivePointV1 k)) (S T : Set F1PhasePt) (m : ℤ)
      (P : H1PassivePointV1 k → F1ZSym),
    IsOpen B → B ⊆ Ω →
    IsOpen S → f1IsConic S → S ⊆ U_rev →
    IsOpen T → f1IsConic T → T ⊆ h3Tube (Metric.ball q₀ rV) rZ rTh →
    (∀ p ∈ B, Set.MapsTo (phi p) T S) →
    f4FamilyIsAnalytic m B S P → f4FamilyIsAnalytic m B T (fun p => straight p (P p))
  backward : ∀ (B : Set (H1PassivePointV1 k)) (T S : Set F1PhasePt) (m : ℤ)
      (Q : H1PassivePointV1 k → F1ZSym),
    IsOpen B → B ⊆ Ω →
    IsOpen T → f1IsConic T → T ⊆ h3Tube (Metric.ball q₀ rV) rZ rTh →
    IsOpen S → f1IsConic S → S ⊆ U_rev →
    (∀ p ∈ B, Set.MapsTo (phiInv p) S T) →
    f4FamilyIsAnalytic m B T Q → f4FamilyIsAnalytic m B S (fun p => straightInv p (Q p))

end

section

-- Source declarations from D_9_12_complex_metric_representatives_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def Thm912ComplexMetricRepresentativesAtV1Projective
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites),
    let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
    let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
    ∃ (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
      (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ ψ : H1PassiveParameterV1 k × Point → Point),
      IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ Ω ⊆ F.param ∧ 0 < r ∧
      Ω ×ˢ Metric.ball (0 : Point) r ⊆ F.skyParent ∧
      Thm912ParameterTaylorOnV1 Ω Λ ∧
      (∀ i j, Thm912PointTaylorOnV1 Ω r (fun q => G q i j)) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r,
        (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i ∧ ‖G q i j‖ ≤ B ∧ ‖(G q)⁻¹ i j‖ ≤ B) ∧
      Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E₀ φ ψ ∧
      ∀ p ∈ Ω,
        let Q := O p.1 p.2
        let g : MetricField := fun x => G (p, x)
        CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧
        (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g' →
          Thm912MatrixGermJetsV1 g g') ∧
        ∃ (hQ : IsIndependentOperatorObjectV2 (Λ p) Q) (hg : IsMarkedEinsteinGerm (Λ p) g),
          let M := Can (Λ p) g hg
          Thm912SameCanonicalFieldsV1 M g (fun x => N (p, x)) (fun x => E₀ (p, x))
            (fun x => φ (p, x)) (fun x => ψ (p, x)) ∧
          (∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
            let B := β (Λ p) Q root hQ
            Thm912MatrixGermJetsV1 g B.gE ∧ M = Can (Λ p) B.gE B.hgE) ∧
          (p ∈ K →
            (∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
              h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root) ∧
            ∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
              h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root →
              thm912RetainedAtV2 P pick Can β (Λ p) Q root hQ g hg)

end

section

-- Source declarations from D_9_12_every_retained_root_v2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def Thm912EveryRetainedFibreAtV2Projective
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites) : Prop :=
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

def Thm912PairedRetainedRootsAtV2Projective
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites)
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

def Thm912EveryRetainedRootAtV2Projective
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites),
    Thm912EveryRetainedFibreAtV2Projective P pick Can β F ∧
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
      IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀ →
      IsPairedLorentzRealFamilyLiftV1Projective F K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
        h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
        q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
        G gN F_N φ_exp ψ_exp γ_N P_LT →
      Thm912PairedRetainedRootsAtV2Projective P pick Can β F K_sym G

end

section

-- Source declarations from D_9_12_joint_beta_window_v1
open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology

def Thm912JointBetaWindowAtV1Projective (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ F.base.rootCore c →
    let B := H1PassiveParameterV1 k
    let N := MPt × (ℂ × ℂ)
    let i := F.base.rootAtlas.index c
    let σ := (O s.1.1 s.1.2).modPatch i
    let Z := fun p : B => O p.1 p.2
    let Y := fun p : B => fun n : N =>
      atlasCoord (Z p).phiY ((Z p).Q n.1 σ.1 σ.2 n.2) i
    let n₀ : N := (s.2,q 0,q 1)
    let y₀ := Y s.1 n₀
    ∃ (e : Fin 4 ≃ Index) (S : B × P9Pt → N)
        (T : Bool → Bool → ι → (B × MPt) × (ℂ × ℂ) → ℂ)
        (Ψ : B → P9Pt → P9Pt) (Ω : Set B) (r : ℝ),
      let X := fun u => (S u).1
      let K := fun (u : B × P9Pt) (l : Index) =>
        skyKod (Z u.1).phiY (Z u.1).alphaY (Z u.1).Q (X u) (Pi.single l 1)
          σ.1 σ.2 (S u).2 i
      let m := fun u => (K u (e 0))⁻¹
      let Φ := fun (p : B) (y : P9Pt) =>
        (![X (p,y) (e 0), X (p,y) (e 1), K (p,y) (e 1) / K (p,y) (e 0),
          K (p,y) (e 2) / K (p,y) (e 0), X (p,y) (e 2)] : P9Pt)
      let W := Ω ×ˢ Metric.ball y₀ r
      let W' := Ω ×ˢ Metric.ball (Φ s.1 y₀) r
      IsOpen Ω ∧ s.1 ∈ Ω ∧ Ω ⊆ F.param ∧ 0 < r ∧
      S (s.1,y₀) = n₀ ∧
      (∀ᶠ z : B × N in 𝓝 (s.1,n₀), z.2.1 (e 3) = s.2 (e 3) →
        S (z.1,Y z.1 z.2) = z.2) ∧
      AnalyticOnNhd ℂ S W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => Φ u.1 u.2) W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => Ψ u.1 u.2) W' ∧
      AnalyticOnNhd ℂ m W ∧
      AnalyticOnNhd ℂ (fun u : B × P9Pt => T σ.1 σ.2 i ((u.1,X u),(S u).2)) W ∧
      (∀ u ∈ W, m u ≠ 0 ∧ ∀ v, p81ContactForm (Φ u.1 u.2) (fderiv ℂ (Φ u.1) u.2 v) =
        m u * p81ContactForm u.2 v) ∧
      (∀ᶠ u : B × P9Pt in 𝓝 (s.1,y₀), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
      (∀ᶠ u : B × P9Pt in 𝓝 (s.1,Φ s.1 y₀), Φ u.1 (Ψ u.1 u.2) = u.2) ∧
      (∀ u ∈ W,
        let n := S u
        let t := (u.1,n.1)
        let v := (![n.2.1,n.2.2] : H3ModQ)
        let o := Z u.1
        let den := opModPrincipal 0
          (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
        n.1 (e 3) = s.2 (e 3) ∧ Y u.1 n = u.2 ∧
        t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
        o.modPatch i = σ ∧ AtlasInChart o.OY (o.Q n.1 σ.1 σ.2 n.2) i ∧
        den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV2 F.base c l (t,v) / den = u.2 l) ∧
        (∀ d : ℂ, d ≠ 0 → (n.2,d) ∈ o.modDom n.1 i ∧ f1ContactToPhase u.2 d ∈ o.UOp i) ∧
        H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
          (fun a b z m => T a b m (t,z)) ∧
        (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
          T σ.1 σ.2 i (t,n.2) = o.tau n.1 σ.1 σ.2 n.2 i)) ∧
      ∀ᶠ p in 𝓝 s.1,
        let y := Y p n₀
        let A := Z p
        let Λ := L p.1 p.2
        let J := fun w => S (p,w)
        let τ := fun w => T σ.1 σ.2 i ((p,(J w).1),(J w).2)
        (p,y) ∈ W ∧ J y = n₀ ∧
        (∀ᶠ w in 𝓝 y, Ψ p (Φ p w) = w) ∧
        (∀ᶠ w in 𝓝 (Φ p y), Φ p (Ψ p w) = w) ∧
        (∀ (P R' : MPt → MPt), P 0 = s.2 → R' s.2 = 0 → AnalyticAt ℂ R' s.2 →
          (∀ᶠ x in 𝓝 s.2, P (R' x) = x) →
          ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) (h4ReindexPointV1 A P) 0)
            (hA : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 A P)),
            Thm912BetaInWindowV1 Can β Λ A P R' K₀ hA σ i e J (Φ p) (fun w => m (p,w)) τ y) ∧
        (s.2 = 0 →
          ∃ hA : IsIndependentOperatorObjectV2 Λ A,
            (p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
              ∃ K₀ : H4OriginalRootAtEndpointV1 (α := α) A 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,0) K₀) ∧
            ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) A 0),
              Thm912BetaInWindowV1 Can β Λ A id id K₀ hA σ i e J (Φ p) (fun w => m (p,w)) τ y)

end

section

-- Source declarations from D_9_12_quantized_beta_cover_v1
open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology

section

variable {k : ℕ} {ι : Type} (w : Thm912QuantizedWindowV1 k ι)

end

section

variable {k : ℕ} {ι V E U C α γ : Type}
  [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
  {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
  {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
  {sites : Set (H1PassivePointV1 k)}

structure Thm912ValidQuantizedWindowV1Projective (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (w : Thm912QuantizedWindowV1 k ι) : Prop where
  center : (w.s,w.q) ∈ F.base.rootCore c
  positive : 0 < w.delta
  isOpen : IsOpen (thm912WindowDomainV1 w)
  contains : (w.s,w.q) ∈ thm912WindowDomainV1 w
  label : w.i = F.base.rootAtlas.index c
  rayEq : ∀ (p : H1PassiveParameterV1 k) (n : MPt × (ℂ × ℂ)),
    let A := O p.1 p.2
    w.Y p n = atlasCoord A.phiY (A.Q n.1 w.patch.1 w.patch.2 n.2) w.i
  kodaira : ∀ u,
    let n := w.S u
    let p := (thm912UnpackPointV1 k u.1).1
    let A := O p.1 p.2
    let K := fun l => skyKod A.phiY A.alphaY A.Q n.1 (Pi.single l 1) w.patch.1 w.patch.2 n.2 w.i
    w.m u = (K (w.e 0))⁻¹ ∧ w.phi u.1 u.2 =
      (![n.1 (w.e 0), n.1 (w.e 1), K (w.e 1) / K (w.e 0),
         K (w.e 2) / K (w.e 0), n.1 (w.e 2)] : P9Pt)
  parentOpen : IsOpen w.parent
  parentMaps : MapsTo (fun p => (thm912UnpackPointV1 k p).1) w.parent F.param
  radius : 0 < w.r
  sectionAnalytic : AnalyticOnNhd ℂ w.S (thm912WindowOldV1 w)
  forwardAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt => w.phi u.1 u.2) (thm912WindowOldV1 w)
  inverseAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt => w.psi u.1 u.2) (thm912WindowTargetV1 w)
  multiplierAnalytic : AnalyticOnNhd ℂ w.m (thm912WindowOldV1 w)
  clockAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × P9Pt =>
    w.T w.patch.1 w.patch.2 w.i (((thm912UnpackPointV1 k u.1).1,(w.S u).1),(w.S u).2)) (thm912WindowOldV1 w)
  contact : ∀ u ∈ (thm912WindowOldV1 w), w.m u ≠ 0 ∧ ∀ v,
    p81ContactForm (w.phi u.1 u.2) (fderiv ℂ (w.phi u.1) u.2 v) = w.m u * p81ContactForm u.2 v
  left : ∀ᶠ u in 𝓝 (thm912PackPointV1 w.s,thm912WindowRayV1 w w.s w.q), w.psi u.1 (w.phi u.1 u.2) = u.2
  right : ∀ᶠ u in 𝓝 (thm912PackPointV1 w.s,w.phi (thm912PackPointV1 w.s) (thm912WindowRayV1 w w.s w.q)),
    w.phi u.1 (w.psi u.1 u.2) = u.2
  original : ∀ u ∈ (thm912WindowOldV1 w),
    let n := w.S u
    let d := thm912UnpackPointV1 k u.1
    let t := (d.1,n.1)
    let v := (![n.2.1,n.2.2] : H3ModQ)
    let o := O d.1.1 d.1.2
    let den := opModPrincipal 0
      (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
    n.1 (w.e 3) = d.2 (w.e 3) ∧ w.Y d.1 n = u.2 ∧
    t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
    o.modPatch w.i = w.patch ∧ AtlasInChart o.OY (o.Q n.1 w.patch.1 w.patch.2 n.2) w.i ∧
    den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV2 F.base c l (t,v) / den = u.2 l) ∧
    (∀ b : ℂ, b ≠ 0 → (n.2,b) ∈ o.modDom n.1 w.i ∧ f1ContactToPhase u.2 b ∈ o.UOp w.i) ∧
    H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
      (fun a b z j => w.T a b j (t,z)) ∧
    (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
      w.T w.patch.1 w.patch.2 w.i (t,n.2) = o.tau n.1 w.patch.1 w.patch.2 n.2 w.i)
  innerCenter : thm912PackPointV1 w.s ∈ w.inner
  innerSub : w.inner ⊆ w.parent
  tubes :
    let y := thm912WindowRayV1 w w.s w.q
    let z := w.phi (thm912PackPointV1 w.s) y
    0 < w.rOld ∧ w.rOld ≤ w.r ∧ 0 < w.rNew ∧ w.rNew ≤ w.r ∧
    w.src ⊆ h2ConicTube (p9ToH2Pt z) w.r ∧ w.tgt ⊆ h2ConicTube (p9ToH2Pt y) w.r ∧
    h2ConicTube (p9ToH2Pt z) w.rNew ⊆ w.rev ∧ h2ConicTube (p9ToH2Pt y) w.rOld ⊆ w.inv
  edge : h912InverseEdgeV1 w.inner w.src w.tgt w.rev w.inv (thm912WindowPhaseV1 w) (thm912WindowPhaseInvV1 w) w.kQ w.kInv
  phaseRight : ∀ p ∈ w.inner, ∀ z ∈ w.rev, thm912WindowPhaseV1 w p (thm912WindowPhaseInvV1 w p z) = z
  phaseAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × F1PhasePt => thm912WindowPhaseV1 w u.1 u.2) (w.inner ×ˢ w.tgt)
  phaseInvAnalytic : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 (k+4) × F1PhasePt => thm912WindowPhaseInvV1 w u.1 u.2) (w.inner ×ˢ w.rev)
  projection : ∀ p ∈ w.inner, ∀ u ∈ w.tgt,
    let y := f1PhaseToContact u
    let n := w.S (p,y)
    let b := (thm912UnpackPointV1 k p).1
    (p,y) ∈ (thm912WindowOldV1 w) ∧ u.2 0 ≠ 0 ∧ u ∈ (O b.1 b.2).UOp w.i ∧
      (n.2,u.2 0) ∈ (O b.1 b.2).modDom n.1 w.i
  centerScales : ∀ b : ℂ, b ≠ 0 →
    let y := thm912WindowRayV1 w w.s w.q
    f1ContactToPhase y b ∈ w.inv ∧ f1ContactToPhase (w.phi (thm912PackPointV1 w.s) y) b ∈ w.rev ∧
    ∀ p ∈ w.inner,
      let z := f1ContactToPhase (w.phi p y) ((w.m (p,y))⁻¹ * b)
      thm912WindowPhaseV1 w p (f1ContactToPhase y b) = z ∧ z ∈ w.rev ∧ thm912WindowPhaseInvV1 w p z = f1ContactToPhase y b
  atPoint : ∀ s q, (s,q) ∈ thm912WindowDomainV1 w → Thm912QuantizedAtV1 Can β L O w s q

structure Thm912QuantizedBetaCoverV1Projective (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can)
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι) : Prop where
  valid : ∀ c j, Thm912ValidQuantizedWindowV1Projective Can β F c (W c j)
  covers : ∀ c s q, (s,q) ∈ F.base.rootCore c → ∃ j, (s,q) ∈ thm912WindowDomainV1 (W c j)
  sky : ∀ s ∈ F.base.pointCore, ∀ a b z, ∃ (i : ι) (c : α) (q : H3ModQ) (j : Fin (n c)),
    let w := W c j
    F.base.rootAtlas.index c = i ∧ (s,q) ∈ F.base.labelledCore i ∧
    (s,q) ∈ F.base.rootCore c ∧ (s,q) ∈ thm912WindowDomainV1 w ∧ w.i = i ∧
    (O s.1.1 s.1.2).modPatch i = w.patch ∧ P1P1Same a b z w.patch.1 w.patch.2 (q 0,q 1) ∧
    Thm912QuantizedAtV1 Can β L O w s q

end

end

section

-- Source declarations from D_9_12_varying_beta_window_v1
open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology

def Thm912VaryingBetaWindowAtV1Projective (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ F.base.rootCore c →
    let B := H1PassiveParameterV1 k
    let M := H1PassiveParameterV1 (k+1)
    let d := thm912UnpackV1 k
    let N := MPt × (ℂ × ℂ)
    let i := F.base.rootAtlas.index c
    let σ := (O s.1.1 s.1.2).modPatch i
    let Z := fun p : B => O p.1 p.2
    let Y := fun p : B => fun n : N =>
      atlasCoord (Z p).phiY ((Z p).Q n.1 σ.1 σ.2 n.2) i
    let n₀ : N := (s.2,q 0,q 1)
    let y₀ := Y s.1 n₀
    ∃ (e : Fin 4 ≃ Index) (S : M × P9Pt → N)
        (T : Bool → Bool → ι → (B × MPt) × (ℂ × ℂ) → ℂ)
        (Ψ : M → P9Pt → P9Pt) (Ω : Set M) (r : ℝ),
      let μ₀ := d.symm (s.1,s.2 (e 3))
      let X := fun u => (S u).1
      let K := fun (u : M × P9Pt) (l : Index) =>
        let A := Z (d u.1).1
        skyKod A.phiY A.alphaY A.Q (X u) (Pi.single l 1) σ.1 σ.2 (S u).2 i
      let m := fun u => (K u (e 0))⁻¹
      let Φ := fun (p : M) (y : P9Pt) =>
        (![X (p,y) (e 0), X (p,y) (e 1), K (p,y) (e 1) / K (p,y) (e 0),
          K (p,y) (e 2) / K (p,y) (e 0), X (p,y) (e 2)] : P9Pt)
      let W := Ω ×ˢ Metric.ball y₀ r
      let W' := Ω ×ˢ Metric.ball (Φ μ₀ y₀) r
      IsOpen Ω ∧ μ₀ ∈ Ω ∧ MapsTo (fun p => (d p).1) Ω F.param ∧ 0 < r ∧
      AnalyticAt ℂ (fun t : B × N => Y t.1 t.2) (s.1,n₀) ∧ S (μ₀,y₀) = n₀ ∧
      AnalyticOnNhd ℂ S W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => Φ u.1 u.2) W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => Ψ u.1 u.2) W' ∧
      AnalyticOnNhd ℂ m W ∧
      AnalyticOnNhd ℂ (fun u : M × P9Pt => T σ.1 σ.2 i (((d u.1).1,X u),(S u).2)) W ∧
      (∀ u ∈ W, m u ≠ 0 ∧ ∀ v, p81ContactForm (Φ u.1 u.2) (fderiv ℂ (Φ u.1) u.2 v) =
        m u * p81ContactForm u.2 v) ∧
      (∀ᶠ u : M × P9Pt in 𝓝 (μ₀,y₀), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
      (∀ᶠ u : M × P9Pt in 𝓝 (μ₀,Φ μ₀ y₀), Φ u.1 (Ψ u.1 u.2) = u.2) ∧
      (∀ u ∈ W,
        let n := S u
        let t := ((d u.1).1,n.1)
        let v := (![n.2.1,n.2.2] : H3ModQ)
        let o := Z (d u.1).1
        let den := opModPrincipal 0
          (F.base.rootAtlas.standard c t (F.base.localGenerator c t)) n.2 1
        n.1 (e 3) = (d u.1).2 ∧ Y (d u.1).1 n = u.2 ∧
        t ∈ F.skyParent ∧ t ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
        o.modPatch i = σ ∧ AtlasInChart o.OY (o.Q n.1 σ.1 σ.2 n.2) i ∧
        den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV2 F.base c l (t,v) / den = u.2 l) ∧
        (∀ b : ℂ, b ≠ 0 → (n.2,b) ∈ o.modDom n.1 i ∧ f1ContactToPhase u.2 b ∈ o.UOp i) ∧
        H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1
          (fun a b z m => T a b m (t,z)) ∧
        (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine o) n.1 (o.tau n.1) →
          T σ.1 σ.2 i (t,n.2) = o.tau n.1 σ.1 σ.2 n.2 i)) ∧
      ∀ᶠ t : B × N in 𝓝 (s.1,n₀),
        let p := t.1
        let n := t.2
        let μ := d.symm (p,n.1 (e 3))
        let y := Y p n
        let A := Z p
        let Λ := L p.1 p.2
        let J := fun w => S (μ,w)
        let τ := fun w => T σ.1 σ.2 i ((p,(J w).1),(J w).2)
        (μ,y) ∈ W ∧ (μ,Φ μ y) ∈ W' ∧ J y = n ∧
        (∀ᶠ w in 𝓝 y, Ψ μ (Φ μ w) = w) ∧
        (∀ᶠ w in 𝓝 (Φ μ y), Φ μ (Ψ μ w) = w) ∧
        ∀ (P R' : MPt → MPt), P 0 = n.1 → R' n.1 = 0 → AnalyticAt ℂ R' n.1 →
          (∀ᶠ x in 𝓝 n.1, P (R' x) = x) →
          ∀ {δ : Type} [Fintype δ] (K₀ : H4OriginalRootAtEndpointV1 (α := δ) (h4ReindexPointV1 A P) 0)
            (hA : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 A P)),
            Thm912BetaInWindowV1 Can β Λ A P R' K₀ hA σ i e J (Φ μ) (fun w => m (μ,w)) τ y

end

section

-- Source declarations from D_9_12_real_beta_on_paired_family_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def Thm912FineRealRootPairV1Projective {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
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

def Thm912RealBetaAtFinePointV1Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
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
    Thm912FineRealRootPairV1Projective F f₁ p A Abar root rootbar ∧
    g =ᶠ[𝓝 (0 : Point)] B.gE ∧ gbar =ᶠ[𝓝 (0 : Point)] Bbar.gE ∧
    Can Λ g hg = Can Λ B.gE B.hgE ∧ Can Λbar gbar hgb = Mbar ∧
    ∃ (h0bar : (0 : MPt) ∈ Mbar.W_can)
      (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Qbar) 0)
      (rcQ : H4OriginalRootAtEndpointV1 (α := Fin Mbar.n_can) (conjOpTuple Mbar.Q_can) 0),
      IsConjugateOriginalRootV1 rootbar rc ∧
      IsConjugateOriginalRootV1 (Mbar.oldQ_can 0 h0bar) rcQ ∧
      Thm912RealBetaFixedSquareAtV1 B Bbar rc rcQ (A.J_aff_orig p) (Abar.J_aff_orig pbar) ∧
      Thm912SameRealTopV1 (Λ := Λ) p A Abar rc root

def Thm912RealBetaOnPairedFamilyAtV1Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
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
      IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
        ε M paramSwap Ω n A W_gl P_gl →
      ∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ K ∩ Ω m →
        h4ConjParamV1 p ∈ K ∩ Ω (paramSwap m) ∧
        Thm912RealBetaAtFinePointV1Projective Can β F f₁ G p (A m) (A (paramSwap m))

end

section

-- Source declarations from D_9_12_sky_module_transport_v1
open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology Matrix

def Thm912SkyModuleTransportV1Projective
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    {c d : α} (w wj : Thm912QuantizedWindowV1 k ι)
    {si sj : H1PassivePointV1 k} {qi rj : H3ModQ} {Bi Bj : Set (H1PassivePointV1 k)}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
    (J : Thm912MovingModuleChartV1Projective F d sj rj Bj wj.tgt)
    (s : H1PassivePointV1 k) (q r : H3ModQ)
    (Ω' : Set (H1PassivePointV1 k)) (St Ss : Set H3ModQ)
    (Rv : H1PassivePointV1 k → OpModSec → OpModSec) : Prop :=
    Ω' ×ˢ St ∈ 𝓝 (s,q) ∧ Ω' ×ˢ Ss ∈ 𝓝 (s,r) ∧
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let idx := F.base.rootAtlas.index
    let i := idx c
    let σ := (Q s).modPatch i
    let y := atlasCoord (Q s).phiY ((Q s).Q s.2 σ.1 σ.2 (q 0,q 1)) i
    let j := idx d
    let τ := (Q s).modPatch j
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let Φ := h912OldPhaseV1 Q i j
    let Ψ := h912OldPhaseV1 Q j i
    let A := h912OldOpV1 Q i j
    let x := f1ContactToPhase y 1
    w.i = i ∧ w.patch = σ ∧ thm912WindowRayV1 w s q = y ∧
    χ q = r ∧ wj.i = j ∧ wj.patch = τ ∧
    ∃ (b : γ) (Ω₀ : Set (H1PassivePointV1 k)) (W₀ Z₀ : Set H3ModQ)
      (B : Set (H1PassivePointV1 k)) (P Uo V' R₀ : Set F1PhasePt)
      (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let A' := fun p : H1PassivePointV1 k => ψ p.1
    H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀ ∧
    s ∈ Ω₀ ∧ q ∈ W₀ ∧ r ∈ Z₀ ∧ Ω₀ ×ˢ W₀ ⊆ thm912WindowDomainV1 w ∧
    Ω₀ ×ˢ Z₀ ⊆ thm912WindowDomainV1 wj ∧
    IsOpen B ∧ s ∈ B ∧ B ⊆ thm912PackPointV1 ⁻¹' (w.inner ∩ wj.inner) ∧
    x ∈ R₀ ∧ Φ s x ∈ V' ∧
    (∀ p ∈ B, Uo ⊆ (Q p).OOp i j ∧ V' ⊆ (Q p).OOp j i) ∧
    h912InverseEdgeV1 B P Uo V' R₀ Φ Ψ A A' ∧
    let T₀ := h3Tube (Metric.ball qi I.rV) I.rZ I.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
    let tr := fun p => (Q p).tauMod p.2 i j
    let Lf := fun p v => I.iso p (tr p (J.isoInv p v))
    let mark := h912OldMarkV1Projective F c d σ τ
    let Inverse := fun Rv : H1PassivePointV1 k → OpModSec → OpModSec =>
      ∀ p ∈ Ω₀, ∀ U V, OpModOvPair (Q p) p.2 i j U V → OpModOvPair (Q p) p.2 j i V U →
        (∀ l v, opModIsAnalytic l U v →
          opModIsAnalytic l V (tr p v) ∧ opModEqOn U (Rv p (tr p v)) v) ∧
        (∀ l w, opModIsAnalytic l V w →
          opModIsAnalytic l U (Rv p w) ∧ opModEqOn V (tr p (Rv p w)) w)
    let Equation := fun (Δ : Set (H1PassivePointV1 k)) (Z : Set H3ModQ) (l : ℤ)
        (v w : H1PassivePointV1 k → OpModSec) =>
      (∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) ∧
      h4JointModuleFamilyV1 Δ Z l v ∧ h4JointModuleFamilyV1 Δ Z l w ∧
      ∀ (a : ℤ) (n : ℕ) (z : H1PassivePointV1 k × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
        h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
    let Lb := fun p w => J.iso p (Rv p (I.isoInv p w))
    Inverse Rv ∧
    ∃ (Ω : Set (H1PassivePointV1 k)) (Vt Vs : Set H3ModQ) (zt ht zs hs : ℝ),
      IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ I.Ω ∧ Ω ⊆ J.Ω ∧
      IsOpen Vt ∧ Vt ⊆ W₀ ∧ Vt ⊆ Metric.ball qi I.rV ∧
      IsOpen Vs ∧ Vs ⊆ Z₀ ∧ Vs ⊆ Metric.ball rj J.rV ∧
      0 < zt ∧ zt ≤ I.rZ ∧ 0 < ht ∧ ht ≤ I.rTh ∧
      0 < zs ∧ zs ≤ J.rZ ∧ 0 < hs ∧ hs ≤ J.rTh ∧
      h912ForwardEdgeV1 Ω (h3Tube Vs zs hs) (h3Tube Vt zt ht) G K ∧
      h912ForwardEdgeV1 Ω T₀ (h3Tube Vs zs hs) H K' ∧
      AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × H3ModQ => lam z.1 z.2) (Ω ×ˢ Vt) ∧
      (∀ p ∈ Ω, ∀ z ∈ Vt, lam p z ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        G p (h1ChosenStraighteningAxisV1 z t) =
          h1ChosenStraighteningAxisV1 (χ z) (lam p z * t)) ∧
      (∀ μ ∈ Ω,
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ V2 V1 →
        MapsTo (G μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (K μ) (Lf μ)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ' V1 V2 →
        MapsTo (H μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
          h4GermStdModAct h4GermStdModAct (K' μ) (Lb μ))) ∧
      IsOpen Ω' ∧ s ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen St ∧ IsPreconnected St ∧ q ∈ St ∧ St ⊆ Vt ∧
      IsOpen Ss ∧ IsPreconnected Ss ∧ r ∈ Ss ∧ Ss ⊆ Vs ∧
      χ '' St = Ss ∧ MapsTo χ' Ss St ∧
      H912OldModuleOverlapV1Projective F c d b σ τ Ω' St Ss ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun p => Lf p opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun p => Lb p opModGen0) ∧
      (∀ p ∈ Ω', ∀ z ∈ St, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = mark (p,z) ∧ mark (p,z) ≠ 0) ∧
      (∀ p ∈ Ω', ∀ z ∈ Ss, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (Lb p opModGen0) (z 0,z 1) t = (mark (p,χ' z))⁻¹) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom St, h5JetEq n z
        (fun x => opModPrincipal 0 (Lf x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => mark (x.1,x.2.1))) ∧
      (∀ n, ∀ z ∈ Ω' ×ˢ h3ConeDom Ss, h5JetEq n z
        (fun x => opModPrincipal 0 (Lb x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => (mark (x.1,χ' x.2.1))⁻¹)) ∧
      ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
        (∀ p ∈ Ω', MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, opModIsAnalytic l (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone Y) (Lf p (J.iso p v)) (I.iso p (tr p v)) ∧
            opModEqOn (h1SymbolCone X) (Lb p (Lf p v)) v) ∧
          ∀ l w, opModIsAnalytic l (h1SymbolCone Y) w →
            opModEqOn (h1SymbolCone X) (Lb p (I.iso p w)) (J.iso p (Rv p w)) ∧
            opModEqOn (h1SymbolCone Y) (Lf p (Lb p w)) w) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω' →
        (MapsTo χ Y X → ∀ l v, h4JointModuleFamilyV1 Δ X l v →
          h4JointModuleFamilyV1 Δ Y l (fun p => Lf p (v p))) ∧
        (MapsTo χ' X Y → ∀ l w, h4JointModuleFamilyV1 Δ Y l w →
          h4JointModuleFamilyV1 Δ X l (fun p => Lb p (w p))) ∧
        (MapsTo χ Y X → MapsTo χ' X Y →
          (∀ l v, h4JointModuleFamilyV1 Δ X l v →
            Equation Δ X l (fun p => Lb p (Lf p (v p))) v) ∧
          (∀ l w, h4JointModuleFamilyV1 Δ Y l w →
            Equation Δ Y l (fun p => Lf p (Lb p (w p))) w) ∧
          (∀ l (v : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone X) (v p)) →
            h4JointModuleFamilyV1 Δ X l (fun p => J.iso p (v p)) →
            Equation Δ Y l (fun p => Lf p (J.iso p (v p))) (fun p => I.iso p (tr p (v p)))) ∧
          ∀ l (w : H1PassivePointV1 k → OpModSec), (∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone Y) (w p)) →
            h4JointModuleFamilyV1 Δ Y l (fun p => I.iso p (w p)) →
            Equation Δ X l (fun p => Lb p (I.iso p (w p))) (fun p => J.iso p (Rv p (w p))))

end

section

-- Source declarations from D_9_12_actual_real_top_normalized_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def Thm912RealTopAtFinePointV1Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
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

def Thm912ActualRealTopNormalizedAtV1Projective
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  Thm912RealBetaOnPairedFamilyAtV1Projective Can β ∧
  ∀ {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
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
      IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
        ε M paramSwap Ω n A W_gl P_gl →
      ∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ K ∩ Ω m →
        h4ConjParamV1 p ∈ K ∩ Ω (paramSwap m) ∧
        Thm912RealTopAtFinePointV1Projective Can β F G p (A m) (A (paramSwap m))

end

section

-- Source declarations from D_9_12_complex_sky_charts_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def Thm912ComplexSkyChartsOnV1Projective
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites)
    (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
    (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ ψ : H1PassiveParameterV1 k × Point → Point) : Prop :=
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
  Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E₀ φ ψ ∧
  ∃ (P : Set (H1PassivePointV1 k)) (Ω' : Set (H1PassiveParameterV1 k))
    (r' ρ R T : ℝ) (A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point),
    IsOpen P ∧ F.base.pointCore ⊆ P ∧ P ⊆ F.skyParent ∧
    H1RelativeContactSkyCoordinatesV1 F.param P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) ∧
    IsOpen Ω' ∧ K ⊆ Ω' ∧ Ω' ⊆ Ω ∧ 0 < r' ∧ r' ≤ r ∧
    Ω' ×ˢ Metric.ball (0 : Point) r' ⊆ P ∧ 0 < ρ ∧ ρ ≤ w ∧
    (∀ q ∈ Ω' ×ˢ Metric.ball (0 : Point) ρ, φ q ∈ Metric.ball (0 : Point) r') ∧
    0 < R ∧ 3 * R ≤ T ∧ R < ρ ∧
    (∀ i j, AnalyticOnNhd ℂ (fun q => A q i j) (Ω' ×ˢ Metric.ball (0 : Point) R)) ∧
    (∀ q ∈ Ω' ×ˢ Metric.ball (0 : Point) R, A q = E₀ q) ∧
    AnalyticOnNhd ℂ γ (Ω' ×ˢ flowDom R 5 T) ∧
    (∀ p ∈ Ω', IsHitFlowData (fun x => N (p,x)) (fun x => A (p,x))
      (fun x v t => γ (p,x,v,t)) ρ R 5 T) ∧
    ∃ (m : ℕ) (center : Fin m → H1PassiveParameterV1 k) (δ r_e : Fin m → ℝ)
      (H : Fin m → H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
      (τH : Fin m → H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ)
      (b : ℝ),
      0 < b ∧ K ⊆ ⋃ i, Metric.ball (center i) (δ i) ∧
      ∀ i, center i ∈ K ∧ b ≤ r_e i ∧
        Thm912ComplexSkyChartV1 O Ω' R T G A φ γ (center i) (δ i) (r_e i) (H i) (τH i)

end

section

-- Source declarations from D_9_12_lorentz_with_shared_roots_v2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix

def Thm912LorentzWithSharedRootsAtV2Projective
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites) : Prop :=
  (∀ (K Ω₀ : Set (H1PassiveParameterV1 k)), IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ →
    ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1Projective F K F.param ε ∧
      IsH4PrescribedFineRealDescentV1Projective F K ε ∧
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
        Thm912PairedRetainedRootsAtV2Projective P pick Can β F K G ∧
        let lift := fun δ : ℝ =>
          ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
            (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
            (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
            (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
            (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
            IsH4OriginalFineLiftV1Projective F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
              δ M paramSwap Ω n A W_gl P_gl
        (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε) ∧
  ∀ (realBase realRetained : Set (Fin k → ℝ)),
    IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
    let K_R := h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
    ∃ Ω₀ : Set (H1PassiveParameterV1 k), IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
      ∃ ε : ℝ, 0 < ε ∧ IsH4FineRealDescentV1Projective F K_R F.param ε ∧
        IsH4PrescribedFineRealDescentV1Projective F K_R ε ∧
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
          Thm912PairedRetainedRootsAtV2Projective P pick Can β F K_R G ∧
          let lift := fun δ : ℝ =>
            ∃ (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (n : ℕ)
              (A : Fin M → H4FineRealChartV1 (k := k) (ι := ι) n)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym),
              IsH4OriginalFineLiftV1Projective F K_R Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
                δ M paramSwap Ω n A W_gl P_gl ∧
              IsH4OriginalFineRealCompatV1Projective D L realBase realRetained Rrad ρ_N r_N K_N Tm_N
                gN F_N γ_N P_LT M paramSwap Ω n A
          (∀ δ : ℝ, 0 < δ → lift δ) ∧ lift ε

end

end ProjectiveTwistorEinsteinGerms.Cards
end
