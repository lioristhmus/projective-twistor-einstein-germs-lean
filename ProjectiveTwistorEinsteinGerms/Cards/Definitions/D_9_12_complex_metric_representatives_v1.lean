module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The degree N Taylor polynomial in the parameter increment, at the given
parameter. Point derivatives can themselves be the values of f. -/
def thm912ParamTaylorV1 {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (N : ℕ) (f : A → Y) (p v : A) : Y :=
  ∑ n ∈ Finset.range (N + 1), (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f p (fun _ => v)

/-- All finite orders are truncations of one convergent expansion of the
named function at p. The equality of polynomials holds for every increment. -/
def Thm912ParameterTaylorOnV1 {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (Ω : Set A) (f : A → Y) : Prop :=
  AnalyticOnNhd ℂ f Ω ∧ ∀ p ∈ Ω, ∃ s : FormalMultilinearSeries ℂ A Y,
    HasFPowerSeriesAt f s p ∧ ∀ N v, thm912ParamTaylorV1 N f p v = s.partialSum (N + 1) v

/-- Actual point derivatives, also of order zero, on a common product.
At any point x, any choice of representatives giving the same x-germ
throughout a parameter neighborhood has the very same parameter jets of
those derivatives. Agreement on the retained compact alone is insufficient. -/
def Thm912PointTaylorOnV1 {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (Ω : Set A) (r : ℝ) (H : A × Point → Y) : Prop :=
  AnalyticOnNhd ℂ H (Ω ×ˢ Metric.ball (0 : Point) r) ∧
  ∀ (n : ℕ) (x : Point), x ∈ Metric.ball (0 : Point) r →
    let J := fun p : A => iteratedFDeriv ℂ n (fun z => H (p, z)) x
    Thm912ParameterTaylorOnV1 Ω J ∧
    ∀ p ∈ Ω, ∀ f : A → Point → Y, (∀ᶠ q in 𝓝 p, (fun z => H (q, z)) =ᶠ[𝓝 x] f q) →
      let J' := fun q => iteratedFDeriv ℂ n (f q) x
      ∀ N, h5JetEq N p J J' ∧ ∀ v, thm912ParamTaylorV1 N J p v = thm912ParamTaylorV1 N J' p v

/-- Agreement of the entire fibre germ and its point derivatives at the mark. -/
def Thm912MarkedGermJetsV1 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f g : Point → Y) : Prop :=
  f =ᶠ[𝓝 (0 : Point)] g ∧ ∀ n : ℕ, iteratedFDeriv ℂ n f 0 = iteratedFDeriv ℂ n g 0

/-- Entrywise version, including equality of the matrix-valued germ. -/
def Thm912MatrixGermJetsV1 (g h : MetricField) : Prop :=
  g =ᶠ[𝓝 (0 : Point)] h ∧
  ∀ i j, Thm912MarkedGermJetsV1 (fun x => g x i j) (fun x => h x i j)

/-- One normal Einstein family N with its radial frame E and initialized
coordinates φ (normal to original) and ψ (original to normal). The
forward and backward laws hold on actual balls. The original ball for
ψ has radius s and contains the image of the smaller normal ball w. -/
def Thm912ComplexNormalWindowV1 {k : ℕ} (Ω : Set (H1PassiveParameterV1 k))
    (Λ : H1PassiveParameterV1 k → ℂ) (r d s w : ℝ)
    (G N E : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ ψ : H1PassiveParameterV1 k × Point → Point) : Prop :=
  0 < d ∧ d ≤ r ∧ 0 < s ∧ s ≤ d ∧ 0 < w ∧ w ≤ d ∧
  (∀ i j, Thm912PointTaylorOnV1 Ω d (fun q => N q i j) ∧
    Thm912PointTaylorOnV1 Ω d (fun q => E q i j)) ∧
  Thm912PointTaylorOnV1 Ω d φ ∧ Thm912PointTaylorOnV1 Ω s ψ ∧
  (∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) d,
    ∀ i j, ‖N q i j‖ ≤ B ∧ ‖(N q)⁻¹ i j‖ ≤ B) ∧
  ∀ p ∈ Ω,
    let g : MetricField := fun x => G (p, x)
    let h : MetricField := fun x => N (p, x)
    let e := fun x => E (p, x)
    let f := fun x => φ (p, x)
    let b := fun y => ψ (p, y)
    IsMarkedNormalEinsteinOn (Λ p) h d ∧ IsRadialFrameOn h d e ∧
    IsCanonicalNormalChartOf (Λ p) g h w e f b ∧
    (∀ x ∈ Metric.ball (0 : Point) d,
      f x ∈ Metric.ball (0 : Point) r ∧ ActualNonlinearMetricPullback.pullback f g x = h x) ∧
    (∀ x ∈ Metric.ball (0 : Point) w, f x ∈ Metric.ball (0 : Point) s) ∧
    (∀ y ∈ Metric.ball (0 : Point) s,
      b y ∈ Metric.ball (0 : Point) d ∧ f (b y) = y ∧
      ActualNonlinearMetricPullback.pullback b h y = g y)

/-- The metric, frame and coordinate fields of the fixed model assignment
are identified fibrewise, including all point derivatives. -/
def Thm912SameCanonicalFieldsV1 {Λ : ℂ} (M : J6eCanonicalModelData Λ)
    (g h e : MetricField) (f b : Point → Point) : Prop :=
  Thm912MatrixGermJetsV1 g M.g_can ∧ Thm912MatrixGermJetsV1 h M.hN_can ∧
  Thm912MatrixGermJetsV1 e M.E_can ∧ Thm912MarkedGermJetsV1 f M.φ_can ∧
  Thm912MarkedGermJetsV1 b M.ψ_can

/-- One complex window for the whole retained set. The model comparison
holds throughout the open window for every supplied endpoint root. On the
compact set the original root is available, and every root retaining that
atlas gives the full retained comparison for this same G. No joint
analyticity of arbitrary choices of charts or operator lifts is asserted. -/
def Thm912ComplexMetricRepresentativesAtV1
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites),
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

end ProjectiveTwistorEinsteinGerms.Cards
end
