module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_conjugate_graph_clause_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

/-!
# Core and `AN49CoreConstructionOnM` interface definitions (Section 6.2, block AN49)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1278.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology BigOperators

/-! ### ANInterfaces counterparts (`AN2MoserLeftOnCharts`, `AN1GraphClause`, `AN1CentralSkyClause`) -/

def AN49MoserLeftOnCharts (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt) : Prop :=
  ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z

def AN49GraphClause (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (V : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) : Prop :=
  ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
    AtlasInChart O₀ (launchOldPoint P Y Q₀ i x q) i ∧
    AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (launchPulledSky Y Q₀ x i.2 i.1 (generationLaunchLabel Y i x q))
      (i, storedMoser Y i true (atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i)) ∧
    storedMoser Y i true (atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i) =
      k5Jet1 (fun q' => Y (.graph i) (x, q')) q

def AN49CentralSkyClause (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (V : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) : Prop :=
  ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀) (launchPulledSky Y Q₀ 0 i.2 i.1 (q 0, q 1)) i ∧
    atlasCoord (launchConjugateTransition Y φ₀) (launchPulledSky Y Q₀ 0 i.2 i.1 (q 0, q 1)) i =
      ![0, 0, q 0, 0, q 1]

/-! ### LaunchNormalizedRay & LaunchPushedSkies counterparts -/

def an49NormalizedMultiplier (Y : StoredRayTuple ℂ) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) : K5Chart → K5Chart → P9Pt → ℂ :=
  fun i j z => (generationHilbertFrameSign j / generationHilbertFrameSign i) *
    c₀ i j (storedMoser Y i false z) * Y (.moserMultiplier i false) z *
      Y (.moserMultiplier j true) (launchConjugateTransition Y φ₀ i j z)

def an49NormalizedRay (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ)) :
    RayTuple K5Chart :=
  (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
    fun _ z => k5AlphaCLM z, an49NormalizedMultiplier Y φ₀ c₀, launchPulledSky Y Q₀,
    G, H, I, X, T)

def AN49AmplitudeCore (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (physical normalized : RayTuple K5Chart) : Prop :=
  IsPrescribedMoser P (generationRayForms physical) D Y ∧
  IsLaunchChartNormalization P D Y physical normalized ∧
  IsActualCentralStorage D Y normalized ∧
  CentralDirectionStorage Y ∧
  IsPushedForwardSkies D Y physical normalized ∧
  IsConjugateNormalizedOverlaps D Y physical normalized

def AN49LaunchCore {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) : Prop :=
  (IsOpen B.nearby ∧ a.retained ⊆ B.nearby ∧ B.nearby ⊆ a.base) ∧
  HasCommonSkyBuffer B.D ∧ 1 < B.Tc ∧ B.Tc < W.Tb ∧
  (∀ s, StoredSkyCore s ⊆ B.D.core s) ∧
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    IsPresentationRayAtlas P (W.ray p ε) ∧
    AN49AmplitudeCore P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε)

/-! ### AN10AN8Defs counterparts -/

def an49Charts {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (_p : GenerationParam k) (_ε : ℂ) : K5Chart → Set P9Pt :=
  fun i => canonChart W.chartRadius (P.physicalChart i)

def an49Overlap {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) : K5Chart → K5Chart → Set P9Pt :=
  fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
    (P.physicalChart i) (P.physicalChart j)

def an49Transition {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) : K5Chart → K5Chart → P9Pt → P9Pt :=
  hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart

def an49Forms {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ) :=
  hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart

def an49Scale {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) : K5Chart → K5Chart → P9Pt → ℂ :=
  hitContactScale (W.frame p ε) (W.geodesic p ε) W.timeRadius P.physicalChart
    (an49Transition P W p ε)

def an49PhysSky {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
  skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart

def AN49MoserBlock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  IsPrescribedMoser P (an49Forms P W p ε) D Y ∧
  (∀ i, ∀ z ∈ D.chart i, ModelSkyIn D z →
    storedMoser Y i false z = generationFlatToPhysical z ∧
    fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z) ∧
  ∀ j, ∀ v ∈ D.chart j, storedMoser Y j false v ∈ an49Charts P W p ε j

def AN49EvaluationBlock (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
    storedEval Y false (storedEval Y true x) = x ∧
    storedEval Y false x = generationEvaluation
      (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
    Y (.density false) x * Y (.density true) x = 1 ∧
    (x = 0 → Y (.density false) x = 1)) ∧
  (storedEval Y false 0 = 0 ∧ storedEval Y true 0 = 0 ∧
    HasFDerivAt (storedEval Y false) (ContinuousLinearMap.id ℂ MPt) 0 ∧
    HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0) ∧
  CentralDirectionStorage Y

def AN49GraphBlock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  AN49GraphClause P D Y D.chart (an49Overlap P W p ε) (an49Transition P W p ε)
    (an49PhysSky P W p ε) ∧
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir),
    ‖q‖ < D.directionRadius →
    atlasCoord (an49Transition P W p ε) (launchOldPoint P Y (an49PhysSky P W p ε) i x q) i ∈
      an49Charts P W p ε i ∧
    (∀ s, atlasCoord (an49Transition P W p ε) (launchOldPoint P Y (an49PhysSky P W p ε) i x q) i ∈
      D.core (.moser i true s)) ∧
    (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
    Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q)) ∧
  AN49CentralSkyClause D Y D.chart (an49Overlap P W p ε) (an49Transition P W p ε)
    (an49PhysSky P W p ε)

def AN49PhysicalModelBlock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) : Prop :=
  ∀ i j z, ModelSkyOverlap D i j z →
    generationFlatToPhysical z ∈ an49Overlap P W p ε i j ∧
    an49Transition P W p ε i j (generationFlatToPhysical z) =
      generationFlatToPhysical (k5Transition i j z)

def AN49SkyBlock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (c : Bool × Bool) (u : ℂ × ℂ),
    ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
    ∃ v ∈ D.chart (P.physicalChart.symm c), storedMoser Y (P.physicalChart.symm c) false v =
      (skyBranch (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (storedEval Y true x) c u).1

def AN49StoredInputs {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  AN49MoserBlock P W p ε D Y ∧ AN49EvaluationBlock D Y ∧ AN49GraphBlock P W p ε D Y ∧
  AN49PhysicalModelBlock P W p ε D ∧ AN49SkyBlock P W p ε D Y

def AN49OuterClause {k : ℕ} (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  (IsOpen B.nearby ∧ a.retained ⊆ B.nearby ∧ B.nearby ⊆ a.base) ∧
  HasCommonSkyBuffer B.D ∧ 1 < B.Tc ∧ B.Tc < W.Tb ∧
  (∀ s, StoredSkyCore s ⊆ B.D.core s) ∧
  ∀ i z, ModelSkyIn B.D z → z ∈ B.D.chart i

def AN49NormalizerInputs {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    (∃ (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
      (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ)),
      B.ray p ε = an49NormalizedRay B.D (B.Y p ε) (an49Overlap P W p ε)
        (an49Transition P W p ε) (an49Scale P W p ε) (an49PhysSky P W p ε) G H I X T) ∧
    AN49StoredInputs P W p ε B.D (B.Y p ε)

/-! ### AN22StoredInterfaces counterparts (`an13WithOptics`, `an13Normalizer`, `AN22SuppliedComponent`) -/

def an49WithOptics (Y opt : StoredRayTuple ℂ) : StoredRayTuple ℂ
  | .cauchy i q => opt (.cauchy i q)
  | .hit i j q => opt (.hit i j q)
  | .hitTime i j => opt (.hitTime i j)
  | .optical i j inv b c => opt (.optical i j inv b c)
  | .affine i j q => opt (.affine i j q)
  | s => Y s

def an49Normalizer {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (N : Set (GenerationParam k)) (D : GenerationDomains)
    (Y opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
    (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
    (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart) :
    AnalyticGenerationNormalization k where
  nearby := N
  D := D
  Tc := 3 / 2
  bound := bound
  Y := fun p ε => an49WithOptics (Y p ε) (opt p ε)
  ray := fun p ε => an49NormalizedRay D (an49WithOptics (Y p ε) (opt p ε)) (an49Overlap P W p ε)
    (an49Transition P W p ε) (an49Scale P W p ε) (an49PhysSky P W p ε) (Gt p ε) (Ht p ε) (It p ε)
    (Xt p ε) (Tt p ε)
  comparison := comparison

def AN49SuppliedComponent : StoredRayComponent → Prop
  | .moser _ _ _ | .moserMultiplier _ _ => True
  | .graph _ | .graphBeforeEvaluation _ | .graphDirectionInverse _ _ => True
  | _ => False

/-! ### Replaced-sky primitives (`an34Sky`, `an34PulledSkyRep`) -/

open Classical in
def an49MixSky {ι : Type} (r : ℝ) (Qin Qout : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) :
    MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
  fun x a b u => if x ∈ Metric.ball (0 : MPt) r then Qin x a b u else Qout x a b u

open Classical in
/-- Represented-chart pulled skies (definitionally equal to `an34PulledSkyRep`). -/
def an49PulledSkyRep (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) :
    MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
  fun x a' b' u =>
    if (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).2 ∈
        storedMoser Y (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).1 false ''
          V (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).1 then
      launchPulledSky Y Q₀ x a' b' u
    else if h : ∃ k,
        (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).2 ∈
          O₀ (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).1 k ∧
        φ₀ (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).1 k
          (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).2 ∈
          storedMoser Y k false '' V k then
      (h.choose, storedMoser Y h.choose true
        (φ₀ (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).1 h.choose
          (Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)).2))
    else launchPulledSky Y Q₀ x a' b' u

/-! ### `AN38CoreConstructionOnM` counterpart (parameterized by `dom`) -/

/-- Core construction parameterized by the common domains `dom`. -/
def AN49CoreConstructionOnM
    (dom : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → GenerationDomains) : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W ∧ W.Tb = 2 ∧
        AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
          ((a.base ×ˢ Metric.ball (0 : ℂ) 3) ×ˢ
            flowDom W.chartRadius W.velocityBound W.timeRadius) ∧
        ∃ (I E4 : (GenerationParam k × ℂ) × MPt → MPt) (ρE : ℝ), 0 < ρE ∧
        ∀ cap : ℝ, 0 < cap →
        ∃ (N : Set (GenerationParam k)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
          (Yd : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k → ℂ →
            StoredRayTuple ℂ),
          δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
          (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
            AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
            I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            storedEval (Yd dens p ε) true x = I ((p, ε), x) ∧
            storedEval (Yd dens p ε) false x = E4 ((p, ε), x)) ∧
          0 < δ ∧ 1 < Rd ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
          0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            Yd dens p ε (.density false) x = dens ((p, ε), x) ∧
            Yd dens p ε (.density true) x = (dens ((p, ε), x))⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y ∈ Metric.ball (0 : MPt) r,
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd dens w.1.1 w.1.2) true w.2)
              ((p, ε), y) ∧
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd dens w.1.1 w.1.2) false w.2)
              ((p, ε), y) ∧
            storedEval (Yd dens p ε) false (storedEval (Yd dens p ε) true y) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ s, AN49SuppliedComponent s →
            StoredRayAnalyticOn N (3 / 2) (dom δ Rd r' rg aff δ₁ R₁ η m')
              (Yd dens) s) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ)
              (i j : K5Chart) (z : P9Pt),
            Yd dens p ε (.multiplier i j false) z = an49NormalizedMultiplier (Yd dens p ε)
              (an49Transition P W p ε) (an49Scale P W p ε) i j z ∧
            Yd dens p ε (.multiplier i j true) z = (an49NormalizedMultiplier (Yd dens p ε)
              (an49Transition P W p ε) (an49Scale P W p ε) i j z)⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ i j,
            (∀ q, StoredRayAnalyticOn N (3 / 2) (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              (.contact i j q)) ∧
            (∀ inv, StoredRayAnalyticOn N (3 / 2) (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              (.multiplier i j inv)) ∧
            ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ z : P9Pt,
              z ∈ (dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
              an49NormalizedMultiplier (Yd dens p ε) (an49Transition P W p ε)
                (an49Scale P W p ε) i j z ≠ 0) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ)
              (i j : K5Chart) (z : P9Pt),
            storedPoint (Yd dens p ε) i j z =
              launchConjugateTransition (Yd dens p ε) (an49Transition P W p ε) i j z) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ i j,
            launchConjugateOverlap (Yd dens p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
                (an49Transition P W p ε) i j ⊆
              launchOverlapCore δ Rd η i j) ∧
          (∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
          ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
            (∀ q, dens (q, 0) = 1) →
          ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
            (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
            (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
            AN49OuterClause a W (an49Normalizer P W N (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              opt bound Gt Ht It Xt Tt comparison) ∧
            AN49NormalizerInputs P W (an49Normalizer P W N (dom δ Rd r' rg aff δ₁ R₁ η m')
              (Yd dens) opt bound Gt Ht It Xt Tt comparison) ∧
            AN49LaunchCore P a W (an49Normalizer P W N (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              opt bound Gt Ht It Xt Tt comparison)) ∧
          R₁ ≤ 1 + cap ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            storedMoser (Yd dens p ε) i false z ∈ launchPhysicalTube δ₁ R₁) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i j : K5Chart),
            ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
            (i.2 ≠ j.2 → 1 / 2 < ‖storedMoser (Yd dens p ε) i false z 3‖) ∧
            (i.1 ≠ j.1 → 1 / 2 < ‖storedMoser (Yd dens p ε) i false z 4‖)) ∧
          (∃ lam : ℝ, 0 < lam ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            lam < ‖(Yd dens p ε) (.moserMultiplier i false) z‖) ∧
          (∃ nJ dJ : ℝ, δ + m < nJ ∧ Rd + m < dJ ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i j : K5Chart),
              ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              storedPoint (Yd dens p ε) i j z ∈ k5Tube nJ dJ ∧
              storedMoser (Yd dens p ε) j false (storedPoint (Yd dens p ε) i j z) =
                an49Transition P W p ε i j (storedMoser (Yd dens p ε) i false z)) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart) (q : Fin 5),
              componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
                (fun p ε => (Yd dens p ε) (.moser i false q))) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
              componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
                (fun p ε => (Yd dens p ε) (.moserMultiplier i false))) ∧
            ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart), ∀ z ∈ k5Tube nJ dJ,
              (Yd dens p ε) (.moserMultiplier i false) z ≠ 0) ∧
          (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart) (y : P9Pt),
            ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
            ∃ z ∈ k5Tube δ Rd, storedMoser (Yd dens p ε) i false z = y ∧ storedMoser (Yd dens p ε) i true y = z) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y : MPt,
            ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖) ∧
          r ≤ ρE ∧
          (∃ S : Set ((GenerationParam k × ℂ) × MPt), IsOpen S ∧
            (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2),
              ∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) ∧
            AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
              ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                  (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
            (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
            (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                (W.metric w.1.1 w.1.2) w.2).det ≠ 0) ∧
            (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4)) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2),
            ∀ x ∈ Metric.ball (0 : MPt) ρE, ‖I ((p, ε), x)‖ < W.chartRadius / 5) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y : MPt, ‖y‖ < ρE →
            ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
            ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I ((p, ε), x))
                  (W.metric p ε) y)⁻¹) i j) / 4 - 1‖ ≤ ‖y‖ / ρE)

end ProjectiveTwistorEinsteinGerms.Cards
