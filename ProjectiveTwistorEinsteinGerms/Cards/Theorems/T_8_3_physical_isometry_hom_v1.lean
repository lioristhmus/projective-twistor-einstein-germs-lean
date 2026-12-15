module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1

/-!
# Section 8.3 Block PA (Part 1): Physical Exponential Map, Isometry Naturality, Rigidity, and Physical Spin-Isometry Hom Bijection

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) establishing the metric-level physical
spin-isometry Hom bijection of Theorem 8.3 (manuscript §8.3, L1641–1666):

1. **Physical exponential map `Ξ_{a, A}`:** Existence (with local analytic inverse and radial
   normality of `pullback Ξ h`) and germ uniqueness of `IsPhysicalExpMap h ρ E a A Ξ`.
2. **Local isometry naturality on geodesics and parallel frames:** Any local isometry `F` pushes
   geodesic segments of `g` to geodesic segments of `h`, and pushes `g`-parallel frame matrices
   `M_g` along `(c, vel)` to `Eh(F(c t)) * vectorMatrix (S t * A₀)` for initialized `h`-spin
   transport `S` along `(F ∘ c, jacobian F (c) *ᵥ vel)`.
3. **Physical spin-isometries ↔ exponential maps ↔ source arrows:** Every physical spin-isometry
   `(F, A)` satisfies `IsPhysicalExpMap h ρh Eh (F 0) A F`, is uniquely determined as a germ at
   `0` by `(F 0, A)`, and realizes `IsSourceArrow Λ (germRecordPair Λ h) (F 0) A (germRecordPair Λ g)`;
   conversely, every short source arrow `IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPair Λ g)`
   induces `IsPhysicalSpinIsometry g h ρh Eh Ξ A` via `Ξ_{a, A}`.
4. **Metric-level physical spin-isometry Hom bijection & central kernel:** Explicit `∃!` and
   canonical `Equiv` between short source instructions `(a, A)` and germ equivalence classes of
   physical spin-isometries `(F, A)` retaining full `A ∈ SL_2 × SL_2`, together with the
   nontrivial central arrow `(id, (-1, -1)) ≠ (id, (1, 1))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_physical_isometry_hom_v1 : Prop :=
  -- (1) Existence (with inverse & radial normality) and germ uniqueness of IsPhysicalExpMap
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
    ∀ a ∈ Metric.ball (0 : Point) ρ, ∀ A : FullSpinGroup.Spin,
      (∃ Ξ Ψ : Point → Point,
        IsPhysicalExpMap h ρ E a A Ξ ∧
        AnalyticAt ℂ Ψ a ∧ Ψ a = 0 ∧
        (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id ∧
        (fun x => Ξ (Ψ x)) =ᶠ[𝓝 a] id ∧
        (∀ᶠ ξ in 𝓝 (0 : Point), ∀ m : Index,
          (∑ p : Index, ∑ q : Index,
            connection (ActualNonlinearMetricPullback.pullback Ξ h)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
                (ActualNonlinearMetricPullback.pullback Ξ h)) ξ p q m * ξ p * ξ q) = 0)) ∧
      ∀ Ξ₁ Ξ₂ : Point → Point,
        IsPhysicalExpMap h ρ E a A Ξ₁ → IsPhysicalExpMap h ρ E a A Ξ₂ →
        Ξ₁ =ᶠ[𝓝 (0 : Point)] Ξ₂) ∧
  -- (2) Local isometry naturality on geodesics and parallel frames along segments on [0, 1]
  (∀ (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (F : Point → Point),
    IsMarkedNormalEinsteinOn Λ g ρg →
    IsMarkedNormalEinsteinOn Λ h ρh →
    ∀ (c vel : ℝ → Point),
      IsGeodesicSegment g ρg (c 0) (vel 0) c vel →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        AnalyticAt ℂ F (c t) ∧
        F (c t) ∈ Metric.ball (0 : Point) ρh ∧
        ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (c t)] g) →
      IsGeodesicSegment h ρh (F (c 0))
        ((ActualNonlinearMetricPullback.jacobian F (c 0)).mulVec (vel 0))
        (fun t => F (c t))
        (fun t => (ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t))) ∧
  (∀ (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
      (F : Point → Point) (c vel : ℝ → Point) (Mg : ℝ → Matrix Index Index ℂ)
      (S : ℝ → FullSpinGroup.Spin) (A₀ : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ g ρg →
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      c t ∈ Metric.ball (0 : Point) ρg ∧
      HasDerivWithinAt c (vel t) (Set.Icc (0 : ℝ) 1) t ∧
      AnalyticAt ℂ F (c t) ∧
      F (c t) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (c t)] g) →
    ContinuousOn vel (Set.Icc (0 : ℝ) 1) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
      HasDerivWithinAt (fun s => Mg s m k)
        (-(∑ p : Index, ∑ q : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            (c t) p q m * vel t p * Mg t q k))
        (Set.Icc (0 : ℝ) 1) t) →
    IsSpinTransportAlong h Eh (fun t => F (c t))
      (fun t => (ActualNonlinearMetricPullback.jacobian F (c t)).mulVec (vel t)) S →
    ActualNonlinearMetricPullback.jacobian F (c 0) * Mg 0 =
      Eh (F (c 0)) * FullSpinGroup.vectorMatrix A₀ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ActualNonlinearMetricPullback.jacobian F (c t) * Mg t =
        Eh (F (c t)) * FullSpinGroup.vectorMatrix (S t * A₀)) ∧
  -- (3) Physical spin-isometries are exponential maps, are rigid, and correspond to IsSourceArrow
  (∀ (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρg →
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
      (∀ F A, IsPhysicalSpinIsometry g h ρh Eh F A →
        IsPhysicalExpMap h ρh Eh (F 0) A F ∧
        IsSourceArrow Λ (germRecordPair Λ h) (F 0) A (germRecordPair Λ g)) ∧
      (∀ F₁ F₂ A,
        IsPhysicalSpinIsometry g h ρh Eh F₁ A →
        IsPhysicalSpinIsometry g h ρh Eh F₂ A →
        F₁ 0 = F₂ 0 → F₁ =ᶠ[𝓝 (0 : Point)] F₂) ∧
      (∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
        IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPair Λ g) →
        ∀ Ξ : Point → Point, IsPhysicalExpMap h ρh Eh a A Ξ →
          IsPhysicalSpinIsometry g h ρh Eh Ξ A)) ∧
  -- (4) Metric-level physical spin-isometry Hom bijection and nontrivial central arrow
  (∀ (Λ : ℂ) (g h : MetricField) (ρg ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρg →
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
      (∀ p : Point × FullSpinGroup.Spin,
        p.1 ∈ Metric.ball (0 : Point) ρh →
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) →
        ∃ F : Point → Point,
          IsPhysicalSpinIsometry g h ρh Eh F p.2 ∧ F 0 = p.1 ∧
          ∀ F' : Point → Point,
            IsPhysicalSpinIsometry g h ρh Eh F' p.2 → F' 0 = p.1 →
            PhysicalSpinArrowGermEq (F', p.2) (F, p.2)) ∧
      (∀ F A, IsPhysicalSpinIsometry g h ρh Eh F A →
        ∃! p : Point × FullSpinGroup.Spin,
          p.1 ∈ Metric.ball (0 : Point) ρh ∧
          IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) ∧
          ∀ Ξ : Point → Point, IsPhysicalExpMap h ρh Eh p.1 p.2 Ξ →
            PhysicalSpinArrowGermEq (F, A) (Ξ, p.2)) ∧
      (∃ e :
        {p : Point × FullSpinGroup.Spin //
          p.1 ∈ Metric.ball (0 : Point) ρh ∧
          IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)} ≃
        Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
            IsPhysicalSpinIsometry g h ρh Eh q.1 q.2} =>
          PhysicalSpinArrowGermEq q₁.1 q₂.1),
        ∀ q : {q : (Point → Point) × FullSpinGroup.Spin //
            IsPhysicalSpinIsometry g h ρh Eh q.1 q.2},
          (e.symm (Quot.mk _ q)).1 = (q.1.1 0, q.1.2))) ∧
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
      IsPhysicalSpinIsometry h h ρ E id 1 ∧
      IsPhysicalSpinIsometry h h ρ E id FullSpinGroup.central ∧
      ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1))

end ProjectiveTwistorEinsteinGerms.Cards
