module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- A complex parameter ball with an open hit domain for each ordered
angular chart. The reads use the original contact and torsor coordinates.
The chart and overlap laws hold on the large domain. The radius of
identification with the supplied moving skies may depend on p. -/
def Thm912ComplexSkyChartV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω_cov : Set (H1PassiveParameterV1 k))
    (r_N Tm_N : ℝ)
    (G F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (p₀ : H1PassiveParameterV1 k) (δ_e r_e : ℝ)
    (H : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (τH : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ) : Prop :=
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
    fun p => opToCalibratedAffine (O p.1 p.2)
  let VBig : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2}
  let VSmall : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
  -- (1) Positive radii & domain inclusion
  0 < δ_e ∧ Metric.ball p₀ δ_e ⊆ Ω_cov ∧ 0 < r_e ∧ r_e < r_N / 200 ∧ 20 * r_e < Tm_N ∧
  -- (2) Joint analyticity & 5×5 invertible D_w H on ball p₀ δ_e ×ˢ VBig r_e
  (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
    (H p c w).2 ∈ (Cf p).U (H p c w).1 ∧
    ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
      (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H q.1 c q.2) i) ∧
      AnalyticAt ℂ
        (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          atlasCoord (Cf q.1).phi (H q.1 c q.2) i) (p, w) ∧
      AnalyticAt ℂ
        (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH q.1 c q.2 i) (p, w) ∧
      ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
        HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
          (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
  -- (3) Exact τH affine-torsor overlap law
  (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
    ∀ i j : ι, AtlasInChart (Cf p).O (H p c w) i → AtlasInChart (Cf p).O (H p c w) j →
      let y := atlasCoord (Cf p).phi (H p c w) i
      τH p c w j = ((Cf p).c i j y)⁻¹ * τH p c w i + (Cf p).a i j y) ∧
  -- (4) Exact biconditional canonHitAt compatibility & global injectivity on VBig r_e
  (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
    w ∈ VBig r_e c → w' ∈ VBig r_e d →
      (AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w') ↔
        ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
  -- (5) Radial hit-path continuation inside VBig (min r_e ρ) for arbitrarily small target radius ρ
  (∀ ρ : ℝ, 0 < ρ →
    ∃ r_rad : ℝ, 0 < r_rad ∧ r_rad ≤ min r_e ρ ∧
      ∀ p ∈ Metric.ball p₀ δ_e, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        w ∈ VSmall r_rad c → w' ∈ VSmall r_rad d →
        (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
        ∃ w_path : ℂ → (Fin 5 → ℂ),
          AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧
          w_path 1 = w' ∧
          ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
            w_path t ∈ VBig (min r_e ρ) d ∧
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
              (canonDir (fun x => F_N (p, x)) c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
              d (w_path t) s τ) ∧
  -- (6) Exact near-origin sky, tau, and skyKod identification
  (∀ p ∈ Metric.ball p₀ δ_e, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_loc c →
      let x := hitBase c w
      let y := φ_exp (p, x)
      ∃ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a b z) ∧
        (∀ i : ι, AtlasInChart (Cf p).O (H p c w) i → τH p c w i = (Cf p).tau y a b z i) ∧
        (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
          ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
            metricPair (G (p, y))
              (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
              μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
  -- (7) Exact central sky Q_0(p) coverage inside hitBase = 0, ‖w 3‖ ≤ 1, ‖w 4‖ ≤ 1
  (∀ p ∈ Metric.ball p₀ δ_e, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_e c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
      AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q 0 ab1 ab2 z))

/-- A single normal-coordinate window and flow for a finite cover of
the whole complex retained set. The hit frame agrees with E₀ on the
flow's base ball. All chart radii r_e have a common positive lower
bound. No uniform bound is imposed on the fibrewise r_loc. This is
the classical sky and torsor component, without an operator lift. -/
def Thm912ComplexSkyChartsOnV1
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites)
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

end ProjectiveTwistorEinsteinGerms.Cards
end
