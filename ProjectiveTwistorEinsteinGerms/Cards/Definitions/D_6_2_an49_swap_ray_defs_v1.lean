module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_core_defs_v1

/-!
# Swap, ray-object, and witness-disc interface definitions (Section 6.2, block AN49)

`an49Comparison`, `AN49MoserAnalytic`, `AN49LaunchRayAll`, `an49SkyOf`, `an49ReplaceSky`,
`an49SwapSky`, `AN49SwapStatement`, `an49Lab`, and `AN49WitnessDiscStatement`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1278.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-! ### AN16RayComparison & AN19LaunchInterface counterparts -/

def an49Comparison (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) : RayHom K5Chart K5Chart :=
  (storedEval Y true, D.chart, fun j => storedMoser Y j false '' D.chart j,
    fun p => (p.1, storedMoser Y p.1 false p.2), fun q => (q.1, storedMoser Y q.1 true q.2),
    fun i j z => G₀ i j (storedMoser Y i false z))

def AN49MoserAnalytic (D : GenerationDomains) (U₀ : K5Chart → Set P9Pt) (Y : StoredRayTuple ℂ) :
    Prop :=
  0 < D.pointRadius ∧ (∀ i, IsOpen (D.chart i)) ∧
  (∀ i, MapsTo (storedMoser Y i false) (D.chart i) (U₀ i)) ∧
  (∀ i, ∀ z ∈ D.chart i, AnalyticAt ℂ (storedMoser Y i false) z) ∧
  (∀ i, ∀ z ∈ D.chart i, AnalyticAt ℂ (storedMoser Y i true) (storedMoser Y i false z)) ∧
  (∀ i, DifferentiableOn ℂ (fun z : P9Pt => Y (.moserMultiplier i false) z) (D.chart i)) ∧
  AnalyticAt ℂ (storedEval Y true) 0 ∧ storedEval Y true 0 = 0 ∧
  HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0

def AN49LaunchRayAll : Prop :=
  ∀ (Λ : ℂ) (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ)),
    IsRayObjectT Λ (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀) →
    IsPrescribedMoser P α₀ D Y →
    IsPushedForwardSkies D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ (fun i j z => G₀ i j (storedMoser Y i false z))
        (fun i z => H₀ i (storedMoser Y i false z)) (fun i z => I₀ i (storedMoser Y i false z))
        (fun i z => X₀ i (storedMoser Y i false z)) (fun i z => T₀ i (storedMoser Y i false z))) →
    AN49MoserAnalytic D U₀ Y →
    IsRayObjectT Λ (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀
      (fun i j z => G₀ i j (storedMoser Y i false z)) (fun i z => H₀ i (storedMoser Y i false z))
      (fun i z => I₀ i (storedMoser Y i false z)) (fun i z => X₀ i (storedMoser Y i false z))
      (fun i z => T₀ i (storedMoser Y i false z))) ∧
    IsRayComparisonT (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀
      (fun i j z => G₀ i j (storedMoser Y i false z)) (fun i z => H₀ i (storedMoser Y i false z))
      (fun i z => I₀ i (storedMoser Y i false z)) (fun i z => X₀ i (storedMoser Y i false z))
      (fun i z => T₀ i (storedMoser Y i false z)))
      (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀) (an49Comparison D Y G₀) ∧
    (RayHom.base (an49Comparison D Y G₀)) =ᶠ[𝓝 (0 : MPt)] storedEval Y true

/-! ### AN34SkyDefs counterparts -/

def an49SkyOf {ι : Type} (S : RayTuple ι) : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
  S.2.2.2.2.2.1

def an49ReplaceSky {ι : Type} (S : RayTuple ι)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) : RayTuple ι :=
  (S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, Q, S.2.2.2.2.2.2)

def an49SwapSky {k : ℕ} (B : AnalyticGenerationNormalization k)
    (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) :
    AnalyticGenerationNormalization k :=
  { B with
    ray := fun p ε => an49ReplaceSky (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) }

def AN49SwapStatement : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k)
    (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt),
    0 < B.D.pointRadius → AN49LaunchCore P a W B →
    ((∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) ∧
      (∀ p ∈ B.nearby, ∀ s x, x ∈ B.D.parent s →
        DifferentiableOn ℂ (fun ε => B.Y p ε s x) (Metric.ball 0 B.Tc) ∧
        ContinuousOn (fun ε => B.Y p ε s x) (Metric.closedBall 0 B.Tc)) ∧
      (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
        ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ B.bound)) →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsStoredCauchySection (B.Y p ε) (B.ray p ε) ∧
      IsRayObjectT (ε * a.label p) (B.ray p ε) ∧
      IsRayComparisonT (B.ray p ε) (W.ray p ε) (B.comparison p ε) ∧
      (RayHom.base (B.comparison p ε)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p ε) true ∧
      CentralHitTimeStorage B.D (B.Y p ε)) →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsLaunchFreshStoredOptics P B.D (B.Y p ε) ((an49SwapSky B Qout).ray p ε) (W.metric p ε)) →
    IsLaunchAnalyticNormalization P a W (an49SwapSky B Qout)

/-! ### AN42WitnessStmt counterpart -/

/-- The physical velocity label (definitionally equal to `an26Lab`, `an28Lab`, `an42Lab`). -/
def an49Lab (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) : ℂ × ℂ :=
  ((F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)
      (p1Other c.1, p1Hat c.2) /
    (F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)
      (p1Hat c.1, p1Hat c.2),
   (F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)
      (p1Hat c.1, p1Other c.2) /
    (F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)
      (p1Hat c.1, p1Hat c.2))

/-- Text of `AN42WitnessDiscStatement`. -/
def AN49WitnessDiscStatement : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}, IsOpen a.base →
    a.base.Nonempty → ∀ {W : CartanGenerationWitness k}, IsCartanGenerationWitness P a W →
    W.Tb = 2 →
    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 3) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius) →
    ∀ {K₁ : Set (GenerationParam k)}, IsCompact K₁ → K₁ ⊆ a.base →
    ∀ {S : Bool × Bool → Set (Fin 5 → ℂ)}, (∀ c, IsCompact (S c)) →
    (∀ c, S c ⊆ canonChart W.chartRadius c) →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool)
      (φ₀ : GenerationParam k → ℂ → ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    (∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) 2,
      IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e (φ₀ p ε)) →
    ∃ (N' : Set (GenerationParam k)) (V : Bool × Bool → Set (Fin 5 → ℂ)) (δ : ℝ),
      IsOpen N' ∧ K₁ ⊆ N' ∧ (∀ c, IsOpen (V c) ∧ S c ⊆ V c) ∧
      0 < δ ∧ δ ≤ W.timeRadius ∧
      ∀ i : ι, ∃ (Y Z : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ →
          Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p ∈ N', ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ w ∈ V (e i),
          p ∈ a.base ∧ w ∈ canonChart W.chartRadius (e i) ∧
          (∀ t : ℂ, ‖t‖ < δ → (Y (((p, ε), w), t)).det ≠ 0 ∧
            opticalPotential (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t = 0) ∧
          ∀ δ₁ : ℝ, 4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
            ‖hitBase (e i) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
            ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
              IsTangentSkyGraph
                (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                  W.chartRadius (e i) (e j))
                (φ₀ p ε) (hilbertForm (W.metric p ε) (W.frame p ε) e)
                (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e) i w
                (e i).1 (e i).2
                (W.geodesic p ε (hitBase (e i) w) (canonDir (W.frame p ε) (e i) w))
                (an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w) ef fr
                (Metric.ball 0 (4 * δ₁))
                (fun u => (Y (((p, ε), w), u))⁻¹ * Z (((p, ε), w), u))

end ProjectiveTwistorEinsteinGerms.Cards
