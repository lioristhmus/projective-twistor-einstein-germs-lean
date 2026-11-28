module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_gen_defs_v1

/-!
# Statement Card: Generalized-Radius O6–O8 Regularity Clauses (Track 6.2-U)

Generalized-radius (`Tc : ℝ`) counterpart of `T_6_2_an49_regularity`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1265–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- O6–O8 regularity clauses from core and optical analyticity at arbitrary output amplitude
radius `Tc : ℝ`. -/
def T_6_2_an49_regularity_gen_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (N : Set (GenerationParam k)) (Tc : ℝ)
    {δ Rd r rg aff δ₁ R₁ η m r' m₁ m₂ : ℝ}, 0 ≤ m₁ → m₁ < m₂ →
    r' + m₂ ≤ r → m₂ ≤ m → m₂ ≤ rg →
    IsCompact a.retained → a.retained ⊆ N →
  ∀ (Yd : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k → ℂ → StoredRayTuple ℂ)
    (dens : (GenerationParam k × ℂ) × MPt → ℂ) (opt : GenerationParam k → ℂ → StoredRayTuple ℂ),
    (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
      Yd dens p ε (.density false) x = dens ((p, ε), x) ∧
      Yd dens p ε (.density true) x = (dens ((p, ε), x))⁻¹) →
    (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
      ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) r,
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
        storedEval (Yd dens w.1.1 w.1.2) true w.2) ((p, ε), y) ∧
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
        storedEval (Yd dens w.1.1 w.1.2) false w.2) ((p, ε), y) ∧
      storedEval (Yd dens p ε) false (storedEval (Yd dens p ε) true y) = y) →
    (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
      m' ≤ rg → ∀ s, AN49SuppliedComponent s →
      StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens) s) →
    AnalyticOnNhd ℂ dens ((N ×ˢ Metric.closedBall (0 : ℂ) Tc) ×ˢ Metric.ball (0 : MPt) r) →
    (∀ q x, dens (q, x) ≠ 0) →
    (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
      m' ≤ rg → ∀ i j,
      (∀ q, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
        (.contact i j q)) ∧
      (∀ inv, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
        (.multiplier i j inv)) ∧
      ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z : P9Pt,
        z ∈ (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
        an49NormalizedMultiplier (Yd dens p ε) (an49Transition P W p ε)
          (an49Scale P W p ε) i j z ≠ 0) →
    (∀ s, AN49OpticalComponent s →
      StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₂) opt s) →
    ∃ L : ℝ, ∀ bound : ℝ, L ≤ bound → ∀ Gt Ht It Xt Tt comparison,
      let B := an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁)
        (Yd dens) opt bound Gt Ht It Xt Tt comparison
      (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) ∧
      (∀ p ∈ B.nearby, ∀ s x, x ∈ B.D.parent s →
        DifferentiableOn ℂ (fun ε => B.Y p ε s x) (Metric.ball 0 B.Tc) ∧
        ContinuousOn (fun ε => B.Y p ε s x) (Metric.closedBall 0 B.Tc)) ∧
      (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
        ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ B.bound)

end ProjectiveTwistorEinsteinGerms.Cards

end
