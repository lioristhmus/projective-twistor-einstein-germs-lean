module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

/-!
# Card 13 (Block E-4): Family-uniform physical hit, projective sky, and holomorphic atlas

Lifts `T_4_2_short_physical_hit`, `T_4_2_short_projective_sky`, and
`T_4_2_short_holomorphic_atlas` to the explicit uniform inner ball radius `δ / 11` depending only
on `(ρ₀, R, T)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Topology WithLp

def T_6_1_family_short_holomorphic_atlas_v1 : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3 * R ≤ T → R < ρ₀ →
    let d := T / 32
    let C := 4 * ρ₀ / d ^ 2
    let δ := min (min d R) ((1 / 72) / (C + 1))
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
      IsHitFlowData g F γ ρ₀ R K T →
      ∀ r : ℝ, 0 < r → r ≤ δ / 11 →
        (∀ (c d' : Bool × Bool) (w z : Fin 5 → ℂ), w ∈ canonChart δ c → z ∈ canonChart δ d' →
          ∀ A, shortChartIncidence g F γ r R K T c w A → shortChartIncidence g F γ r R K T d' z A →
            ∃ b τ : ℂ, canonHitAt F γ T (hitBase c w) (canonDir F c w) d' z b τ) ∧
        (∀ (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
          ∀ (a b : Bool) (z : ℂ × ℂ),
            let v := (F x).mulVec (nullDir (a, b) z)
            let sky := skyFamily F γ T R (Equiv.refl (Bool × Bool)) x a b z
            ∃ P : ShortDirection g r, shortRep P x v ∧
              shortChartIncidence g F γ r R K T sky.1 sky.2 (Quotient.mk _ P)) ∧
        (let X := Quotient (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
        let φ := hitTransition F γ T R (Equiv.refl (Bool × Bool))
        ∃ (c : X → Bool × Bool) (U : X → Set (Fin 5 → ℂ)) (a : (A : X) → U A → X),
          IsHitTransition F γ T R (Equiv.refl (Bool × Bool)) φ ∧
          (∀ A, U A ⊆ canonChart R (c A) ∧ IsOpen (U A) ∧ IsOpenEmbedding (a A) ∧ A ∈ range (a A) ∧
            ∀ (w : U A) B, a A w = B ↔ shortChartIncidence g F γ r R K T (c A) w.val B) ∧
          (∀ A B, let O := {w | ∃ hw : w ∈ U A, a A ⟨w, hw⟩ ∈ range (a B)}
            IsOpen O ∧ O ⊆ hitOverlap F γ T R (c A) (c B) ∧ DifferentiableOn ℂ (φ (c A) (c B)) O ∧
            ∀ (w : U A) (z : U B), a A w = a B z →
              φ (c A) (c B) w.val = z.val ∧ φ (c B) (c A) z.val = w.val) ∧
          ∀ A B C (w : U A) (z : U B) (v : U C), a A w = a B z → a B z = a C v →
            φ (c B) (c C) (φ (c A) (c B) w.val) = φ (c A) (c C) w.val)

end ProjectiveTwistorEinsteinGerms.Cards
