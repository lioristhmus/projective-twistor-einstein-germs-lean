module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Ray clock time, hyperplane root, and physical ray velocity definitions (Section 6.2, version 1)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1271–1275.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric FixedTangent PlaneWaves CoordinateFields

/-- The time of the normalized ray: the inverse clock of the rate `Φ²` at `s / a`. -/
def an32Time (Φ : ℂ → ℂ) (ρ : ℝ) (a : ℂ) (s : ℂ) : ℂ :=
  an20ClockInv1 (fun t => Φ t ^ 2) ρ (s / a)

/-- The hyperplane root of the physical ray inside `an49HypHitTime`. -/
def an35HypRoot (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
    an20PhysRay e F γ Y i z s (p1Hat (e j).1, p1Hat (e j).2) = 0

/-- The frame reading `F(η t)⁻¹ η'(t)` of the physical ray velocity. -/
def an28Vel (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) : Point :=
  (F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)

/-- The hat component of `an28Vel`. -/
def an28Amp (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) : ℂ :=
  an28Vel F γ c w t (p1Hat c.1, p1Hat c.2)

end ProjectiveTwistorEinsteinGerms.Cards
