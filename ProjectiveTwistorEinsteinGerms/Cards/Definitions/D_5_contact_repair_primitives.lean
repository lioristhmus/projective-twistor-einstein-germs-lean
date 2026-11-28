module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech_split

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Fixed factor-1 contour operation on every parameter slice. -/
def contactRepairFactor1 {E : Type} (k : ℤ) (r : ℝ)
    (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) : P1P1Chart → E → ℂ × ℂ → ℂ :=
  fun σ t p => if σ.1 then p.1 ^ (k + 1).toNat *
      p1LaurentSouth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1
    else p1LaurentNorth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1

/-- Fixed factor-2 contour operation on every parameter slice. -/
def contactRepairFactor2 {E : Type} (k : ℤ) (r : ℝ)
    (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) : P1P1Chart → E → ℂ × ℂ → ℂ :=
  fun σ t p => if σ.2 then p.2 ^ (k + 1).toNat *
      p1LaurentSouth r (fun w => c (σ.1, false) (σ.1, true) t (p.1, w)) p.2
    else p1LaurentNorth r (fun w => c (σ.1, false) (σ.1, true) t (p.1, w)) p.2

/-- The two nested contour splittings for Bₙ, with radii fixed by the outer
and inner domains. The second operation acts on the horizontal residual. -/
def contactRepairLinePrimitive {E : Type} (a b : ℤ) (R R' : ℝ)
    (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) : P1P1Chart → E → ℂ × ℂ → ℂ :=
  let r₁ := (R'+R)/2
  let r₂ := (R'+r₁)/2
  let f := contactRepairFactor1 a r₁ c
  let v := fun i j t p => c i j t p - p1p1CechDelta0 a b (fun i => f i t) i j p
  fun i t p => f i t p + contactRepairFactor2 b r₂ v i t p

end ProjectiveTwistorEinsteinGerms.Cards
