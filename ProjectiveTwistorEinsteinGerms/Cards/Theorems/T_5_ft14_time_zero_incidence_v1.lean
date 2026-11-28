module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_ray_ode_defs_v1

/-!
# Canonical time-zero incidence, flat identities, and all-order landing congruence (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Filter Matrix
open scoped Topology

/-- Bundles the 9 public theorems of `FT14TimeZeroIncidence`:
1. `ft14_initPoint_analytic_and_incidence`
2. `ft14_flatScalar_fderiv`
3. `ft14_flat_vel_coord4_ne_zero`
4. `ft14_flatBase_eq_ft2RayBase`
5. `ft14_flat_incidence`
6. `ft14_flat_hit`
7. `ft14_flat_ray_coord4_deriv`
8. `ft14_flat_vel_eq_ft2RayDir`
9. `ft14_landing_congruence` -/
def T_5_ft14_time_zero_incidence_v1 : Prop :=
  (∀ (g : ℂ → MPt → K5Dir → ℂ) (i : K5Chart) (z0 : P9Pt),
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      ((0 : ℂ), ft14FlatBase i z0, ![z0 2, z0 4]) →
    (∀ᶠ x in 𝓝 (ft14FlatBase i z0), ∀ q : K5Dir, g 0 x q = ft2FlatScalar i x q) →
    ft14InitPoint (g 0) i z0 = ft14FlatBase i z0 ∧
    AnalyticAt ℂ (fun p : ℂ × P9Pt => ft14InitPoint (g p.1) i p.2) ((0 : ℂ), z0) ∧
    (∀ᶠ p in 𝓝 ((0 : ℂ), z0), ∀ m : Fin 5,
      k5Jet1 (g p.1 (ft14InitPoint (g p.1) i p.2)) ![p.2 2, p.2 4] m = p.2 m) ∧
    ∀ M : ℕ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (g ε (ft14InitPoint (g ε) i z0)) ![z0 2, z0 4] m) =
        jetTrunc M (fun _ => z0 m)) ∧
  (∀ (i : K5Chart) (g0 : MPt → K5Dir → ℂ) (c : MPt) {r0 : ℝ},
    (∀ y ∈ ball c r0, ∀ q : K5Dir, g0 y q = ft2FlatScalar i y q) →
    ∀ (q : K5Dir) {y : MPt}, y ∈ ball c r0 →
    fderiv ℂ (fun y' => g0 y' q) y = fderiv ℂ (fun y' => ft2FlatScalar i y' q) c) ∧
  (∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
    ft2RayDir i z (p1Other j.2, p1Other j.1) ≠ 0) ∧
  (∀ (i : K5Chart) (z : P9Pt), ft14FlatBase i z = ft2RayBase i z) ∧
  (∀ (i : K5Chart) (z : P9Pt) (t : ℂ),
    k5Jet1 (ft2FlatScalar i (ft2RayPoint i z t)) ![z 2, z 4] = z) ∧
  (∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
    ft2RayPoint i z (ft2HitTime i j z) = ft14FlatBase j (k5Transition i j z)) ∧
  (∀ (i j : K5Chart) (z : P9Pt) (t : ℂ),
    deriv (fun s => ft2RayPoint i z s (p1Other j.2, p1Other j.1)) t =
      ft2RayDir i z (p1Other j.2, p1Other j.1)) ∧
  (∀ (i : K5Chart) (z : P9Pt) (c : MPt),
    (FixedTangent.metric)⁻¹ *ᵥ
      (fun b : Index => fderiv ℂ (fun y => ft2FlatScalar i y ![z 2, z 4]) c (Pi.single b 1)) =
    ft2RayDir i z) ∧
  (∀ (M : ℕ) (j : K5Chart)
      (gi gj : ℂ → MPt → K5Dir → ℂ) (φ : ℂ → P9Pt → P9Pt)
      (x : ℂ → ℂ → MPt) (y : ℂ → MPt) (z : P9Pt) (t0 : ℂ),
    AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) ((0 : ℂ), t0) →
    AnalyticAt ℂ y 0 →
    x 0 t0 = y 0 →
    deriv (fun t => x 0 t (p1Other j.2, p1Other j.1)) t0 ≠ 0 →
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => gi p.1 p.2.1 p.2.2) ((0 : ℂ), y 0, ![z 2, z 4]) →
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => gj p.1 p.2.1 p.2.2)
      ((0 : ℂ), y 0, ![φ 0 z 2, φ 0 z 4]) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 p.2) ((0 : ℂ), z) →
    (∀ᶠ u in 𝓝 (y 0), ∀ d : K5Dir, gj 0 u d = ft2FlatScalar j u d) →
    k5Jet1 (gi 0 (y 0)) ![z 2, z 4] = z →
    (∀ᶠ t in 𝓝 t0, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gi ε (x ε t)) ![z 2, z 4] m) = jetTrunc M (fun _ => z m)) →
    (∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (gj ε (y ε)) ![φ ε z 2, φ ε z 4] m) =
        jetTrunc M (fun ε => φ ε z m)) →
    (∀ᶠ u in 𝓝 (y 0), ∀ m : Fin 5,
      jetTrunc M (fun ε => φ ε (k5Jet1 (gi ε u) ![z 2, z 4]) m) =
        jetTrunc M (fun ε => k5Jet1 (gj ε u) (k5DirProj (φ ε) (gi ε u) ![z 2, z 4]) m)) →
    let τ : ℂ → ℂ := fun ε => ft14HitTimeSel j (x ε) (y ε) t0
    τ 0 = t0 ∧ AnalyticAt ℂ τ 0 ∧
      ∀ b : Index, jetTrunc M (fun ε => x ε (τ ε) b) = jetTrunc M (fun ε => y ε b))

end ProjectiveTwistorEinsteinGerms.Cards
