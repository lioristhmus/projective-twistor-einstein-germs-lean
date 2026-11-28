module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The standard tractor connection of an Einstein metric is regular-normal (manuscript 549,
601): in coordinate components, with the connection matrix `A y l k v = (trConn Λ g y v e_k)_l`
near `x`, the Gram matrix `Hm x` of the coordinate tractor form
`σρ' + ρσ' + g_x(μ, μ')`, the constant sections `I = (1, 0, -Λ/6)` and `X = (0, 0, 1)`, the
conditions N1–N3 of `IsRegularNormalAt` hold at `x` as soon as `g` is symmetric near `x`,
nondegenerate at `x`, `A` is differentiable at `x`, and `Ric(g) = Λ g` at `x`. -/
def T_4_tractor_regular_normal : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (x : Point) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
    (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) →
    (∀ b c, WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x b c = Λ * g x b c) →
    (∀ᶠ y in 𝓝 x, ∀ (l k : Fin 6) (v : MPt),
      A y l k v = trConn Λ g y v (Pi.single k 1) l) →
    (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    (∀ u u' : Fin 6 → ℂ,
      bundleForm (Hm x) u u' = u 0 * u' 5 + u 5 * u' 0 + metricPair (g x) (trMu u) (trMu u')) →
    IsRegularNormalAt Λ A (fun _ => trVec 1 0 (-Λ / 6)) (fun _ => trVec 0 0 1) Hm x

end ProjectiveTwistorEinsteinGerms.Cards
