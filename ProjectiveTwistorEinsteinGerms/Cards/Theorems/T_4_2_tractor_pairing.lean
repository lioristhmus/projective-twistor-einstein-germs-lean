module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The canonical tractor connection preserves the tractor form along a curve (manuscript 548,
600): if `a` and `b` are parallel along the curve `f` at time `t`
(`a' = -trConn(f, f', a)`, `b' = -trConn(f, f', b)`), `g` is differentiable at `f t`, symmetric
near `f t` with `det g(f t) ≠ 0`, then `s ↦ trFormAt (g (f s)) (a s) (b s)` has derivative `0`
at `t`. -/
def T_4_2_tractor_pairing : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (f : ℂ → Point) (a b : ℂ → (Fin 6 → ℂ)) (t : ℂ),
    (g (f t)).det ≠ 0 → (∀ᶠ y in 𝓝 (f t), ∀ p q, g y p q = g y q p) →
    (∀ p q, DifferentiableAt ℂ (fun y => g y p q) (f t)) → DifferentiableAt ℂ f t →
    HasDerivAt a (-trConn Λ g (f t) (deriv f t) (a t)) t →
    HasDerivAt b (-trConn Λ g (f t) (deriv f t) (b t)) t →
    HasDerivAt (fun s => trFormAt (g (f s)) (a s) (b s)) 0 t

end ProjectiveTwistorEinsteinGerms.Cards
