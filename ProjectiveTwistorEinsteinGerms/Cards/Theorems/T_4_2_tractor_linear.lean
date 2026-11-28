module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Linearity facts of the coordinate tractor algebra: `trFormAt m` is bilinear; the bilinear form
of its Gram matrix `trFormMatAt m` is `trFormAt m`; `trFrameMat F` is the matrix of `trFrame F`;
`trConn Λ g x v u` is linear in `u` and in `v`; its components are the matrix entries
`trConn Λ g x v e_k l`; and `trConnCLM` evaluates to `trConn`. -/
def T_4_2_tractor_linear : Prop :=
  (∀ (m : Matrix Index Index ℂ) (u u' w : Fin 6 → ℂ) (a : ℂ),
    trFormAt m (u + u') w = trFormAt m u w + trFormAt m u' w ∧
    trFormAt m (a • u) w = a * trFormAt m u w ∧
    trFormAt m w (u + u') = trFormAt m w u + trFormAt m w u' ∧
    trFormAt m w (a • u) = a * trFormAt m w u) ∧
  (∀ (m : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ),
    bundleForm (trFormMatAt m) u u' = trFormAt m u u') ∧
  (∀ (F : Matrix Index Index ℂ) (u : Fin 6 → ℂ), (trFrameMat F).mulVec u = trFrame F u) ∧
  (∀ (Λ : ℂ) (g : MetricField) (x v v' : Point) (u u' : Fin 6 → ℂ) (a : ℂ),
    trConn Λ g x v (u + u') = trConn Λ g x v u + trConn Λ g x v u' ∧
    trConn Λ g x v (a • u) = a • trConn Λ g x v u ∧
    trConn Λ g x (v + v') u = trConn Λ g x v u + trConn Λ g x v' u ∧
    trConn Λ g x (a • v) u = a • trConn Λ g x v u) ∧
  (∀ (Λ : ℂ) (g : MetricField) (x v : Point) (u : Fin 6 → ℂ) (l : Fin 6),
    trConn Λ g x v u l = ∑ k : Fin 6, trConn Λ g x v (Pi.single k 1) l * u k) ∧
  (∀ (Λ : ℂ) (g : MetricField) (y v : Point) (l k : Fin 6),
    trConnCLM Λ g y l k v = trConn Λ g y v (Pi.single k 1) l)

end ProjectiveTwistorEinsteinGerms.Cards
