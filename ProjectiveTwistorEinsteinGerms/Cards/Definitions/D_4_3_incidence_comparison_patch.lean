module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A chosen incidence box and its pair of maps between genuine ray
charts. The same box may be used at different centers on its sky. -/
structure RayIncidencePatch (ι κ : Type) where
  sourceSpin : Bool × Bool
  sourceChart : ι
  targetChart : κ
  box : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)
  forward : (Fin 5 → ℂ) → (Fin 5 → ℂ)
  backward : (Fin 5 → ℂ) → (Fin 5 → ℂ)

/-- The local inverse and contact identities at a central point of
a specified patch, retaining the actual source incidence, recovered
metric, and target incidence, spin frame and coordinate readout. -/
def IsRayIncidencePatchAt {ι κ : Type} (g : MetricField) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool)
    (P : RayIncidencePatch ι κ) (z : ℂ × ℂ) : Prop :=
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let i := P.sourceChart
  let j := P.targetChart
  let d := lab j
  let p := (p1Hat d.1,p1Hat d.2)
  let e := P.box
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let y₀ := q (0,z)
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
  let f := P.forward
  let bk := P.backward
  (0,z) ∈ e.source ∧ (∀ u, e u = (q u,u.1 p)) ∧
  ContDiffAt ℂ 2 e (0,z) ∧ ContDiffAt ℂ 2 e.symm (y₀,0) ∧
  (∀ᶠ u in 𝓝 ((0 : MPt),z), AtlasInChart O (Q u.1 a b u.2) i) ∧
  (∀ᶠ y in 𝓝 y₀, y ∈ U i ∧ AtlasSame O φ (Q (X y 0) a b (Z y 0)) (i,y) ∧
    DifferentiableAt ℂ f y ∧ bk (f y) = y ∧ f y ∈ U' j ∧ hitBase d (f y) = X y 0 ∧
    AtlasSame O' φ' (j,f y) (Q' (X y 0) d.1 d.2 (hitDir (f y))) ∧
    (∃ t : ℂ, t ≠ 0 ∧ deriv (X y) 0 = t • canonDir F d (f y)) ∧
    (∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (f y) (fderiv ℂ f y v) = μ * α i y v) ∧
    ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v, metricPair (g (X y 0)) (deriv (X y) 0) v =
      ν * skyKod φ α Q (X y 0) v a b (Z y 0) i) ∧
  (∀ᶠ w in 𝓝 (f y₀), DifferentiableAt ℂ bk w ∧ f (bk w) = w ∧ w ∈ U' j)

end ProjectiveTwistorEinsteinGerms.Cards
