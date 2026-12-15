module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Normalization on one actual cone chart for a whole parameter
neighbourhood. The transition ratios use the projective root on the
returned sky and the principal coefficient of the mixed transitions.
The chosen vector is a section on the whole base. -/
def T_h_4_relative_root_descent_v6 : Prop :=
  ∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (Z : α → Set F1QuadricPt) (σ : E → α → P1P1Chart)
    (w : E → α → F1QuadricPt → H3ModQ)
    (J : E → α → α → F1QuadricPt → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let R := fun μ i j z => h4P1RootTrans (σ μ i) (σ μ j) (w μ i z 0,w μ i z 1)
    let c := fun μ i j z => R μ i j z / J μ i j z
    let solves := fun μ (b : α → ℂ) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, b i * c μ i j z = b j
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ i, ∀ μ ∈ S, ∀ᶠ ν in 𝓝 μ, σ ν i = σ μ i) →
    (∀ i, ∀ z ∈ U i, AnalyticOnNhd ℂ (fun μ => w μ i z) S) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun μ => J μ i j z) S) →
    (∀ μ ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
      R μ i j z ≠ 0 ∧ J μ i j z ≠ 0 ∧
      p1p1Coord (σ μ i) (σ μ j) (w μ i z 0,w μ i z 1) = (w μ j z 0,w μ j z 1) ∧
      ∀ᶠ y in 𝓝[U i ∩ U j] z, c μ i j y = c μ i j z) →
    (∀ μ ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
      J μ i j z * J μ j k z = J μ i k z) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun μ => c μ i j z) S) ∧
    (∀ μ ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
      c μ i j z * c μ j k z = c μ i k z) ∧
    ∀ o : α, ∀ r : E → ℂ, AnalyticOnNhd ℂ r S → (∀ μ ∈ S, r μ ≠ 0) →
      ∃ b : E → α → ℂ,
        (∀ i, AnalyticOnNhd ℂ (fun μ => b μ i) S) ∧
        ∀ μ ∈ S, b μ o = r μ ∧ (∀ i, b μ i ≠ 0) ∧ solves μ (b μ) ∧
          ∀ f, solves μ f → ∀ i, f i = f o / r μ * b μ i

end ProjectiveTwistorEinsteinGerms.Cards
end
