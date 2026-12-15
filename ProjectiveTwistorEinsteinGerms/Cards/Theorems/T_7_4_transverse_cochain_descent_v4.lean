module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- A Laurent zero-cochain on the split incidence charts reads the actual
transported threefold zero-cochain, in each original chart, along every
short leaf. In particular the two transverse reads cannot choose independent
solutions of the Cousin problem. -/
def T_7_4_transverse_cochain_descent_v4 : Prop :=
  ∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {h : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {D D' : Bool → Set (Fin 3 → ℂ)}
    {Q Q' : Bool → Bool → Set (Fin 3 → ℂ)}
    {θ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {t : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ}
    {lam bq : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {f : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    {d : Bool → ι → (Fin 3 → ℂ) → ℂ}
    {L : Bool → Point × ℂ → ι × (Fin 3 → ℂ)}
    {K : Bool → ι → Point × ℂ → ℂ},
    IsHoloAtlas 3 U O φ → IsHoloAtlas 3 D Q θ → IsHoloLineBundle D Q θ lam →
    (∀ a, ∀ u ∈ D a, bq a a u = 0) →
    IsE2ShortLeafData h E R₀ (r / 2) ε D' Q' θ H Γ →
    (∀ a, D' a ⊆ D a) → (∀ a b, Q' a b ⊆ Q a b) →
    (∀ a, DifferentiableOn ℂ (fun u : (Fin 2 → ℂ) × (Fin 3 → ℂ) => t a u.1 u.2)
      (ball (0 : Fin 2 → ℂ) (2*r) ×ˢ D a)) →
    (∀ a, ∀ u ∈ D a, ∀ v ∈ ball (0 : Fin 2 → ℂ) (2*r), t a v u ≠ 0) →
    (∀ a, ∀ u ∈ D' a, ∀ v ∈ ball (0 : Fin 2 → ℂ) r,
      t a v u = e1ParallelFactor1 h E Γ a v u) →
    (∀ u ∈ Q false true, ∀ v ∈ ball (0 : Fin 2 → ℂ) (2*r),
      ‖(WithLp.toLp 2 (Γ false v u).1 : EuclideanSpace ℂ Index)‖ < r →
      lam false true u = t true (alphaFree true (Γ false v u).1) (θ false true u) /
        (t false v u * (Γ false v u).2)) →
    (∀ a i, DifferentiableOn ℂ (d a i) {u | u ∈ D a ∧ AtlasInChart O (f (a,u)) i}) →
    (∀ a, ∀ u ∈ D a, ∀ v ∈ ball (0 : Fin 2 → ℂ) (2*r),
      AtlasSame O φ (L a (Γ a v u)) (f (a,u))) →
    (∀ a, ∀ u ∈ D a, ∀ i, AtlasInChart O (f (a,u)) i →
      ∀ v ∈ ball (0 : Fin 2 → ℂ) (2*r), t a v u * K a i (Γ a v u) = K a i (alphaSection a u)) →
    (∀ a b i j u, u ∈ Q a b → AtlasInChart O (f (a,u)) i →
      AtlasInChart O (f (b,θ a b u)) j →
      bq a b u = (K a i (alphaSection a u))⁻¹ ^ 6 * β i j (atlasCoord φ (f (a,u)) i) +
        lam a b u ^ 6 * d b j (θ a b u) - d a i u) →
    ∀ (x : Point), x ∈ ball 0 ε → ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
    ∀ (F : ℂ → ℂ) (b : Bool → ι → ℂ → ℂ) (V : Bool → ι → Set ℂ),
      (∀ a i, IsOpen (V a i) ∧ ∀ z ∈ V a i, AtlasInChart O (L a (x,z)) i) →
      (∀ a z, ‖z‖ < 4/3 → ∃ i, z ∈ V a i) →
      (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) →
      let c := fun a i j (z : ℂ) => (K a i (x,z))⁻¹ ^ 6 * β i j (atlasCoord φ (L a (x,z)) i)
      (∀ a i j z, z ∈ V a i → z ∈ V a j → c a i j z = b a j z - b a i z) →
      (∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 → z ∈ V false i → z⁻¹ ∈ V true j →
        c false i j z - F z = z ^ (-6 : ℤ) * b true j z⁻¹ - b false i z) →
      ∀ (R : ℝ), 1 < R → R ≤ 4/3 →
      ∀ v : Bool → ℂ → ℂ, (∀ a, DifferentiableOn ℂ (v a) (ball 0 R)) →
      (∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R →
        e1QuotientPullback h E H Γ (bq false true) (x,z) - F z =
          z ^ (-6 : ℤ) * v true z⁻¹ - v false z) →
      ∀ a i z, z ∈ ball (0 : ℂ) R → z ∈ V a i →
        let y := H a (x,z)
        v a z - b a i z = (t a (alphaFree a x) y)^6 * d a i y

end ProjectiveTwistorEinsteinGerms.Cards
end
