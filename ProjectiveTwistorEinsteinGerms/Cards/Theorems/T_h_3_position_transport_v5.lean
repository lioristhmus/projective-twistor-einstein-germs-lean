module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1–H.3, G.3. A local operator chart is tested only on the three
position symbols. Its contact map and inverse are actual analytic germs.
For each of the two orientations use the lift on the output chart, the old
overlap in that orientation and the inverse lift on the input chart. The
old family is pulled back along any analytic parameter map (in particular
a constant or the projection from the moving point space). On every
compatible subwindow these tests give three successive transports for
arbitrary symbol families, including dependence along projection fibres. -/
def T_h_3_position_transport_v5 : Prop :=
  let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
    ∃ (Ω : Set F) (S U : Set F1PhasePt)
      (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
      let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
      IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
      (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
      (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
      ∀ μ ∈ Ω, ∀ z ∈ U,
        let y := f1PhaseToContact z
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
  ∀ {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup D] [NormedSpace ℂ D]
      (π : E → D) (Ω : Set E) (Us Ut : Set F1PhasePt)
      (phase : E → F1PhasePt → F1PhasePt)
      (R : E → F1ZSym → F1ZSym) (φ : D → F1ZSym → F1ZSym) (L : E → F1ZSym → F1ZSym),
    AnalyticOnNhd ℂ π Ω →
    (∀ p ∈ Ω, ∀ q ∈ Ut, phase p q ∈ Us →
      ∃ y x, Germ p q y L ∧ Germ (π p) y x φ ∧ Germ p x (phase p q) R) →
    ∀ B, IsOpen B → B ⊆ Ω → ∀ (U V : Set F1PhasePt) (m : ℤ),
      IsOpen U → f1IsConic U → U ⊆ Us →
      IsOpen V → f1IsConic V → V ⊆ Ut →
      (∀ p ∈ B, MapsTo (phase p) V U) →
      ∀ μ ∈ B, ∀ q ∈ V,
        ∃ (A : Set E) (X Y W : Set F1PhasePt),
          IsOpen A ∧ μ ∈ A ∧ A ⊆ B ∧ q ∈ W ∧ W ⊆ V ∧
          (∀ Q, h2FamilyIsAnalytic m A U Q →
            h2FamilyIsAnalytic m A X (fun p => R p (Q p))) ∧
          (∀ Q, h2FamilyIsAnalytic m A X Q →
            h2FamilyIsAnalytic m A Y (fun p => φ (π p) (Q p))) ∧
          (∀ Q, h2FamilyIsAnalytic m A Y Q →
            h2FamilyIsAnalytic m A W (fun p => L p (Q p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
