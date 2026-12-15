module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_sky_graph_contraction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Evolve the actual contraction of an analytic sky graph in its contraction
time. The central passive parameter has stationary graph, as for the contraction
of a coordinate germ at its centre. This permits the whole specified amplitude
disk to be used on smaller open source and target charts. -/
def T_h_4c2c_sky_graph_contraction_transport_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (D : Set ℂ) (Ω : Set E) (μ₀ : E) (V : Set H3ModQ)
    (f : ℂ × E × H3ModQ → ℂ) (U : Set F1PhasePt) (pt₀ : F1PhasePt),
    let Dₐ := Metric.ball (0 : ℂ) R
    let Φ := h4ContractionPhaseV1 f 1
    let Ψ := h4ContractionPhaseV1 f (-1)
    let H := fun a μ pt => h4ContractionSpeedV1 f (a, μ, h3BaseQ pt) * pt.2 0
    let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (a, μ, q))
    let L : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P a =>
      f4NormalTransportZ (fun t => B t μ) (fun t => Φ t μ) (fun t => Ψ t μ) m P a
    let LInv : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P a =>
      f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a - s) μ))
        (f4RevPhi (fun t => Φ t μ) (fun t => Ψ t μ) a)
        (f4RevPsi (fun t => Φ t μ) (fun t => Ψ t μ) a) m P a
    0 < R → Metric.closedBall 0 R ⊆ D → IsOpen D →
    IsOpen Ω → μ₀ ∈ Ω → IsOpen V →
    AnalyticOnNhd ℂ f (D ×ˢ Ω ×ˢ V) →
    (∀ a ∈ Metric.closedBall 0 R, ∀ q ∈ V, f (a, μ₀, q) = f (0, μ₀, q)) →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    pt₀ ∈ U → h3BaseQ pt₀ ∈ V →
    ∃ (Ω' : Set E) (U_big U_src U_tgt U_rev U_inv : Set F1PhasePt),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      (∀ W ∈ ({U_big, U_src, U_tgt, U_rev, U_inv} : Set (Set F1PhasePt)),
        IsOpen W ∧ f1IsConic W ∧ pt₀ ∈ W) ∧
      U_inv ⊆ U_rev ∧ U_rev ⊆ U_tgt ∧ U_tgt ⊆ U_src ∧ U_src ⊆ U_big ∧ U_big ⊆ U ∧
      (∀ a ∈ Dₐ, ∀ μ ∈ Ω', Set.MapsTo (Ψ a μ) U_rev U_tgt ∧ Set.MapsTo (Φ a μ) U_inv U_rev) ∧
      f4IsClassicalTubeFlow Dₐ Ω' U_src U_tgt U_big H Φ Ψ ∧
      f4FamilyIsAnalytic 1 (Dₐ ×ˢ Ω') U_big (fun x : ℂ × E => B x.1 x.2) ∧
      (∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ pt ∈ U_big, f1Principal 1 (B a μ) pt = H a μ pt) ∧
      (∀ a ∈ Dₐ, ∀ μ ∈ Ω',
        f1ZEqOn U_big (f1ZAdjoint 1 (B a μ)) (f1ZSmul (-1) (B a μ))) ∧
      (∀ (m : ℤ) (P : E → F1ZSym), f4FamilyIsAnalytic m Ω' U_src P →
        f4FamilyIsAnalytic m (Dₐ ×ˢ Ω') U_tgt (fun x : ℂ × E => L m x.2 (P x.2) x.1) ∧
        (∀ μ ∈ Ω', f1ZEqOn U_tgt (L m μ (P μ) 0) (P μ)) ∧
        (∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ pt ∈ U_tgt,
          f1Principal m (L m μ (P μ) a) pt = f1Principal m (P μ) (Φ a μ pt)) ∧
        (∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ d : ℤ, d ≤ m → ∀ pt ∈ U_tgt,
          HasDerivAt (fun τ => L m μ (P μ) τ d pt.1 pt.2)
            (f1ZComm 1 m (B a μ) (L m μ (P μ) a) d pt.1 pt.2) a)) ∧
      (∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m U_src P →
        f1ZEqOn U_rev (LInv m μ (L m μ P a) a) P) ∧
      (∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m U_tgt P →
        f1ZEqOn U_inv (L m μ (LInv m μ P a) a) P)

end ProjectiveTwistorEinsteinGerms.Cards
