module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every homogeneous polynomial-valued global section of O(2,2) on the
four actual bidiscs comes from null evaluation of a trace-free symmetric tensor. -/
def T_5_weighted_tensor_section : Prop :=
  ∀ (R : ℝ) (n : ℕ) (F : WChart0), 1 < R →
    (∀ s, ∀ z ∈ p1p1ChartDomain R, F s z ∈ d5Hom n) →
    (∀ e : FixedTangent.Index →₀ ℕ,
      IsP1P1Cochain0 R (fun s z => (F s z).coeff e) ∧
      IsP1P1Cocycle0 2 2 R (fun s z => (F s z).coeff e)) →
    ∃ A ∈ d5SymTF n, ∀ s, ∀ z ∈ p1p1ChartDomain R,
      F s z = wTensorValue A (wNullFrame s z)

end ProjectiveTwistorEinsteinGerms.Cards
