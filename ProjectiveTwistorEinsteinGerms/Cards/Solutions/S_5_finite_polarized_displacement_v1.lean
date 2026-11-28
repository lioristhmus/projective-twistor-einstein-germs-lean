module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_finite_polarized_displacement
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude

theorem S_5_finite_polarized_displacement_v1.main (basic : T_5_jet_coeff_basic) (n : ℕ)
    (s : Bool) (x mid : JetAlgebra (n+1)) (agree : restriction n x = restriction n mid) :
    let c := polarizedFrameSign s * jetCoeff (n+1) (x-mid) (n+1)
    x-mid = (polarizedFrameSign s * c) • highestGenerator n := by
  intro c
  have small : x-mid ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (x-mid) = 0
    rw [map_sub,agree,sub_self]
  obtain ⟨a,ha⟩ := (mem_highestIdeal_iff n _).mp small
  have top : jetCoeff (n+1) (highestGenerator n) (n+1) = 1 := by
    simpa [highestGenerator] using (basic (n+1)).2.2.2.2.1 (n+1) (n+1) le_rfl
  change x-mid = (polarizedFrameSign s * (polarizedFrameSign s * jetCoeff (n+1) (x-mid) (n+1))) • _
  rw [ha,(basic (n+1)).2.1,top,mul_one]
  cases s <;> simp [polarizedFrameSign]

theorem S_5_finite_polarized_displacement_v1 (h₁ : T_5_jet_coeff_basic) :
    T_5_finite_polarized_displacement := by
  unfold T_5_finite_polarized_displacement
  exact S_5_finite_polarized_displacement_v1.main h₁

end ProjectiveTwistorEinsteinGerms.Cards
