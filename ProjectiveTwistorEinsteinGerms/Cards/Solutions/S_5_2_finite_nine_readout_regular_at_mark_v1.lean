module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_finite_nine_readout_regular_at_mark

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude
open scoped BigOperators

theorem S_5_2_finite_nine_readout_regular_at_mark_v1.rowAt {R : Type} [CommRing R] (v : Fin 9 → Fin 4 → R) (j : Fin 9) :
    nineDirectionSystem v j.castSucc = nineQuadRow (v j) := by fin_cases j <;> rfl

theorem S_5_2_finite_nine_readout_regular_at_mark_v1.finiteSystemMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 9 → Fin 4 → R) :
    φ.mapMatrix (nineDirectionSystem v) = nineDirectionSystem (fun j k => φ (v j k)) := by
  ext i k
  change φ (nineDirectionSystem v i k) = nineDirectionSystem _ i k
  refine Fin.lastCases ?_ (fun j => ?_) i
  · fin_cases k <;> norm_num [nineDirectionSystem,map_ofNat]
  · rw [rowAt,rowAt]
    fin_cases k <;> norm_num [nineQuadRow,map_ofNat]

theorem S_5_2_finite_nine_readout_regular_at_mark_v1.main
    (nineGridRightInverse : T_5_2_nine_grid_right_inverse) {N : ℕ} (v : Fin 9 → Fin 4 → JetAlgebra N)
    (flat : ∀ j k, residue N (v j k) = algebraMap ℚ ℂ (nineFlatCovectors j k)) :
    (nineDirectionSystem (fun j k => residue N (v j k))).det ≠ 0 := by
  unfold T_5_2_nine_grid_right_inverse at nineGridRightInverse
  have eq : nineDirectionSystem (fun j k => residue N (v j k)) =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
    rw [finiteSystemMap]
    exact congrArg nineDirectionSystem (funext fun j => funext fun k => flat j k)
  rw [eq,← RingHom.map_det]
  exact ((Matrix.isUnit_det_of_right_inverse nineGridRightInverse).map (algebraMap ℚ ℂ)).ne_zero

theorem S_5_2_finite_nine_readout_regular_at_mark_v1 (h₁ : T_5_2_nine_grid_right_inverse) :
    T_5_2_finite_nine_readout_regular_at_mark := by
  unfold T_5_2_finite_nine_readout_regular_at_mark
  exact S_5_2_finite_nine_readout_regular_at_mark_v1.main h₁

end ProjectiveTwistorEinsteinGerms.Cards
