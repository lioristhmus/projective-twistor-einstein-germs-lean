module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_source_nine_direction_flat_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

theorem S_9_7_source_nine_direction_flat_residue_v1_v1
    (hRes : T_6_jet_trunc_residue) : T_9_7_source_nine_direction_flat_residue_v1 := by
  intro k P a E N p x hFR hp hx v j c
  let C := E.stage N p
  let R := E.readout N p
  let f := R.lift.graph
  let u := nineDirectionGrid (K := ℂ) j
  let q : K5Dir := ![u.1,u.2]
  have hRead : IsSourceStageReadout C R := ((hFR.1.2 p hp N).1).1.1
  have hFlat := ((hFR.2.2.2.2 p hp).2 N).1
  have hq : ‖q‖ ≤ 1 := by
    dsimp only [q, u]
    fin_cases j <;> simp [nineDirectionGrid, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
  have hR : (fun y => f 0 (false,false) y q) =ᶠ[𝓝 x] fun y => ft2FlatScalar (false,false) y q := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hDir := hq.trans_lt hRead.2.1
    have hEq := congrArg (residue N) (hRead.2.2.1.1 (false,false) y hy q hDir)
    rw [hRes N] at hEq
    exact hEq.symm.trans ((hFlat y hy).2.1 (false,false) q hDir)
  have hCLM : (fun y => ft2FlatScalar (false,false) y q) = ⇑(ft2ScalarCLM (false,false) q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  have hfd (b : Index) : fderiv ℂ (fun y => f 0 (false,false) y q) x (Pi.single b 1) =
      ft2FlatScalar (false,false) (Pi.single b 1) q := by
    rw [hR.fderiv_eq (𝕜 := ℂ), hCLM, (ft2ScalarCLM (false,false) q).fderiv]
    exact (congrFun hCLM (Pi.single b 1)).symm
  change residue N (jetTrunc N (fun ε => nineSpinEntries (nineGraphCovectors (f ε (false,false)) x j) c)) = _
  rw [hRes N]
  have hCov : nineGraphCovectors (f 0 (false,false)) x j =
      fun b => ft2FlatScalar (false,false) (Pi.single b 1) q := funext hfd
  rw [hCov]
  dsimp only [q, u]
  fin_cases j <;> fin_cases c <;>
    norm_num [nineSpinEntries, nineFlatCovectors, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other]

end ProjectiveTwistorEinsteinGerms.Cards

end
