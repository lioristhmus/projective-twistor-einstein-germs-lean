module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_factors_stay_distinct
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_ruling_lines

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

theorem S_4_3_projective_factors_stay_distinct_v1 (hline : T_4_3_segre_ruling_lines) :
    T_4_3_projective_factors_stay_distinct := by
  intro a b u v hu hv hn
  have spinCont (c : Bool) (i : Fin 2) : Continuous (fun z : ℂ => p1Spinor c z i) := by
    unfold p1Spinor
    split_ifs
    · exact continuous_const
    · exact continuous_id
  let w := fun x => p1Spinor a (u x) 0 * p1Spinor b (v x) 1 -
    p1Spinor a (u x) 1 * p1Spinor b (v x) 0
  have wc : ContinuousAt w 0 :=
    ((((spinCont a 0).continuousAt).comp hu).mul (((spinCont b 1).continuousAt).comp hv)).sub
      ((((spinCont a 1).continuousAt).comp hu).mul (((spinCont b 0).continuousAt).comp hv))
  have wn : w 0 ≠ 0 := fun h => hn ((hline.1 a b (u 0) (v 0)).mp h)
  exact (wc.eventually_ne wn).mono fun x hx h => hx ((hline.1 a b (u x) (v x)).mpr h)

end ProjectiveTwistorEinsteinGerms.Cards
