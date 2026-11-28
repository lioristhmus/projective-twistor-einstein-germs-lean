module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_actual_stage_rows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_native_stage_conormal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude Set
open scoped Topology

theorem S_5_moser_actual_stage_rows_v1_v1
    (localRow : T_5_moser_native_stage_conormal_v1)
    (flatCover : T_5_moser_flat_reference_cover_v1)
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (trial : T_5_moser_trial_scalar_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic) :
    T_5_moser_actual_stage_rows_v1 := by
  intro N P C stage R δ big pos flat logs point hol norm fits F
  have joint (σ : P1P1Chart) (x : MPt) (hx : x ∈ ball (0 : MPt) δ) (q : K5Dir)
      (hq : q ∈ finiteScalarDirectionDomain R) : AnalyticAt ℂ (F σ) (0, x, q) := by
    let D := fun y : MPt × K5Dir => fun _ : Unit => C.graph σ.swap y.1 y.2
    exact analyticAt_pi_iff.mp (projAnalytic N D
      (isOpen_ball.prod (scalarRes.1 R)) (fun _ => hol σ.swap) (x, q) ⟨hx, hq⟩ 0) ()
  refine ⟨fun x hx σ p hp => joint σ x hx _ ⟨hp.1.1, hp.2.1⟩, ?_, ?_⟩
  · intro p hp
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self pos : (0 : MPt) ∈ ball 0 δ)] with y hy
    exact (moving.1 N _).trans
      (flatCover.2.2.2.2.1 C _ y R big flat (norm y hy)
        (false, false) (trialDirection p) ⟨hp.1.1, hp.2.1⟩)
  · intro x hx σ τ ii p hp
    let A := finiteTrialScalarOfLower (fun i => C.graph i x)
    let q := trialDirection p
    let z := finiteTrialScalarGraph A σ.swap (0, q)
    let Y := fun e : ℂ => finiteTrialScalarImage C A σ.swap τ.swap (e, q)
    let a := fun e : ℂ => ((Y e) 2, (Y e) 4)
    have dom := (flatCover.2.2.2.2.2 C _ x R big flat (norm x hx) σ τ p hp).2
    have ref := trial.2.2.2.2.2.2.2.2.2.1 C A R big flat σ τ p hp dom.1
    have hs := joint σ x hx q (fam.2.2.1 hp)
    have ds := joint τ x hx _ ref.2.2
    have fixed : AnalyticAt ℂ (A σ.swap) (0, q) := AnalyticAt.comp (g := F σ)
      (f := fun v : ℂ × K5Dir => (v.1, x, v.2)) hs
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
    have ay : AnalyticAt ℂ Y 0 :=
      (trial.2.1 C stage A σ.swap τ.swap q fixed dom.1).comp
        (f := fun e : ℂ => (e, q)) (analyticAt_id.prod analyticAt_const)
    have ap : AnalyticAt ℂ a 0 := (analyticAt_pi_iff.mp ay 2).prod (analyticAt_pi_iff.mp ay 4)
    let shuffle := fun v : (ℂ × MPt) × K5Dir => (v.1.1, v.1.2, v.2)
    have rearrange (v : (ℂ × MPt) × K5Dir) : AnalyticAt ℂ shuffle v :=
      (analyticAt_fst.comp (f := @Prod.fst (ℂ × MPt) K5Dir) analyticAt_fst).prod
        ((analyticAt_snd.comp (f := @Prod.fst (ℂ × MPt) K5Dir) analyticAt_fst).prod analyticAt_snd)
    obtain ⟨c, _, residueEq, rows⟩ := localRow C stage σ.swap τ.swap (logs _ _ ii) (point _ _ ii) q x
      dom.1 dom.2.1 dom.2.2 (AnalyticAt.comp (g := F σ) (f := shuffle) hs (rearrange _))
      (AnalyticAt.comp (g := F τ) (f := shuffle) ds (rearrange _)) (by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact fits y hy σ τ p hp)
    have a₀ : a 0 = p1p1Coord σ τ p := congrArg (fun v : K5Dir => (v 0, v 1)) ref.2.1
    exact ⟨z, a, c, rfl, dom.2.1, ap, a₀, ⟨⟨ref.2.2.1, False.elim⟩, ref.2.2.2, False.elim⟩,
      residueEq, fun l => rows (Pi.single l 1)⟩

end ProjectiveTwistorEinsteinGerms.Cards
