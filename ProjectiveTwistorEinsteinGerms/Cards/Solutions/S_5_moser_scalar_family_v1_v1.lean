module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

private theorem msf_partialAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1, p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ), v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

private theorem msf_finiteScalarFamilyGraphPoint_angles (ringJet : T_6_jet_trunc_ring_hom)
    {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ) :
    finiteScalarFamilyGraphPoint f p 2 = algebraMap ℂ _ p.1 ∧
      finiteScalarFamilyGraphPoint f p 4 = algebraMap ℂ _ p.2 := by
  have const (c : ℂ) : jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c :=
    (ringJet N (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c
  exact ⟨const p.1, const p.2⟩

private theorem msf_truncSub (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (a b : ℂ → ℂ) (aA : AnalyticAt ℂ a 0) (aB : AnalyticAt ℂ b 0) :
    jetTrunc N (fun ε => a ε - b ε) = jetTrunc N a - jetTrunc N b := by
  have minus := ringJet N (fun _ => (-1 : ℂ)) b analyticAt_const aB
  have neg : jetTrunc N (fun ε => -b ε) = -jetTrunc N b := by
    simpa only [minus.2.2, map_neg, map_one, neg_one_mul] using minus.2.1
  simp only [sub_eq_add_neg]
  rw [(ringJet N a (fun ε => -b ε) aA aB.fun_neg).1, neg]

private theorem msf_finiteScalarFamilyGraphPoint_value (liftJet : T_6_jet_trunc_lift)
    (ringJet : T_6_jet_trunc_ring_hom)
    {N : ℕ} (f : K5Dir → JetAlgebra N) (p : ℂ × ℂ)
    (hF : AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, ![p.1, p.2])) :
    let Z := finiteScalarFamilyGraphPoint f p
    Z 0 + Z 2 * Z 1 = f ![p.1, p.2] := by
  intro Z
  let q : K5Dir := ![p.1, p.2]
  let F := fun w : ℂ × K5Dir => jetLift N (f w.2) w.1
  let a := fun ε => F (ε, q)
  let b := fun ε => fderiv ℂ (fun u => F (ε, u)) q (Pi.single 0 1)
  have insert : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
  have anA : AnalyticAt ℂ a 0 := AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, q)) hF insert rfl
  have anB : AnalyticAt ℂ b 0 := AnalyticAt.comp_of_eq (f := fun ε : ℂ => (ε, q))
    (msf_partialAnalytic hF (Pi.single 0 1)) insert rfl
  have aProd : AnalyticAt ℂ (fun ε => p.1 * b ε) 0 := analyticAt_const.fun_mul anB
  have product := ringJet N (fun _ => p.1) b analyticAt_const anB
  have z0 : Z 0 = f q - algebraMap ℂ (JetAlgebra N) p.1 * Z 1 := by
    change jetTrunc N (fun ε => a ε - p.1 * b ε) = f q - algebraMap ℂ _ p.1 * jetTrunc N b
    rw [msf_truncSub ringJet N a _ anA aProd, product.2.1, product.2.2]
    exact congrArg (fun u => u - algebraMap ℂ _ p.1 * jetTrunc N b) (liftJet N (f q))
  have z2 : Z 2 = algebraMap ℂ _ p.1 := (msf_finiteScalarFamilyGraphPoint_angles ringJet f p).1
  change Z 0 + Z 2 * Z 1 = f q
  rw [z0, z2, sub_add_cancel]

private theorem msf_finiteScalarFamilyAction_angles
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (transport : T_5_cech_overlap_transport)
    (ringJet : T_6_jet_trunc_ring_hom)
    {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (R : ℝ) (hr : 1 < R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ)
    (action : FiniteScalarFamilyActionAt C f σ τ p) :
    let Z := finiteScalarFamilyGraphPoint (f σ.swap) p
    let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
    stagePointJetBody N Z ∈ k5Overlap σ.swap τ.swap ∧
    (stagePointJetBody N Z 2, stagePointJetBody N Z 4) = p ∧
    (residue N (W 2), residue N (W 4)) = p1p1Coord σ τ p ∧
    (![residue N (W 2), residue N (W 4)] : K5Dir) ∈ finiteScalarDirectionDomain R := by
  intro Z W
  let z := stagePointJetBody N Z
  let w := stagePointJetBody N W
  have q := msf_finiteScalarFamilyGraphPoint_angles ringJet (f σ.swap) p
  have z2 : z 2 = p.1 := (congrArg (residue N) q.1).trans ((residue N).commutes p.1)
  have z4 : z 4 = p.2 := (congrArg (residue N) q.2).trans ((residue N).commutes p.2)
  have regular : z ∈ k5Overlap σ.swap τ.swap := by
    have positive : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [z4]
      exact norm_pos_iff.mp (positive.trans (hp.2.2 h))
    · rw [z2]
      exact norm_pos_iff.mp (positive.trans (hp.1.2 h))
  have w0 : w = k5Transition σ.swap τ.swap z :=
    (moving.2.2.1 N (C.point σ.swap τ.swap) Z).trans (flat _ _ z action.1)
  have eqAngle : (residue N (W 2), residue N (W 4)) = p1p1Coord σ τ p := by
    change (w 2, w 4) = _
    calc
      _ = ((k5Transition σ.swap τ.swap z) 2, (k5Transition σ.swap τ.swap z) 4) :=
        congrArg (fun v : P9Pt => (v 2, v 4)) w0
      _ = p1p1Coord σ τ (z 2, z 4) := (scalarRes.2.1 σ τ z regular).1
      _ = _ := congrArg (p1p1Coord σ τ) (Prod.ext z2 z4)
  have there := (transport R σ τ τ p hr hp hp).1
  refine ⟨regular, Prod.ext z2 z4, eqAngle, ?_⟩
  have w2 : residue N (W 2) = (p1p1Coord σ τ p).1 := congrArg Prod.fst eqAngle
  have w4 : residue N (W 4) = (p1p1Coord σ τ p).2 := congrArg Prod.snd eqAngle
  rw [w2, w4]
  exact ⟨there.1.1, there.2.1⟩

private theorem msf_finiteScalarFourValues_same {N : ℕ} {f g : K5Dir → JetAlgebra N}
    (eq : finiteScalarFourEvaluation f = finiteScalarFourEvaluation g) :
    ∀ a b : Bool, f ![(if a then 1 else 0), (if b then 1 else 0)] =
      g ![(if a then 1 else 0), (if b then 1 else 0)] := by
  have h00 := congrFun eq (0, 0)
  have h10 := congrFun eq (1, 0)
  have h01 := congrFun eq (0, 1)
  have h11 := congrFun eq (1, 1)
  norm_num [finiteScalarFourEvaluation] at h00 h10 h01 h11
  intro a b
  cases a <;> cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · exact h00
  · linear_combination h01 + h00
  · linear_combination h10 + h00
  · linear_combination h11 + h10 + h01 + h00

theorem S_5_moser_scalar_family_v1_v1
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (transport : T_5_cech_overlap_transport)
    (liftJet : T_6_jet_trunc_lift)
    (ringJet : T_6_jet_trunc_ring_hom) :
    T_5_moser_scalar_family_v1 :=
  ⟨fun _ _ _ hol act four => ⟨hol, act, four⟩,
    fun hp => ⟨hp.1.1, hp.2.1⟩,
    fun hp => ⟨hp.1.1, hp.2.1⟩,
    fun f p => msf_finiteScalarFamilyGraphPoint_angles ringJet f p,
    fun f p hF => msf_finiteScalarFamilyGraphPoint_value liftJet ringJet f p hF,
    fun C f R hr flat σ τ p hp act =>
      msf_finiteScalarFamilyAction_angles moving scalarRes transport ringJet C f R hr flat σ τ p hp act,
    fun eq => msf_finiteScalarFourValues_same eq⟩

end ProjectiveTwistorEinsteinGerms.Cards
