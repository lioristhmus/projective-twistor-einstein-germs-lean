module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_pre_evaluation_from_actual_material_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_local_material_branch_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

open scoped Topology

private theorem scalarOfGraphJet (f : K5Dir → ℂ) (q : K5Dir) :
    k5GraphU (k5Jet1 f q) = f q := by simp [k5GraphU,k5Jet1]

/-- Read the graph before evaluation at a fixed physical launch x, from the
actual hit in its own physical chart. The old angle is taken from the
stored inverse at E4(x), rather than being supplied independently. -/
private theorem storedPreEvaluationFromActualMaterialHit (localMaterialBranchAtlas : T_4_2_sky_glue → T_6_3_local_material_branch_atlas)
    (glue : T_4_2_sky_glue) (P : GenerationPresentation) (Λ : ℂ)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ < D.directionRadius) (x : MPt) (hx : ‖x‖ < R/5)
    (inside : storedEval Y false x ∈ Metric.ball (0:MPt) D.pointRadius)
    (left : storedEval Y true (storedEval Y false x) = x)
    (h₁ : ‖preEvaluationOldAngle Y i x q 0‖ < 5/4)
    (h₂ : ‖preEvaluationOldAngle Y i x q 1‖ < 5/4) :
    let u := preEvaluationOldAngle Y i x q
    let H := (skyBranch F γ T R x (P.physicalChart i) (u 0,u 1)).1
    let Z := storedMoser Y i true H
    Z 2 = q 0 ∧ Z 4 = q 1 ∧ Y (.graphBeforeEvaluation i) (x,q) = k5GraphU Z := by
  let y := storedEval Y false x
  let u := preEvaluationOldAngle Y i x q
  let H := (skyBranch F γ T R x (P.physicalChart i) (u 0,u 1)).1
  let φ := hitTransition F γ T R P.physicalChart
  let c := P.physicalChart i
  let R₀ := skyFamily F γ T R P.physicalChart x c.1 c.2 (u 0,u 1)
  have old : atlasCoord φ R₀ i = H :=
    (localMaterialBranchAtlas glue P i g F γ ρ R K T data tr x hx (u 0,u 1) h₁ h₂).2
  rcases S with ⟨U,O,ψ,α,m,Q,X,B,I,J,L⟩
  have st := (stored.2.2 y inside).2.2.2.2 i q hq
  have scalar := st.2.2.2.2.2.1
  have eq := st.2.2.2.2.2.2
  change storedMoser Y i true (atlasCoord φ
      (skyFamily F γ T R P.physicalChart (storedEval Y true y) c.1 c.2 (u 0,u 1)) i) =
      k5Jet1 (fun q' => Y (.graph i) (y,q')) q at eq
  change Y (.graph i) (y,q) = Y (.graphBeforeEvaluation i) (storedEval Y true y,q) at scalar
  change storedEval Y true y = x at left
  rw [left] at eq scalar
  rw [show atlasCoord φ (skyFamily F γ T R P.physicalChart x c.1 c.2 (u 0,u 1)) i = H from old] at eq
  refine ⟨congrFun eq 2,congrFun eq 4,?_⟩
  exact scalar.symm.trans ((scalarOfGraphJet _ q).symm.trans (congrArg k5GraphU eq).symm)

/-- The card `T_6_3_stored_pre_evaluation_from_actual_material_hit`. -/
theorem S_6_3_stored_pre_evaluation_from_actual_material_hit_v1
    (h1 : T_6_3_local_material_branch_atlas)
    (h2 : T_4_2_sky_glue) :
    T_6_3_stored_pre_evaluation_from_actual_material_hit := by
  unfold T_6_3_stored_pre_evaluation_from_actual_material_hit
  intro P Λ g F γ A ρ R K T data tr D Y S stored i q hq x hx inside left h₁ h₂
  exact @storedPreEvaluationFromActualMaterialHit (fun _ => h1) h2 P Λ g F γ A ρ R K T data tr D Y S stored i q hq x hx inside left h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
