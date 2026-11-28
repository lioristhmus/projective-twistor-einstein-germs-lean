module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_hit_readout_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_hit_transition_and_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_inverse_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- Read all five coordinates and the velocity factor of the two original
physical hits. The inverse radial frame is evaluated at each moving target
before truncation. Fixed-point frame equality is required only near the
common residue target. -/
private theorem actualMovingHitReadoutJets (physicalHitTransitionAndSpeed : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_4_2_physical_hit_transition_and_speed) (actualMatrixAction_analytic : T_6_3_actual_matrix_action_analytic) (actualMatrixActionJets_eq : T_6_jet_trunc_ring_hom → T_6_3_actual_matrix_action_jets_eq) (actualMatrixInverseJets_eq : T_6_jet_trunc_ring_hom → T_6_3_actual_matrix_inverse_jets_eq)
    (mul : T_6_jet_trunc_ring_hom) (inv : T_6_jet_trunc_inv)
    (residue : T_6_jet_trunc_residue) (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (c : Bool × Bool)
    (E F : ℂ → Point → Matrix Index Index ℂ) (h k : ℂ → PhysicalHitReadout)
    (frameE : ∀ ε, (h ε).frame = E ε) (frameF : ∀ ε, (k ε).frame = F ε)
    (validE : ∀ᶠ ε in 𝓝 0, (h ε).valid c) (validF : ∀ᶠ ε in 𝓝 0, (k ε).valid c)
    (pointE : AnalyticAt ℂ (fun ε => (h ε).point) 0)
    (pointF : AnalyticAt ℂ (fun ε => (k ε).point) 0)
    (velocityE : AnalyticAt ℂ (fun ε => deriv ((h ε).path (h ε).x (h ε).k) (h ε).time) 0)
    (velocityF : AnalyticAt ℂ (fun ε => deriv ((k ε).path (k ε).x (k ε).k) (k ε).time) 0)
    (samePoint : jetTruncVec N (fun ε => (h ε).point) = jetTruncVec N (fun ε => (k ε).point))
    (sameVelocity :
      jetTruncVec N (fun ε => deriv ((h ε).path (h ε).x (h ε).k) (h ε).time) =
        jetTruncVec N (fun ε => deriv ((k ε).path (k ε).x (k ε).k) (k ε).time))
    (jointE : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 i j) (0,(h 0).point))
    (jointF : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => F z.1 z.2 i j) (0,(h 0).point))
    (sameFrame : ∀ᶠ y in 𝓝 (h 0).point, ∀ i j,
      jetTrunc N (fun ε => E ε y i j) = jetTrunc N (fun ε => F ε y i j)) :
    jetTruncVec N (fun ε => (h ε).w) = jetTruncVec N (fun ε => (k ε).w) ∧
      jetTrunc N (fun ε => (h ε).speed) = jetTrunc N (fun ε => (k ε).speed) := by
  let y := fun ε => (h ε).point
  let z := fun ε => (k ε).point
  let A := fun ε => E ε (y ε)
  let B := fun ε => F ε (z ε)
  let p := fun ε => deriv ((h ε).path (h ε).x (h ε).k) (h ε).time
  let q := fun ε => deriv ((k ε).path (k ε).x (k ε).k) (k ε).time
  have center : y 0 = z 0 := by
    funext i
    exact (residue N (fun ε => y ε i)).symm.trans
      ((congrArg (Amplitude.residue N) (congrFun samePoint i)).trans (residue N (fun ε => z ε i)))
  have hA (i j : Index) : AnalyticAt ℂ (fun ε => A ε i j) 0 :=
    (jointE i j).comp (f := fun ε => (ε,y ε)) (analyticAt_id.prod pointE)
  have hB (i j : Index) : AnalyticAt ℂ (fun ε => B ε i j) 0 := by
    have hf : AnalyticAt ℂ (fun u : ℂ × Point => F u.1 u.2 i j) (0,z 0) := by
      rw [← center]
      exact jointF i j
    exact hf.comp (f := fun ε => (ε,z ε)) (analyticAt_id.prod pointF)
  have detA : (A 0).det ≠ 0 := by
    change (E 0 (h 0).point).det ≠ 0
    rw [← frameE 0]
    exact validE.self_of_nhds.2.1
  have detB : (B 0).det ≠ 0 := by
    change (F 0 (k 0).point).det ≠ 0
    rw [← frameF 0]
    exact validF.self_of_nhds.2.1
  have jAB (i j : Index) : jetTrunc N (fun ε => A ε i j) = jetTrunc N (fun ε => B ε i j) := by
    have e := comp Index Index N (fun u => E u.1 u.2 i) (fun u => F u.1 u.2 i) y z
      pointE pointF (AnalyticAt.pi (jointE i)) (AnalyticAt.pi (jointF i))
      (sameFrame.mono fun _ hs => funext (hs i)) samePoint
    exact congrFun e j
  have ai := AnalyticMatrixInverse.analyticAt_inverse_component A hA detA
  have bi := AnalyticMatrixInverse.analyticAt_inverse_component B hB detB
  have jets := actualMatrixActionJets_eq mul N (fun ε => (A ε)⁻¹) (fun ε => (B ε)⁻¹) p q
    ai bi velocityE velocityF (actualMatrixInverseJets_eq mul N A B hA hB detA detB jAB) sameVelocity
  have Evalue : (fun ε => (h ε).velocity) = fun ε => ((A ε)⁻¹).mulVec (p ε) := by
    funext ε
    simp only [PhysicalHitReadout.velocity, frameE, A, y, p]
  have Fvalue : (fun ε => (k ε).velocity) = fun ε => ((B ε)⁻¹).mulVec (q ε) := by
    funext ε
    simp only [PhysicalHitReadout.velocity, frameF, B, z, q]
  have ea : AnalyticAt ℂ (fun ε => (h ε).velocity) 0 :=
    Evalue ▸ actualMatrixAction_analytic (fun ε => (A ε)⁻¹) p ai velocityE
  have fa : AnalyticAt ℂ (fun ε => (k ε).velocity) 0 :=
    Fvalue ▸ actualMatrixAction_analytic (fun ε => (B ε)⁻¹) q bi velocityF
  have ev : jetTruncVec N (fun ε => (h ε).velocity) = jetTruncVec N (fun ε => (k ε).velocity) :=
    Evalue ▸ Fvalue ▸ jets
  have out := physicalHitTransitionAndSpeed mul inv N c h k validE validF (analyticAt_pi_iff.mp ea)
    (analyticAt_pi_iff.mp fa) (fun i => congrFun samePoint i) (fun i => congrFun ev i)
  exact ⟨funext out.1, out.2⟩

/-- The card `T_6_3_actual_moving_hit_readout_jets`. -/
theorem S_6_3_actual_moving_hit_readout_jets_v1
    (h1 : T_4_2_physical_hit_transition_and_speed)
    (h2 : T_6_3_actual_matrix_action_analytic)
    (h3 : T_6_3_actual_matrix_action_jets_eq)
    (h4 : T_6_3_actual_matrix_inverse_jets_eq)
    (h5 : T_6_jet_trunc_ring_hom)
    (h6 : T_6_jet_trunc_inv)
    (h7 : T_6_jet_trunc_residue)
    (h8 : T_6_jet_multivariate_comp_vec) :
    T_6_3_actual_moving_hit_readout_jets := by
  unfold T_6_3_actual_moving_hit_readout_jets
  intro N c E F h k frameE frameF validE validF pointE pointF velocityE velocityF samePoint sameVelocity jointE jointF sameFrame
  exact @actualMovingHitReadoutJets (fun _ _ => h1) h2 (fun _ => h3) (fun _ => h4) h5 h6 h7 h8 N c E F h k frameE frameF validE validF pointE pointF velocityE velocityF samePoint sameVelocity jointE jointF sameFrame

end ProjectiveTwistorEinsteinGerms.Cards
