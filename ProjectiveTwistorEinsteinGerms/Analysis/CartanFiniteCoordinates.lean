module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanColumnExtension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CartanFiniteCoordinates

open DirectionalDerivatives OriginalCartanColumnExtension
open scoped Topology

def snocLinearEquiv (m : ℕ) : ((Fin m → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (m+1) → ℂ) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ℂ))
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' z x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Standard sup coordinates, including the empty old coordinate space.
The product max norm and the snoc norm agree exactly. -/
def snocIso (m : ℕ) : ((Fin m → ℂ) × ℂ) ≃ₗᵢ[ℂ] (Fin (m+1) → ℂ) :=
  LinearIsometryEquiv.ofBounds (snocLinearEquiv m)
    (by
      intro x
      change ‖(Fin.snoc x.1 x.2 : Fin (m+1) → ℂ)‖ ≤ ‖x‖
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using (norm_snd_le x)
      · simpa using (norm_le_pi_norm x.1 j).trans (norm_fst_le x))
    (by
      intro x
      change ‖(Fin.init x, x (Fin.last m))‖ ≤ ‖x‖
      rw [Prod.norm_def]
      apply max_le
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
        intro i
        exact norm_le_pi_norm x i.castSucc
      · exact norm_le_pi_norm x (Fin.last m))

theorem snocIso_apply (m : ℕ) (q : Fin m → ℂ) (z : ℂ) :
    snocIso m (q, z) = Fin.snoc q z := rfl

theorem snocIso_symm_apply (m : ℕ) (x : Fin (m+1) → ℂ) :
    (snocIso m).symm x = (Fin.init x, x (Fin.last m)) := rfl

theorem snocIso_symm_snoc (m : ℕ) (q : Fin m → ℂ) (z : ℂ) :
    (snocIso m).symm (Fin.snoc q z) = (q, z) := by
  rw [← snocIso_apply]
  exact (snocIso m).symm_apply_apply _

theorem snocIso_old (m : ℕ) (i : Fin m) :
    snocIso m (Pi.single i (1 : ℂ), 0) = Pi.single i.castSucc (1 : ℂ) := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [snocIso_apply]
  · simp [snocIso_apply, Pi.single_apply]

theorem snocIso_new (m : ℕ) :
    snocIso m (0, (1 : ℂ)) = Pi.single (Fin.last m) (1 : ℂ) := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [snocIso_apply]
  · simp [snocIso_apply]

theorem snocIso_symm_direction (m : ℕ) (j : Fin (m+1)) :
    (snocIso m).symm (Pi.single j (1 : ℂ)) =
      extendedDirections (fun i : Fin m => Pi.single i (1 : ℂ)) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [← snocIso_new]
    simp [extendedDirections]
  · rw [← snocIso_old]
    simp [extendedDirections]

theorem snocIso_symm_mem_ball (m : ℕ) (r : ℝ) (x : Fin (m+1) → ℂ) :
    ((snocIso m).symm x ∈ Metric.ball (0 : (Fin m → ℂ) × ℂ) r) ↔
      x ∈ Metric.ball (0 : Fin (m+1) → ℂ) r := by
  simp only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

/-- Genuine directional chain rule for a continuous linear coordinate map. -/
theorem directional_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (f : F → ℂ) (x v : E) (hf : AnalyticAt ℂ f (L x)) :
    directional v (fun y => f (L y)) x = directional (L v) f (L x) := by
  have hc := hf.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt
  unfold directional
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using!
    congrArg (fun K : E →L[ℂ] ℂ => K v) hc.fderiv

end ProjectiveTwistorEinsteinGerms.CartanFiniteCoordinates
