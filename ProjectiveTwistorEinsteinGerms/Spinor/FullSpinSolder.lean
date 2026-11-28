module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveFamily
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricSolder
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The actual two-spinor tensor product and the constructed metric solder

An explicit inverse identifies the tensor product of the original two spinor
spaces with the original four-component Point. The already constructed metric
frame then supplies the actual solder, with its induced epsilon-pair metric.
The retained spin pair is distinct even when its underlying vector frame is
the same. No surjectivity onto all orthogonal frames or analytic lifting
theorem is inferred from this construction.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FullSpinSolder

open Module FixedTangent PlaneWaves FullSpinGroup MetricFrameOperations
open scoped BigOperators TensorProduct

abbrev TensorSpace := FullSpinGroup.Spinor ⊗[ℂ] FullSpinGroup.Spinor

def covectorBilinear : FullSpinGroup.Spinor →ₗ[ℂ] FullSpinGroup.Spinor →ₗ[ℂ] Point :=
  LinearMap.mk₂ ℂ spinCovector
    (fun u v w => by funext a; simp [spinCovector, add_mul])
    (fun c u v => by funext a; simp [spinCovector, mul_assoc])
    (fun u v w => by funext a; simp [spinCovector, mul_add])
    (fun c u v => by funext a; simp [spinCovector, mul_left_comm])

def tensorToPoint : TensorSpace →ₗ[ℂ] Point := TensorProduct.lift covectorBilinear

theorem tensorToPoint_tmul (u v : FullSpinGroup.Spinor) :
    tensorToPoint (u ⊗ₜ[ℂ] v) = spinCovector u v := rfl

def pointToTensor : Point →ₗ[ℂ] TensorSpace where
  toFun v := ∑ a : Index, v a • ((Pi.single a.1 1) ⊗ₜ[ℂ] (Pi.single a.2 1))
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem tensor_basis_image (a : Index) :
    tensorToPoint ((Pi.single a.1 1) ⊗ₜ[ℂ] (Pi.single a.2 1)) = Pi.single a 1 := by
  funext b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [tensorToPoint_tmul, spinCovector, Pi.single_apply]

theorem tensorToPoint_pointToTensor (v : Point) : tensorToPoint (pointToTensor v) = v := by
  change tensorToPoint (∑ a : Index, v a • ((Pi.single a.1 1) ⊗ₜ[ℂ] (Pi.single a.2 1))) = v
  simp only [map_sum, map_smul, tensor_basis_image]
  funext a
  simp [Pi.single_apply]

theorem spinor_expansion (u : FullSpinGroup.Spinor) :
    (∑ a : SpinIndex, u a • (Pi.single a 1 : FullSpinGroup.Spinor)) = u := by
  funext a
  simp [Pi.single_apply]

theorem pointToTensor_spinCovector (u v : FullSpinGroup.Spinor) :
    pointToTensor (spinCovector u v) = u ⊗ₜ[ℂ] v := by
  calc
    _ = ∑ a : SpinIndex, ∑ b : SpinIndex,
        (u a * v b) • ((Pi.single a 1) ⊗ₜ[ℂ] (Pi.single b 1)) := by
      simp only [pointToTensor, spinCovector, Fintype.sum_prod_type, LinearMap.coe_mk,
        AddHom.coe_mk]
    _ = (∑ a : SpinIndex, u a • (Pi.single a 1 : FullSpinGroup.Spinor)) ⊗ₜ[ℂ]
        (∑ b : SpinIndex, v b • (Pi.single b 1 : FullSpinGroup.Spinor)) := by
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
      rw [Finset.sum_comm]
    _ = _ := by rw [spinor_expansion, spinor_expansion]

theorem pointToTensor_tensorToPoint (t : TensorSpace) : pointToTensor (tensorToPoint t) = t := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro u v
    rw [tensorToPoint_tmul, pointToTensor_spinCovector]
  · intro x y hx hy
    simp only [map_add, hx, hy]

def tensorEquiv : TensorSpace ≃ₗ[ℂ] Point :=
  { tensorToPoint with
    invFun := pointToTensor
    left_inv := pointToTensor_tensorToPoint
    right_inv := tensorToPoint_pointToTensor }

theorem tensorEquiv_tmul (u v : FullSpinGroup.Spinor) :
    tensorEquiv (u ⊗ₜ[ℂ] v) = spinCovector u v := rfl

theorem tensorEquiv_intertwines (g : Spin) (t : TensorSpace) :
    tensorEquiv (TensorProduct.congr (spinorAction g.1) (spinorAction g.2) t) =
      vectorAction g (tensorEquiv t) := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro u v
    simp only [TensorProduct.congr_tmul, tensorEquiv_tmul, vectorAction_product_coordinates]
  · intro x y hx hy
    simp only [map_add, hx, hy]

theorem pair_pure (u v w z : FullSpinGroup.Spinor) :
    pair FixedTangent.metric (spinCovector u v) (spinCovector w z) =
      epsilonPair u w * epsilonPair v z := by
  norm_num [pair, FixedTangent.metric, epsilonLower, spinCovector, epsilonPair,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

def frameEquiv (M : Matrix Index Index ℂ) (hD : IndefiniteMetricFrame.Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) : TensorSpace ≃ₗ[ℂ] Point :=
  tensorEquiv.trans ((vectorAction g).trans (MetricFrameBasis.frameEquiv M hD hM))

theorem frameEquiv_tmul (M : Matrix Index Index ℂ) (hD : IndefiniteMetricFrame.Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) (u v : FullSpinGroup.Spinor) :
    frameEquiv M hD hM g (u ⊗ₜ[ℂ] v) = MetricSolder.solder M
      (spinCovector (spinorAction g.1 u) (spinorAction g.2 v)) := by
  change MetricFrameBasis.frameEquiv M hD hM (vectorAction g (tensorEquiv (u ⊗ₜ[ℂ] v))) = _
  rw [tensorEquiv_tmul, vectorAction_product_coordinates, MetricSolder.frameEquiv_apply]

theorem frameEquiv_pair_pure (M : Matrix Index Index ℂ) (hD : IndefiniteMetricFrame.Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) (u v w z : FullSpinGroup.Spinor) :
    pair M (frameEquiv M hD hM g (u ⊗ₜ[ℂ] v)) (frameEquiv M hD hM g (w ⊗ₜ[ℂ] z)) =
      epsilonPair u w * epsilonPair v z := by
  rw [frameEquiv_tmul, frameEquiv_tmul, MetricSolder.solder_pair M hD hM,
    pair_pure, epsilonPair_preserved, epsilonPair_preserved]

theorem frameEquiv_pair (M : Matrix Index Index ℂ) (hD : IndefiniteMetricFrame.Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) (t s : TensorSpace) :
    pair M (frameEquiv M hD hM g t) (frameEquiv M hD hM g s) =
      pair FixedTangent.metric (tensorEquiv t) (tensorEquiv s) := by
  have ha (A : Matrix Index Index ℂ) (u v w : Point) :
      pair A (u + v) w = pair A u w + pair A v w := by
    simp [pair, mul_add, add_mul, Finset.sum_add_distrib]
  have hb (A : Matrix Index Index ℂ) (u v w : Point) :
      pair A u (v + w) = pair A u v + pair A u w := by
    simp [pair, mul_add, Finset.sum_add_distrib]
  refine TensorProduct.inductionOn t ?_ ?_
  · intro u v
    refine TensorProduct.inductionOn s ?_ ?_
    · intro w z
      rw [frameEquiv_pair_pure, tensorEquiv_tmul, tensorEquiv_tmul, pair_pure]
    · intro x y hx hy
      simpa only [map_add, hb] using congrArg₂ (· + ·) hx hy
  · intro x y hx hy
    simpa only [map_add, ha] using congrArg₂ (· + ·) hx hy

theorem frameEquiv_flat :
    frameEquiv FixedTangent.metric IndefiniteMetricFrame.admissible_metric
      FixedTangent.metric_symmetric 1 = tensorEquiv := by
  simp only [frameEquiv, map_one, MetricSolder.frameEquiv_metric,
    LinearEquiv.one_eq_refl, LinearEquiv.trans_refl]

theorem frameEquiv_fiber (M : Matrix Index Index ℂ) (hD : IndefiniteMetricFrame.Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) :
    frameEquiv M hD hM g = frameEquiv M hD hM 1 ↔ g = 1 ∨ g = central := by
  constructor
  · intro h
    apply (vectorAction_kernel g).mp
    apply LinearEquiv.ext
    intro x
    apply (MetricFrameBasis.frameEquiv M hD hM).injective
    have he := congrArg (fun E : TensorSpace ≃ₗ[ℂ] Point => E (tensorEquiv.symm x)) h
    simpa only [frameEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      map_one] using he
  · rintro (rfl | rfl)
    · rfl
    · unfold frameEquiv
      rw [vectorAction_central, map_one]

def selectedComponents (N : ℕ) (w : SelectedWaveFamily.Joint N) (g : Spin)
    (u v : FullSpinGroup.Spinor) (a : Index) : ℂ :=
  MetricSolder.solder (SelectedWaveFamily.metric N w)
    (spinCovector (spinorAction g.1 u) (spinorAction g.2 v)) a

theorem analyticAt_selectedComponents (N : ℕ) (w : SelectedWaveFamily.Joint N)
    (hw : w ∈ SelectedWaveFamily.domain N) (g : Spin) (u v : FullSpinGroup.Spinor) (a : Index) :
    AnalyticAt ℝ (fun z => selectedComponents N z g u v a) w :=
  SelectedWaveFamily.analyticAt_solder N w hw _ a

def selectedFrameEquiv (N : ℕ) (w : SelectedWaveFamily.Joint N)
    (hw : w ∈ SelectedWaveFamily.domain N) (g : Spin) : TensorSpace ≃ₗ[ℂ] Point :=
  frameEquiv (SelectedWaveFamily.metric N w)
    (AnalyticMetricFrame.admissible_of_mem_domain
      (M := FiniteWaveFamily.metric (LorentzWavePair.pairedParameters (SelectedWaveFamily.amplitude N))
        (LorentzWavePair.pairedFrequency (SelectedWaveFamily.frequency N))
        (LorentzWavePair.pairedCovectors (SelectedWaveFamily.null N))
        (LorentzWavePair.pairedCovectors (SelectedWaveFamily.polarization N)))
      (u := SelectedWaveFamily.lift N w) hw.1)
    (FiniteAnalyticFrame.metric_symmetric (LorentzWavePair.pairedParameters (SelectedWaveFamily.amplitude N))
      (LorentzWavePair.pairedFrequency (SelectedWaveFamily.frequency N))
      (LorentzWavePair.pairedCovectors (SelectedWaveFamily.null N))
      (LorentzWavePair.pairedCovectors (SelectedWaveFamily.polarization N)) (SelectedWaveFamily.lift N w)) g

theorem selectedFrameEquiv_tmul (N : ℕ) (w : SelectedWaveFamily.Joint N)
    (hw : w ∈ SelectedWaveFamily.domain N) (g : Spin) (u v : FullSpinGroup.Spinor) (a : Index) :
    selectedFrameEquiv N w hw g (u ⊗ₜ[ℂ] v) a = selectedComponents N w g u v a := by
  exact congrFun (frameEquiv_tmul _ _ _ g u v) a

theorem selectedFrameEquiv_zero (N : ℕ) (x : Point) :
    selectedFrameEquiv N (0, x) (SelectedWaveFamily.zero_mem_domain N x) 1 = tensorEquiv := by
  change frameEquiv (SelectedWaveFamily.metric N (0, x)) _ _ 1 = tensorEquiv
  simpa only [SelectedWaveFamily.metric_zero] using! frameEquiv_flat

end ProjectiveTwistorEinsteinGerms.FullSpinSolder
