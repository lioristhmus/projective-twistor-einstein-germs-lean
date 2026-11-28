module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricSolder

/-!
# Actual restriction of the constructed basis to the Hermitian real form

The real space is the original sigma-fixed subspace with its inherited norm.
The real bilinear form is proved to complexify to the same metric contraction;
it is not an entrywise-real replacement.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.RealMetricFrame

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate MetricFrameOperations
open IndefiniteMetricFrame MetricFrameBasis MetricSolder Module
open scoped BigOperators

theorem solder_sigma (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hr : sigmaMatrix M = M) (x : Point) : solder M (sigma x) = sigma (solder M x) := by
  funext a
  have hf (j : Fin 4) : conj (frameVector M j a.swap) = frameVector M j a :=
    congrFun (IndefiniteMetricFrame.frame_fixed M hD hr j) a
  change (∑ j, PhysicalFrame.pointToCoordinates (sigma x) j * frameVector M j a) =
    conj (∑ j, PhysicalFrame.pointToCoordinates x j * frameVector M j a.swap)
  rw [PhysicalFrame.pointToCoordinates_sigma]
  simp only [map_sum, map_mul, hf]

theorem frameEquiv_sigma (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) (x : Point) :
    frameEquiv M hD hM (sigma x) = sigma (frameEquiv M hD hM x) := by
  rw [frameEquiv_apply, frameEquiv_apply, solder_sigma M hD hr]

theorem frameEquiv_symm_sigma (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) (x : Point) :
    (frameEquiv M hD hM).symm (sigma x) = sigma ((frameEquiv M hD hM).symm x) := by
  apply (frameEquiv M hD hM).injective
  rw [LinearEquiv.apply_symm_apply, frameEquiv_sigma M hD hM hr,
    LinearEquiv.apply_symm_apply]

def realEquiv (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) :
    ↥hermitianSubspace ≃ₗ[ℝ] ↥hermitianSubspace where
  toFun x := ⟨frameEquiv M hD hM (x : Point), by
    apply (mem_hermitianSubspace _).mpr
    have h := frameEquiv_sigma M hD hM hr (x : Point)
    rw [(mem_hermitianSubspace _).mp x.property] at h
    exact h.symm⟩
  invFun x := ⟨(frameEquiv M hD hM).symm (x : Point), by
    apply (mem_hermitianSubspace _).mpr
    have h := frameEquiv_symm_sigma M hD hM hr (x : Point)
    rw [(mem_hermitianSubspace _).mp x.property] at h
    exact h.symm⟩
  left_inv x := by
    apply Subtype.ext
    exact (frameEquiv M hD hM).symm_apply_apply (x : Point)
  right_inv x := by
    apply Subtype.ext
    exact (frameEquiv M hD hM).apply_symm_apply (x : Point)
  map_add' x y := by
    apply Subtype.ext
    exact (frameEquiv M hD hM).map_add (x : Point) (y : Point)
  map_smul' c x := by
    apply Subtype.ext
    exact ((frameEquiv M hD hM).restrictScalars ℝ).map_smul c (x : Point)

def realBasis (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) :
    Basis (Fin 4) ℝ ↥hermitianSubspace :=
  PhysicalFrame.realFrameBasis.map (realEquiv M hD hM hr)

theorem realBasis_apply (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) (j : Fin 4) :
    (realBasis M hD hM hr j : Point) = frameVector M j := by
  rw [realBasis, Basis.map_apply]
  change frameEquiv M hD hM (PhysicalFrame.realFrameBasis j : Point) = frameVector M j
  rw [PhysicalFrame.realFrameBasis_apply, frameEquiv_on_seed]

def realPair (M : Matrix Index Index ℂ) (x y : ↥hermitianSubspace) : ℝ :=
  (pair M (x : Point) (y : Point)).re

theorem realPair_cast (M : Matrix Index Index ℂ) (hr : sigmaMatrix M = M)
    (x y : ↥hermitianSubspace) : (realPair M x y : ℂ) = pair M (x : Point) (y : Point) := by
  have h := pair_fixed M hr (x : Point) (y : Point)
    ((mem_hermitianSubspace _).mp x.property) ((mem_hermitianSubspace _).mp y.property)
  have hi : (pair M (x : Point) (y : Point)).im = 0 := by
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  apply Complex.ext
  · rfl
  · change 0 = (pair M (x : Point) (y : Point)).im
    exact hi.symm

theorem realBasis_gram (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (hr : sigmaMatrix M = M) (j k : Fin 4) :
    realPair M (realBasis M hD hM hr j) (realBasis M hD hM hr k) =
      if j = k then (if j = 0 then 1 else -1) else 0 := by
  unfold realPair
  rw [realBasis_apply, realBasis_apply, IndefiniteMetricFrame.frame_gram M hD hM]
  split_ifs <;> norm_num

end ProjectiveTwistorEinsteinGerms.RealMetricFrame
