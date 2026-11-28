module

public import ProjectiveTwistorEinsteinGerms.Curvature.LorentzWavePair
public import Mathlib.Analysis.Real.Sqrt

/-!
# Actual Hermitian physical frame for the original eta

The time vector is the normalized diagonal sum, not the spin component 00.
All original Point/Pi norms stay in place; no isometry is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PhysicalFrame

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate Module
open scoped BigOperators

def halfRoot : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem halfRoot_sq : halfRoot ^ 2 = (1 / 2 : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)))
  unfold halfRoot
  rw [inv_pow, hs]
  norm_num

theorem halfRoot_conj : conj halfRoot = halfRoot := by simp [halfRoot]

def rawFrame (j : Fin 4) (a : Index) : ℂ :=
  if j = 0 then (if a = (0, 0) then 1 else if a = (1, 1) then 1 else 0)
  else if j = 1 then (if a = (0, 1) then 1 else if a = (1, 0) then 1 else 0)
  else if j = 2 then (if a = (0, 1) then Complex.I else if a = (1, 0) then -Complex.I else 0)
  else (if a = (0, 0) then 1 else if a = (1, 1) then -1 else 0)

def frame (j : Fin 4) : Point := fun a => halfRoot * rawFrame j a

def etaPair (v w : Point) : ℂ := ∑ a, ∑ b, FixedTangent.metric a b * v a * w b

theorem etaPair_scale (c d : ℂ) (v w : Point) :
    etaPair (fun a => c * v a) (fun a => d * w a) = c * d * etaPair v w := by
  unfold etaPair
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem rawFrame_gram (j k : Fin 4) :
    etaPair (rawFrame j) (rawFrame k) = if j = k then (if j = 0 then 2 else -2) else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [etaPair, rawFrame, Fintype.sum_prod_type, Fin.sum_univ_two,
      FixedTangent.metric, epsilonLower, Complex.I_sq]

theorem frame_gram (j k : Fin 4) :
    etaPair (frame j) (frame k) = if j = k then (if j = 0 then 1 else -1) else 0 := by
  unfold frame
  rw [etaPair_scale, ← pow_two, halfRoot_sq, rawFrame_gram]
  by_cases h : j = k
  · subst k
    by_cases hj : j = 0 <;> norm_num [hj]
  · simp [h]

theorem frame_sigma (j : Fin 4) : sigma (frame j) = frame j := by
  funext a
  rcases a with ⟨a, a'⟩
  fin_cases j <;> fin_cases a <;> fin_cases a' <;>
    norm_num [sigma, frame, rawFrame, halfRoot_conj]

def coordinatesToPoint (y : Fin 4 → ℂ) : Point := fun a => ∑ j, y j * frame j a

def pointToCoordinates (x : Point) (j : Fin 4) : ℂ :=
  if j = 0 then halfRoot * (x (0, 0) + x (1, 1))
  else if j = 1 then halfRoot * (x (0, 1) + x (1, 0))
  else if j = 2 then -Complex.I * halfRoot * (x (0, 1) - x (1, 0))
  else halfRoot * (x (0, 0) - x (1, 1))

theorem coordinates_left_inverse (y : Fin 4 → ℂ) :
    pointToCoordinates (coordinatesToPoint y) = y := by
  funext j
  fin_cases j <;>
    norm_num [pointToCoordinates, coordinatesToPoint, frame, rawFrame, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [halfRoot_sq, Complex.I_sq] <;> ring

theorem coordinates_right_inverse (x : Point) :
    coordinatesToPoint (pointToCoordinates x) = x := by
  funext a
  rcases a with ⟨a, a'⟩
  fin_cases a <;> fin_cases a' <;>
    norm_num [pointToCoordinates, coordinatesToPoint, frame, rawFrame, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [halfRoot_sq, Complex.I_sq] <;> ring

def complexFrameEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Point where
  toFun := coordinatesToPoint
  invFun := pointToCoordinates
  left_inv := coordinates_left_inverse
  right_inv := coordinates_right_inverse
  map_add' x y := by
    funext a
    simp only [coordinatesToPoint, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    funext a
    simp only [coordinatesToPoint, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

def complexFrameBasis : Basis (Fin 4) ℂ Point := Basis.ofEquivFun complexFrameEquiv.symm

theorem complexFrameBasis_apply (j : Fin 4) : complexFrameBasis j = frame j := by
  change (Basis.ofEquivFun complexFrameEquiv.symm : Fin 4 → Point) j = frame j
  rw [Basis.coe_ofEquivFun]
  change coordinatesToPoint (Pi.single j 1) = frame j
  funext a
  fin_cases j <;> norm_num [coordinatesToPoint, Pi.single_apply, Fin.sum_univ_succ]

theorem coordinates_sigma (y : Fin 4 → ℂ) :
    sigma (coordinatesToPoint y) = coordinatesToPoint (fun j => conj (y j)) := by
  funext a
  have hf (j : Fin 4) : conj (frame j a.swap) = frame j a := congrFun (frame_sigma j) a
  unfold sigma coordinatesToPoint
  simp only [map_sum, map_mul, hf]

theorem pointToCoordinates_sigma (x : Point) :
    pointToCoordinates (sigma x) = fun j => conj (pointToCoordinates x j) := by
  apply complexFrameEquiv.injective
  change coordinatesToPoint (pointToCoordinates (sigma x)) =
    coordinatesToPoint (fun j => conj (pointToCoordinates x j))
  rw [coordinates_right_inverse, ← coordinates_sigma, coordinates_right_inverse]

theorem real_coordinates_cast (x : Point) (hx : sigma x = x) (j : Fin 4) :
    ((pointToCoordinates x j).re : ℂ) = pointToCoordinates x j := by
  have h := congrFun (pointToCoordinates_sigma x) j
  rw [hx] at h
  have hz : (pointToCoordinates x j).im = 0 := by
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  apply Complex.ext
  · rfl
  · change 0 = (pointToCoordinates x j).im
    exact hz.symm

def realFrameEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ↥hermitianSubspace where
  toFun y := ⟨coordinatesToPoint (fun j => (y j : ℂ)), by
    apply (mem_hermitianSubspace _).mpr
    simp only [coordinates_sigma, Complex.conj_ofReal]⟩
  invFun x := fun j => (pointToCoordinates (x : Point) j).re
  left_inv y := by
    funext j
    change (pointToCoordinates (coordinatesToPoint (fun j => (y j : ℂ))) j).re = y j
    rw [coordinates_left_inverse]
    rfl
  right_inv x := by
    apply Subtype.ext
    change coordinatesToPoint (fun j => ((pointToCoordinates (x : Point) j).re : ℂ)) = (x : Point)
    have he : (fun j => ((pointToCoordinates (x : Point) j).re : ℂ)) = pointToCoordinates (x : Point) := by
      funext j
      exact real_coordinates_cast (x : Point) ((mem_hermitianSubspace _).mp x.property) j
    rw [he, coordinates_right_inverse]
  map_add' x y := by
    apply Subtype.ext
    funext a
    change (∑ j, ((x j + y j : ℝ) : ℂ) * frame j a) =
      (∑ j, (x j : ℂ) * frame j a) + ∑ j, (y j : ℂ) * frame j a
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    apply Subtype.ext
    funext a
    change (∑ j, ((c * y j : ℝ) : ℂ) * frame j a) =
      (c : ℂ) * ∑ j, (y j : ℂ) * frame j a
    simp only [Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

def realFrameBasis : Basis (Fin 4) ℝ ↥hermitianSubspace := Basis.ofEquivFun realFrameEquiv.symm

theorem realFrameBasis_apply (j : Fin 4) : (realFrameBasis j : Point) = frame j := by
  change ((Basis.ofEquivFun realFrameEquiv.symm : Fin 4 → ↥hermitianSubspace) j : Point) = frame j
  rw [Basis.coe_ofEquivFun]
  change coordinatesToPoint (fun i => (((Pi.single j (1 : ℝ) : Fin 4 → ℝ) i : ℝ) : ℂ)) = frame j
  funext a
  fin_cases j <;> norm_num [coordinatesToPoint, Pi.single_apply, Fin.sum_univ_succ]

end ProjectiveTwistorEinsteinGerms.PhysicalFrame
