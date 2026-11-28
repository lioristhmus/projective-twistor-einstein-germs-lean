module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingHermitianBound
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerFullTensor

open FixedTangent Spinor FullTensorHermitianNorm OriginalLeadingHermitianBound
open OriginalHorizontalHighestInsertion

abbrev OuterIndex (n m : ℕ) := Index × FullIndex n m
abbrev DoubleIndex (n m : ℕ) := Index × (Index × FullIndex n m)

/-- Full ordered-component readout of V* tensor the ORIGINAL mixed input. -/
def outerReadout (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    EuclideanSpace ℂ (OuterIndex n m) :=
  WithLp.toLp 2 (fun s => fullTensor n m (D s.1) s.2)

theorem outerReadout_injective (n m : ℕ) : Function.Injective (outerReadout n m) := by
  intro D E h
  funext a
  apply fullTensor_injective n m
  ext s
  exact congrArg (fun T : EuclideanSpace ℂ (OuterIndex n m) => T (a, s)) h

/-- J is literal regrouping by the source's insertion of one spinor of each
kind, including every derivative slot. No normalization factor is added. -/
def J (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1))
    (a b : Index) : MixedInput ℂ n m := basisInsertion b n m (D a)

def JReadout (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    EuclideanSpace ℂ (DoubleIndex n m) :=
  WithLp.toLp 2 (fun s => fullTensor n m (J n m D s.1 s.2.1) s.2.2)

def regroupEquiv (n m : ℕ) : DoubleIndex n m ≃ OuterIndex (n + 1) (m + 1) :=
  Equiv.prodCongr (Equiv.refl Index) (prefixEquiv n m)

def regroupIsometry (n m : ℕ) :
    EuclideanSpace ℂ (OuterIndex (n + 1) (m + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (DoubleIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regroupEquiv n m).symm

theorem regroup_outerReadout (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    regroupIsometry n m (outerReadout (n + 1) (m + 1) D) = JReadout n m D := by
  ext s
  exact (fullTensor_basisInsertion_apply s.2.1 n m (D s.1) s.2.2).symm

theorem JReadout_norm (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    ‖JReadout n m D‖ = ‖outerReadout (n + 1) (m + 1) D‖ := by
  rw [← regroup_outerReadout]
  exact (regroupIsometry n m).norm_map _

theorem JReadout_inner (n m : ℕ)
    (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inner ℂ (JReadout n m D) (JReadout n m E) =
      inner ℂ (outerReadout (n + 1) (m + 1) D) (outerReadout (n + 1) (m + 1) E) := by
  rw [← regroup_outerReadout, ← regroup_outerReadout]
  exact (regroupIsometry n m).inner_map_map _ _

def swapOuter (n m : ℕ) : DoubleIndex n m ≃ DoubleIndex n m where
  toFun s := (s.2.1, (s.1, s.2.2))
  invFun s := (s.2.1, (s.1, s.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def tau (n m : ℕ) : EuclideanSpace ℂ (DoubleIndex n m) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (DoubleIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapOuter n m)

theorem tau_apply (n m : ℕ) (T : EuclideanSpace ℂ (DoubleIndex n m))
    (a b : Index) (s : FullIndex n m) : tau n m T (a, (b, s)) = T (b, (a, s)) := rfl

theorem tau_involutive (n m : ℕ) (T : EuclideanSpace ℂ (DoubleIndex n m)) :
    tau n m (tau n m T) = T := by
  ext s
  rfl

theorem tau_selfadjoint (n m : ℕ) (T S : EuclideanSpace ℂ (DoubleIndex n m)) :
    inner ℂ (tau n m T) S = inner ℂ T (tau n m S) := by
  calc
    _ = inner ℂ (tau n m T) (tau n m (tau n m S)) := by rw [tau_involutive]
    _ = _ := (tau n m).inner_map_map _ _

/-- The source's unhalved Spencer alternation (1-tau)J. -/
def deltaReadout (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    EuclideanSpace ℂ (DoubleIndex n m) := JReadout n m D - tau n m (JReadout n m D)

theorem deltaReadout_apply (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1))
    (a b : Index) (s : FullIndex n m) :
    deltaReadout n m D (a, (b, s)) =
      fullTensor n m (basisInsertion b n m (D a) - basisInsertion a n m (D b)) s := by
  rw [map_sub]
  rfl

theorem deltaReadout_antisymmetric (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    tau n m (deltaReadout n m D) = -deltaReadout n m D := by
  simp only [deltaReadout, map_sub, tau_involutive, neg_sub]

theorem deltaReadout_pairing (n m : ℕ)
    (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inner ℂ (deltaReadout n m D) (deltaReadout n m E) =
      2 * (inner ℂ (outerReadout (n + 1) (m + 1) D) (outerReadout (n + 1) (m + 1) E) -
        inner ℂ (JReadout n m D) (tau n m (JReadout n m E))) := by
  simp only [deltaReadout, inner_sub_left, inner_sub_right]
  rw [tau_selfadjoint, (tau n m).inner_map_map]
  simp only [JReadout_inner]
  ring

theorem deltaReadout_norm_sq (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    ‖deltaReadout n m D‖ ^ 2 =
      2 * (‖outerReadout (n + 1) (m + 1) D‖ ^ 2 -
        (inner ℂ (JReadout n m D) (tau n m (JReadout n m D))).re) := by
  unfold deltaReadout
  rw [norm_sub_sq (𝕜 := ℂ)]
  simp only [(tau n m).norm_map, JReadout_norm]
  change ‖outerReadout (n + 1) (m + 1) D‖ ^ 2 -
    2 * (inner ℂ (JReadout n m D) (tau n m (JReadout n m D))).re +
    ‖outerReadout (n + 1) (m + 1) D‖ ^ 2 = _
  ring

theorem J_positive (r : ℕ) (D : Index → FreePlus ℂ (r + 1)) (a b : Index) :
    J (r + 4) r D a b = insertPlus b r (D a) := rfl

theorem J_negative (r : ℕ) (D : Index → FreeMinus ℂ (r + 1)) (a b : Index) :
    J r (r + 4) D a b = insertMinus b r (D a) := rfl

end ProjectiveTwistorEinsteinGerms.ActualSpencerFullTensor
end
