module

public import ProjectiveTwistorEinsteinGerms.Formal.FiniteCovariantTensor
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalTensorTimeDerivative

open FormalFiniteCovariantTensor
open scoped BigOperators

variable {σ S : Type*} [DecidableEq σ] [CommRing S]

/-- Finite-product Leibniz rule, retaining the empty product and zero factors. -/
theorem derivative_prod (s : Finset σ) (f : σ → PowerSeries S) :
    PowerSeries.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * PowerSeries.derivative (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,PowerSeries.derivative_one,Finset.sum_empty]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,
        Finset.sum_insert ha,Finset.erase_insert ha,Finset.mul_sum]
      have htail :
          (∑ i ∈ s, f a * ((∏ j ∈ s.erase i, f j) * PowerSeries.derivative (f i))) =
            ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j) *
              PowerSeries.derivative (f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
        have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_erase.mp h).2
        rw [Finset.erase_insert_of_ne hai,Finset.prod_insert hnot]
        ring
      rw [htail]
      ring

variable {ι : Type*} [Fintype σ] [Fintype ι]

/-- Formal time derivative of the full finite-slot component pullback. -/
theorem derivative_transform (M : ι → ι → PowerSeries S)
    (T : (σ → ι) → PowerSeries S) (v : σ → ι) :
    PowerSeries.derivative (transform M T v) =
      transform M (fun w => PowerSeries.derivative (T w)) v +
        frameDerivative M (fun i j => PowerSeries.derivative (M i j)) T v := by
  have hterms (w : σ → ι) :
      PowerSeries.derivative ((∏ s : σ, M (v s) (w s)) * T w) =
        (∏ s : σ, M (v s) (w s)) * PowerSeries.derivative (T w) +
          ∑ s : σ, ((∏ t ∈ Finset.univ.erase s, M (v t) (w t)) *
            PowerSeries.derivative (M (v s) (w s))) * T w := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_prod,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  unfold transform frameDerivative
  rw [map_sum]
  simp_rw [hterms]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- The parallel-frame equation converts all frame derivatives into the full
negative covariant connection insertion. Actual g/P must supply hM separately. -/
theorem derivative_transform_parallel (Γ M : ι → ι → PowerSeries S)
    (T : (σ → ι) → PowerSeries S)
    (hM : ∀ i j, PowerSeries.derivative (M i j) = parallelFrameDerivative Γ M i j)
    (v : σ → ι) :
    PowerSeries.derivative (transform M T v) =
      transform M (fun w => PowerSeries.derivative (T w) - connectionAction Γ T w) v := by
  have hDM : (fun i j => PowerSeries.derivative (M i j)) = parallelFrameDerivative Γ M :=
    funext (fun i => funext (hM i))
  rw [derivative_transform,hDM,frameDerivative_parallel]
  calc
    _ = transform M ((fun w => PowerSeries.derivative (T w)) - connectionAction Γ T) v := by
      simpa only [sub_eq_add_neg] using
        (transform_sub M (fun w => PowerSeries.derivative (T w)) (connectionAction Γ T) v).symm
    _ = _ := rfl

end ProjectiveTwistorEinsteinGerms.FormalTensorTimeDerivative
