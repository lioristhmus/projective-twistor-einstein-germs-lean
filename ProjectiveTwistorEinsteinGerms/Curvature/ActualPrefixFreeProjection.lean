module

public import ProjectiveTwistorEinsteinGerms.Spinor.NestedFreeProjection
public import ProjectiveTwistorEinsteinGerms.Curvature.HighestJet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualPrefixFreeProjection

open FixedTangent Spinor HighestSpinor HighestCurvature OrderZeroCurvature
open NestedFreeProjection

def slotConsEquiv (r : ℕ) : Option (Slots r) ≃ Slots (r + 1) where
  toFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr k) => .inr k
  invFun
    | .inl j => Fin.cases none (fun i => some (.inl i)) j
    | .inr k => some (.inr k)
  left_inv := by
    intro z
    cases z with
    | none => rfl
    | some z => cases z <;> rfl
  right_inv := by
    rintro (j | k)
    · exact Fin.cases rfl (fun _ => rfl) j
    · rfl

def derivativeConsEquiv (r : ℕ) : Option (Fin r) ≃ Fin (r + 1) where
  toFun | none => 0 | some i => i.succ
  invFun := Fin.cases none some
  left_inv := by intro z; cases z <;> rfl
  right_inv := by intro j; exact Fin.cases rfl (fun _ => rfl) j

def prefixArray {r : ℕ} (h : Index) (T : HighestSpinor.Array (r + 1)) : HighestSpinor.Array r := fun u p =>
  T (fun z => ((slotConsEquiv r).symm z).elim h.1 u)
    (fun z => ((derivativeConsEquiv r).symm z).elim h.2 p)

def prefixAverageArray {r : ℕ} (T : HighestSpinor.Array (r + 1)) : HighestSpinor.Array (r + 1) :=
  transport (slotConsEquiv r).symm (derivativeConsEquiv r).symm
    (prefixInnerAverage (transport (slotConsEquiv r) (derivativeConsEquiv r) T))

private theorem transport_back {ι κ ι' κ' : Type*} (e : ι ≃ ι') (f : κ ≃ κ')
    (T : BiArray ι' κ') : transport e.symm f.symm (transport e f T) = T := by
  funext u p
  apply congrArg₂ T
  · funext z
    simp only [Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  · funext z
    simp only [Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem prefixAverageArray_apply {r : ℕ} (T : HighestSpinor.Array (r + 1))
    (u : Slots (r + 1) → SpinIndex) (p : Fin (r + 1) → SpinIndex) :
    prefixAverageArray T u p =
      HighestSpinor.average (prefixArray (u (.inl 0), p 0) T)
        (fun z => u (slotConsEquiv r (some z))) (Fin.tail p) := by
  change prefixInnerAverage (transport (slotConsEquiv r) (derivativeConsEquiv r) T)
    (u ∘ slotConsEquiv r) (p ∘ derivativeConsEquiv r) = _
  rw [prefixInnerAverage_apply, average_eq_original r]
  rfl

theorem prefixAverage_coherence {r : ℕ} (T : HighestSpinor.Array (r + 1)) :
    HighestSpinor.average (prefixAverageArray T) = HighestSpinor.average T := by
  rw [← average_eq_original (r + 1), ← average_eq_original (r + 1)]
  unfold prefixAverageArray
  rw [average_transport, average_absorbs_prefix, average_transport]
  exact transport_back (slotConsEquiv r) (derivativeConsEquiv r) _

def prefixJet {r : ℕ} (h : Index) (J : Jet (r + 1)) : Jet r :=
  fun v => J (Fin.cons h v)

theorem plusArray_prefix {r : ℕ} (h : Index) (J : Jet (r + 1)) :
    plusArray (prefixJet h J) = prefixArray h (plusArray J) := by
  funext u p
  have hv : (fun i : Fin (r + 1) =>
      ((((slotConsEquiv r).symm (.inl i)).elim h.1 u),
        (((derivativeConsEquiv r).symm i).elim h.2 p))) =
      Fin.cons h (fun i : Fin r => (u (.inl i), p i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  unfold plusArray prefixJet prefixArray
  dsimp only
  rw [hv]
  rfl

theorem minusArray_prefix {r : ℕ} (h : Index) (J : Jet (r + 1)) :
    minusArray (prefixJet h J) = prefixArray (h.2, h.1) (minusArray J) := by
  funext u p
  have hv : (fun i : Fin (r + 1) =>
      ((((derivativeConsEquiv r).symm i).elim h.1 p),
        (((slotConsEquiv r).symm (.inl i)).elim h.2 u))) =
      Fin.cons h (fun i : Fin r => (p i, u (.inl i))) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  unfold minusArray prefixJet prefixArray
  dsimp only
  rw [hv]
  rfl

theorem plusInput_prefix_projection {r : ℕ} (J : Jet (r + 1)) :
    HighestSpinor.plusProjection (prefixAverageArray (plusArray J)) = plusInput J := by
  unfold plusInput HighestSpinor.plusProjection
  rw [prefixAverage_coherence]

theorem minusInput_prefix_projection {r : ℕ} (J : Jet (r + 1)) :
    HighestSpinor.minusProjection (prefixAverageArray (minusArray J)) = minusInput J := by
  unfold minusInput HighestSpinor.minusProjection HighestSpinor.plusProjection
  rw [prefixAverage_coherence]

end ProjectiveTwistorEinsteinGerms.ActualPrefixFreeProjection
end
