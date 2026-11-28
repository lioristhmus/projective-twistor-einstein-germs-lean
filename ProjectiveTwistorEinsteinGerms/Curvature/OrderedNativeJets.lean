module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteNativeVariation

/-!
# Original derivative-slot order in actual native first variations

The List is read from the actual Fin r derivative slots, starting at zero.
The four curvature slots are unchanged. No permutation symmetry of nonlinear
native covariant jets is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedNativeJets

open FixedTangent PlaneWaves CoordinateCovariantJets NativeJetVariation OrderedWaveJets
open FiniteWaveFamily (Parameters)
open FiniteWaveGeometry

def coordinateWord {r : ℕ} (v : Slots r → Index) : List Index :=
  List.ofFn (fun i : Fin r => v (.inl i))

def curvatureSlots {r : ℕ} (v : Slots r → Index) : Slots 0 → Index :=
  Sum.elim Fin.elim0 (fun j => v (.inr j))

theorem curvatureSlots_zero (v : Slots 0 → Index) : curvatureSlots v = v := by
  funext s
  cases s with
  | inl i => exact Fin.elim0 i
  | inr j => rfl

theorem curvatureSlots_tail {r : ℕ} (v : Slots (r + 1) → Index) :
    curvatureSlots (tail v) = curvatureSlots v := rfl

theorem coordinateWord_cons {r : ℕ} (v : Slots (r + 1) → Index) :
    coordinateWord v = v (.inl 0) :: coordinateWord (tail v) := by
  simp only [coordinateWord, List.ofFn_succ]
  rfl

theorem partialJet_eq_orderedPartial (F : Field 0) (r : ℕ) (x : Point) (v : Slots r → Index) :
    partialJet F r x v = orderedPartial (coordinateWord v) (fun y => F y (curvatureSlots v)) x := by
  induction r generalizing x with
  | zero => simp only [partialJet, coordinateWord, List.ofFn_zero, orderedPartial, curvatureSlots_zero]
  | succ r ih =>
      change coordPartial (v (.inl 0)) (fun y => partialJet F r y (tail v)) x = _
      simp only [ih, curvatureSlots_tail, coordinateWord_cons, orderedPartial_cons]

theorem deriv_finite_native_ordered {ι : Type*} [Fintype ι]
    (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) (direction : Parameters ι)
    (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun t : ℂ => nativeJet
      (metricField amplitude τ k p (parameterLine direction t))
      (inverseField amplitude τ k p (parameterLine direction t)) r x v) 0 =
    orderedPartial (coordinateWord v) (fun y => deriv (fun t : ℂ =>
      WaveMetricGeometry.weyl
        (metricField amplitude τ k p (parameterLine direction t))
        (inverseField amplitude τ k p (parameterLine direction t)) y
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) 0) x := by
  rw [FiniteNativeVariation.deriv_nativeJet_line_zero, partialJet_eq_orderedPartial]
  rfl

end ProjectiveTwistorEinsteinGerms.OrderedNativeJets
