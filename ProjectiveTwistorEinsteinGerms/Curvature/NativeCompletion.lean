module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeCommutator

/-!
# Direct full-vector finite completion and its faithful component system

Each field is an actual tensor equation. Individual nonlinear jets have only
the original innermost Bianchi equation. Arbitrary upper storage is irrelevant
to a finite completion; truncation can replace every higher tensor by zero.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent Spinor HighestCurvature OrderedCurvature

structure NativeAtOrder (r : ℕ) (Λ : ℂ) (Φ : Family) : Prop where
  algebraic : NativeAlgebraic (Φ r)
  ricci : ricciContraction (Φ r) = ricciTarget r Λ
  bianchi : nativeInnermost r (Φ r)
  commutator : NativeCommutatorAt r Φ

def NativeFiniteCompletion (N : ℕ) (Λ : ℂ) (Φ : Family) : Prop :=
  ∀ r, r ≤ N → NativeAtOrder r Λ Φ

theorem familyAtOrder_iff (F : RawFamily) (r : ℕ) (Λ : ℂ) :
    NativeAtOrder r Λ (familyOfRaw F) ↔ AtOrder r Λ F := by
  constructor
  · intro h
    exact ⟨(familyAlgebraic_iff F r).mp h.algebraic,
      (familyRicci_iff F r Λ).mp h.ricci,
      (familyInnermost_iff F r).mp h.bianchi,
      (familyCommutator_iff F r).mp h.commutator⟩
  · intro h
    exact ⟨(familyAlgebraic_iff F r).mpr h.algebraic,
      (familyRicci_iff F r Λ).mpr h.ricci,
      (familyInnermost_iff F r).mpr h.bianchi,
      (familyCommutator_iff F r).mpr h.commutator⟩

theorem nativeAtOrder_iff_raw (Φ : Family) (r : ℕ) (Λ : ℂ) :
    NativeAtOrder r Λ Φ ↔ AtOrder r Λ (rawOfFamily Φ) := by
  have h := familyAtOrder_iff (rawOfFamily Φ) r Λ
  rwa [familyOfRaw_rawOfFamily] at h

theorem nativeFinite_iff_raw (Φ : Family) (N : ℕ) (Λ : ℂ) :
    NativeFiniteCompletion N Λ Φ ↔ FiniteCompletion N Λ (rawOfFamily Φ) := by
  constructor
  · intro h r hr
    exact (nativeAtOrder_iff_raw Φ r Λ).mp (h r hr)
  · intro h r hr
    exact (nativeAtOrder_iff_raw Φ r Λ).mpr (h r hr)

theorem familyFinite_iff (F : RawFamily) (N : ℕ) (Λ : ℂ) :
    NativeFiniteCompletion N Λ (familyOfRaw F) ↔ FiniteCompletion N Λ F := by
  simpa only [rawOfFamily_familyOfRaw] using nativeFinite_iff_raw (familyOfRaw F) N Λ

theorem nativeFinite_congr {N : ℕ} {Λ : ℂ} {Φ Ψ : Family}
    (he : ∀ r, r ≤ N → Φ r = Ψ r) (h : NativeFiniteCompletion N Λ Φ) :
    NativeFiniteCompletion N Λ Ψ := by
  apply (nativeFinite_iff_raw Ψ N Λ).mpr
  exact finiteCompletion_congr ((sameThrough_family_iff N Φ Ψ).mpr he)
    ((nativeFinite_iff_raw Φ N Λ).mp h)

def truncateFamily (N : ℕ) (Φ : Family) : Family := fun r => if r ≤ N then Φ r else 0

theorem nativeFinite_truncate {N : ℕ} {Λ : ℂ} {Φ : Family}
    (h : NativeFiniteCompletion N Λ Φ) : NativeFiniteCompletion N Λ (truncateFamily N Φ) := by
  apply nativeFinite_congr _ h
  intro r hr
  simp only [truncateFamily, ite_eq_left hr]

theorem truncateFamily_above (N : ℕ) (Φ : Family) (r : ℕ) (hr : N < r) :
    truncateFamily N Φ r = 0 := by
  simp only [truncateFamily, ite_eq_right (Nat.not_le_of_lt hr)]

theorem native_attainable_difference_iff {r : ℕ} {Λ : ℂ} {Φ : Family}
    (hΦ : NativeFiniteCompletion r Λ Φ) (f : Form r) :
    (∃ Ψ : Family, NativeFiniteCompletion r Λ Ψ ∧
      (∀ k, k < r → Ψ k = Φ k) ∧ Ψ r - Φ r = f) ↔ NativeCompatible f := by
  have hF := (nativeFinite_iff_raw Φ r Λ).mp hΦ
  constructor
  · rintro ⟨Ψ, hΨ, hs, hf⟩
    apply (finite_attainable_tensor_difference_iff hF f).mp
    refine ⟨rawOfFamily Ψ, (nativeFinite_iff_raw Ψ r Λ).mp hΨ,
      (sameBelow_family_iff r Ψ Φ).mpr hs, ?_⟩
    exact (tensor_topDifference_family r Ψ Φ).trans hf
  · intro hf
    obtain ⟨G, hG, hs, ht⟩ := (finite_attainable_tensor_difference_iff hF f).mpr hf
    refine ⟨familyOfRaw G, (familyFinite_iff G r Λ).mpr hG, ?_, ?_⟩
    · apply (sameBelow_family_iff r (familyOfRaw G) Φ).mp
      simpa only [rawOfFamily_familyOfRaw] using hs
    · have he := tensor_topDifference_family r (familyOfRaw G) Φ
      rw [rawOfFamily_familyOfRaw] at he
      exact he.symm.trans ht

theorem native_existsUnique_free_difference {r : ℕ} {Λ : ℂ} {Φ Ψ : Family}
    (hΦ : NativeFiniteCompletion r Λ Φ) (hΨ : NativeFiniteCompletion r Λ Ψ)
    (hs : ∀ k, k < r → Φ k = Ψ k) :
    ∃! U : FreePlus ℂ r × FreeMinus ℂ r,
      tensor (ofInputs U.1 U.2) = Φ r - Ψ r := by
  have hF := (nativeFinite_iff_raw Φ r Λ).mp hΦ
  have hG := (nativeFinite_iff_raw Ψ r Λ).mp hΨ
  simpa only [tensor_topDifference_family] using
    finite_existsUnique_free_tensor_difference hF hG ((sameBelow_family_iff r Φ Ψ).mpr hs)

theorem native_free_inputs_with_readouts {r : ℕ} {Λ : ℂ} {Φ : Family}
    (hΦ : NativeFiniteCompletion r Λ Φ) (U : FreePlus ℂ r) (V : FreeMinus ℂ r) :
    ∃ Ψ : Family, NativeFiniteCompletion r Λ Ψ ∧ (∀ k, k < r → Ψ k = Φ k) ∧
      plusInput (components (Ψ r - Φ r)) = U ∧
      minusInput (components (Ψ r - Φ r)) = V := by
  obtain ⟨Ψ, hΨ, hs, ht⟩ := (native_attainable_difference_iff hΦ (tensor (ofInputs U V))).mpr
    (tensor_native (ofInputs_compatible U V))
  refine ⟨Ψ, hΨ, hs, ?_, ?_⟩
  · rw [ht, components_tensor, plusInput_ofInputs]
  · rw [ht, components_tensor, minusInput_ofInputs]

end ProjectiveTwistorEinsteinGerms.TensorCurvature
