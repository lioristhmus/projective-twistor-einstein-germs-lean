module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedSpencerBounds

open FixedTangent Spinor HighestCurvature OrderZeroCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OrderedSpencerSource OrderedSpencerLinear
open OriginalCandidateWeightedHomogeneity

def AtLeast {σ : Type*} (n : ℕ) (P : Expansion σ) : Prop :=
  ∀ t ∈ P, t.1 ≠ 0 → n ≤ t.2.length

theorem atLeast_nil {σ : Type*} (n : ℕ) : AtLeast n ([] : Expansion σ) := by
  intro t ht
  cases ht

theorem atLeast_word {σ : Type*} (v : List σ) : AtLeast v.length (word v) := by
  intro t ht _
  have he : t = (1, v) := by simpa only [word, List.mem_singleton] using ht
  subst t
  exact Nat.le_refl _

theorem atLeast_append {σ : Type*} {n : ℕ} {P Q : Expansion σ}
    (hP : AtLeast n P) (hQ : AtLeast n Q) : AtLeast n (P ++ Q) := by
  intro t ht hn
  rcases List.mem_append.mp ht with h | h
  · exact hP t h hn
  · exact hQ t h hn

theorem atLeast_scale {σ : Type*} {n : ℕ} (c : ℂ) {P : Expansion σ}
    (hP : AtLeast n P) : AtLeast n (scale c P) := by
  intro t ht hn
  obtain ⟨⟨d, v⟩, hd, rfl⟩ := List.mem_map.mp ht
  exact hP (d, v) hd (mul_ne_zero_iff.mp hn).2

theorem atLeast_multiply {σ : Type*} {n m : ℕ} {P Q : Expansion σ}
    (hP : AtLeast n P) (hQ : AtLeast m Q) : AtLeast (n + m) (multiply P Q) := by
  intro t ht hn
  obtain ⟨⟨c, u⟩, hc, hr⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨d, v⟩, hd, rfl⟩ := List.mem_map.mp hr
  have hp := hP (c, u) hc (mul_ne_zero_iff.mp hn).1
  have hq := hQ (d, v) hd (mul_ne_zero_iff.mp hn).2
  simpa only [List.length_append] using Nat.add_le_add hp hq

theorem atLeast_finiteSum {ι σ : Type*} [Fintype ι] {n : ℕ}
    (P : ι → Expansion σ) (hP : ∀ i, AtLeast n (P i)) : AtLeast n (finiteSum P) := by
  intro t ht hn
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  exact hP i t hi hn

theorem atLeast_of_positive_weight {σ : Type*} (w : σ → ℕ) {n : ℕ}
    (hn : 0 < n) {P : Expansion σ} (hP : Homogeneous w n P) : AtLeast 1 P := by
  intro t ht hc
  have hw := hP t ht hc
  by_cases he : t.2 = []
  · rw [he] at hw
    change 0 = n at hw
    omega
  · exact List.length_pos_iff.mpr he

theorem atLeast_coefficient (r n : ℕ) (J : JetWords r)
    (hJ : ∀ v a b c d, AtLeast n (J v a b c d)) (row : Row r) :
    AtLeast n (coefficientWord r J row) := by
  apply atLeast_finiteSum
  intro v
  apply atLeast_finiteSum
  intro a
  apply atLeast_finiteSum
  intro b
  apply atLeast_finiteSum
  intro c
  apply atLeast_finiteSum
  intro d
  exact atLeast_scale _ (hJ v a b c d)

theorem candidate_atLeast (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    AtLeast 1 (candidateWord r v a b c d) :=
  atLeast_of_positive_weight recordWeight (by omega) (candidate_weight r v a b c d)

theorem raised_atLeast (a b c e : Index) : AtLeast 1 (raisedWord a b c e) :=
  atLeast_of_positive_weight recordWeight (by omega) (raised_weight a b c e)

theorem action_atLeast (r : ℕ) (a b : Index) (v : Fin r → Index) (c d e f : Index) :
    AtLeast 2 (actionWord r a b v c d e f) := by
  apply atLeast_append
  · exact atLeast_finiteSum _ (fun _ => atLeast_finiteSum _ (fun _ =>
      atLeast_multiply (raised_atLeast _ _ _ _) (candidate_atLeast r _ _ _ _ _)))
  · exact atLeast_finiteSum _ (fun _ => atLeast_finiteSum _ (fun _ =>
      atLeast_multiply (raised_atLeast _ _ _ _) (candidate_atLeast r _ _ _ _ _)))

/-- The actual all-slot curvature K has no constant or singleton ordered
term before collection; Lambda is counted as its own factor. -/
theorem K_atLeast (a b : Index) (r : ℕ) (q : ProjectionRow r) : AtLeast 2 (KWord a b r q) :=
  atLeast_coefficient r 2 _ (action_atLeast r a b) _

theorem wordDerivative_atLeast {σ : Type*} (D : σ → Expansion σ)
    (hD : ∀ z, AtLeast 1 (D z)) (v : List σ) :
    AtLeast v.length (wordDerivative D v) := by
  induction v with
  | nil => exact atLeast_nil _
  | cons z v ih =>
      have hl := atLeast_multiply (hD z) (atLeast_word v)
      have hr := atLeast_multiply (atLeast_word [z]) ih
      change AtLeast (1 + v.length) (multiply (word [z]) (wordDerivative D v)) at hr
      have he : 1 + v.length = (z :: v).length := by simp [Nat.add_comm]
      rw [he] at hl hr
      exact atLeast_append hl hr

theorem derive_atLeast {σ : Type*} (D : σ → Expansion σ)
    (hD : ∀ z, AtLeast 1 (D z)) {n : ℕ} {P : Expansion σ}
    (hP : AtLeast n P) : AtLeast n (derive D P) := by
  intro t ht hn
  obtain ⟨⟨c, v⟩, hp, hr⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨d, u⟩, hd, rfl⟩ := List.mem_map.mp hr
  exact (hP (c, v) hp (mul_ne_zero_iff.mp hn).1).trans
    (wordDerivative_atLeast D hD v (d, u) hd (mul_ne_zero_iff.mp hn).2)

theorem spencer_atLeast {σ : Type*} (n m d : ℕ)
    (P : SourceCoordinates n m → Expansion σ) (hP : ∀ i, AtLeast d (P i))
    (k : OutputCoordinates (n + 1) (m + 1)) : AtLeast d (spencerWords n m P k) := by
  intro t ht hn
  exact property_lift (spencerLinear n m) P (fun v => d ≤ v.length) hP k t ht hn

theorem wordWeight_member {σ : Type*} (w : σ → ℕ) (v : List σ) (z : σ) (hz : z ∈ v) :
    w z ≤ wordWeight w v := by
  induction v with
  | nil => cases hz
  | cons x v ih =>
      rcases List.mem_cons.mp hz with h | h
      · subst z
        exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)

theorem recordWeight_ge_two (z : RecordVariable) : 2 ≤ recordWeight z := by
  rcases z with u | ⟨r, q⟩
  · exact Nat.le_refl 2
  · change 2 ≤ r + 2
    omega

theorem nonempty_weight (v : List RecordVariable) (hv : v ≠ []) :
    2 ≤ wordWeight recordWeight v := by
  cases v with
  | nil => exact False.elim (hv rfl)
  | cons z v => exact (recordWeight_ge_two z).trans (Nat.le_add_right _ _)

theorem member_weight_with_other (v : List RecordVariable) (hlen : 2 ≤ v.length)
    (z : RecordVariable) (hz : z ∈ v) : recordWeight z + 2 ≤ wordWeight recordWeight v := by
  cases v with
  | nil => cases hz
  | cons x v =>
      rcases List.mem_cons.mp hz with h | h
      · subst z
        have hv : v ≠ [] := by intro he; simp [he] at hlen
        have hw := nonempty_weight v hv
        change recordWeight x + 2 ≤ recordWeight x + wordWeight recordWeight v
        omega
      · have hw := wordWeight_member recordWeight v z h
        have hx := recordWeight_ge_two x
        change recordWeight z + 2 ≤ recordWeight x + wordWeight recordWeight v
        omega

/-- Weight plus genuinely nonlinear ordered support implies the strict
record-order gate needed by a recursive Q_r presentation. -/
theorem nonlinear_weight_strict_lower (r : ℕ) (P : RecordWords)
    (hweight : Homogeneous recordWeight (r + 3) P) (hnonlinear : AtLeast 2 P)
    (t : ℂ × List RecordVariable) (ht : t ∈ P) (hc : t.1 ≠ 0)
    (j : ℕ) (q : ProjectionRow j) (hz : (.inr ⟨j, q⟩ : RecordVariable) ∈ t.2) : j < r := by
  have hw := member_weight_with_other t.2 (hnonlinear t ht hc) (.inr ⟨j, q⟩) hz
  rw [hweight t ht hc] at hw
  change (j + 2) + 2 ≤ r + 3 at hw
  omega

/-- Applied to the literal all-slot K: every input order is <=r, without
using nonzero coefficients of its aggregated commutative polynomial. -/
theorem K_record_order (a b : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ KWord a b r q) (hc : t.1 ≠ 0)
    (j : ℕ) (p : ProjectionRow j) (hz : (.inr ⟨j, p⟩ : RecordVariable) ∈ t.2) : j ≤ r := by
  have hw := member_weight_with_other t.2 (K_atLeast a b r q t ht hc) (.inr ⟨j, p⟩) hz
  rw [K_weight a b r q t ht hc] at hw
  change (j + 2) + 2 ≤ r + 4 at hw
  omega

end ProjectiveTwistorEinsteinGerms.OrderedSpencerBounds
end
