module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerBounds
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKWords

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedSpencerCore

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OrderedSpencerLinear OrderedSpencerSource
open OrderedSpencerBounds OriginalCandidateWeightedHomogeneity

/- Finite ordered recursion with the curvature-first, target-second K source.
The exact original QRecord aggregate/evaluation is proved separately.
No equality with the original raw LIST coefficients is asserted. -/

abbrev Family := (a : Index) → (r : ℕ) → ProjectionRow r → RecordWords

def generator (R : Family) (a : Index) : RecordVariable → RecordWords
  | .inl _ => []
  | .inr ⟨j, q⟩ => leadingWord a j q ++ R a j q

def positiveSource (R : Family) (r : ℕ) (s : SourceCoordinates (r + 4) r) : RecordWords :=
  subtract (derive (generator R s.2.1) (R s.1 r ((0 : Fin 2), s.2.2)))
    (NormalizedKWords.KWord s.1 s.2.1 r ((0 : Fin 2), s.2.2))

def negativeSource (R : Family) (r : ℕ) (s : SourceCoordinates r (r + 4)) : RecordWords :=
  subtract (derive (generator R s.2.1) (R s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1))))
    (NormalizedKWords.KWord s.1 s.2.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))

def step (R : Family) (r : ℕ) (a : Index) (q : ProjectionRow (r + 1)) : RecordWords :=
  if q.1 = 0 then spencerWords (r + 4) r (positiveSource R r) (a, q.2)
  else spencerWords r (r + 4) (negativeSource R r) (a, (q.2.2, q.2.1))

def Weighted (R : Family) : Prop :=
  ∀ a r q, Homogeneous recordWeight (r + 3) (R a r q)

def Nonlinear (R : Family) : Prop := ∀ a r q, AtLeast 2 (R a r q)

theorem generator_weight (R : Family) (hR : Weighted R) (a : Index) (z : RecordVariable) :
    Homogeneous recordWeight (recordWeight z + 1) (generator R a z) := by
  rcases z with u | ⟨j, q⟩
  · exact homogeneous_nil _ _
  · have h := homogeneous_append (leading_weight a j q) (hR a j q)
    change Homogeneous recordWeight (j + 2 + 1) (leadingWord a j q ++ R a j q)
    have he : j + 2 + 1 = j + 3 := by omega
    rw [he]
    exact h

theorem horizontal_weight (R : Family) (hR : Weighted R) (a b : Index) (r : ℕ)
    (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 4) (derive (generator R a) (R b r q)) := by
  have h := homogeneous_derive (generator R a) (generator_weight R hR a) (hR b r q)
  have he : r + 3 + 1 = r + 4 := by omega
  rwa [he] at h

theorem horizontal_nonlinear (R : Family) (hW : Weighted R) (hN : Nonlinear R)
    (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    AtLeast 2 (derive (generator R a) (R b r q)) := by
  apply derive_atLeast _ ?_ (hN b r q)
  intro z
  exact atLeast_of_positive_weight recordWeight (by
    have h := recordWeight_ge_two z
    omega) (generator_weight R hW a z)

theorem step_weight (R : Family) (hR : Weighted R) (r : ℕ) (a : Index)
    (q : ProjectionRow (r + 1)) : Homogeneous recordWeight (r + 1 + 3) (step R r a q) := by
  have he : r + 1 + 3 = r + 4 := by omega
  rw [he]
  unfold step
  split_ifs
  · exact homogeneous_spencerWords _ _ _ _ _ (fun _ =>
      homogeneous_subtract (horizontal_weight R hR _ _ r _) (NormalizedKWords.KWord_weight _ _ r _)) _
  · exact homogeneous_spencerWords _ _ _ _ _ (fun _ =>
      homogeneous_subtract (horizontal_weight R hR _ _ r _) (NormalizedKWords.KWord_weight _ _ r _)) _

private theorem normalized_K_atLeast (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    AtLeast 2 (NormalizedKWords.KWord a b r q) := by
  intro t ht hc
  have h := NormalizedKWords.KWord_term_length a b r q t ht hc
  omega

theorem step_nonlinear (R : Family) (hW : Weighted R) (hN : Nonlinear R) (r : ℕ) (a : Index)
    (q : ProjectionRow (r + 1)) : AtLeast 2 (step R r a q) := by
  have hS (b c : Index) (p : ProjectionRow r) :
      AtLeast 2 (subtract (derive (generator R c) (R b r p)) (NormalizedKWords.KWord b c r p)) :=
    atLeast_append (horizontal_nonlinear R hW hN c b r p) (atLeast_scale _ (normalized_K_atLeast b c r p))
  unfold step
  split_ifs
  · exact spencer_atLeast _ _ 2 _ (fun _ => hS _ _ _) _
  · exact spencer_atLeast _ _ 2 _ (fun _ => hS _ _ _) _

def stage : ℕ → Family
  | 0 => fun _ _ _ => []
  | n + 1 => fun a j q => if h : j = n + 1 then step (stage n) n a (h ▸ q) else stage n a j q

theorem stage_properties (n : ℕ) : Weighted (stage n) ∧ Nonlinear (stage n) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro a j q
        exact homogeneous_nil _ _
      · intro a j q
        exact atLeast_nil _
  | succ n ih =>
      obtain ⟨hW, hN⟩ := ih
      refine ⟨?_, ?_⟩
      · intro a j q
        by_cases hj : j = n + 1
        · subst j
          simpa only [stage, dite_true] using step_weight (stage n) hW n a q
        · simpa only [stage, dite_eq_right hj] using hW a j q
      · intro a j q
        by_cases hj : j = n + 1
        · subst j
          simpa only [stage, dite_true] using step_nonlinear (stage n) hW hN n a q
        · simpa only [stage, dite_eq_right hj] using hN a j q

def recursiveWord (a : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords := stage r a r q

theorem recursive_weight (a : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (recursiveWord a r q) := (stage_properties r).1 a r q

theorem recursive_nonlinear (a : Index) (r : ℕ) (q : ProjectionRow r) :
    AtLeast 2 (recursiveWord a r q) := (stage_properties r).2 a r q

theorem recursive_strict_lower (a : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ recursiveWord a r q) (hc : t.1 ≠ 0)
    (j : ℕ) (p : ProjectionRow j) (hz : (.inr ⟨j, p⟩ : RecordVariable) ∈ t.2) : j < r :=
  nonlinear_weight_strict_lower r _ (recursive_weight a r q) (recursive_nonlinear a r q)
    t ht hc j p hz

theorem recursive_valence (a : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ recursiveWord a r q) (hc : t.1 ≠ 0) :
    wordSpinValence t.2 + 4 * wordScalarCount t.2 = 2 * r + 6 := by
  have h := word_valence_identity t.2
  rw [recursive_weight a r q t ht hc] at h
  omega

theorem recursive_zero (a : Index) (q : ProjectionRow 0) : recursiveWord a 0 q = [] := rfl

theorem stage_diagonal (n j : ℕ) (a : Index) (q : ProjectionRow j) (hj : j ≤ n) :
    stage n a j q = recursiveWord a j q := by
  revert hj
  induction n with
  | zero =>
      intro hj
      have he : j = 0 := by omega
      subst j
      rfl
  | succ n ih =>
      intro hj
      by_cases he : j = n + 1
      · subst j
        rfl
      · have hle : j ≤ n := by omega
        change (if h : j = n + 1 then step (stage n) n a (h ▸ q) else stage n a j q) = _
        rw [dite_eq_right he]
        exact ih hle

def recursivePointWord (a : Point) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  finiteSum (fun h : Index => scale (a h) (recursiveWord h r q))

theorem recursivePoint_weight (a : Point) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (recursivePointWord a r q) :=
  homogeneous_finiteSum _ (fun h => homogeneous_scale _ (recursive_weight h r q))

theorem recursivePoint_nonlinear (a : Point) (r : ℕ) (q : ProjectionRow r) :
    AtLeast 2 (recursivePointWord a r q) :=
  atLeast_finiteSum _ (fun h => atLeast_scale _ (recursive_nonlinear h r q))

theorem recursivePoint_strict_lower (a : Point) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ recursivePointWord a r q) (hc : t.1 ≠ 0)
    (j : ℕ) (p : ProjectionRow j) (hz : (.inr ⟨j, p⟩ : RecordVariable) ∈ t.2) : j < r :=
  nonlinear_weight_strict_lower r _ (recursivePoint_weight a r q) (recursivePoint_nonlinear a r q)
    t ht hc j p hz

theorem recursivePoint_valence (a : Point) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ recursivePointWord a r q) (hc : t.1 ≠ 0) :
    wordSpinValence t.2 + 4 * wordScalarCount t.2 = 2 * r + 6 := by
  have h := word_valence_identity t.2
  rw [recursivePoint_weight a r q t ht hc] at h
  omega

end ProjectiveTwistorEinsteinGerms.NormalizedSpencerCore
end

