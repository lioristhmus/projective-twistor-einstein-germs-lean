module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerBounds
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedSpencerStep

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedSpencerRecursion

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OrderedSpencerLinear OrderedSpencerSource
open OrderedSpencerBounds OriginalOrderedSpencerStep
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal OriginalHorizontalHighestInsertion
open OriginalCandidateWeightedHomogeneity

theorem evaluate_wordDerivative_local {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : σ → A) (D : σ → Expansion σ) (δ : Derivation ℂ A A) (v : List σ)
    (hD : ∀ z ∈ v, evaluate f (D z) = δ (f z)) :
    evaluate f (wordDerivative D v) = δ (wordValue f v) := by
  revert hD
  induction v with
  | nil => intro hD; simp [wordDerivative, evaluate, wordValue]
  | cons z v ih =>
      intro hD
      have hz := hD z List.mem_cons_self
      have hv := ih (fun x hx => hD x (List.mem_cons_of_mem z hx))
      change evaluate f (multiply (D z) (word v) ++ multiply (atom z) (wordDerivative D v)) =
        δ (f z * wordValue f v)
      rw [evaluate_append, evaluate_multiply, evaluate_multiply, evaluate_word, evaluate_atom, hz, hv]
      simp only [Derivation.leibniz, smul_eq_mul]
      ring

/-- Matching is required only at factors of nonzero individual terms;
unused future ranks and zero-coefficient list entries impose no hypothesis. -/
theorem evaluate_derive_local {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : σ → A) (D : σ → Expansion σ) (δ : Derivation ℂ A A) (P : Expansion σ)
    (hD : ∀ t ∈ P, t.1 ≠ 0 → ∀ z ∈ t.2, evaluate f (D z) = δ (f z)) :
    evaluate f (derive D P) = δ (evaluate f P) := by
  revert hD
  induction P with
  | nil => intro hD; simp [derive, evaluate]
  | cons t P ih =>
      intro hD
      rcases t with ⟨c, v⟩
      have htail := ih (fun t ht hc => hD t (List.mem_cons_of_mem (c, v) ht) hc)
      change evaluate f (scale c (wordDerivative D v) ++ derive D P) =
        δ (c • wordValue f v + evaluate f P)
      rw [evaluate_append, evaluate_scale]
      by_cases hc : c = 0
      · subst c
        simpa only [zero_smul, zero_add] using htail
      · rw [evaluate_wordDerivative_local f D δ v
          (hD (c, v) List.mem_cons_self hc), htail, map_add]
        exact congrArg (fun x : A => x + δ (evaluate f P))
          (δ.toLinearMap.map_smul c (wordValue f v)).symm

abbrev Family := (a : Index) → (r : ℕ) → ProjectionRow r → RecordWords

def generator (R : Family) (a : Index) : RecordVariable → RecordWords
  | .inl _ => []
  | .inr ⟨j, q⟩ => leadingWord a j q ++ R a j q

def positiveSource (R : Family) (r : ℕ) (s : SourceCoordinates (r + 4) r) : RecordWords :=
  subtract (derive (generator R s.2.1) (R s.1 r ((0 : Fin 2), s.2.2)))
    (KWord s.1 s.2.1 r ((0 : Fin 2), s.2.2))

def negativeSource (R : Family) (r : ℕ) (s : SourceCoordinates r (r + 4)) : RecordWords :=
  subtract (derive (generator R s.2.1) (R s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1))))
    (KWord s.1 s.2.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))

def step (R : Family) (r : ℕ) (a : Index) (q : ProjectionRow (r + 1)) : RecordWords :=
  if q.1 = 0 then spencerWords (r + 4) r (positiveSource R r) (a, q.2)
  else spencerWords r (r + 4) (negativeSource R r) (a, (q.2.2, q.2.1))

def Weighted (R : Family) : Prop :=
  ∀ a r q, Homogeneous recordWeight (r + 3) (R a r q)

def Nonlinear (R : Family) : Prop := ∀ a r q, AtLeast 2 (R a r q)

def Correct (R : Family) (n : ℕ) : Prop :=
  ∀ a r q, r ≤ n → aggregate (R a r q) = QRecord a r q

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
      homogeneous_subtract (horizontal_weight R hR _ _ r _) (K_weight _ _ r _)) _
  · exact homogeneous_spencerWords _ _ _ _ _ (fun _ =>
      homogeneous_subtract (horizontal_weight R hR _ _ r _) (K_weight _ _ r _)) _

theorem step_nonlinear (R : Family) (hW : Weighted R) (hN : Nonlinear R) (r : ℕ) (a : Index)
    (q : ProjectionRow (r + 1)) : AtLeast 2 (step R r a q) := by
  have hS (b c : Index) (p : ProjectionRow r) :
      AtLeast 2 (subtract (derive (generator R c) (R b r p)) (KWord b c r p)) :=
    atLeast_append (horizontal_nonlinear R hW hN c b r p) (atLeast_scale _ (K_atLeast b c r p))
  unfold step
  split_ifs
  · exact spencer_atLeast _ _ 2 _ (fun _ => hS _ _ _) _
  · exact spencer_atLeast _ _ 2 _ (fun _ => hS _ _ _) _

theorem horizontal_correct (R : Family) (hW : Weighted R) (hN : Nonlinear R)
    (n : ℕ) (hC : Correct R n) (a b : Index) (q : ProjectionRow n) :
    aggregate (derive (generator R a) (R b n q)) = HRecord a (QRecord b n q) := by
  rw [← hC b n q (Nat.le_refl n)]
  apply evaluate_derive_local
  intro t ht hc z hz
  rcases z with u | ⟨j, p⟩
  · cases u
    change 0 = HRecord a cosmologicalVariable
    exact (HRecord_cosmologicalVariable a).symm
  · have hj := nonlinear_weight_strict_lower n (R b n q) (hW b n q) (hN b n q)
      t ht hc j p hz
    change aggregate (leadingWord a j p ++ R a j p) = HRecord a (originalRecordVariable j p)
    rw [show aggregate (leadingWord a j p ++ R a j p) =
      aggregate (leadingWord a j p) + aggregate (R a j p) from evaluate_append _ _ _,
      aggregate_leading, hC a j p (Nat.le_of_lt hj)]
    exact (HRecord_eq_leading_add_Q a j p).symm

theorem aggregate_spencer_congr (n m : ℕ) (P T : SourceCoordinates n m → RecordWords)
    (h : ∀ i, aggregate (P i) = aggregate (T i)) (k : OutputCoordinates (n + 1) (m + 1)) :
    aggregate (spencerWords n m P k) = aggregate (spencerWords n m T k) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [← evaluate_record, ← evaluate_record, evaluate_spencerWords, evaluate_spencerWords]
  apply congrArg (fun f => spencerLinear n m f k)
  funext i
  rw [evaluate_record, evaluate_record, h i]

theorem step_correct (R : Family) (hW : Weighted R) (hN : Nonlinear R)
    (n : ℕ) (hC : Correct R n) (a : Index) (q : ProjectionRow (n + 1)) :
    aggregate (step R n a q) = QRecord a (n + 1) q := by
  have hp (s : SourceCoordinates (n + 4) n) :
      aggregate (positiveSource R n s) = aggregate (plusSource n s) := by
    change evaluate MvPolynomial.X (subtract _ _) = evaluate MvPolynomial.X (subtract _ _)
    rw [evaluate_subtract, evaluate_subtract]
    apply congrArg (fun v : RecordPolynomial => v - aggregate (KWord s.1 s.2.1 n _))
    exact (horizontal_correct R hW hN n hC _ _ _).trans (aggregate_HQ _ _ n _).symm
  have hm (s : SourceCoordinates n (n + 4)) :
      aggregate (negativeSource R n s) = aggregate (minusSource n s) := by
    change evaluate MvPolynomial.X (subtract _ _) = evaluate MvPolynomial.X (subtract _ _)
    rw [evaluate_subtract, evaluate_subtract]
    apply congrArg (fun v : RecordPolynomial => v - aggregate (KWord s.1 s.2.1 n _))
    exact (horizontal_correct R hW hN n hC _ _ _).trans (aggregate_HQ _ _ n _).symm
  rcases q with ⟨c, k⟩
  fin_cases c
  · change aggregate (spencerWords (n + 4) n (positiveSource R n) (a, k)) = _
    exact (aggregate_spencer_congr _ _ _ _ hp _).trans (aggregate_plusStep n a k)
  · change aggregate (spencerWords n (n + 4) (negativeSource R n) (a, (k.2, k.1))) = _
    exact (aggregate_spencer_congr _ _ _ _ hm _).trans (aggregate_minusStep n a (k.2, k.1))

/-- Genuine finite-stage Nat recursion, initialized by Q0=0. Future entries
are empty lists; each next diagonal uses only this already constructed stage. -/
def stage : ℕ → Family
  | 0 => fun _ _ _ => []
  | n + 1 => fun a j q => if h : j = n + 1 then step (stage n) n a (h ▸ q) else stage n a j q

theorem stage_properties (n : ℕ) : Weighted (stage n) ∧ Nonlinear (stage n) ∧ Correct (stage n) n := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro a j q
        exact homogeneous_nil _ _
      · intro a j q
        exact atLeast_nil _
      · intro a j q hj
        have he : j = 0 := by omega
        subst j
        exact (QRecord_zero a q).symm
  | succ n ih =>
      obtain ⟨hW, hN, hC⟩ := ih
      refine ⟨?_, ?_, ?_⟩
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
      · intro a j q hj
        by_cases he : j = n + 1
        · subst j
          simpa only [stage, dite_true] using step_correct (stage n) hW hN n hC a q
        · have hle : j ≤ n := by omega
          simpa only [stage, dite_eq_right he] using hC a j q hle

def recursiveWord (a : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords := stage r a r q

theorem aggregate_recursive (a : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (recursiveWord a r q) = QRecord a r q :=
  (stage_properties r).2.2 a r q (Nat.le_refl r)

theorem recursive_weight (a : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (recursiveWord a r q) := (stage_properties r).1 a r q

theorem recursive_nonlinear (a : Index) (r : ℕ) (q : ProjectionRow r) :
    AtLeast 2 (recursiveWord a r q) := (stage_properties r).2.1 a r q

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

theorem aggregate_recursivePoint (a : Point) (r : ℕ) (q : ProjectionRow r) :
    aggregate (recursivePointWord a r q) = OriginalRecordPointHorizontal.QPoint a r q := by
  change evaluate MvPolynomial.X (finiteSum _) = _
  rw [evaluate_finiteSum]
  unfold OriginalRecordPointHorizontal.QPoint
  apply Finset.sum_congr rfl
  intro h _
  rw [evaluate_scale]
  change a h • aggregate (recursiveWord h r q) = _
  rw [aggregate_recursive]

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

end ProjectiveTwistorEinsteinGerms.OrderedSpencerRecursion
end
