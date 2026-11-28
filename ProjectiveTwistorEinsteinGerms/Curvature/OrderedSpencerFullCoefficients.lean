module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedBinaryTensorCoefficient
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerLinear
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalSpencerDoubleReadout
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKFullCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedSpencerFullCoefficients

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient
open OrderedBinaryTensorCoefficient OrderedSpencerLinear OriginalUpperRowsTensorBridge
open ActualSpencerAdjoint ActualSpencerComplementaryInverse
open scoped BigOperators

private theorem moment_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P Q : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (P ++ Q) F = wordMoment P F + wordMoment Q F := by
  simp only [wordMoment, List.map_append, List.sum_append]

private theorem moment_flatMap {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (L : List ι) (P : ι → Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (L.flatMap P) F = (L.map (fun i => wordMoment (P i) F)).sum := by
  induction L with
  | nil => simp [wordMoment]
  | cons i L ih =>
      simp only [List.flatMap_cons, moment_append, List.map_cons, List.sum_cons, ih]

private theorem moment_scale {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (c : ℂ) (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (scale c P) F = c • wordMoment P F := by
  induction P with
  | nil => simp [wordMoment, scale]
  | cons t P ih =>
      change (c * t.1) • F t.2 + wordMoment (scale c P) F =
        c • (t.1 • F t.2 + wordMoment P F)
      rw [ih, smul_add, smul_smul]

private theorem moment_finiteSum {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module ℂ M]
    (P : ι → Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (finiteSum P) F = ∑ i, wordMoment (P i) F := by
  rw [finiteSum, moment_flatMap]
  exact Finset.sum_map_toList _ _

private theorem moment_indicator (P : Expansion RecordVariable) (w : List RecordVariable) :
    wordMoment P (fun u => if u = w then (1 : ℂ) else 0) = wordCoefficient P w := by
  simpa using wordMoment_basisRead (fun _ : Unit => w) P (fun _ => (1 : ℂ))

/-- EVERY linear observation of the complete ordered factor word commutes
with the original finite lift. F need not factor into variable evaluations;
positions, repeated labels and observations sensitive to factor order stay distinct. -/
theorem wordMoment_lift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (P : ι → Expansion RecordVariable) (F : List RecordVariable → ℂ) (k : κ) :
    wordMoment (lift L P k) F = L (fun i => wordMoment (P i) F) k := by
  unfold lift
  rw [moment_finiteSum]
  simp only [moment_scale, smul_eq_mul]
  exact (linear_coordinate_sum L _ k).symm

/-- Literal ordered word coefficients commute, without collecting input factors. -/
theorem wordCoefficient_lift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (P : ι → Expansion RecordVariable) (w : List RecordVariable) (k : κ) :
    wordCoefficient (lift L P k) w = L (fun i => wordCoefficient (P i) w) k := by
  simpa only [moment_indicator] using
    wordMoment_lift L P (fun u => if u = w then (1 : ℂ) else 0) k

/-- The EXISTING original full coefficient, independently read at each source
coordinate. No alternate multilinear or symmetrized coefficient is introduced. -/
def sourceCoefficient {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (a b : Index) : MixedInput ℂ n m :=
  orderedCoefficient z n m (fun k => P (a, b, k)) V

def outputCoefficient {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (a : Index) : MixedInput ℂ (n + 1) (m + 1) :=
  orderedCoefficient z (n + 1) (m + 1) (fun k => spencerWords n m P (a, k)) V

/-- Exact commutation on ALL independent full input occurrences, any arity,
any input types, any uncollected LIST source. The right side is original M J*
with its actual averages, rational factors and physical component ranks. -/
theorem outputCoefficient_actual {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a : Index) :
    outputCoefficient z n m P V a =
      MInput n m (JAdjointInput n m (doubleReadout n m (sourceCoefficient z n m P V))) a := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [outputCoefficient, orderedCoefficient_component_read]
  change wordMoment (lift (spencerLinear n m) P (a, (i, j))) (componentWordRead z V) = _
  rw [wordMoment_lift]
  have he : (fun s => wordMoment (P s) (componentWordRead z V)) =
      (fun s => mixedComponent ℂ n m s.2.2.1 s.2.2.2
        (sourceCoefficient z n m P V s.1 s.2.1)) := by
    funext s
    exact (orderedCoefficient_component_read z n m (fun k => P (s.1, s.2.1, k)) V
      s.2.2.1 s.2.2.2).symm
  exact (congrArg (fun f => spencerLinear n m f (a, (i, j))) he).trans
    (spencerLinear_actual n m (sourceCoefficient z n m P V) a (i, j))

private theorem mixedComponent_neg (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1))
    (T : MixedInput ℂ n m) :
    mixedComponent ℂ n m i j (-T) = -mixedComponent ℂ n m i j T := by
  have h : mixedComponent ℂ n m i j (-T) + mixedComponent ℂ n m i j T = 0 :=
    ((mixedComponent ℂ n m i j).map_add (-T) T).symm.trans
      ((congrArg (mixedComponent ℂ n m i j) (TensorProduct.neg_add_cancel T)).trans
        (mixedComponent ℂ n m i j).map_zero)
  linear_combination h

theorem sourceCoefficient_negate {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a b : Index) :
    sourceCoefficient z n m (fun s => negate (P s)) V a b =
      -sourceCoefficient z n m P V a b := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [mixedComponent_neg, sourceCoefficient, sourceCoefficient,
    orderedCoefficient_component_read, orderedCoefficient_component_read,
    negate, moment_scale, neg_one_smul]

/-- The negative K source appearing literally in the positive Spencer recursion. -/
def positiveCurvatureWords (r : ℕ) (s : SourceCoordinates (r + 4) r) :
    Expansion RecordVariable := negate (NormalizedKWords.KWord s.1 s.2.1 r (0, s.2.2))

/-- The same literal source in negative chirality, with physical input ranks swapped. -/
def negativeCurvatureWords (r : ℕ) (s : SourceCoordinates r (r + 4)) :
    Expansion RecordVariable :=
  negate (NormalizedKWords.KWord s.1 s.2.1 r (1, (s.2.2.2, s.2.2.1)))

theorem positive_curvature_source {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a b : Index) :
    sourceCoefficient z (r + 4) r (positiveCurvatureWords r) V a b =
      -NormalizedKFullCoefficient.plusCoefficient z a b r V := by
  exact sourceCoefficient_negate z (r + 4) r
    (fun s => NormalizedKWords.KWord s.1 s.2.1 r (0, s.2.2)) V a b

theorem negative_curvature_source {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a b : Index) :
    sourceCoefficient z r (r + 4) (negativeCurvatureWords r) V a b =
      -NormalizedKFullCoefficient.minusCoefficient z a b r V := by
  exact sourceCoefficient_negate z r (r + 4)
    (fun s => NormalizedKWords.KWord s.1 s.2.1 r (1, (s.2.2.2, s.2.2.1))) V a b

/-- The actual ordered coefficient of the curvature Spencer word lift is EXACTLY
M J* (-K), for every arity/type word and all independent full tensor inputs. -/
theorem positive_curvature_output {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a : Index) :
    outputCoefficient z (r + 4) r (positiveCurvatureWords r) V a =
      MInput (r + 4) r (JAdjointInput (r + 4) r (doubleReadout (r + 4) r
        (fun b c => -NormalizedKFullCoefficient.plusCoefficient z b c r V))) a := by
  rw [outputCoefficient_actual]
  have h : sourceCoefficient z (r + 4) r (positiveCurvatureWords r) V =
      (fun b c => -NormalizedKFullCoefficient.plusCoefficient z b c r V) := by
    funext b c
    exact positive_curvature_source z r V b c
  rw [h]

theorem negative_curvature_output {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (a : Index) :
    outputCoefficient z r (r + 4) (negativeCurvatureWords r) V a =
      MInput r (r + 4) (JAdjointInput r (r + 4) (doubleReadout r (r + 4)
        (fun b c => -NormalizedKFullCoefficient.minusCoefficient z b c r V))) a := by
  rw [outputCoefficient_actual]
  have h : sourceCoefficient z r (r + 4) (negativeCurvatureWords r) V =
      (fun b c => -NormalizedKFullCoefficient.minusCoefficient z b c r V) := by
    funext b c
    exact negative_curvature_source z r V b c
  rw [h]

end ProjectiveTwistorEinsteinGerms.OrderedSpencerFullCoefficients
end
