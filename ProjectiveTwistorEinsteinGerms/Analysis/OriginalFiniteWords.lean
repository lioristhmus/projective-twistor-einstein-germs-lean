module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteStepDomains
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFlowInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinInvolution
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteWords

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open ActualGroupedAnalyticRecordSpace FullSpinRecordCompatibility
open OriginalJointRecordSeries OriginalRecordInvolution OriginalFormalInvolution
open OriginalFlowInvolution OriginalSpinInvolution OriginalFiniteStepDomains
open scoped ComplexConjugate

/-- Instructions retain the full Spin label and the actual complex flow parameters. -/
inductive Instruction where
  | horizontal (a : EuclideanSpace ℂ Index) (z : ℂ)
  | spin (g : Spin)

def Allowed (B A time : ℝ) : Instruction → Prop
  | .horizontal a z => ‖a‖ ≤ A ∧ ‖z‖ < time
  | .spin g => EntriesBound g B

def WordBounded (B A time : ℝ) {n : ℕ} (w : Fin n → Instruction) : Prop :=
  ∀ i, Allowed B A time (w i)

theorem allowed_mono {B A s t : ℝ} (hst : s ≤ t) (i : Instruction)
    (hi : Allowed B A s i) : Allowed B A t i := by
  cases i with
  | horizontal a z => exact ⟨hi.1,hi.2.trans_le hst⟩
  | spin g => exact hi

theorem head_allowed {B A s t : ℝ} {n : ℕ} (w : Fin (n+1) → Instruction)
    (hw : WordBounded B A (min s t) w) : Allowed B A s (w 0) :=
  allowed_mono (min_le_left s t) (w 0) (hw 0)

theorem tail_bounded {B A s t : ℝ} {n : ℕ} (w : Fin (n+1) → Instruction)
    (hw : WordBounded B A (min s t) w) : WordBounded B A t (Fin.tail w) :=
  fun i => allowed_mono (min_le_right s t) (w i.succ) (hw i.succ)

/-- No arbitrary extension is chosen outside the certified Spin/time domain. -/
def evalStep {B A M R : ℝ} (d : StepDomain B A M R) :
    (i : Instruction) → Allowed B A d.time i → Record R → Record d.radius
  | .horizontal a z, _, X => jointSum R d.radius ((X,a),z)
  | .spin g, hg, X => spinMap d g hg X

theorem evalStep_norm {B A M R : ℝ} (d : StepDomain B A M R)
    (i : Instruction) (hi : Allowed B A d.time i) (X : Record R) (hX : ‖X‖ ≤ M) :
    ‖evalStep d i hi X‖ ≤ d.bound := by
  cases i with
  | horizontal a z => exact d.flow_bound X a hX hi.1 z hi.2.le
  | spin g => exact spinMap_norm d g hi X hX

def RealInstruction : Instruction → Prop
  | .horizontal a z => cDirection a = a ∧ conj z = z
  | .spin g => barSwap g = g

def WordReal {n : ℕ} (w : Fin n → Instruction) : Prop :=
  ∀ i, RealInstruction (w i)

theorem evalStep_real {B A M R : ℝ} (d : StepDomain B A M R)
    (i : Instruction) (hi : Allowed B A d.time i) (X : Record R)
    (hX : cRecord R X = X) (hreal : RealInstruction i) :
    cRecord d.radius (evalStep d i hi X) = evalStep d i hi X := by
  cases i with
  | horizontal a z => exact jointSum_fixed R d.radius X a z hX hreal.1 hreal.2
  | spin g =>
    have hb : Admissible (barSwap g) R d.radius d.K := by
      rw [show barSwap g = g from hreal]
      exact d.admissible g hi
    have h := transport_kappa g R d.radius d.K d.K (d.admissible g hi) hb X
    simpa only [evalStep,spinMap,show barSwap g = g from hreal,hX] using h

/-- Numerical plans are chosen before the word and input. The next source radius
and original Record norm budget are exactly the preceding output radius/budget. -/
inductive Plan (B A : ℝ) : ℕ → ℝ → ℝ → Type where
  | nil {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) : Plan B A 0 R M
  | cons {n : ℕ} {R M : ℝ} (d : StepDomain B A M R)
      (tail : Plan B A n d.radius d.bound) : Plan B A (n+1) R M

def outputRadius {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → ℝ
  | _, R, _, .nil _ _ => R
  | _, _, _, .cons _ q => outputRadius q

def outputBound {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → ℝ
  | _, _, M, .nil _ _ => M
  | _, _, _, .cons _ q => outputBound q

def commonTime {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → ℝ
  | _, _, _, .nil _ _ => 1
  | _, _, _, .cons d q => min d.time (commonTime q)

def positiveRadii {B A : ℝ} : {n : ℕ} → {R M : ℝ} → Plan B A n R M → Prop
  | _, R, _, .nil _ _ => 0 < R
  | _, R, _, .cons d q => 0 < R ∧ 0 < d.radius ∧ positiveRadii q

theorem outputRadius_pos {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    0 < outputRadius p := by
  induction p with
  | nil hR hM => exact hR
  | cons d q ih => exact ih

theorem outputRadius_le {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    outputRadius p ≤ R := by
  induction p with
  | nil hR hM => exact le_rfl
  | cons d q ih => exact ih.trans d.radius_lt.le

theorem outputBound_nonneg {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    0 ≤ outputBound p := by
  induction p with
  | nil hR hM => exact hM
  | cons d q ih => exact ih

theorem commonTime_pos {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    0 < commonTime p := by
  induction p with
  | nil hR hM => exact zero_lt_one
  | cons d q ih => exact lt_min d.time_pos ih

theorem positiveRadii_proved {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    positiveRadii p := by
  induction p with
  | nil hR hM => exact hR
  | cons d q ih => exact ⟨d.source_pos,d.radius_pos,ih⟩

/-- Existence follows from the proved actual primitive domains; no word-domain
or solution-existence premise is introduced. Includes zero A and zero M. -/
theorem nonempty_plan (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (n : ℕ)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) : Nonempty (Plan B A n R M) := by
  induction n generalizing R M with
  | zero => exact ⟨.nil hR hM⟩
  | succ n ih =>
    obtain ⟨d⟩ := nonempty_stepDomain B A M R hB hA hM hR
    obtain ⟨q⟩ := ih d.radius d.bound d.radius_pos d.bound_nonneg
    exact ⟨.cons d q⟩

/-- Actual successive original jointSum/Spin transport, with explicit source and
target radii in evalStep. The empty word is the identity. -/
def eval {B A : ℝ} : {n : ℕ} → {R M : ℝ} → (p : Plan B A n R M) →
    (w : Fin n → Instruction) → WordBounded B A (commonTime p) w →
    Record R → Record (outputRadius p)
  | _, _, _, .nil _ _, _, _, X => X
  | _, _, _, .cons d q, w, hw, X =>
    eval q (Fin.tail w) (tail_bounded (s := d.time) (t := commonTime q) w hw)
      (evalStep d (w 0) (head_allowed (s := d.time) (t := commonTime q) w hw) X)

theorem eval_nil {B A R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (w : Fin 0 → Instruction) (hw : WordBounded B A 1 w) (X : Record R) :
    eval (.nil hR hM) w hw X = X := rfl

theorem eval_cons {B A R M : ℝ} {n : ℕ} (d : StepDomain B A M R)
    (q : Plan B A n d.radius d.bound) (w : Fin (n+1) → Instruction)
    (hw : WordBounded B A (commonTime (.cons d q)) w) (X : Record R) :
    eval (.cons d q) w hw X =
      eval q (Fin.tail w) (tail_bounded (s := d.time) (t := commonTime q) w hw)
        (evalStep d (w 0) (head_allowed (s := d.time) (t := commonTime q) w hw) X) := rfl

theorem eval_proof_independent {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M)
    (w : Fin n → Instruction) (h1 h2 : WordBounded B A (commonTime p) w)
    (X : Record R) : eval p w h1 X = eval p w h2 X := rfl

/-- Recursive trace of EVERY actual intermediate input bound, including the
last output. This is proved below, rather than supplied as a domain hypothesis. -/
def safeTrace {B A : ℝ} : {n : ℕ} → {R M : ℝ} → (p : Plan B A n R M) →
    (w : Fin n → Instruction) → WordBounded B A (commonTime p) w → Record R → Prop
  | _, _, M, .nil _ _, _, _, X => ‖X‖ ≤ M
  | _, _, M, .cons d q, w, hw, X => ‖X‖ ≤ M ∧
    safeTrace q (Fin.tail w) (tail_bounded (s := d.time) (t := commonTime q) w hw)
      (evalStep d (w 0) (head_allowed (s := d.time) (t := commonTime q) w hw) X)

theorem eval_safe {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
      (X : Record R), ‖X‖ ≤ M → safeTrace p w hw X := by
  induction p with
  | nil hR hM => intro w hw X hX; exact hX
  | cons d q ih =>
    intro w hw X hX
    exact ⟨hX,ih (Fin.tail w) _ _ (evalStep_norm d (w 0) _ X hX)⟩

theorem eval_norm {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
      (X : Record R), ‖X‖ ≤ M → ‖eval p w hw X‖ ≤ outputBound p := by
  induction p with
  | nil hR hM => intro w hw X hX; exact hX
  | cons d q ih =>
    intro w hw X hX
    exact ih (Fin.tail w) _ _ (evalStep_norm d (w 0) _ X hX)

theorem eval_real {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
      (X : Record R), cRecord R X = X → WordReal w →
      cRecord (outputRadius p) (eval p w hw X) = eval p w hw X := by
  induction p with
  | nil hR hM => intro w hw X hX hreal; exact hX
  | cons d q ih =>
    intro w hw X hX hreal
    exact ih (Fin.tail w) _ _ (evalStep_real d (w 0) _ X hX (hreal 0))
      (fun i => hreal i.succ)

/-- For every fixed finite length, one numerical plan precedes ALL bounded words
and inputs. Actual forward evaluation preserves every intermediate original
budget and real data. This does not assert inverse-word cancellation or Lie laws. -/
theorem uniform_actual_finite_words (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : Plan B A n R M,
      0 < commonTime p ∧ positiveRadii p ∧ 0 < outputRadius p ∧ outputRadius p ≤ R ∧
      0 ≤ outputBound p ∧
      ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
        (X : Record R), ‖X‖ ≤ M → safeTrace p w hw X ∧
        ‖eval p w hw X‖ ≤ outputBound p ∧
        (cRecord R X = X → WordReal w →
          cRecord (outputRadius p) (eval p w hw X) = eval p w hw X) := by
  obtain ⟨p⟩ := nonempty_plan B A hB hA n R M hR hM
  refine ⟨p,commonTime_pos p,positiveRadii_proved p,outputRadius_pos p,
    outputRadius_le p,outputBound_nonneg p,?_⟩
  intro w hw X hX
  exact ⟨eval_safe p w hw X hX,eval_norm p w hw X hX,eval_real p w hw X⟩

end ProjectiveTwistorEinsteinGerms.OriginalFiniteWords
