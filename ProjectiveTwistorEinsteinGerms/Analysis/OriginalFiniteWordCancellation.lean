module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteWordReversal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteWordCancellation

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open ActualGroupedAnalyticRecordSpace OriginalRadiusLossBanachFlow
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordReversal

theorem word_mono {B A s t : ℝ} {n : ℕ} (hst : s ≤ t)
    (w : Fin n → Instruction) (hw : WordBounded B A s w) : WordBounded B A t w :=
  fun i => allowed_mono hst (w i) (hw i)

theorem inverseWord_head {n : ℕ} (w : Fin (n+1) → Instruction) :
    inverseWord w 0 = inverseInstruction (w (Fin.last n)) := by
  simp only [inverseWord,Fin.rev_zero]

theorem inverseWord_tail {n : ℕ} (w : Fin (n+1) → Instruction) :
    Fin.tail (inverseWord w) = inverseWord (Fin.init w) := by
  funext i
  change inverseInstruction (w i.succ.rev) = inverseInstruction (w i.rev.castSucc)
  rw [Fin.rev_succ]

/-- Append one actual domain, with its source radius/budget equal to the prior
output. This reorganizes numerical plans, without changing any instruction. -/
def snocPlan {B A : ℝ} : {n : ℕ} → {R M : ℝ} → (p : Plan B A n R M) →
    StepDomain B A (outputBound p) (outputRadius p) → Plan B A (n+1) R M
  | _, _, _, .nil _ _, d => .cons d (.nil d.radius_pos d.bound_nonneg)
  | _, _, _, .cons a q, d => .cons a (snocPlan q d)

theorem outputRadius_snocPlan {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ d : StepDomain B A (outputBound p) (outputRadius p),
      outputRadius (snocPlan p d) = d.radius := by
  induction p with
  | nil hR hM => intro d; rfl
  | cons a q ih => intro d; exact ih d

theorem outputBound_snocPlan {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ d : StepDomain B A (outputBound p) (outputRadius p),
      outputBound (snocPlan p d) = d.bound := by
  induction p with
  | nil hR hM => intro d; rfl
  | cons a q ih => intro d; exact ih d

theorem commonTime_snocPlan {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ d : StepDomain B A (outputBound p) (outputRadius p),
      commonTime (snocPlan p d) = min (commonTime p) d.time := by
  induction p with
  | nil hR hM => intro d; exact min_comm _ _
  | cons a q ih =>
    intro d
    change min a.time (commonTime (snocPlan q d)) = min (min a.time (commonTime q)) d.time
    rw [ih d,min_assoc]

theorem snoc_prefix_time {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M)
    (d : StepDomain B A (outputBound p) (outputRadius p)) :
    commonTime (snocPlan p d) ≤ commonTime p := by
  rw [commonTime_snocPlan]
  exact min_le_left _ _

theorem snoc_last_time {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M)
    (d : StepDomain B A (outputBound p) (outputRadius p)) :
    commonTime (snocPlan p d) ≤ d.time := by
  rw [commonTime_snocPlan]
  exact min_le_right _ _

theorem snoc_prefix_bounded {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M)
    (d : StepDomain B A (outputBound p) (outputRadius p))
    (w : Fin (n+1) → Instruction) (hw : WordBounded B A (commonTime (snocPlan p d)) w) :
    WordBounded B A (commonTime p) (Fin.init w) :=
  fun i => allowed_mono (snoc_prefix_time p d) (w i.castSucc) (hw i.castSucc)

theorem snoc_last_allowed {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M)
    (d : StepDomain B A (outputBound p) (outputRadius p))
    (w : Fin (n+1) → Instruction) (hw : WordBounded B A (commonTime (snocPlan p d)) w) :
    Allowed B A d.time (w (Fin.last n)) :=
  allowed_mono (snoc_last_time p d) _ (hw (Fin.last n))

theorem eval_snocPlan {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M) :
    ∀ (d : StepDomain B A (outputBound p) (outputRadius p))
      (w : Fin (n+1) → Instruction) (hw : WordBounded B A (commonTime (snocPlan p d)) w)
      (X : Record R), eval (snocPlan p d) w hw X =
        evalStep d (w (Fin.last n)) (snoc_last_allowed p d w hw)
          (eval p (Fin.init w) (snoc_prefix_bounded p d w hw) X) := by
  induction p with
  | nil hR hM => intro d w hw X; rfl
  | cons a q ih =>
    intro d w hw X
    exact ih d (Fin.tail w)
      (tail_bounded (s := a.time) (t := commonTime (snocPlan q d)) w hw)
      (evalStep a (w 0) (head_allowed (s := a.time) (t := commonTime (snocPlan q d)) w hw) X)

theorem snocPlan_view {B A : ℝ} (n : ℕ) :
    ∀ {R M : ℝ} (p : Plan B A (n+1) R M),
      ∃ q : Plan B A n R M, ∃ d : StepDomain B A (outputBound q) (outputRadius q),
        p = snocPlan q d := by
  induction n with
  | zero =>
    intro R M p
    cases p with
    | cons d q =>
      cases q with
      | nil hR hM => exact ⟨.nil d.source_pos d.input_nonneg,d,rfl⟩
  | succ n ih =>
    intro R M p
    cases p with
    | cons a q =>
      obtain ⟨q0,d,rfl⟩ := ih q
      exact ⟨.cons a q0,d,rfl⟩

/-- General inverse induction. Backward input radius/budget can differ from the
forward output: their actual physical family equality and bounds are explicit.
Every restart equality below is PROVED by the preceding primitive cancellation. -/
theorem eval_inverse_family {B A : ℝ} (n : ℕ) :
    ∀ {R M S N : ℝ} (p : Plan B A n R M) (q : Plan B A n S N)
      (delta : ℝ), delta ≤ commonTime p/4 → delta ≤ commonTime q/4 →
      ∀ (w : Fin n → Instruction) (_hw : WordBounded B A delta w)
        (hp : WordBounded B A (commonTime p) w)
        (hq : WordBounded B A (commonTime q) (inverseWord w))
        (X : Record R) (Y : Record S), ‖X‖ ≤ M → ‖Y‖ ≤ N →
        toFamily S Y = toFamily (outputRadius p) (eval p w hp X) →
        toFamily (outputRadius q) (eval q (inverseWord w) hq Y) = toFamily R X := by
  induction n with
  | zero =>
    intro R M S N p q delta hdeltaP hdeltaQ w hw hp hq X Y hX hY hstart
    cases p
    cases q
    exact hstart
  | succ n ih =>
    intro R M S N p q delta hdeltaP hdeltaQ w hw hp hq X Y hX hY hstart
    obtain ⟨p0,d,rfl⟩ := snocPlan_view n p
    cases q with
    | cons e rest =>
      have hprefixTime := snoc_prefix_time p0 d
      have hlastTime := snoc_last_time p0 d
      have hrestTime : commonTime (.cons e rest) ≤ commonTime rest := min_le_right _ _
      have heTime : commonTime (.cons e rest) ≤ e.time := min_le_left _ _
      have hdeltaP0 : delta ≤ commonTime p0/4 := by linarith
      have hdeltaRest : delta ≤ commonTime rest/4 := by linarith
      have hdeltaPair : delta ≤ pairTime d e := by
        apply le_min <;> linarith
      let i : Instruction := w (Fin.last n)
      have hi : Allowed B A (pairTime d e) i := allowed_mono hdeltaPair i (hw (Fin.last n))
      let hp0 := snoc_prefix_bounded p0 d w hp
      let X0 : Record (outputRadius p0) := eval p0 (Fin.init w) hp0 X
      have hX0 : ‖X0‖ ≤ outputBound p0 := eval_norm p0 (Fin.init w) hp0 X hX
      rw [outputRadius_snocPlan p0 d] at hstart
      have hrestart : toFamily S Y = toFamily d.radius
          (evalStep d i (allowed_mono (pairTime_le_left d e) i hi) X0) := by
        simpa only [eval_snocPlan,X0,i,hp0] using hstart
      let Y1 : Record e.radius := evalStep e (inverseWord w 0)
        (head_allowed (s := e.time) (t := commonTime rest) (inverseWord w) hq) Y
      have hY1 : ‖Y1‖ ≤ e.bound := evalStep_norm e (inverseWord w 0) _ Y hY
      have hY1family : toFamily e.radius Y1 = toFamily (outputRadius p0) X0 := by
        have hc := evalStep_inverse_restarted d e i hi X0 Y hX0 hY hrestart
        simpa only [Y1,inverseWord_head,i] using hc
      have hw0 : WordBounded B A delta (Fin.init w) := fun j => hw j.castSucc
      have hrest : WordBounded B A (commonTime rest) (inverseWord (Fin.init w)) := by
        rw [← inverseWord_tail]
        exact tail_bounded (s := e.time) (t := commonTime rest) (inverseWord w) hq
      have h := ih p0 rest delta hdeltaP0 hdeltaRest (Fin.init w) hw0 hp0 hrest
        X Y1 hX hY1 hY1family
      simpa only [eval,outputRadius,inverseWord_tail,Y1] using h

/-- Both numerical routes are chosen before ALL words and inputs. The backward
route starts at exactly the proved forward output radius and original budget. -/
structure InversePlan (B A : ℝ) (n : ℕ) (R M : ℝ) where
  forward : Plan B A n R M
  backward : Plan B A n (outputRadius forward) (outputBound forward)

theorem nonempty_inversePlan (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    Nonempty (InversePlan B A n R M) := by
  obtain ⟨p⟩ := nonempty_plan B A hB hA n R M hR hM
  obtain ⟨q⟩ := nonempty_plan B A hB hA n (outputRadius p) (outputBound p)
    (outputRadius_pos p) (outputBound_nonneg p)
  exact ⟨⟨p,q⟩⟩

def inverseTime {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) : ℝ :=
  min (commonTime p.forward/4) (commonTime p.backward/4)

theorem inverseTime_pos {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) :
    0 < inverseTime p :=
  lt_min (div_pos (commonTime_pos p.forward) (by norm_num))
    (div_pos (commonTime_pos p.backward) (by norm_num))

theorem inverseTime_le_forward {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) :
    inverseTime p ≤ commonTime p.forward := by
  have h : inverseTime p ≤ commonTime p.forward/4 := min_le_left _ _
  linarith [commonTime_pos p.forward]

theorem inverseTime_le_backward {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) :
    inverseTime p ≤ commonTime p.backward := by
  have h : inverseTime p ≤ commonTime p.backward/4 := min_le_right _ _
  linarith [commonTime_pos p.backward]

def forwardEval {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w) :
    Record R → Record (outputRadius p.forward) :=
  eval p.forward w (word_mono (inverseTime_le_forward p) w hw)

def backwardEval {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w) :
    Record (outputRadius p.forward) → Record (outputRadius p.backward) :=
  eval p.backward w (word_mono (inverseTime_le_backward p) w hw)

def roundTripSafe {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w) (X : Record R) : Prop :=
  safeTrace p.forward w (word_mono (inverseTime_le_forward p) w hw) X ∧
    safeTrace p.backward (inverseWord w)
      (word_mono (inverseTime_le_backward p) _ (inverseWord_bounded w hw)) (forwardEval p w hw X)

theorem roundTripSafe_proved {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
    (X : Record R) (hX : ‖X‖ ≤ M) : roundTripSafe p w hw X :=
  ⟨eval_safe p.forward w _ X hX,
    eval_safe p.backward (inverseWord w) _ _ (eval_norm p.forward w _ X hX)⟩

theorem inverse_output_radius_le {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) :
    outputRadius p.backward ≤ R := (outputRadius_le p.backward).trans (outputRadius_le p.forward)

/-- Actual finite inverse-word evaluation, as equality to the ORIGINAL physical
restriction at the positive final radius. No word-inverse witness is assumed. -/
theorem cancel {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) (hR : 0 < R)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    backwardEval p (inverseWord w) (inverseWord_bounded w hw) (forwardEval p w hw X) =
      restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
        (inverse_output_radius_le p) X := by
  have h := eval_inverse_family n p.forward p.backward (inverseTime p)
    (min_le_left _ _) (min_le_right _ _) w hw
    (word_mono (inverseTime_le_forward p) w hw)
    (word_mono (inverseTime_le_backward p) _ (inverseWord_bounded w hw))
    X (forwardEval p w hw X) hX (eval_norm p.forward w _ X hX) rfl
  apply FiniteSpinRecordAction.record_toFamily_injective
    (outputRadius p.backward) (outputRadius_pos p.backward)
  exact h.trans (restriction_toFamily (outputRadius p.backward) R
    (outputRadius_pos p.backward) hR (inverse_output_radius_le p) X).symm

theorem cancel_inverse {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M) (hR : 0 < R)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    backwardEval p w hw (forwardEval p (inverseWord w) (inverseWord_bounded w hw) X) =
      restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
        (inverse_output_radius_le p) X := by
  simpa only [inverseWord_inverseWord] using cancel p hR (inverseWord w) (inverseWord_bounded w hw) X hX

/-- Common positive domains, proved intermediate ORIGINAL norm budgets and both
orders of cancellation for EVERY bounded full-Spin/horizontal word of fixed length.
Composite derivatives and Lie identifications are separate conclusions. -/
theorem uniform_actual_inverse_words (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : InversePlan B A n R M,
      0 < inverseTime p ∧ 0 < outputRadius p.backward ∧ outputRadius p.backward ≤ R ∧
      ∀ (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
        (X : Record R), ‖X‖ ≤ M →
        roundTripSafe p w hw X ∧
        backwardEval p (inverseWord w) (inverseWord_bounded w hw) (forwardEval p w hw X) =
          restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
            (inverse_output_radius_le p) X ∧
        backwardEval p w hw (forwardEval p (inverseWord w) (inverseWord_bounded w hw) X) =
          restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
            (inverse_output_radius_le p) X := by
  obtain ⟨p⟩ := nonempty_inversePlan B A M R hB hA hM hR n
  refine ⟨p,inverseTime_pos p,outputRadius_pos p.backward,inverse_output_radius_le p,?_⟩
  intro w hw X hX
  exact ⟨roundTripSafe_proved p w hw X hX,cancel p hR w hw X hX,cancel_inverse p hR w hw X hX⟩

end ProjectiveTwistorEinsteinGerms.OriginalFiniteWordCancellation
