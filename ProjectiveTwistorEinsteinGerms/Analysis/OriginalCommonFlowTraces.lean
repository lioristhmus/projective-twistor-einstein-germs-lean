module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalFiniteDomains
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCommonFlowTraces

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalFormalFlow ActualOriginalTimeCoefficients
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalTensorRecordSum OriginalTensorTimeDerivative OriginalJointRecordSeries OriginalRadiusLossBanachFlow
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordReversal OriginalFiniteWordCancellation
open OriginalStrictFiniteDomains OriginalFiniteWordAnalyticFamilies OriginalNormalFiniteDomains

def StepEquation {B A M R : ℝ} (d : StepDomain B A M R) (u : ℝ) (hu : 0 < u)
    (X : Record R) : Instruction → Prop
  | .horizontal a z => ∃ hur : u < d.radius,
      theta groupedB u ‖jointSum R d.radius ((X,a),z)‖ < 1 ∧
      HasDerivAt (fun w => restriction u d.radius hu d.radius_pos hur.le (jointSum R d.radius ((X,a),w)))
        (horizontalRecord u d.radius hu d.radius_pos hur (jointSum R d.radius ((X,a),z)) a) z
  | .spin _ => True

theorem stepEquation_proved {B A M R : ℝ} (d : StepDomain B A M R) (u : ℝ) (hu : 0 < u)
    (hcap : u < d.radius ∧ theta groupedB u d.bound < 1) (i : Instruction)
    (hi : Allowed B A d.time i) (X : Record R) (hX : ‖X‖ ≤ M) : StepEquation d u hu X i := by
  cases i with
  | horizontal a z =>
    exact ⟨hcap.1,step_equation_on_common_domain d u hu hcap.1 hcap.2 X a hX hi.1 z hi.2⟩
  | spin g => exact True.intro

def StepTermwise {B A M R : ℝ} (d : StepDomain B A M R) (X : Record R) : Instruction → Prop
  | .horizontal a z =>
    ∃ hT : ∀ k, SummableFamily d.radius (tensorCoefficients a (toFamily R X) k),
      HasFPowerSeriesOnBall (deriv (timeCurve R d.radius X a))
        (recordDerivativeSeries d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT)
        (0 : ℂ) (ENNReal.ofReal d.time) ∧
      HasDerivAt (timeCurve R d.radius X a) (deriv (timeCurve R d.radius X a) z) z ∧
      HasSum (fun k => z^k •
        (recordDerivativeSeries d.radius d.radius_pos (tensorCoefficients a (toFamily R X)) hT).coeff k)
        (deriv (timeCurve R d.radius X a) z) ∧
      ∀ r, HasSum (fun k => z^k • fiberEquiv r
        (horizontalTimeCoefficient a (tensorCoefficients a (toFamily R X)) k r))
        (decodeFiber d.radius r (deriv (timeCurve R d.radius X a) z))
  | .spin _ => True

theorem stepTermwise_proved {B A M R : ℝ} (d : StepDomain B A M R) (hn : Normal d)
    (i : Instruction) (hi : Allowed B A d.time i) (X : Record R) (hX : ‖X‖ ≤ M) :
    StepTermwise d X i := by
  cases i with
  | horizontal a z =>
    obtain ⟨hT,hseries,hdata⟩ := normal_termwise_time_derivative d hn X a hX hi.1
    exact ⟨hT,hseries,hdata z hi.2⟩
  | spin g => exact True.intro

/-- Equations are asserted at the ACTUAL input of each executed instruction. -/
def EquationTrace {B A : ℝ} (u : ℝ) (hu : 0 < u) :
    {n : ℕ} → {R M : ℝ} → (p : Plan B A n R M) → (w : Fin n → Instruction) →
    WordBounded B A (commonTime p) w → Record R → Prop
  | _, _, _, .nil _ _, _, _, _ => True
  | _, _, _, .cons d q, w, hw, X => StepEquation d u hu X (w 0) ∧
    EquationTrace u hu q (Fin.tail w) (tail_bounded (s := d.time) (t := commonTime q) w hw)
      (evalStep d (w 0) (head_allowed (s := d.time) (t := commonTime q) w hw) X)

def TermwiseTrace {B A : ℝ} :
    {n : ℕ} → {R M : ℝ} → (p : Plan B A n R M) → (w : Fin n → Instruction) →
    WordBounded B A (commonTime p) w → Record R → Prop
  | _, _, _, .nil _ _, _, _, _ => True
  | _, _, _, .cons d q, w, hw, X => StepTermwise d X (w 0) ∧
    TermwiseTrace q (Fin.tail w) (tail_bounded (s := d.time) (t := commonTime q) w hw)
      (evalStep d (w 0) (head_allowed (s := d.time) (t := commonTime q) w hw) X)

theorem equationTrace_proved {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) (u : ℝ) (hu : 0 < u) :
    AllEquationDomains p u → ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
      (X : Record R), ‖X‖ ≤ M → EquationTrace u hu p w hw X := by
  induction p with
  | nil hR hM => intro hc w hw X hX; exact True.intro
  | cons d q ih =>
    intro hc w hw X hX
    exact ⟨stepEquation_proved d u hu ⟨hc.1,hc.2.1⟩ (w 0)
      (head_allowed (s := d.time) (t := commonTime q) w hw) X hX,
      ih hc.2.2 (Fin.tail w) _ _ (evalStep_norm d (w 0) _ X hX)⟩

theorem termwiseTrace_proved {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) :
    NormalPlan p → ∀ (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
      (X : Record R), ‖X‖ ≤ M → TermwiseTrace p w hw X := by
  induction p with
  | nil hR hM => intro hn w hw X hX; exact True.intro
  | cons d q ih =>
    intro hn w hw X hX
    exact ⟨stepTermwise_proved d hn.1 (w 0)
      (head_allowed (s := d.time) (t := commonTime q) w hw) X hX,
      ih hn.2 (Fin.tail w) _ _ (evalStep_norm d (w 0) _ X hX)⟩

def TraceReady {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) (u : ℝ) (hu : 0 < u)
    (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w) (X : Record R) : Prop :=
  safeTrace p w hw X ∧ EquationTrace u hu p w hw X ∧ TermwiseTrace p w hw X

theorem traceReady_proved {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) (u : ℝ) (hu : 0 < u)
    (hn : NormalPlan p) (hc : AllEquationDomains p u)
    (w : Fin n → Instruction) (hw : WordBounded B A (commonTime p) w)
    (X : Record R) (hX : ‖X‖ ≤ M) : TraceReady p u hu w hw X :=
  ⟨eval_safe p w hw X hX,equationTrace_proved p u hu hc w hw X hX,
    termwiseTrace_proved p hn w hw X hX⟩

theorem inverse_traces_proved {B A R M : ℝ} {n : ℕ} (p : InversePlan B A n R M)
    (u : ℝ) (hu : 0 < u) (hn : NormalPlan p.forward ∧ NormalPlan p.backward)
    (hc : AllEquationDomains p.forward u ∧ AllEquationDomains p.backward u)
    (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    TraceReady p.forward u hu w (word_mono (inverseTime_le_forward p) w hw) X ∧
      TraceReady p.backward u hu (inverseWord w)
        (word_mono (inverseTime_le_backward p) _ (inverseWord_bounded w hw)) (forwardEval p w hw X) :=
  ⟨traceReady_proved p.forward u hu hn.1 hc.1 w _ X hX,
    traceReady_proved p.backward u hu hn.2 hc.2 (inverseWord w) _ _ (eval_norm p.forward w _ X hX)⟩

/-- Every bounded ORIGINAL record set has ONE norm budget before A/B/n and all
words. The same normal strict inverse Plans have a common positive equation radius,
actual intermediate ODE/termwise traces and BOTH physical cancellations. -/
theorem bounded_set_normal_common_domains (R : ℝ) (hR : 0 < R)
    (S : Set (Record R)) (hS : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X ∈ S, ‖X‖ ≤ M) ∧
      ∀ (B A : ℝ), 0 ≤ B → 0 ≤ A → ∀ n : ℕ,
        ∃ p : InversePlan B A n R M, Strict p.forward ∧ Strict p.backward ∧
          NormalPlan p.forward ∧ NormalPlan p.backward ∧
          ∃ u : ℝ, ∃ hu : 0 < u,
            u < outputRadius p.forward ∧ u < outputRadius p.backward ∧
            AllEquationDomains p.forward u ∧ AllEquationDomains p.backward u ∧
            ∀ (w : Fin n → Instruction) (hw : WordBounded B A (inverseTime p) w)
              (X : Record R), X ∈ S →
              TraceReady p.forward u hu w (word_mono (inverseTime_le_forward p) w hw) X ∧
              TraceReady p.backward u hu (inverseWord w)
                (word_mono (inverseTime_le_backward p) _ (inverseWord_bounded w hw)) (forwardEval p w hw X) ∧
              backwardEval p (inverseWord w) (inverseWord_bounded w hw) (forwardEval p w hw X) =
                restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
                  (inverse_output_radius_le p) X ∧
              backwardEval p w hw (forwardEval p (inverseWord w) (inverseWord_bounded w hw) X) =
                restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
                  (inverse_output_radius_le p) X := by
  obtain ⟨M,hM,hset⟩ := hS.exists_pos_norm_le
  refine ⟨M,hM.le,hset,?_⟩
  intro B A hB hA n
  obtain ⟨p,hp,hq,hnp,hnq⟩ := nonempty_normal_strict_inversePlan B A M R hB hA hM.le hR n
  obtain ⟨u,hu,hup,huq,hcp,hcq⟩ := common_equation_domains p
  refine ⟨p,hp,hq,hnp,hnq,u,hu,hup,huq,hcp,hcq,?_⟩
  intro w hw X hXS
  have hX : ‖X‖ ≤ M := hset X hXS
  obtain ⟨htp,htq⟩ := inverse_traces_proved p u hu ⟨hnp,hnq⟩ ⟨hcp,hcq⟩ w hw X hX
  exact ⟨htp,htq,cancel p hR w hw X hX,cancel_inverse p hR w hw X hX⟩

end ProjectiveTwistorEinsteinGerms.OriginalCommonFlowTraces
