module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRecordFlowPacket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTheorem33

open FixedTangent Spinor FullSpinGroup FullSpinLorentz FullSpinBoundedParameters FullSpinUniformDirectionBound
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction FullSpinRecordCompatibility
open ActualOriginalHorizontalField OriginalJointRecordSeries OriginalRadiusLossBanachFlow
open OriginalRecordInvolution OriginalFormalInvolution OriginalFlowInvolution OriginalSpinInvolution
open SpinRankTransportIdentification FullSpinRecordJointAnalytic OriginalSpinLeadingRecordCovariance
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordReversal OriginalFiniteWordCancellation
open OriginalStrictFiniteDomains OriginalFiniteWordAnalyticFamilies OriginalNormalFiniteDomains
open OriginalCommonFlowTraces OriginalNormalSpinCovariance OriginalRecordFlowPacket
open scoped ComplexConjugate

universe u

theorem wordCertificate {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n)
    (w : Fin n → Instruction) (hw : WordBounded B A D.time w) :
    WordBounded B A (inverseTime D.words) w := word_mono D.time_words w hw

/-- Initial value,original norm,joint analyticity,actual original ODE/native
termwise derivative,and genuine conjugate-time/fixed-real laws on ONE time domain. -/
def PrimitiveLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    toFamily D.primitive.radius (jointSum R D.primitive.radius ((X,a),0)) = toFamily R X ∧
    ∀ z : ℂ, ‖z‖ < D.time →
      ‖jointSum R D.primitive.radius ((X,a),z)‖ ≤ D.primitive.bound ∧
      AnalyticAt ℂ (jointSum R D.primitive.radius) ((X,a),z) ∧
      StepEquation D.primitive D.lower D.lower_pos X (.horizontal a z) ∧
      StepTermwise D.primitive X (.horizontal a z) ∧
      cRecord D.primitive.radius (jointSum R D.primitive.radius ((X,a),z)) =
        jointSum R D.primitive.radius ((cRecord R X,cDirection a),conj z) ∧
      Summable (fun v => jointTerm R D.primitive.radius v ((cRecord R X,cDirection a),conj z)) ∧
      (cRecord R X = X → cDirection a = a → conj z = z →
        cRecord D.primitive.radius (jointSum R D.primitive.radius ((X,a),z)) =
          jointSum R D.primitive.radius ((X,a),z))

theorem primitive_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : PrimitiveLaw D := by
  intro X a hX ha
  refine ⟨D.primitive.flow_initial X a hX ha,?_⟩
  intro z hz
  have hzd : ‖z‖ < D.primitive.time := hz.trans_le D.time_primitive
  have hi : Allowed B A D.primitive.time (.horizontal a z) := ⟨ha,hzd⟩
  obtain ⟨hk,hs⟩ := step_conjugate_time_convergence D.primitive X a hX ha z hzd.le
  exact ⟨D.primitive.flow_bound X a hX ha z hzd.le,D.primitive.flow_analytic X a hX ha z hzd,
    stepEquation_proved D.primitive D.lower D.lower_pos ⟨D.lower_primitive,D.theta_primitive⟩
      (.horizontal a z) hi X hX,
    stepTermwise_proved D.primitive D.primitive_normal (.horizontal a z) hi X hX,
    hk,hs,fun hrealX hrealA hrealZ => jointSum_fixed R D.primitive.radius X a z hrealX hrealA hrealZ⟩

def TracePair {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n)
    (w : Fin n → Instruction) (hw : WordBounded B A D.time w) (X : Record R) : Prop :=
  TraceReady D.words.forward D.lower D.lower_pos w
    (word_mono (inverseTime_le_forward D.words) w (wordCertificate D w hw)) X ∧
  TraceReady D.words.backward D.lower D.lower_pos (inverseWord w)
    (word_mono (inverseTime_le_backward D.words) _ (inverseWord_bounded w (wordCertificate D w hw)))
    (forwardEval D.words w (wordCertificate D w hw) X)

theorem trace_pair {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n)
    (w : Fin n → Instruction) (hw : WordBounded B A D.time w) (X : Record R) (hX : ‖X‖ ≤ M) :
    TracePair D w hw X :=
  inverse_traces_proved D.words D.lower D.lower_pos D.words_normal
    ⟨D.equations_forward,D.equations_backward⟩ w (wordCertificate D w hw) X hX

/-- Both orders,with BOTH actual intermediate equation/termwise traces explicit.
The return is the original X restricted to the same positive final radius. -/
def WordLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  ∀ (w : Fin n → Instruction) (hw : WordBounded B A D.time w) (X : Record R), ‖X‖ ≤ M →
    TracePair D w hw X ∧ TracePair D (inverseWord w) (inverseWord_bounded w hw) X ∧
    backwardEval D.words (inverseWord w) (inverseWord_bounded w (wordCertificate D w hw))
        (forwardEval D.words w (wordCertificate D w hw) X) =
      restriction (outputRadius D.words.backward) R (outputRadius_pos D.words.backward)
        D.primitive.source_pos (inverse_output_radius_le D.words) X ∧
    backwardEval D.words w (wordCertificate D w hw)
        (forwardEval D.words (inverseWord w) (inverseWord_bounded w (wordCertificate D w hw)) X) =
      restriction (outputRadius D.words.backward) R (outputRadius_pos D.words.backward)
        D.primitive.source_pos (inverse_output_radius_le D.words) X ∧
    (cRecord R X = X → WordReal w →
      cRecord (outputRadius D.words.forward) (forwardEval D.words w (wordCertificate D w hw) X) =
        forwardEval D.words w (wordCertificate D w hw) X ∧
      cRecord (outputRadius D.words.backward)
        (backwardEval D.words (inverseWord w) (inverseWord_bounded w (wordCertificate D w hw))
          (forwardEval D.words w (wordCertificate D w hw) X)) =
        backwardEval D.words (inverseWord w) (inverseWord_bounded w (wordCertificate D w hw))
          (forwardEval D.words w (wordCertificate D w hw) X))

theorem word_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : WordLaw D := by
  intro w hw X hX
  let hc := wordCertificate D w hw
  refine ⟨trace_pair D w hw X hX,trace_pair D (inverseWord w) (inverseWord_bounded w hw) X hX,
    cancel D.words D.primitive.source_pos w hc X hX,
    cancel_inverse D.words D.primitive.source_pos w hc X hX,?_⟩
  intro hrealX hrealWord
  have hrealF : cRecord (outputRadius D.words.forward) (forwardEval D.words w hc X) =
      forwardEval D.words w hc X := eval_real D.words.forward w _ X hrealX hrealWord
  exact ⟨hrealF,eval_real D.words.backward (inverseWord w) _ _ hrealF (inverseWord_real w hrealWord)⟩

/-- All normed-complex parameter spaces,including finite-dimensional ones.
Bounds are required only on the open U;the returned functions equal actual eval
at EVERY point of U and carry the same common-u native traces and real laws. -/
def LocalLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E), IsOpen U →
    ∀ (w : Fin n → InstructionFamily E)
      (hw : ∀ y ∈ U, WordBounded B A D.time (wordValue w y)),
      (∀ y ∈ U, WordAnalyticAt w y) → ∀ X : E → Record R,
      AnalyticOnNhd ℂ X U → (∀ y ∈ U, ‖X y‖ ≤ M) →
      ∃ F : E → Record (outputRadius D.words.forward), ∃ G : E → Record (outputRadius D.words.backward),
        AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ G U ∧
        (∀ (y : E) (hy : y ∈ U),
          F y = forwardEval D.words (wordValue w y) (wordCertificate D _ (hw y hy)) (X y) ∧
          G y = backwardEval D.words (inverseWord (wordValue w y))
            (inverseWord_bounded _ (wordCertificate D _ (hw y hy))) (F y) ∧
          TracePair D (wordValue w y) (hw y hy) (X y) ∧
          G y = restriction (outputRadius D.words.backward) R (outputRadius_pos D.words.backward)
            D.primitive.source_pos (inverse_output_radius_le D.words) (X y) ∧
          (cRecord R (X y) = X y → WordReal (wordValue w y) →
            cRecord (outputRadius D.words.forward) (F y) = F y ∧
            cRecord (outputRadius D.words.backward) (G y) = G y)) ∧
        ∀ y ∈ U, DifferentiableAt ℂ F y ∧ DifferentiableAt ℂ G y

theorem local_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : LocalLaw.{u} D := by
  intro E _ _ U hU w hw ha X hX hbound
  have hc : ∀ y ∈ U, WordBounded B A (inverseTime D.words) (wordValue w y) :=
    fun y hy => wordCertificate D _ (hw y hy)
  obtain ⟨F,G,hF,hG,hdata,hdiff⟩ := local_inverse_families_holomorphy D.words D.words_strict
    D.primitive.source_pos U hU w hc ha X hX hbound
  refine ⟨F,G,hF,hG,?_,hdiff⟩
  intro y hy
  obtain ⟨hf,hg,_hround,hcancel,hreal⟩ := hdata y hy
  exact ⟨hf,hg,trace_pair D _ (hw y hy) (X y) (hbound y hy),hcancel,hreal⟩

/-- Actual active full-Spin action,original norm budget,joint parameter
holomorphy,and full Lorentz-real fixed-set preservation,with the SAME d/K. -/
def SpinActionLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  (∀ (g : Spin) (hg : EntriesBound g B) (X : Record R), ‖X‖ ≤ M →
    toFamily D.primitive.radius (spinMap D.primitive g hg X) = familyAction g (toFamily R X) ∧
      ‖spinMap D.primitive g hg X‖ ≤ D.primitive.bound) ∧
  (∀ (L : Factor) (hg : EntriesBound (lorentz L) B) (X : Record R), cRecord R X = X →
    cRecord D.primitive.radius (spinMap D.primitive (lorentz L) hg X) =
      spinMap D.primitive (lorentz L) hg X) ∧
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → Spin) (x : E),
    AnalyticEntries g x → ∀ (hg : EntriesBound (g x) B) (X : Record R),
      AnalyticAt ℂ (fun p : E × Record R => spinRecordMap R D.primitive.radius (g p.1) p.2) (x,X) ∧
      spinRecordMap R D.primitive.radius (g x) X = spinMap D.primitive (g x) hg X

theorem spin_action_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : SpinActionLaw.{u} D := by
  refine ⟨?_,?_,?_⟩
  · intro g hg X hX
    exact ⟨transport_toFamily g R D.primitive.radius D.primitive.K (D.primitive.admissible g hg) X,
      spinMap_norm D.primitive g hg X hX⟩
  · intro L hg X hreal
    exact transport_lorentz_real L R D.primitive.radius D.primitive.K
      (D.primitive.admissible (lorentz L) hg) X hreal
  · intro E _ _ g x he hg X
    exact ⟨spinRecordMap_family_joint_analytic g x he R D.primitive.radius D.primitive.K
      (D.primitive.admissible (g x) hg) D.primitive_strict X,
      spinRecordMap_eq_transport (g x) R D.primitive.radius D.primitive.K
        (D.primitive.admissible (g x) hg) D.primitive_strict X⟩

def CovarianceLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  ∀ (g : Spin) (hg : EntriesBound g B) (X : Record R) (a : EuclideanSpace ℂ Index),
    ‖X‖ ≤ M → ‖a‖ ≤ A → ∀ z : ℂ, ‖z‖ < D.time →
      spinMap D.afterSpin g hg (jointSum R D.primitive.radius ((X,a),z)) =
        jointSum D.primitive.radius D.afterSpin.radius
          ((spinMap D.primitive g hg X,directionAction g a),z) ∧
      restriction D.lower D.afterSpin.radius D.lower_pos D.afterSpin.radius_pos D.lower_afterSpin.le
          (spinMap D.afterSpin g hg (jointSum R D.primitive.radius ((X,a),z))) =
        restriction D.lower D.afterSpin.radius D.lower_pos D.afterSpin.radius_pos D.lower_afterSpin.le
          (jointSum D.primitive.radius D.afterSpin.radius
            ((spinMap D.primitive g hg X,directionAction g a),z))

theorem covariance_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : CovarianceLaw D := by
  intro g hg X a hX ha z hz
  have htime : ‖z‖ < spinTime D.primitive D.afterSpin :=
    lt_min (hz.trans_le D.time_primitive) (hz.trans_le D.time_afterSpin)
  have h := D.spin_law g hg X a hX ha z htime
  exact ⟨h,congrArg (restriction D.lower D.afterSpin.radius D.lower_pos D.afterSpin.radius_pos
    D.lower_afterSpin.le) h⟩

/-- The chosen actual word representative agrees with ANY other legitimate
Plan/physical input representative,so the endpoint is not a list of unrelated flows. -/
def CoherenceLaw {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  ∀ {C S N : ℝ} (q : Plan B C n S N) (w : Fin n → Instruction)
    (hp : WordBounded B A (commonTime D.words.forward) w) (hq : WordBounded B C (commonTime q) w)
    (X : Record R) (Y : Record S), ‖X‖ ≤ M → ‖Y‖ ≤ N → toFamily R X = toFamily S Y →
    toFamily (outputRadius D.words.forward) (eval D.words.forward w hp X) =
      toFamily (outputRadius q) (eval q w hq Y)

theorem coherence_law {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : CoherenceLaw D := by
  intro C S N q w hp hq X Y hX hY hXY
  exact eval_physical_congr D.words.forward q w hp hq X Y hX hY hXY

/-- All actual laws are tied to ONE proved normal/strict numerical packet,
common positive time and lower equation radius. Normal and all stage caps are
part of Domains itself;none is an extra unproved solution hypothesis. -/
def Conclusion {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Prop :=
  PrimitiveLaw D ∧ WordLaw D ∧ LocalLaw.{u} D ∧ SpinActionLaw.{u} D ∧ CovarianceLaw D ∧ CoherenceLaw D

theorem all_laws {B A M R : ℝ} {n : ℕ} (D : Domains B A M R n) : Conclusion.{u} D :=
  ⟨primitive_law D,word_law D,local_law D,spin_action_law D,covariance_law D,coherence_law D⟩

/-- Raw uniform bound form retains M=0,A=0 and the empty word. -/
theorem uniform_theorem33 (B A M R : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ D : Domains B A M R n, Conclusion.{u} D := by
  obtain ⟨D⟩ := nonempty_domains B A M R hB hA hM hR n
  exact ⟨D,all_laws D⟩

/-- Public v1.0 Theorem 3.3: every bounded ORIGINAL analytic-record set has
ONE original norm budget before parameter bounds,length,all words and families.
The entire conclusion uses the same constructed actual domains and common time/u. -/
theorem theorem3_3 (R : ℝ) (hR : 0 < R) (S : Set (Record R)) (hS : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X ∈ S, ‖X‖ ≤ M) ∧
      ∀ (B A : ℝ), 0 ≤ B → 0 ≤ A → ∀ n : ℕ,
        ∃ D : Domains B A M R n, Conclusion.{u} D := by
  obtain ⟨M,hM,hset⟩ := hS.exists_pos_norm_le
  exact ⟨M,hM.le,hset,fun B A hB hA n => uniform_theorem33 B A M R hB hA hM.le hR n⟩

end ProjectiveTwistorEinsteinGerms.OriginalTheorem33
