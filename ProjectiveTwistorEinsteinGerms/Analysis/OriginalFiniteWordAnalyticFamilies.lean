module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalStrictFiniteDomains
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteWordAnalyticFamilies

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters FullSpinRecordJointAnalytic
open ActualGroupedAnalyticRecordSpace FullSpinRecordCompatibility
open OriginalRadiusLossBanachFlow OriginalJointRecordSeries OriginalRecordInvolution
open OriginalFiniteStepDomains OriginalFiniteWords
open OriginalFiniteWordReversal OriginalFiniteWordCancellation OriginalStrictFiniteDomains
open scoped Topology

/-- Fixed instruction shape,with actual direction/time or full Spin parameters. -/
inductive InstructionFamily (E : Type*) where
  | horizontal (a : E → EuclideanSpace ℂ Index) (z : E → ℂ)
  | spin (g : E → Spin)

def familyValue {E : Type*} : InstructionFamily E → E → Instruction
  | .horizontal a z, y => .horizontal (a y) (z y)
  | .spin g, y => .spin (g y)

def wordValue {E : Type*} {n : ℕ} (w : Fin n → InstructionFamily E) (y : E) :
    Fin n → Instruction := fun j => familyValue (w j) y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def FamilyAnalyticAt : InstructionFamily E → E → Prop
  | .horizontal a z, x => AnalyticAt ℂ a x ∧ AnalyticAt ℂ z x
  | .spin g, x => AnalyticEntries g x

def WordAnalyticAt {n : ℕ} (w : Fin n → InstructionFamily E) (x : E) : Prop :=
  ∀ j, FamilyAnalyticAt (w j) x

def stepFamily {B A M R : ℝ} (d : StepDomain B A M R) (i : InstructionFamily E)
    (hi : ∀ y, Allowed B A d.time (familyValue i y)) (X : E → Record R) : E → Record d.radius :=
  fun y => evalStep d (familyValue i y) (hi y) (X y)

theorem stepFamily_analytic {B A M R : ℝ} (d : StepDomain B A M R)
    (hstrict : d.radius*d.K^2 < R) (i : InstructionFamily E)
    (hi : ∀ y, Allowed B A d.time (familyValue i y)) (X : E → Record R) (x : E)
    (hI : FamilyAnalyticAt i x) (hX : AnalyticAt ℂ X x) (hbound : ‖X x‖ ≤ M) :
    AnalyticAt ℂ (stepFamily d i hi X) x := by
  cases i with
  | horizontal a z =>
    have h := d.flow_analytic (X x) (a x) hbound (hi x).1 (z x) (hi x).2
    have hp : AnalyticAt ℂ (fun y => ((X y,a y),z y)) x := (hX.prod hI.1).prod hI.2
    exact AnalyticAt.comp (f := fun y => ((X y,a y),z y)) (g := jointSum R d.radius) h hp
  | spin g =>
    have h := transport_family_joint_analytic g x hI R d.radius d.K
      (fun y => d.admissible (g y) (hi y)) hstrict (X x)
    have hp : AnalyticAt ℂ (fun y => (y,X y)) x := analyticAt_id.prod hX
    exact AnalyticAt.comp (f := fun y => (y,X y))
      (g := fun p : E × Record R => transport (g p.1) R d.radius d.K
        (d.admissible (g p.1) (hi p.1)) p.2) h hp

def evalFamily {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M)
    (w : Fin n → InstructionFamily E)
    (hw : ∀ y, WordBounded B A (commonTime p) (wordValue w y))
    (X : E → Record R) : E → Record (outputRadius p) :=
  fun y => eval p (wordValue w y) (hw y) (X y)

/-- Same literal finite evaluator,with original norm budget supplied at each step. -/
theorem evalFamily_analytic {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) :
    Strict p → ∀ (w : Fin n → InstructionFamily E)
      (hw : ∀ y, WordBounded B A (commonTime p) (wordValue w y))
      (X : E → Record R) (x : E), WordAnalyticAt w x → AnalyticAt ℂ X x → ‖X x‖ ≤ M →
      AnalyticAt ℂ (evalFamily p w hw X) x := by
  induction p with
  | nil hR hM => intro hs w hw X x hW hX hbound; exact hX
  | cons d q ih =>
    intro hs w hw X x hW hX hbound
    let hh : ∀ y, Allowed B A d.time (familyValue (w 0) y) :=
      fun y => head_allowed (s := d.time) (t := commonTime q) (wordValue w y) (hw y)
    let ht : ∀ y, WordBounded B A (commonTime q) (wordValue (Fin.tail w) y) :=
      fun y => tail_bounded (s := d.time) (t := commonTime q) (wordValue w y) (hw y)
    let Y : E → Record d.radius := stepFamily d (w 0) hh X
    have hY : AnalyticAt ℂ Y x := stepFamily_analytic d hs.1 (w 0) hh X x (hW 0) hX hbound
    have hYbound : ‖Y x‖ ≤ d.bound := evalStep_norm d (familyValue (w 0) x) (hh x) (X x) hbound
    exact ih hs.2 (Fin.tail w) ht Y x (fun j => hW j.succ) hY hYbound

/- Only parameters are extended outside the neighborhood,using their base value.
On the neighborhood every parameter,Spin label and actual evaluation is unchanged. -/
omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
def clamp {F : Type*} (U : Set E) (base : E) (f : E → F) (y : E) : F := by
  classical
  exact if y ∈ U then f y else f base

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem clamp_eq_of_mem {F : Type*} (U : Set E) (base : E) (f : E → F)
    (y : E) (hy : y ∈ U) : clamp U base f y = f y := by
  classical
  simp only [clamp,ite_eq_left hy]

omit [NormedSpace ℂ E] in
theorem clamp_eventuallyEq {F : Type*} (U : Set E) (base : E) (f : E → F)
    (x : E) (hU : U ∈ 𝓝 x) : f =ᶠ[𝓝 x] clamp U base f :=
  Filter.eventually_of_mem hU (fun y hy => (clamp_eq_of_mem U base f y hy).symm)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
def clipFamily (U : Set E) (base : E) : InstructionFamily E → InstructionFamily E
  | .horizontal a z => .horizontal (clamp U base a) (clamp U base z)
  | .spin g => .spin (clamp U base g)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem clipFamily_value (U : Set E) (base : E) (i : InstructionFamily E) (y : E) :
    familyValue (clipFamily U base i) y =
      clamp U base (familyValue i) y := by
  classical
  cases i with
  | horizontal a z =>
    by_cases hy : y ∈ U
    · simp only [clipFamily,familyValue,clamp,ite_eq_left hy]
    · simp only [clipFamily,familyValue,clamp,ite_eq_right hy]
  | spin g =>
    by_cases hy : y ∈ U
    · simp only [clipFamily,familyValue,clamp,ite_eq_left hy]
    · simp only [clipFamily,familyValue,clamp,ite_eq_right hy]

theorem clipFamily_analytic (U : Set E) (base : E) (i : InstructionFamily E) (x : E)
    (hU : U ∈ 𝓝 x) (hi : FamilyAnalyticAt i x) : FamilyAnalyticAt (clipFamily U base i) x := by
  cases i with
  | horizontal a z =>
    exact ⟨hi.1.congr (clamp_eventuallyEq U base a x hU),
      hi.2.congr (clamp_eventuallyEq U base z x hU)⟩
  | spin g =>
    intro a b
    have heq := clamp_eventuallyEq U base g x hU
    exact ⟨(hi a b).1.congr (heq.mono (fun y hy => congrArg (fun q : Spin => q.1 a b) hy)),
      (hi a b).2.congr (heq.mono (fun y hy => congrArg (fun q : Spin => q.2 a b) hy))⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
def clipWord {n : ℕ} (U : Set E) (base : E) (w : Fin n → InstructionFamily E) :
    Fin n → InstructionFamily E := fun j => clipFamily U base (w j)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem clipWord_bounded {B A time : ℝ} {n : ℕ} (U : Set E) (base : E) (hb : base ∈ U)
    (w : Fin n → InstructionFamily E)
    (hw : ∀ y ∈ U, WordBounded B A time (wordValue w y)) :
    ∀ y, WordBounded B A time (wordValue (clipWord U base w) y) := by
  classical
  intro y j
  change Allowed B A time (familyValue (clipFamily U base (w j)) y)
  rw [clipFamily_value]
  by_cases hy : y ∈ U
  · rw [clamp_eq_of_mem U base (familyValue (w j)) y hy]
    exact hw y hy j
  · simpa only [clamp,ite_eq_right hy,wordValue] using hw base hb j

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem clipWord_value {n : ℕ} (U : Set E) (base : E) (w : Fin n → InstructionFamily E)
    (y : E) (hy : y ∈ U) : wordValue (clipWord U base w) y = wordValue w y := by
  classical
  funext j
  exact (clipFamily_value U base (w j) y).trans (clamp_eq_of_mem U base (familyValue (w j)) y hy)

/-- Actual local holomorphic family on ANY open parameter neighborhood,without
requiring globally bounded holomorphic parameters. All intermediate actual bounds
are proved on that neighborhood,for the SAME original evaluator. -/
theorem local_family_holomorphy {B A R M : ℝ} {n : ℕ} (p : Plan B A n R M) (hs : Strict p)
    (U : Set E) (hU : IsOpen U) (w : Fin n → InstructionFamily E)
    (hw : ∀ y ∈ U, WordBounded B A (commonTime p) (wordValue w y))
    (ha : ∀ y ∈ U, WordAnalyticAt w y) (X : E → Record R)
    (hX : AnalyticOnNhd ℂ X U) (hbound : ∀ y ∈ U, ‖X y‖ ≤ M) :
    ∃ F : E → Record (outputRadius p), AnalyticOnNhd ℂ F U ∧
      (∀ (y : E) (hy : y ∈ U), F y = eval p (wordValue w y) (hw y hy) (X y) ∧
        safeTrace p (wordValue w y) (hw y hy) (X y)) ∧
      ∀ y ∈ U, DifferentiableAt ℂ F y := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨base,hbase⟩ := hne
    let wc := clipWord U base w
    have hc : ∀ y, WordBounded B A (commonTime p) (wordValue wc y) :=
      clipWord_bounded U base hbase w hw
    let F : E → Record (outputRadius p) := evalFamily p wc hc X
    have hF : AnalyticOnNhd ℂ F U := by
      intro y hy
      exact evalFamily_analytic p hs wc hc X y
        (fun j => clipFamily_analytic U base (w j) y (hU.mem_nhds hy) (ha y hy j))
        (hX y hy) (hbound y hy)
    refine ⟨F,hF,?_,fun y hy => (hF y hy).differentiableAt⟩
    intro y hy
    refine ⟨?_,eval_safe p (wordValue w y) (hw y hy) (X y) (hbound y hy)⟩
    change eval p (wordValue (clipWord U base w) y) (hc y) (X y) = _
    simp only [clipWord_value U base w y hy]
  · refine ⟨fun _ => 0,?_,?_,?_⟩
    all_goals intro y hy; exact False.elim (hne ⟨y,hy⟩)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
def inverseFamily : InstructionFamily E → InstructionFamily E
  | .horizontal a z => .horizontal a (fun y => -z y)
  | .spin g => .spin (fun y => (g y)⁻¹)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem inverseFamily_value (i : InstructionFamily E) (y : E) :
    familyValue (inverseFamily i) y = inverseInstruction (familyValue i y) := by
  cases i <;> rfl

theorem inverseFamily_analytic (i : InstructionFamily E) (x : E) (hi : FamilyAnalyticAt i x) :
    FamilyAnalyticAt (inverseFamily i) x := by
  cases i with
  | horizontal a z => exact ⟨hi.1,hi.2.neg⟩
  | spin g => exact inverse_entries_analytic g x hi

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
def inverseFamilyWord {n : ℕ} (w : Fin n → InstructionFamily E) : Fin n → InstructionFamily E :=
  fun j => inverseFamily (w j.rev)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem inverseFamilyWord_value {n : ℕ} (w : Fin n → InstructionFamily E) (y : E) :
    wordValue (inverseFamilyWord w) y = inverseWord (wordValue w y) := by
  funext j
  exact inverseFamily_value (w j.rev) y

theorem inverseFamilyWord_analytic {n : ℕ} (w : Fin n → InstructionFamily E) (x : E)
    (hw : WordAnalyticAt w x) : WordAnalyticAt (inverseFamilyWord w) x :=
  fun j => inverseFamily_analytic (w j.rev) x (hw j.rev)

/-- SAME two numerical inverse Plans: actual local forward and reverse families
are both holomorphic,with original intermediate bounds,cancellation and real laws. -/
theorem local_inverse_families_holomorphy {B A R M : ℝ} {n : ℕ}
    (p : InversePlan B A n R M) (hs : Strict p.forward ∧ Strict p.backward) (hR : 0 < R)
    (U : Set E) (hU : IsOpen U) (w : Fin n → InstructionFamily E)
    (hw : ∀ y ∈ U, WordBounded B A (inverseTime p) (wordValue w y))
    (ha : ∀ y ∈ U, WordAnalyticAt w y) (X : E → Record R)
    (hX : AnalyticOnNhd ℂ X U) (hbound : ∀ y ∈ U, ‖X y‖ ≤ M) :
    ∃ F : E → Record (outputRadius p.forward), ∃ G : E → Record (outputRadius p.backward),
      AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ G U ∧
      (∀ (y : E) (hy : y ∈ U),
        F y = forwardEval p (wordValue w y) (hw y hy) (X y) ∧
        G y = backwardEval p (inverseWord (wordValue w y))
          (inverseWord_bounded _ (hw y hy)) (F y) ∧
        roundTripSafe p (wordValue w y) (hw y hy) (X y) ∧
        G y = restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
          (inverse_output_radius_le p) (X y) ∧
        (cRecord R (X y) = X y → WordReal (wordValue w y) →
          cRecord (outputRadius p.forward) (F y) = F y ∧
          cRecord (outputRadius p.backward) (G y) = G y)) ∧
      ∀ y ∈ U, DifferentiableAt ℂ F y ∧ DifferentiableAt ℂ G y := by
  have hp : ∀ y ∈ U, WordBounded B A (commonTime p.forward) (wordValue w y) :=
    fun y hy => word_mono (inverseTime_le_forward p) _ (hw y hy)
  obtain ⟨F,hF,hFeq,hFDiff⟩ := local_family_holomorphy p.forward hs.1 U hU w hp ha X hX hbound
  have hFbound : ∀ y ∈ U, ‖F y‖ ≤ outputBound p.forward := by
    intro y hy
    rw [(hFeq y hy).1]
    exact eval_norm p.forward _ _ (X y) (hbound y hy)
  have hq : ∀ y ∈ U, WordBounded B A (commonTime p.backward) (wordValue (inverseFamilyWord w) y) := by
    intro y hy
    rw [inverseFamilyWord_value]
    exact word_mono (inverseTime_le_backward p) _ (inverseWord_bounded _ (hw y hy))
  obtain ⟨G,hG,hGeq,hGDiff⟩ := local_family_holomorphy p.backward hs.2 U hU (inverseFamilyWord w)
    hq (fun y hy => inverseFamilyWord_analytic w y (ha y hy)) F hF hFbound
  refine ⟨F,G,hF,hG,?_,fun y hy => ⟨hFDiff y hy,hGDiff y hy⟩⟩
  intro y hy
  have hforward : F y = forwardEval p (wordValue w y) (hw y hy) (X y) := (hFeq y hy).1
  have hbackward : G y = backwardEval p (inverseWord (wordValue w y))
      (inverseWord_bounded _ (hw y hy)) (F y) := by
    simpa only [backwardEval,inverseFamilyWord_value] using (hGeq y hy).1
  refine ⟨hforward,hbackward,roundTripSafe_proved p _ (hw y hy) (X y) (hbound y hy),?_,?_⟩
  · rw [hbackward,hforward]
    exact cancel p hR _ (hw y hy) (X y) (hbound y hy)
  · intro hrealX hrealWord
    have hrealF : cRecord (outputRadius p.forward) (F y) = F y := by
      rw [hforward]
      exact eval_real p.forward _ _ (X y) hrealX hrealWord
    refine ⟨hrealF,?_⟩
    rw [hbackward]
    exact eval_real p.backward _ _ (F y) hrealF (inverseWord_real _ hrealWord)

universe u

/-- One PROVED numerical Plan before ALL normed-complex parameter spaces,open
neighborhoods,bounded actual families and inputs. Includes finite-dimensional
holomorphic families and zero A/M; gives actual local derivatives. -/
theorem uniform_actual_finite_word_holomorphy (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : Plan B A n R M, Strict p ∧ 0 < commonTime p ∧ 0 < outputRadius p ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
        (U : Set F) (_hU : IsOpen U) (w : Fin n → InstructionFamily F)
        (hw : ∀ y ∈ U, WordBounded B A (commonTime p) (wordValue w y))
        (_ha : ∀ y ∈ U, WordAnalyticAt w y) (X : F → Record R),
        AnalyticOnNhd ℂ X U → (∀ y ∈ U, ‖X y‖ ≤ M) →
        ∃ Y : F → Record (outputRadius p), AnalyticOnNhd ℂ Y U ∧
          (∀ (y : F) (hy : y ∈ U), Y y = eval p (wordValue w y) (hw y hy) (X y) ∧
            safeTrace p (wordValue w y) (hw y hy) (X y)) ∧
          ∀ y ∈ U, DifferentiableAt ℂ Y y := by
  obtain ⟨p,hp⟩ := nonempty_strict_plan B A hB hA n R M hR hM
  refine ⟨p,hp,commonTime_pos p,outputRadius_pos p,?_⟩
  intro F _ _ U hU w hw ha X hX hbound
  exact local_family_holomorphy p hp U hU w hw ha X hX hbound

/-- Strict forward/inverse domains are PROVED before all local families/spaces.
Both actual local routes have holomorphic parameter dependence and derivatives,
all original intermediate budgets,and the same physical cancellation/real laws. -/
theorem uniform_actual_inverse_word_holomorphy (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ∃ p : InversePlan B A n R M, Strict p.forward ∧ Strict p.backward ∧
      0 < inverseTime p ∧ 0 < outputRadius p.backward ∧ outputRadius p.backward ≤ R ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
        (U : Set F) (_hU : IsOpen U) (w : Fin n → InstructionFamily F)
        (hw : ∀ y ∈ U, WordBounded B A (inverseTime p) (wordValue w y))
        (_ha : ∀ y ∈ U, WordAnalyticAt w y) (X : F → Record R),
        AnalyticOnNhd ℂ X U → (∀ y ∈ U, ‖X y‖ ≤ M) →
        ∃ Y : F → Record (outputRadius p.forward), ∃ Z : F → Record (outputRadius p.backward),
          AnalyticOnNhd ℂ Y U ∧ AnalyticOnNhd ℂ Z U ∧
          (∀ (y : F) (hy : y ∈ U),
            Y y = forwardEval p (wordValue w y) (hw y hy) (X y) ∧
            Z y = backwardEval p (inverseWord (wordValue w y))
              (inverseWord_bounded _ (hw y hy)) (Y y) ∧
            roundTripSafe p (wordValue w y) (hw y hy) (X y) ∧
            Z y = restriction (outputRadius p.backward) R (outputRadius_pos p.backward) hR
              (inverse_output_radius_le p) (X y) ∧
            (cRecord R (X y) = X y → WordReal (wordValue w y) →
              cRecord (outputRadius p.forward) (Y y) = Y y ∧
              cRecord (outputRadius p.backward) (Z y) = Z y)) ∧
          ∀ y ∈ U, DifferentiableAt ℂ Y y ∧ DifferentiableAt ℂ Z y := by
  obtain ⟨p,hp,hq⟩ := nonempty_strict_inversePlan B A M R hB hA hM hR n
  refine ⟨p,hp,hq,inverseTime_pos p,outputRadius_pos p.backward,inverse_output_radius_le p,?_⟩
  intro F _ _ U hU w hw ha X hX hbound
  exact local_inverse_families_holomorphy p ⟨hp,hq⟩ hR U hU w hw ha X hX hbound

end ProjectiveTwistorEinsteinGerms.OriginalFiniteWordAnalyticFamilies
