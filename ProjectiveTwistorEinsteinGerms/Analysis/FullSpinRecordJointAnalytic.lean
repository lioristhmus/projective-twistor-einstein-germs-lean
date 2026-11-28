module

public import ProjectiveTwistorEinsteinGerms.Analysis.SpinRankTransportIdentification
public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinBoundedParameters
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullSpinRecordJointAnalytic

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorSlotHilbertBound
open ActualGroupedAnalyticRecordSpace HilbertTensorSlotMultilinear SpinRankFiniteSeries
open SpinRankNormalSeries SpinRankTransportIdentification FullSpinRecordCompatibility
open FullSpinBoundedParameters
open scoped Matrix.Norms.Elementwise

abbrev SpinHilbert := EuclideanSpace ℂ SpinIndex

/-- The ACTUAL transpose representation,as a complex linear equivalence into TRUE Hilbert operators. -/
def matrixOperatorEquiv : SpinMatrix ≃ₗ[ℂ] Operator :=
  ((Matrix.transposeLinearEquiv SpinIndex SpinIndex ℂ ℂ).trans
    (Matrix.toEuclideanLin : SpinMatrix ≃ₗ[ℂ] (SpinHilbert →ₗ[ℂ] SpinHilbert))).trans
      (LinearMap.toContinuousLinearMap : (SpinHilbert →ₗ[ℂ] SpinHilbert) ≃ₗ[ℂ] Operator)

def matrixOperatorCLM : SpinMatrix →L[ℂ] Operator := matrixOperatorEquiv.toLinearMap.toContinuousLinearMap

theorem matrixOperatorCLM_apply (A : SpinMatrix) : matrixOperatorCLM A = positiveOperator A := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem positiveOperator_family_analytic (A : E → SpinMatrix) (x : E)
    (h : ∀ i j : SpinIndex, AnalyticAt ℂ (fun p => A p i j) x) :
    AnalyticAt ℂ (fun p => positiveOperator (A p)) x := by
  have hA : AnalyticAt ℂ A x := AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => h i j))
  change AnalyticAt ℂ (fun p => matrixOperatorCLM (A p)) x
  exact AnalyticAt.comp (f := A) (g := fun B : SpinMatrix => matrixOperatorCLM B)
    (matrixOperatorCLM.analyticAt (A x)) hA

/-- The original finite native-entry meaning of an analytic genuine Spin family. -/
def AnalyticEntries (g : E → Spin) (x : E) : Prop :=
  ∀ i j : SpinIndex, AnalyticAt ℂ (fun p => (g p).1 i j) x ∧
    AnalyticAt ℂ (fun p => (g p).2 i j) x

theorem inverse_entries_analytic (g : E → Spin) (x : E) (h : AnalyticEntries g x) :
    AnalyticEntries (fun p => (g p)⁻¹) x := by
  intro i j
  exact ⟨analytic_factor_inverse_entries (fun p => (g p).1) x (fun a b => (h a b).1) i j,
    analytic_factor_inverse_entries (fun p => (g p).2) x (fun a b => (h a b).2) i j⟩

theorem spinOperators_family_analytic (g : E → Spin) (x : E) (h : AnalyticEntries g x) :
    AnalyticAt ℂ (fun p => spinOperators (g p)) x := by
  have ha := positiveOperator_family_analytic
    (fun p => (((g p).1⁻¹ : Factor) : SpinMatrix)) x
    (analytic_factor_inverse_entries (fun p => (g p).1) x (fun i j => (h i j).1))
  have hb := positiveOperator_family_analytic
    (fun p => (((g p).2⁻¹ : Factor) : SpinMatrix)) x
    (analytic_factor_inverse_entries (fun p => (g p).2) x (fun i j => (h i j).2))
  exact ha.prod hb

def familyParameter (R : ℝ) (g : E → Spin) (p : E × Record R) : Parameter R :=
  (spinOperators (g p.1),p.2)

theorem familyParameter_analytic (g : E → Spin) (x : E) (he : AnalyticEntries g x)
    (R : ℝ) (X : Record R) : AnalyticAt ℂ (familyParameter R g) (x,X) := by
  have ho : AnalyticAt ℂ (fun p : E × Record R => spinOperators (g p.1)) (x,X) :=
    AnalyticAt.comp (f := fun p : E × Record R => p.1) (g := fun q : E => spinOperators (g q))
      (spinOperators_family_analytic g x he) analyticAt_fst
  exact ho.prod analyticAt_snd

/-- Genuine joint Banach analyticity of the SAME original action for an ACTUAL Spin-entry family. -/
theorem spinRecordMap_family_joint_analytic (g : E → Spin) (x : E) (he : AnalyticEntries g x)
    (R t K : ℝ) (h : Admissible (g x) R t K) (hstrict : t*K^2 < R) (X : Record R) :
    AnalyticAt ℂ (fun p : E × Record R => spinRecordMap R t (g p.1) p.2) (x,X) := by
  change AnalyticAt ℂ ((fullSum R t) ∘ familyParameter R g) (x,X)
  have hs : AnalyticAt ℂ (fullSum R t) (familyParameter R g (x,X)) :=
    fullSum_analyticAt R t K h.1 h.2.1 h.2.2.1 hstrict (spinOperators (g x),X)
    (spinOperators_norm_bound (g x) R t K h)
  exact AnalyticAt.comp (f := familyParameter R g) (g := fullSum R t)
    hs (familyParameter_analytic g x he R X)

/-- With actual numeric certificates on the family,transport agrees as a FUNCTION at all points. -/
theorem transport_family_joint_analytic (g : E → Spin) (x : E) (he : AnalyticEntries g x)
    (R t K : ℝ) (a : ∀ p, Admissible (g p) R t K) (hstrict : t*K^2 < R) (X : Record R) :
    AnalyticAt ℂ (fun p : E × Record R => transport (g p.1) R t K (a p.1) p.2) (x,X) := by
  have h := spinRecordMap_family_joint_analytic g x he R t K (a x) hstrict X
  convert h using 1
  funext p
  exact (spinRecordMap_eq_transport (g p.1) R t K (a p.1) hstrict p.2).symm

theorem changed_frame_family_joint_analytic (g : E → Spin) (x : E) (he : AnalyticEntries g x)
    (R t K : ℝ) (h : Admissible (g x)⁻¹ R t K) (hstrict : t*K^2 < R) (X : Record R) :
    AnalyticAt ℂ (fun p : E × Record R => spinRecordMap R t (g p.1)⁻¹ p.2) (x,X) :=
  spinRecordMap_family_joint_analytic (fun p => (g p)⁻¹) x (inverse_entries_analytic g x he)
    R t K h hstrict X

/-- A strict common positive parent BEFORE ALL bounded g and ALL original Record inputs. -/
theorem uniform_strict_spin_parent (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ t K : ℝ, 0 < t ∧ t < R ∧ 1 ≤ K ∧ t*K^2 < R ∧
      ∀ g : Spin, EntriesBound g B → Admissible g R t K ∧ Admissible g⁻¹ R t K := by
  obtain ⟨u,K,hu,huR,hK,hall⟩ := uniform_admissible_parent B R hB hR
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hden : 0 < 2*K^2 := mul_pos (by norm_num) (sq_pos_of_pos hKp)
  let t := min u (R/(2*K^2))
  have ht : 0 < t := lt_min hu (div_pos hR hden)
  have htu : t ≤ u := min_le_left _ _
  have hcap : t ≤ R/(2*K^2) := min_le_right _ _
  have hstrict : t*K^2 < R := by
    calc
      _ ≤ (R/(2*K^2))*K^2 := mul_le_mul_of_nonneg_right hcap (sq_nonneg K)
      _ = R/2 := by field_simp [hKp.ne']
      _ < R := half_lt_self hR
  refine ⟨t,K,ht,htu.trans_lt huR,hK,hstrict,?_⟩
  intro g hg
  obtain ⟨ha,hb⟩ := hall g hg
  exact ⟨admissible_shrink_target g R u K t ha ht htu,
    admissible_shrink_target g⁻¹ R u K t hb ht htu⟩

/-- Uniform positive radii/physical bounds and joint holomorphy of the SAME bounded original action. -/
theorem uniform_bounded_spin_family_joint_analytic (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ a : ∀ g : Spin, EntriesBound g B → Admissible g R t K,
      0 < t ∧ t < R ∧ 1 ≤ K ∧ t*K^2 < R ∧
      (∀ (g : Spin) (hg : EntriesBound g B), ‖transport g R t K (a g hg)‖ ≤ K^4 ∧
        ∀ X : Record R, spinRecordMap R t g X = transport g R t K (a g hg) X) ∧
      ∀ (g : E → Spin) (x : E), AnalyticEntries g x → EntriesBound (g x) B →
        ∀ X : Record R,
          AnalyticAt ℂ (fun p : E × Record R => spinRecordMap R t (g p.1) p.2) (x,X) := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_strict_spin_parent B R hB hR
  let a : ∀ g : Spin, EntriesBound g B → Admissible g R t K := fun g hg => (hall g hg).1
  refine ⟨t,K,a,ht,htR,hK,hstrict,?_,?_⟩
  · intro g hg
    exact ⟨transport_norm_bound g R t K (a g hg),
      fun X => spinRecordMap_eq_transport g R t K (a g hg) hstrict X⟩
  · intro g x he hg X
    exact spinRecordMap_family_joint_analytic g x he R t K (a (g x) hg) hstrict X

end ProjectiveTwistorEinsteinGerms.FullSpinRecordJointAnalytic
