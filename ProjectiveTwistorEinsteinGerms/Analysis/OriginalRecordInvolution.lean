module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalGroupedInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordInvolution

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open OriginalGroupedInvolution
open scoped BigOperators ENNReal ComplexConjugate

def fiberKappa (j : ℕ) (X : Fiber j) : Fiber j :=
  fiberEquiv j (groupedKappa j ((fiberEquiv j).symm X))

theorem fiberKappa_add (j : ℕ) (X Y : Fiber j) :
    fiberKappa j (X+Y) = fiberKappa j X + fiberKappa j Y := by
  simp only [fiberKappa,map_add,groupedKappa_add]

theorem fiberKappa_smul (j : ℕ) (c : ℂ) (X : Fiber j) :
    fiberKappa j (c • X) = conj c • fiberKappa j X := by
  simp only [fiberKappa,map_smul,groupedKappa_smul]

theorem fiberKappa_involutive (j : ℕ) (X : Fiber j) :
    fiberKappa j (fiberKappa j X) = X := by
  simp only [fiberKappa,LinearEquiv.symm_apply_apply,groupedKappa_involutive,
    LinearEquiv.apply_symm_apply]

theorem fiberKappa_norm (j : ℕ) (X : Fiber j) : ‖fiberKappa j X‖ = ‖X‖ := by
  change groupedNorm j (groupedKappa j ((fiberEquiv j).symm X)) = ‖X‖
  rw [groupedKappa_norm,← fiber_norm,LinearEquiv.apply_symm_apply]

/-- The original whole-record involution acts on the actual l1 Hermitian fibers.
It introduces no convergence or solution witness. -/
def cRecord (R : ℝ) (X : Record R) : Record R :=
  (⟨fun j => fiberKappa j (encoded R X j),
    (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by
      simpa only [ENNReal.toReal_one,Real.rpow_one,fiberKappa_norm] using
        encoded_summable R X)⟩ : lp Fiber 1)

theorem cRecord_apply (R : ℝ) (X : Record R) (j : ℕ) :
    cRecord R X j = fiberKappa j (X j) := rfl

theorem cRecord_add (R : ℝ) (X Y : Record R) :
    cRecord R (X+Y) = cRecord R X + cRecord R Y := by
  apply lp.ext
  funext j
  exact fiberKappa_add j (X j) (Y j)

theorem cRecord_smul (R : ℝ) (c : ℂ) (X : Record R) :
    cRecord R (c • X) = conj c • cRecord R X := by
  apply lp.ext
  funext j
  exact fiberKappa_smul j c (X j)

theorem cRecord_involutive (R : ℝ) (X : Record R) :
    cRecord R (cRecord R X) = X := by
  apply lp.ext
  funext j
  exact fiberKappa_involutive j (X j)

theorem cRecord_norm (R : ℝ) (X : Record R) : ‖cRecord R X‖ = ‖X‖ := by
  rw [encoded_norm,encoded_norm]
  apply tsum_congr
  intro j
  exact fiberKappa_norm j (X j)

def cRecordLinear (R : ℝ) : Record R →ₗ[ℝ] Record R where
  toFun := cRecord R
  map_add' := cRecord_add R
  map_smul' c X := by
    change cRecord R (c • X) = c • cRecord R X
    rw [← algebraMap_smul ℂ c X,cRecord_smul]
    change conj (c : ℂ) • cRecord R X = c • cRecord R X
    rw [Complex.conj_ofReal]
    exact algebraMap_smul ℂ c (cRecord R X)

/-- This is real continuous linear,with exact norm preservation,not complex linear. -/
def cRecordCLM (R : ℝ) : Record R →L[ℝ] Record R :=
  (cRecordLinear R).mkContinuous 1 (by
    intro X
    change ‖cRecord R X‖ ≤ 1 * ‖X‖
    rw [cRecord_norm,one_mul])

theorem cRecordCLM_apply (R : ℝ) (X : Record R) : cRecordCLM R X = cRecord R X := rfl

def familyKappa (F : Family) : Family := fun j => groupedKappa j (F j)

theorem familyKappa_summable (R : ℝ) (F : Family) (hF : SummableFamily R F) :
    SummableFamily R (familyKappa F) := by
  simpa only [SummableFamily,familyKappa,groupedKappa_norm] using hF

theorem familyKappa_norm (R : ℝ) (F : Family) :
    familyNorm R (familyKappa F) = familyNorm R F := by
  simp only [familyNorm,familyKappa,groupedKappa_norm]

/-- Exact physical decoder bridge: the radius/factorial weights are real.
The equality uses the original norm and the same entire grouped family. -/
theorem toFamily_cRecord (R : ℝ) (X : Record R) :
    toFamily R (cRecord R X) = familyKappa (toFamily R X) := by
  funext j
  change (fiberEquiv j).symm
      ((weight R j : ℂ)⁻¹ • fiberKappa j (X j)) =
    groupedKappa j ((fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • X j))
  simp only [map_smul,fiberKappa,LinearEquiv.symm_apply_apply,groupedKappa_smul,
    map_inv₀,Complex.conj_ofReal]

theorem cRecord_ofFamily (R : ℝ) (hR : 0 < R) (F : Family)
    (hF : SummableFamily R F) :
    cRecord R (ofFamily R hR.le F hF) =
      ofFamily R hR.le (familyKappa F) (familyKappa_summable R F hF) := by
  apply (recordEquivFamily R hR).injective
  apply Subtype.ext
  change toFamily R (cRecord R (ofFamily R hR.le F hF)) =
    toFamily R (ofFamily R hR.le (familyKappa F) (familyKappa_summable R F hF))
  simp only [toFamily_cRecord,toFamily_ofFamily R hR]

theorem cRecord_restrict (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s ≤ R)
    (X : Record R) :
    cRecord s (restrict s R hs hR hsR X) = restrict s R hs hR hsR (cRecord R X) := by
  apply (recordEquivFamily s hs).injective
  apply Subtype.ext
  change toFamily s (cRecord s (restrict s R hs hR hsR X)) =
    toFamily s (restrict s R hs hR hsR (cRecord R X))
  simp only [toFamily_cRecord,restrict_toFamily]

/-- The manuscript's direction sigma in the original Euclidean coordinates. -/
def cDirection (a : EuclideanSpace ℂ Index) : EuclideanSpace ℂ Index :=
  WithLp.toLp 2 (fun h => conj (a h.swap))

theorem cDirection_apply (a : EuclideanSpace ℂ Index) (h : Index) :
    cDirection a h = conj (a h.swap) := rfl

theorem cDirection_sigma (a : EuclideanSpace ℂ Index) :
    WithLp.ofLp (cDirection a) = LorentzWavePair.sigma (WithLp.ofLp a) := rfl

theorem cDirection_involutive (a : EuclideanSpace ℂ Index) :
    cDirection (cDirection a) = a := by
  ext h
  simp only [cDirection_apply,Prod.swap_swap,starRingEnd_self_apply]

theorem cDirection_norm (a : EuclideanSpace ℂ Index) : ‖cDirection a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,cDirection_apply,Complex.norm_conj,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

def cDirectionLinear : EuclideanSpace ℂ Index →ₗ[ℝ] EuclideanSpace ℂ Index where
  toFun := cDirection
  map_add' a b := by
    ext h
    exact map_add (starRingEnd ℂ) _ _
  map_smul' c a := by
    ext h
    exact Complex.conjCLE.map_smul c (a h.swap)

def cDirectionCLM : EuclideanSpace ℂ Index →L[ℝ] EuclideanSpace ℂ Index :=
  cDirectionLinear.toContinuousLinearMap

theorem cDirectionCLM_apply (a : EuclideanSpace ℂ Index) :
    cDirectionCLM a = cDirection a := rfl

end ProjectiveTwistorEinsteinGerms.OriginalRecordInvolution
