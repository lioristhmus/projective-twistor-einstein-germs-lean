module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicScalarCoordinates
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarCharacteristicField
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicPhasePushforward

open Set Filter Metric CharacteristicScalarCoordinates ActualScalarCharacteristicBounds
open scoped Topology

abbrev PhaseSpace := ℂ × ℂ

def yMap (p : PhaseSpace) : ℂ := p.1^2*p.2

def psi (a b : ℝ) (p : PhaseSpace) : PhaseSpace :=
  (p.1*timeFactor a b (yMap p),p.2*invariantFactor a b (yMap p))

def yDifferential (p : PhaseSpace) : PhaseSpace →L[ℂ] ℂ :=
  (2*p.1*p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ+p.1^2 • ContinuousLinearMap.snd ℂ ℂ ℂ

def psiDifferential (a b : ℝ) (p : PhaseSpace) : PhaseSpace →L[ℂ] PhaseSpace :=
  (timeFactor a b (yMap p) • ContinuousLinearMap.fst ℂ ℂ ℂ+
    (p.1*deriv (timeFactor a b) (yMap p)) • yDifferential p).prod
  (invariantFactor a b (yMap p) • ContinuousLinearMap.snd ℂ ℂ ℂ+
    (p.2*deriv (invariantFactor a b) (yMap p)) • yDifferential p)

theorem yDifferential_apply (p v : PhaseSpace) :
    yDifferential p v = 2*p.1*p.2*v.1+p.1^2*v.2 := by simp [yDifferential,smul_eq_mul]

theorem psiDifferential_apply (a b : ℝ) (p v : PhaseSpace) :
    psiDifferential a b p v =
      (timeFactor a b (yMap p)*v.1+p.1*deriv (timeFactor a b) (yMap p)*yDifferential p v,
       invariantFactor a b (yMap p)*v.2+p.2*deriv (invariantFactor a b) (yMap p)*yDifferential p v) := by
  simp [psiDifferential,smul_eq_mul]

theorem yMap_analyticAt (p : PhaseSpace) : AnalyticAt ℂ yMap p :=
  (analyticAt_fst.pow 2).mul analyticAt_snd

theorem hasFDerivAt_yMap (p : PhaseSpace) : HasFDerivAt yMap (yDifferential p) p := by
  have hz : HasFDerivAt (fun q : PhaseSpace => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have hw : HasFDerivAt (fun q : PhaseSpace => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  apply ((hz.pow 2).mul hw).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [yDifferential,smul_eq_mul]
  ring

theorem psi_analyticAt (a b : ℝ) (p : PhaseSpace)
    (hk : AnalyticAt ℂ (timeFactor a b) (yMap p))
    (hh : AnalyticAt ℂ (invariantFactor a b) (yMap p)) : AnalyticAt ℂ (psi a b) p :=
  (analyticAt_fst.mul (hk.comp (yMap_analyticAt p))).prod
    (analyticAt_snd.mul (hh.comp (yMap_analyticAt p)))

theorem hasFDerivAt_psi (a b : ℝ) (p : PhaseSpace)
    (hk : AnalyticAt ℂ (timeFactor a b) (yMap p))
    (hh : AnalyticAt ℂ (invariantFactor a b) (yMap p)) :
    HasFDerivAt (psi a b) (psiDifferential a b p) p := by
  have hz : HasFDerivAt (fun q : PhaseSpace => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have hw : HasFDerivAt (fun q : PhaseSpace => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hy := hasFDerivAt_yMap p
  have hkc := hk.differentiableAt.hasDerivAt.hasFDerivAt.comp p hy
  have hhc := hh.differentiableAt.hasDerivAt.hasFDerivAt.comp p hy
  apply ((hz.mul hkc).prodMk (hw.mul hhc)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [psiDifferential,smul_eq_mul]
    ring
  · simp [psiDifferential,smul_eq_mul]
    ring

theorem psi_zero_M (a b : ℝ) (M : ℂ) : psi a b (0,M) = (0,M) := by
  simp [psi,yMap,timeFactor_zero,invariantFactor_zero]

theorem psiDifferential_zero_M (a b : ℝ) (M : ℂ) :
    psiDifferential a b (0,M) = ContinuousLinearMap.id ℂ PhaseSpace := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [psiDifferential,yDifferential,yMap,timeFactor_zero,invariantFactor_zero]
  · simp [psiDifferential,yDifferential,yMap,timeFactor_zero,invariantFactor_zero]

theorem psi_analyticAt_zero_M (a b : ℝ) (M : ℂ) : AnalyticAt ℂ (psi a b) (0,M) :=
  psi_analyticAt a b (0,M) (by simpa [yMap] using timeFactor_analyticAt_zero a b)
    (by simpa [yMap] using invariantFactor_analyticAt_zero a b)

theorem hasFDerivAt_psi_zero_M (a b : ℝ) (M : ℂ) :
    HasFDerivAt (psi a b) (ContinuousLinearMap.id ℂ PhaseSpace) (0,M) := by
  have h := hasFDerivAt_psi a b (0,M) (by simpa [yMap] using timeFactor_analyticAt_zero a b)
    (by simpa [yMap] using invariantFactor_analyticAt_zero a b)
  rw [psiDifferential_zero_M] at h
  exact h

theorem hasStrictFDerivAt_psi_zero_M (a b : ℝ) (M : ℂ) :
    HasStrictFDerivAt (psi a b) (ContinuousLinearMap.id ℂ PhaseSpace) (0,M) := by
  have h := (psi_analyticAt_zero_M a b M).hasStrictFDerivAt
  rw [(hasFDerivAt_psi_zero_M a b M).fderiv] at h
  exact h

theorem original_denominator_eq (b : ℝ) (p : PhaseSpace) :
    denominator b p.1 p.2 = baseDenominator b (yMap p) := by
  unfold denominator baseDenominator yMap
  ring

theorem field_first_normal_form (A a b : ℝ) (p : PhaseSpace)
    (hd : baseDenominator b (yMap p) ≠ 0) :
    (ActualScalarCharacteristicField.vectorField A a b p).1 =
      -(A : ℂ)*spatialPolynomial a b (yMap p)/(baseDenominator b (yMap p))^2 := by
  change -(A : ℂ)*(1+p.1*partialW a b p.1 p.2) = _
  rw [weighted_partialW,original_denominator_eq]
  unfold spatialPolynomial
  field_simp [hd]
  dsimp [yMap]
  ring

theorem field_second_normal_form (A a b : ℝ) (p : PhaseSpace) :
    (ActualScalarCharacteristicField.vectorField A a b p).2 =
      (A : ℂ)*(a : ℂ)*p.1*p.2^2*(1+(b : ℂ)*yMap p)/(baseDenominator b (yMap p))^2 := by
  change (A : ℂ)*p.1*partialZ a b p.1 p.2 = _
  rw [mul_assoc,weighted_partialZ,original_denominator_eq]
  dsimp [yMap]
  ring

theorem field_y_normal_form (A a b : ℝ) (p : PhaseSpace)
    (hd : baseDenominator b (yMap p) ≠ 0) :
    yDifferential p (ActualScalarCharacteristicField.vectorField A a b p) =
      -(A : ℂ)*p.1*p.2*turningFactor a b (yMap p)/baseDenominator b (yMap p) := by
  rw [yDifferential_apply,field_first_normal_form A a b p hd,field_second_normal_form]
  unfold spatialPolynomial turningFactor ComplexAnalyticPrimitive.scalarC
  field_simp [hd]
  unfold baseDenominator yMap
  ring

/-- The derivative of the actual Psi sends the original field to the actual constant field. -/
theorem actual_field_pushforward (A a b : ℝ) (p : PhaseSpace)
    (hk : AnalyticAt ℂ (timeFactor a b) (yMap p))
    (hh : AnalyticAt ℂ (invariantFactor a b) (yMap p))
    (hd : baseDenominator b (yMap p) ≠ 0) (ht : turningFactor a b (yMap p) ≠ 0)
    (hdh : HasDerivAt (invariantFactor a b) (invariantFactor a b (yMap p)*ComplexAnalyticPrimitive.q a b (yMap p)) (yMap p))
    (hid : spatialPolynomial a b (yMap p)*timeFactor a b (yMap p)+
      yMap p*baseDenominator b (yMap p)*turningFactor a b (yMap p)*deriv (timeFactor a b) (yMap p) =
        (baseDenominator b (yMap p))^2) :
    fderiv ℂ (psi a b) p (ActualScalarCharacteristicField.vectorField A a b p) = (-(A : ℂ),0) := by
  rw [(hasFDerivAt_psi a b p hk hh).fderiv,psiDifferential_apply]
  apply Prod.ext
  · rw [field_first_normal_form A a b p hd,field_y_normal_form A a b p hd]
    calc
      timeFactor a b (yMap p)*(-(A : ℂ)*spatialPolynomial a b (yMap p)/(baseDenominator b (yMap p))^2)+
          p.1*deriv (timeFactor a b) (yMap p)*
            (-(A : ℂ)*p.1*p.2*turningFactor a b (yMap p)/baseDenominator b (yMap p)) =
          -(A : ℂ)/(baseDenominator b (yMap p))^2*
            (spatialPolynomial a b (yMap p)*timeFactor a b (yMap p)+
              yMap p*baseDenominator b (yMap p)*turningFactor a b (yMap p)*deriv (timeFactor a b) (yMap p)) := by
        field_simp [hd]
        dsimp [yMap]
        ring
      _ = -(A : ℂ) := by rw [hid]; field_simp [hd]
  · rw [field_second_normal_form,field_y_normal_form A a b p hd,hdh.deriv]
    have hq : ComplexAnalyticPrimitive.q a b (yMap p) =
        (a : ℂ)*(1+(b : ℂ)*yMap p)/(baseDenominator b (yMap p)*turningFactor a b (yMap p)) := rfl
    rw [hq]
    field_simp [hd,ht]
    ring

/-- The true scalar disk supplies every hypothesis of the actual original-field pushforward. -/
theorem actual_phase_coordinate_domain (a b : ℝ) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ p : PhaseSpace, yMap p ∈ ball (0 : ℂ) eta →
      AnalyticAt ℂ (psi a b) p ∧ ∀ A : ℝ,
        fderiv ℂ (psi a b) p (ActualScalarCharacteristicField.vectorField A a b p) = (-(A : ℂ),0) := by
  obtain ⟨eta,heta,hh,_hs,_hE,_hK,hk,hdata⟩ := actual_scalar_coordinate_disk a b
  refine ⟨eta,heta,?_⟩
  intro p hp
  rcases hdata (yMap p) hp with ⟨hd,ht,hdh,_hds,hid⟩
  exact ⟨psi_analyticAt a b p (hk _ hp) (hh _ hp),
    fun A => actual_field_pushforward A a b p (hk _ hp) (hh _ hp) hd ht hdh hid⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicPhasePushforward
