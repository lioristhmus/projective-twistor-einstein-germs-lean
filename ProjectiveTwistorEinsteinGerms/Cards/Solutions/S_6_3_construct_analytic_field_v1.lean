module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_construct_analytic_field
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude

open scoped Topology BigOperators

open PrescribedMoserField

private theorem expansion (v : P9Pt) : (∑ j : Basis5, v j • basis j) = v := by
  funext i
  simp [basis, Finset.sum_apply, Pi.single_apply]

private theorem covecSum (A : P9Pt →L[ℂ] ℂ) (v : P9Pt) :
    (∑ j : Basis5, A (basis j) * v j) = A v := by
  conv_rhs => rw [← expansion v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem exteriorSum (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x v w : P9Pt) :
    (∑ j : Basis5, formDeriv α x (basis j) w * v j) = formDeriv α x v w := by
  unfold formDeriv
  conv_rhs => rw [← expansion v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem evaluatedSystem (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (γ : P9Pt →L[ℂ] ℂ) (x v : P9Pt)
    (horizontal : α x v = 0)
    (equation : ∀ w, α x w = 0 → formDeriv α x v w = -γ w) :
    (system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i))).mulVec v =
      rhs (fun i => α x (basis i)) (fun i => γ (basis i)) := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · exact (covecSum (α x) v).trans horizontal
  · let u := basis r.succ
    let w := (α x (basis 0)) • u - (α x u) • (basis 0)
    have hkw : α x w = 0 := by simp [w, mul_comm]
    have hw := equation w hkw
    have linear (j : Basis5) : formDeriv α x (basis j) w =
        α x (basis 0) * formDeriv α x (basis j) u - α x u * formDeriv α x (basis j) (basis 0) := by
      simp only [formDeriv, w, map_sub, map_smul, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      ring
    change (∑ j : Basis5, (α x (basis 0) * formDeriv α x (basis j) u -
      α x u * formDeriv α x (basis j) (basis 0)) * v j) = _
    simp_rw [← linear]
    rw [exteriorSum, hw]
    simp [rhs, w, u]

private theorem flatRowsUnit (r s : ℂ) : (flatRows r s).det ≠ 0 := by
  let B : Matrix Basis5 Basis5 ℂ :=
    ![![1,0,r,s,0], ![0,0,-1,0,0], ![0,1,0,0,0], ![0,0,0,0,1], ![0,0,0,-1,0]]
  have inv : flatRows r s * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [flatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem systemOnMarkedSky (α : P9Pt → P9Pt →L[ℂ] ℂ) (x : P9Pt)
    (value : α x = k5AlphaCLM x)
    (derivative : fderiv ℂ α x = fderiv ℂ k5AlphaCLM x) :
    system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i)) =
      flatRows (x 2) (x 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) x :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) x).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
  have eval (v w : P9Pt) : formDeriv α x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv
    rw [derivative, hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _
    simp
  ext i j
  refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [system, flatRows, value, k5AlphaCLM, basis, Pi.single_apply]
  · simp only [system, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;> norm_num [flatRows, value, k5AlphaCLM, eval, basis, Pi.single_apply]

private theorem systemImpliesContact
    (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (γ : P9Pt →L[ℂ] ℂ) (x v : P9Pt)
    (unit : α x (basis 0) ≠ 0)
    (hv : (system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i))).mulVec v =
      rhs (fun i => α x (basis i)) (fun i => γ (basis i))) :
    α x v = 0 ∧ ∀ w, α x w = 0 → formDeriv α x v w = -γ w := by
  let L : P9Pt →L[ℂ] ℂ := fderiv ℂ α x v -
    (ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ α x) + γ
  have hL (w : P9Pt) : L w = formDeriv α x v w + γ w := rfl
  have row0 := congrFun hv 0
  refine ⟨(covecSum (α x) v).symm.trans row0, ?_⟩
  have rows (i : Basis5) : α x (basis 0) * L (basis i) = α x (basis i) * L (basis 0) := by
    refine Fin.cases rfl (fun r => ?_) i
    have eq := congrFun hv r.succ
    change (∑ j : Basis5, (α x (basis 0) * formDeriv α x (basis j) (basis r.succ) -
      α x (basis r.succ) * formDeriv α x (basis j) (basis 0)) * v j) =
      -(α x (basis 0) * γ (basis r.succ) - α x (basis r.succ) * γ (basis 0)) at eq
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, exteriorSum] at eq
    rw [hL, hL]
    linear_combination eq
  intro w hw
  have eq : α x (basis 0) * L w = L (basis 0) * α x w := by
    rw [← covecSum L w, ← covecSum (α x) w, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, rows j]
    ring
  rw [hw, mul_zero] at eq
  exact eq_neg_of_add_eq_zero_left ((hL w) ▸ (mul_eq_zero.mp eq).resolve_left unit)

/-- Solve the manuscript's prescribed Moser equations with the actual
coordinate form and exterior derivative, without assuming a preexisting
field. All arguments may vary jointly with position, path time and amplitude. -/
private theorem PrescribedMoserField.constructAnalyticField {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : E → P9Pt → P9Pt →L[ℂ] ℂ) (γ : E → P9Pt →L[ℂ] ℂ)
    (x : E → P9Pt) (p : E)
    (aa : ∀ i, AnalyticAt ℂ (fun e => α e (x e) (basis i)) p)
    (ad : ∀ i, AnalyticAt ℂ (fun e => γ e (basis i)) p)
    (aw : ∀ j i, AnalyticAt ℂ (fun e => formDeriv (α e) (x e) (basis j) (basis i)) p)
    (value : α p (x p) = k5AlphaCLM (x p))
    (derivative : fderiv ℂ (α p) (x p) = fderiv ℂ k5AlphaCLM (x p)) :
    let field := fun e => canonicalField (α e) (γ e) (x e)
    AnalyticAt ℂ field p ∧
      ∀ᶠ e in 𝓝 p, ∀ v : P9Pt, v = field e ↔
        α e (x e) v = 0 ∧ ∀ w, α e (x e) w = 0 → formDeriv (α e) (x e) v w = -γ e w := by
  let a := fun e i => α e (x e) (basis i)
  let b := fun e => rhs (a e) (fun i => γ e (basis i))
  let A : E → Matrix Basis5 Basis5 ℂ := fun e => system (a e)
    (fun j i => formDeriv (α e) (x e) (basis j) (basis i))
  have hA (i j : Basis5) : AnalyticAt ℂ (fun e => A e i j) p := by
    refine Fin.cases (aa j) (fun k => ?_) i
    exact ((aa 0).fun_mul (aw j k.succ)).sub ((aa k.succ).fun_mul (aw j 0))
  have hB (i : Basis5) : AnalyticAt ℂ (fun e => b e i) p := by
    refine Fin.cases analyticAt_const (fun k => ?_) i
    exact (((aa 0).fun_mul (ad k.succ)).sub ((aa k.succ).fun_mul (ad 0))).neg
  have heq : A p = flatRows (x p 2) (x p 3) := systemOnMarkedSky _ _ value derivative
  have hd : (A p).det ≠ 0 := heq ▸ flatRowsUnit _ _
  let field := fun e => ((A e)⁻¹).mulVec (b e)
  have hfield : AnalyticAt ℂ field p := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun e => ∑ j : Basis5, (A e)⁻¹ i j * b e j) p
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component A hA hd i j).fun_mul (hB j)
  have h0 : α p (x p) (basis 0) ≠ 0 := by simp [value,k5AlphaCLM,basis]
  refine ⟨hfield,?_⟩
  filter_upwards [(AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hd,
    (aa 0).continuousAt.eventually_ne h0] with e he hu
  intro v
  have detUnit := isUnit_iff_ne_zero.mpr he
  constructor
  · rintro rfl
    apply systemImpliesContact _ _ _ _ hu
    change (A e).mulVec (((A e)⁻¹).mulVec (b e)) = b e
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ detUnit,Matrix.one_mulVec]
  · rintro ⟨hor,eq⟩
    have hx := evaluatedSystem _ _ _ v hor eq
    change (A e).mulVec v = b e at hx
    change v = ((A e)⁻¹).mulVec (b e)
    rw [← hx,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ detUnit,Matrix.one_mulVec]

/-- The card `T_6_3_construct_analytic_field`. -/
theorem S_6_3_construct_analytic_field_v1 :
    T_6_3_construct_analytic_field := by
  unfold T_6_3_construct_analytic_field
  intro E x_2 x_3 α γ x p aa ad aw value derivative
  exact @PrescribedMoserField.constructAnalyticField E x_2 x_3 α γ x p aa ad aw value derivative

end ProjectiveTwistorEinsteinGerms.Cards
