module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial

theorem S_c_1_local_primitive_v1.c1DirectionApply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem S_c_1_local_primitive_v1.c1DirectionX (k : Index → ℂ) (i : Index) : wRayD k (X i) = C (k i) := by
  rw [S_c_1_local_primitive_v1.c1DirectionApply, Finset.sum_eq_single i]
  · simp [C_eq_smul_one]
  · intro j _ hji
    rw [pderiv_X_of_ne (Ne.symm hji), smul_zero]
  · simp

theorem S_c_1_local_primitive_v1.c1ReturnConstantOnRay (k : Index → ℂ) (L : D5Poly) (hL : wRayD k L = 1)
    (p : D5Poly) : wRayD k (c1ReturnToSlice k L p) = 0 := by
  have coord (i : Index) : wRayD k (c1ReturnToSlice k L (X i)) = 0 := by
    rw [c1ReturnToSlice, aeval_X, map_sub, Derivation.map_smul, S_c_1_local_primitive_v1.c1DirectionX, hL, C_eq_smul_one, sub_self]
  induction p using MvPolynomial.induction_on with
  | C c => rw [c1ReturnToSlice, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp only [map_mul, Derivation.leibniz, coord, hp, smul_zero, add_zero]

theorem S_c_1_local_primitive_v1.c1ReturnEvalOnSlice (k : Index → ℂ) (L : D5Poly) (x : Index → ℂ)
    (hx : eval x L = 0) (p : D5Poly) : eval x (c1ReturnToSlice k L p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [c1ReturnToSlice, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, c1ReturnToSlice, aeval_X, map_sub, eval_X]
    simp [MvPolynomial.smul_eval, hx]

theorem S_c_1_local_primitive_v1.c1FixedPrimitiveSpec (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (n : ℕ) (a : Index) (k : Index → ℂ) (ka : k a = 1)
    (L q : D5Poly) (hL : L ∈ d5Hom 1) (hLk : wRayD k L = 1) (hq : q ∈ d5Hom n) :
    c1FixedPrimitive n a k L q ∈ d5Hom (n + 1) ∧
    wRayD k (c1FixedPrimitive n a k L q) = ((n : ℂ) + 1) • q ∧
    ∀ x : Index → ℂ, eval x L = 0 → eval x (c1FixedPrimitive n a k L q) = 0 := by
  obtain ⟨hdeg, hright⟩ := (twice n a k ka).1 q hq
  let b := wRayD k (wRayI2 a k q)
  have hb : b ∈ d5Hom (n + 1) := by
    dsimp [b]
    rw [S_c_1_local_primitive_v1.c1DirectionApply]
    apply Submodule.sum_mem
    intro i _
    exact (d5Hom (n + 1)).smul_mem _ (by simpa [d5PD] using (lower (n+2) i _ hdeg).1)
  have coords (i : Index) : (X i - k i • L) ∈ d5Hom 1 :=
    (d5Hom 1).sub_mem (isHomogeneous_X ℂ i) ((d5Hom 1).smul_mem _ hL)
  have hproj : c1ReturnToSlice k L b ∈ d5Hom (n+1) := by
    have H : b.IsHomogeneous (n+1) := hb
    change ((aeval (fun i => X i - k i • L)) b).IsHomogeneous (n+1)
    simpa using H.aeval (g := fun i => X i - k i • L) coords
  refine ⟨(d5Hom _).smul_mem _ ((d5Hom _).sub_mem hb hproj), ?_, ?_⟩
  · simp only [c1FixedPrimitive, Derivation.map_smul, map_sub, hright, S_c_1_local_primitive_v1.c1ReturnConstantOnRay k L hLk,
      sub_zero]
  · intro x hx
    simp [c1FixedPrimitive, MvPolynomial.smul_eval, S_c_1_local_primitive_v1.c1ReturnEvalOnSlice k L x hx]

end

section

open FixedTangent MvPolynomial Complex MeasureTheory Metric Set
open scoped NNReal

theorem S_c_1_local_primitive_v1.c1ContinuousCircleParameters {X : Type}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (S : Set X) (hS : IsLocallyClosed S) (F : X → ℂ → ℂ) (r : ℝ)
    (hF : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (S ×ˢ sphere 0 |r|)) :
    ContinuousOn (fun x => circleIntegral (F x) 0 r) S := by
  let _ : LocallyCompactSpace S := hS.locallyCompactSpace
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : S => circleIntegral (F x.val) 0 r)
  let G : S → ℝ → ℂ :=
    fun x θ => deriv (circleMap 0 r) θ • F x.val (circleMap 0 r θ)
  have hParam : Continuous (fun p : S × ℝ => (p.1.val, circleMap 0 r p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_circleMap 0 r).comp continuous_snd)
  have hData : Continuous (fun p : S × ℝ => F p.1.val (circleMap 0 r p.2)) :=
    hF.comp_continuous hParam (fun p => ⟨p.1.property, circleMap_mem_sphere' 0 r p.2⟩)
  have hVelocity : Continuous (fun p : S × ℝ => deriv (circleMap 0 r) p.2) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
  have hG : Continuous (Function.uncurry G) := hVelocity.smul hData
  have H := continuous_parametric_integral_of_continuous (μ := volume) hG
    (s := Icc 0 (2 * Real.pi)) isCompact_Icc
  simpa only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Icc_eq_integral_Ioc, G] using H

theorem S_c_1_local_primitive_v1.c1NonzeroCauchyDenominator {r : ℝ} {z w : ℂ}
    (hz : z ∈ sphere 0 r) (hw : w ∈ ball 0 r) : z - w ≠ 0 := by
  intro h
  have hzw := sub_eq_zero.mp h
  subst z
  exact (ne_of_lt (mem_ball.mp hw)) (mem_sphere.mp hz)

theorem S_c_1_local_primitive_v1.appendixCProductCauchyDifferentiable (circleDiff : T_holo_circle_integral_differentiable)
    (R₁ R₂ : ℝ≥0) (h₁ : 0 < R₁) (h₂ : 0 < R₂) (f : ℂ × ℂ → ℂ)
    (hF : ContinuousOn f (sphere 0 R₁ ×ˢ sphere 0 R₂)) :
    DifferentiableOn ℂ (appendixCProductCauchy R₁ R₂ f) (ball 0 R₁ ×ˢ ball 0 R₂) := by
  let B₁ : Set ℂ := ball 0 R₁
  let B₂ : Set ℂ := ball 0 R₂
  let S₁ : Set ℂ := sphere 0 R₁
  let S₂ : Set ℂ := sphere 0 R₂
  let U : Set (ℂ × ℂ) := B₁ ×ˢ B₂
  let V : Set (ℂ × ℂ) := B₂ ×ˢ S₁
  let inner : ℂ × ℂ → ℂ :=
    fun q => appendixCBoundaryCauchy R₂ (fun z₂ => f (q.2, z₂)) q.1
  have abs₁ : |(R₁ : ℝ)| = R₁ := abs_of_pos (NNReal.coe_pos.mpr h₁)
  have abs₂ : |(R₂ : ℝ)| = R₂ := abs_of_nonneg R₂.coe_nonneg
  have hV : IsLocallyClosed V := by
    refine ⟨Prod.fst ⁻¹' B₂, Prod.snd ⁻¹' S₁, isOpen_ball.preimage continuous_fst,
      isClosed_sphere.preimage continuous_snd, rfl⟩
  have hInnerData :
      ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p.2 - p.1.1)⁻¹ • f (p.1.2, p.2))
        (V ×ˢ S₂) := by
    have hKernel : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p.2 - p.1.1)⁻¹) (V ×ˢ S₂) :=
      (continuous_snd.sub (continuous_fst.comp continuous_fst)).continuousOn.inv₀
        (fun _ hp => S_c_1_local_primitive_v1.c1NonzeroCauchyDenominator hp.2 hp.1.1)
    have hData : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => f (p.1.2, p.2)) (V ×ˢ S₂) :=
      hF.comp' ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun _ hp => ⟨hp.1.2, hp.2⟩)
    exact hKernel.smul hData
  have hInner : ContinuousOn inner V := by
    have h := S_c_1_local_primitive_v1.c1ContinuousCircleParameters V hV
      (fun q z₂ => (z₂ - q.1)⁻¹ • f (q.2, z₂)) R₂ (by simpa only [abs₂] using hInnerData)
    exact h.fun_const_smul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
  let F : (ℂ × ℂ) → ℂ → ℂ := fun q z₁ => (z₁ - q.1)⁻¹ • inner (q.2, z₁)
  have hOuterData : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => F p.1 p.2) (U ×ˢ S₁) := by
    have hKernel : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p.2 - p.1.1)⁻¹) (U ×ˢ S₁) :=
      (continuous_snd.sub (continuous_fst.comp continuous_fst)).continuousOn.inv₀
        (fun _ hp => S_c_1_local_primitive_v1.c1NonzeroCauchyDenominator hp.2 hp.1.1)
    have hData : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => inner (p.1.2, p.2)) (U ×ˢ S₁) :=
      hInner.comp' ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun _ hp => ⟨hp.1.2, hp.2⟩)
    exact hKernel.smul hData
  have hOuterDiff : ∀ z₁ ∈ S₁, DifferentiableOn ℂ (fun q => F q z₁) U := by
    intro z₁ hz₁
    have hData : ContinuousOn (fun z₂ => f (z₁, z₂)) S₂ :=
      hF.comp' (continuous_const.prodMk continuous_id).continuousOn (fun _ hz₂ => ⟨hz₁, hz₂⟩)
    have hInt : CircleIntegrable (fun z₂ => f (z₁, z₂)) 0 R₂ :=
      (show ContinuousOn (fun z₂ => f (z₁, z₂)) (sphere 0 |(R₂ : ℝ)|) by
        simpa only [abs₂] using hData).circleIntegrable'
    have hCauchy : DifferentiableOn ℂ (appendixCBoundaryCauchy R₂ (fun z₂ => f (z₁, z₂))) B₂ := by
      simpa only [appendixCBoundaryCauchy, B₂, Metric.eball_coe] using!
        (hasFPowerSeriesOn_cauchy_integral hInt h₂).differentiableOn
    have hInnerDiff : DifferentiableOn ℂ (fun q : ℂ × ℂ => inner (q.2, z₁)) U :=
      hCauchy.comp differentiable_snd.differentiableOn (fun _ hq => hq.2)
    have hKernel : DifferentiableOn ℂ (fun q : ℂ × ℂ => (z₁ - q.1)⁻¹) U :=
      ((differentiableOn_const z₁).sub differentiable_fst.differentiableOn).inv
        (fun _ hq => S_c_1_local_primitive_v1.c1NonzeroCauchyDenominator hz₁ hq.1)
    exact hKernel.smul hInnerDiff
  have h := circleDiff (ℂ × ℂ) U F 0 R₁ (isOpen_ball.prod isOpen_ball)
    (by simpa only [abs₁] using hOuterData) (by simpa only [abs₁] using hOuterDiff)
  exact h.fun_const_smul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)

theorem S_c_1_local_primitive_v1.appendixCProjectPolynomialCoeff (R₁ R₂ : ℝ≥0) (m : ℕ) (A : ℂ × ℂ → D5Poly)
    (q : ℂ × ℂ) (e : Index →₀ ℕ) :
    (appendixCProjectPolynomial R₁ R₂ m A q).coeff e =
      if e.degree = m then appendixCProductCauchy R₁ R₂ (fun z => (A z).coeff e) q else 0 := by
  classical
  simp [appendixCProjectPolynomial, MvPolynomial.coeff_monomial]

theorem S_c_1_local_primitive_v1.appendixCProjectPolynomialHomogeneous (R₁ R₂ : ℝ≥0) (m : ℕ)
    (A : ℂ × ℂ → D5Poly) (q : ℂ × ℂ) :
    appendixCProjectPolynomial R₁ R₂ m A q ∈ d5Hom m := by
  classical
  unfold appendixCProjectPolynomial
  apply (d5Hom m).sum_mem
  intro e he
  have memE : e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset ↔ e.degree = m :=
    Set.Finite.mem_toFinset _
  have hedeg : e.degree = m := memE.mp he
  exact isHomogeneous_monomial _ hedeg

theorem S_c_1_local_primitive_v1.appendixCProjectPolynomialHolomorphic (circleDiff : T_holo_circle_integral_differentiable)
    (R₁ R₂ : ℝ≥0) (h₁ : 0 < R₁) (h₂ : 0 < R₂) (m : ℕ) (A : ℂ × ℂ → D5Poly)
    (hA : ∀ e : Index →₀ ℕ, ContinuousOn (fun z => (A z).coeff e) (sphere 0 R₁ ×ˢ sphere 0 R₂))
    (e : Index →₀ ℕ) : DifferentiableOn ℂ
      (fun q => (appendixCProjectPolynomial R₁ R₂ m A q).coeff e) (ball 0 R₁ ×ˢ ball 0 R₂) := by
  by_cases he : e.degree = m
  · simpa only [S_c_1_local_primitive_v1.appendixCProjectPolynomialCoeff, ite_eq_left he] using
      S_c_1_local_primitive_v1.appendixCProductCauchyDifferentiable circleDiff R₁ R₂ h₁ h₂ (fun z => (A z).coeff e) (hA e)
  · simpa only [S_c_1_local_primitive_v1.appendixCProjectPolynomialCoeff, ite_eq_right he] using
      (differentiableOn_const (c := (0 : ℂ)) :
        DifferentiableOn ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) (ball 0 R₁ ×ˢ ball 0 R₂))

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

abbrev S_c_1_local_primitive_v1.SkyCoord := ℂ × ℂ

inductive S_c_1_local_primitive_v1.C1FiniteHol (U : Set S_c_1_local_primitive_v1.SkyCoord) : (S_c_1_local_primitive_v1.SkyCoord → D5Poly) → Prop where
  | term (h : S_c_1_local_primitive_v1.SkyCoord → ℂ) (dh : DifferentiableOn ℂ h U) (p : D5Poly) :
      S_c_1_local_primitive_v1.C1FiniteHol U (fun q => h q • p)
  | add {F G} : S_c_1_local_primitive_v1.C1FiniteHol U F → S_c_1_local_primitive_v1.C1FiniteHol U G → S_c_1_local_primitive_v1.C1FiniteHol U (fun q => F q + G q)

theorem S_c_1_local_primitive_v1.c1FiniteHolConst {U : Set S_c_1_local_primitive_v1.SkyCoord} (p : D5Poly) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun _ => p) := by
  simpa using S_c_1_local_primitive_v1.C1FiniteHol.term (fun _ => 1) (differentiableOn_const 1) p

theorem S_c_1_local_primitive_v1.c1FiniteHolCoeff {U : Set S_c_1_local_primitive_v1.SkyCoord} {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hf : S_c_1_local_primitive_v1.C1FiniteHol U F) : appendixCAngularHolomorphic U F := by
  intro e
  induction hf with
  | term h dh p => simpa [coeff_smul, Pi.mul_def] using dh.mul (differentiableOn_const (p.coeff e))
  | add _ _ hf hg => simpa [Pi.add_def] using hf.add hg

theorem S_c_1_local_primitive_v1.c1FiniteHolSmul {U : Set S_c_1_local_primitive_v1.SkyCoord} {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) (h : S_c_1_local_primitive_v1.SkyCoord → ℂ) (dh : DifferentiableOn ℂ h U) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun q => h q • F q) := by
  induction hF with
  | term g dg p => simpa [smul_smul] using S_c_1_local_primitive_v1.C1FiniteHol.term (fun q => h q * g q) (dh.mul dg) p
  | add hf hg ihf ihg => simpa [smul_add] using S_c_1_local_primitive_v1.C1FiniteHol.add ihf ihg

theorem S_c_1_local_primitive_v1.c1FiniteHolSub {U : Set S_c_1_local_primitive_v1.SkyCoord} {F G : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) (hG : S_c_1_local_primitive_v1.C1FiniteHol U G) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun q => F q - G q) := by
  have hG' := S_c_1_local_primitive_v1.c1FiniteHolSmul hG (fun _ => -1) (differentiableOn_const (-1))
  simpa only [neg_one_smul, sub_eq_add_neg] using S_c_1_local_primitive_v1.C1FiniteHol.add hF hG'

theorem S_c_1_local_primitive_v1.c1FiniteHolLinear {U : Set S_c_1_local_primitive_v1.SkyCoord} {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) (L : D5Poly →ₗ[ℂ] D5Poly) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun q => L (F q)) := by
  induction hF with
  | term h dh p => simpa using S_c_1_local_primitive_v1.C1FiniteHol.term h dh (L p)
  | add hf hg ihf ihg => simpa using S_c_1_local_primitive_v1.C1FiniteHol.add ihf ihg

theorem S_c_1_local_primitive_v1.c1FiniteHolMul {U : Set S_c_1_local_primitive_v1.SkyCoord} {F G : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) (hG : S_c_1_local_primitive_v1.C1FiniteHol U G) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun q => F q * G q) := by
  induction hF with
  | term h dh p =>
      have fixed := S_c_1_local_primitive_v1.c1FiniteHolLinear hG (LinearMap.mulLeft ℂ p)
      simpa [smul_mul_assoc] using S_c_1_local_primitive_v1.c1FiniteHolSmul fixed h dh
  | add hf hg ihf ihg => simpa [add_mul] using S_c_1_local_primitive_v1.C1FiniteHol.add ihf ihg

theorem S_c_1_local_primitive_v1.c1FiniteHolAeval {U : Set S_c_1_local_primitive_v1.SkyCoord} (V : S_c_1_local_primitive_v1.SkyCoord → Index → D5Poly)
    (hV : ∀ i, S_c_1_local_primitive_v1.C1FiniteHol U (fun q => V q i)) {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) : S_c_1_local_primitive_v1.C1FiniteHol U (fun q => aeval (V q) (F q)) := by
  have fixed (p : D5Poly) : S_c_1_local_primitive_v1.C1FiniteHol U (fun q => aeval (V q) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using (S_c_1_local_primitive_v1.c1FiniteHolConst (U := U) (C c))
    | add p r hp hr => simpa using S_c_1_local_primitive_v1.C1FiniteHol.add hp hr
    | mul_X p i hp => simpa using S_c_1_local_primitive_v1.c1FiniteHolMul hp (hV i)
  induction hF with
  | term h dh p => simpa using S_c_1_local_primitive_v1.c1FiniteHolSmul (fixed p) h dh
  | add hf hg ihf ihg => simpa using S_c_1_local_primitive_v1.C1FiniteHol.add ihf ihg

theorem S_c_1_local_primitive_v1.c1FiniteHolSum {U : Set S_c_1_local_primitive_v1.SkyCoord} {J : Type} (I : Finset J)
    (F : J → S_c_1_local_primitive_v1.SkyCoord → D5Poly) (hf : ∀ i ∈ I, S_c_1_local_primitive_v1.C1FiniteHol U (F i)) :
    S_c_1_local_primitive_v1.C1FiniteHol U (fun q => ∑ i ∈ I, F i q) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using S_c_1_local_primitive_v1.c1FiniteHolConst (U := U) 0
  | insert i I hi ih =>
    simpa [hi] using S_c_1_local_primitive_v1.C1FiniteHol.add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem S_c_1_local_primitive_v1.c1FiniteHolExpansion {U : Set S_c_1_local_primitive_v1.SkyCoord} {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : appendixCAngularHolomorphic U F) (m : ℕ) (deg : ∀ q ∈ U, F q ∈ d5Hom m) :
    ∃ G : S_c_1_local_primitive_v1.SkyCoord → D5Poly, S_c_1_local_primitive_v1.C1FiniteHol U G ∧ EqOn G F U := by
  classical
  let E := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have memE (e : Index →₀ ℕ) : e ∈ E ↔ e.degree = m := Set.Finite.mem_toFinset _
  let G : S_c_1_local_primitive_v1.SkyCoord → D5Poly := fun q => ∑ e ∈ E, (F q).coeff e • monomial e 1
  refine ⟨G, S_c_1_local_primitive_v1.c1FiniteHolSum E _ (fun e _ => S_c_1_local_primitive_v1.C1FiniteHol.term _ (hF e) (monomial e 1)), ?_⟩
  intro q hq
  apply MvPolynomial.ext
  intro e
  have hCoeff : (G q).coeff e = if e ∈ E then (F q).coeff e else 0 := by
    simp [G, coeff_monomial]
  rw [hCoeff]
  by_cases he : e ∈ E
  · simp [he]
  · have hZero := (show (F q).IsHomogeneous m from deg q hq).coeff_eq_zero
      (fun h => he ((memE e).mpr h))
    simp [he, hZero]

theorem S_c_1_local_primitive_v1.c1RayDerivativeApply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem S_c_1_local_primitive_v1.c1FiniteHolRay {U : Set S_c_1_local_primitive_v1.SkyCoord} (k : S_c_1_local_primitive_v1.SkyCoord → Index → ℂ)
    (hk : ∀ i, DifferentiableOn ℂ (fun q => k q i) U) {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) : S_c_1_local_primitive_v1.C1FiniteHol U (fun q => wRayD (k q) (F q)) := by
  simpa only [S_c_1_local_primitive_v1.c1RayDerivativeApply] using
    S_c_1_local_primitive_v1.c1FiniteHolSum Finset.univ (fun i q => k q i • pderiv i (F q)) (fun i _ =>
      S_c_1_local_primitive_v1.c1FiniteHolSmul (S_c_1_local_primitive_v1.c1FiniteHolLinear hF (pderiv i).toLinearMap) _ (hk i))

theorem S_c_1_local_primitive_v1.c1FiniteHolShear {U : Set S_c_1_local_primitive_v1.SkyCoord} (a : Index) (k : S_c_1_local_primitive_v1.SkyCoord → Index → ℂ)
    (hk : ∀ i, DifferentiableOn ℂ (fun q => k q i) U) {F : S_c_1_local_primitive_v1.SkyCoord → D5Poly}
    (hF : S_c_1_local_primitive_v1.C1FiniteHol U F) : S_c_1_local_primitive_v1.C1FiniteHol U (fun q => wShear a (k q) (F q)) := by
  unfold wShear
  apply S_c_1_local_primitive_v1.c1FiniteHolAeval _ _ hF
  intro i
  by_cases h : i = a
  · simpa [h] using S_c_1_local_primitive_v1.c1FiniteHolConst (U := U) (X a)
  · simpa [h, MvPolynomial.C_mul'] using
      S_c_1_local_primitive_v1.C1FiniteHol.add (S_c_1_local_primitive_v1.c1FiniteHolConst (U := U) (X i)) (S_c_1_local_primitive_v1.C1FiniteHol.term _ (hk i) (X a))

theorem S_c_1_local_primitive_v1.appendixCAngularRayDerivative (U : Set (ℂ × ℂ)) (m : ℕ) (k : ℂ × ℂ → Index → ℂ)
    (hk : ∀ i, DifferentiableOn ℂ (fun q => k q i) U) (F : ℂ × ℂ → D5Poly)
    (hF : appendixCAngularHolomorphic U F) (deg : ∀ q ∈ U, F q ∈ d5Hom m) :
    appendixCAngularHolomorphic U (fun q => wRayD (k q) (F q)) := by
  obtain ⟨G, hG, eq⟩ := S_c_1_local_primitive_v1.c1FiniteHolExpansion hF m deg
  intro e
  apply (S_c_1_local_primitive_v1.c1FiniteHolCoeff (S_c_1_local_primitive_v1.c1FiniteHolRay k hk hG) e).congr
  intro q hq
  rw [eq hq]

theorem S_c_1_local_primitive_v1.appendixCAngularFixedPrimitive (U : Set (ℂ × ℂ)) (m : ℕ) (i : Index)
    (k : ℂ × ℂ → Index → ℂ) (hk : ∀ j, DifferentiableOn ℂ (fun q => k q j) U)
    (L B : ℂ × ℂ → D5Poly) (hL : appendixCAngularHolomorphic U L)
    (hB : appendixCAngularHolomorphic U B)
    (Ldeg : ∀ q ∈ U, L q ∈ d5Hom 1) (Bdeg : ∀ q ∈ U, B q ∈ d5Hom m) :
    appendixCAngularHolomorphic U (fun q => c1FixedPrimitive m i (k q) (L q) (B q)) := by
  obtain ⟨L', hL', eqL⟩ := S_c_1_local_primitive_v1.c1FiniteHolExpansion hL 1 Ldeg
  obtain ⟨B', hB', eqB⟩ := S_c_1_local_primitive_v1.c1FiniteHolExpansion hB m Bdeg
  have hI : S_c_1_local_primitive_v1.C1FiniteHol U (fun q => wRayI2 i (k q) (B' q)) := by
    unfold wRayI2
    apply S_c_1_local_primitive_v1.c1FiniteHolShear i _ (fun j => (hk j).neg)
    apply S_c_1_local_primitive_v1.c1FiniteHolLinear _ (wSliceI i)
    apply S_c_1_local_primitive_v1.c1FiniteHolLinear _ (wSliceI i)
    exact S_c_1_local_primitive_v1.c1FiniteHolShear i k hk hB'
  have hD := S_c_1_local_primitive_v1.c1FiniteHolRay k hk hI
  have hReturn : S_c_1_local_primitive_v1.C1FiniteHol U
      (fun q => c1ReturnToSlice (k q) (L' q) (wRayD (k q) (wRayI2 i (k q) (B' q)))) := by
    unfold c1ReturnToSlice
    apply S_c_1_local_primitive_v1.c1FiniteHolAeval _ _ hD
    intro j
    exact S_c_1_local_primitive_v1.c1FiniteHolSub (S_c_1_local_primitive_v1.c1FiniteHolConst (X j)) (S_c_1_local_primitive_v1.c1FiniteHolSmul hL' _ (hk j))
  have hC := S_c_1_local_primitive_v1.c1FiniteHolCoeff
    (S_c_1_local_primitive_v1.c1FiniteHolSmul (S_c_1_local_primitive_v1.c1FiniteHolSub hD hReturn) _ (differentiableOn_const ((m : ℂ) + 1)))
  intro e
  apply (hC e).congr
  intro q hq
  simp only [c1FixedPrimitive, eqL hq, eqB hq]

theorem S_c_1_local_primitive_v1.appendixCCorrectedPrimitiveSpec
    (circleDiff : T_holo_circle_integral_differentiable)
    (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (R₁ R₂ : ℝ≥0) (h₁ : 0 < R₁) (h₂ : 0 < R₂) (m : ℕ) (i : Index)
    (k : ℂ × ℂ → Index → ℂ) (L A b : ℂ × ℂ → D5Poly)
    (hA : ∀ e : Index →₀ ℕ, ContinuousOn (fun q => (A q).coeff e) (sphere 0 R₁ ×ˢ sphere 0 R₂)) :
    let U : Set (ℂ × ℂ) := ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂
    (∀ j, DifferentiableOn ℂ (fun q => k q j) U) →
    appendixCAngularHolomorphic U L → appendixCAngularHolomorphic U b →
    (∀ q ∈ U, k q i = 1 ∧ L q ∈ d5Hom 1 ∧ wRayD (k q) (L q) = 1 ∧
      b q ∈ d5Hom m ∧ wRayD (k q) (A q) = ((m : ℂ) + 1) • b q) →
    let a := appendixCCorrectedPrimitive R₁ R₂ m i k L A b
    appendixCAngularHolomorphic U a ∧
    ∀ q ∈ U, a q ∈ d5Hom (m + 1) ∧ wRayD (k q) (a q) = ((m : ℂ) + 1) • b q ∧
      let w := A q - appendixCProjectPolynomial R₁ R₂ (m + 1) A q
      a q = A q - (w - c1FixedPrimitive m i (k q) (L q) (((m : ℂ) + 1)⁻¹ • wRayD (k q) w)) := by
  let U : Set (ℂ × ℂ) := ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂
  change (∀ j, DifferentiableOn ℂ (fun q => k q j) U) →
    appendixCAngularHolomorphic U L → appendixCAngularHolomorphic U b → _
  intro hk hL hb hRight
  let PA := appendixCProjectPolynomial R₁ R₂ (m + 1) A
  let n : ℂ := (m : ℂ) + 1
  have hn : n ≠ 0 := by
    change ((m : ℂ) + 1) ≠ 0
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let err : ℂ × ℂ → D5Poly := fun q => b q - n⁻¹ • wRayD (k q) (PA q)
  have hPA : appendixCAngularHolomorphic U PA :=
    S_c_1_local_primitive_v1.appendixCProjectPolynomialHolomorphic circleDiff R₁ R₂ h₁ h₂ (m + 1) A hA
  have degPA (q) : PA q ∈ d5Hom (m + 1) := S_c_1_local_primitive_v1.appendixCProjectPolynomialHomogeneous R₁ R₂ _ A q
  have degErr (q) (hq : q ∈ U) : err q ∈ d5Hom m := by
    change b q - n⁻¹ • wRayD (k q) (PA q) ∈ d5Hom m
    apply (d5Hom m).sub_mem (hRight q hq).2.2.2.1
    apply (d5Hom m).smul_mem
    rw [S_c_1_local_primitive_v1.c1RayDerivativeApply]
    apply (d5Hom m).sum_mem
    intro j _
    exact (d5Hom m).smul_mem _ (by simpa [d5PD] using (lower (m + 1) j (PA q) (degPA q)).1)
  have holErr : appendixCAngularHolomorphic U err := by
    have holD := S_c_1_local_primitive_v1.appendixCAngularRayDerivative U (m + 1) k hk PA hPA (fun q _ => degPA q)
    intro e
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change DifferentiableOn ℂ (fun q => read (b q - n⁻¹ • wRayD (k q) (PA q))) U
    simpa only [map_sub, map_smul] using! (hb e).fun_sub ((holD e).fun_const_smul n⁻¹)
  have holR := S_c_1_local_primitive_v1.appendixCAngularFixedPrimitive U m i k hk L err hL holErr
    (fun q hq => (hRight q hq).2.1) degErr
  refine ⟨fun e => ?_, ?_⟩
  · let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change DifferentiableOn ℂ
      (fun q => read (PA q + c1FixedPrimitive m i (k q) (L q) (err q))) U
    simpa only [map_add] using! (hPA e).fun_add (holR e)
  · intro q hq
    obtain ⟨hpivot, degL, dL, _, dA⟩ := hRight q hq
    obtain ⟨degR, dR, _⟩ :=
      S_c_1_local_primitive_v1.c1FixedPrimitiveSpec twice lower m i (k q) hpivot (L q) (err q) degL dL (degErr q hq)
    change PA q + c1FixedPrimitive m i (k q) (L q) (err q) ∈ d5Hom (m + 1) ∧
      wRayD (k q) (PA q + c1FixedPrimitive m i (k q) (L q) (err q)) = n • b q ∧ _
    refine ⟨(d5Hom _).add_mem (degPA q) degR, ?_, ?_⟩
    · rw [map_add, dR]
      change wRayD (k q) (PA q) + n • (b q - n⁻¹ • wRayD (k q) (PA q)) = n • b q
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul, add_comm, sub_add_cancel]
    · have normD : n⁻¹ • wRayD (k q) (A q - PA q) = err q := by
        change wRayD (k q) (A q) = n • b q at dA
        simp only [err, map_sub, smul_sub, dA, smul_smul, inv_mul_cancel₀ hn, one_smul]
      change PA q + c1FixedPrimitive m i (k q) (L q) (err q) =
        A q - (A q - PA q - c1FixedPrimitive m i (k q) (L q) (n⁻¹ • wRayD (k q) (A q - PA q)))
      rw [normD]
      abel

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

theorem S_c_1_local_primitive_v1.c1UnitPivot (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := by
  simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]

theorem S_c_1_local_primitive_v1.c1UnitRayHol (P : GenerationPresentation) (s : P1P1Chart) (a : Index) :
    Differentiable ℂ (fun q => appendixCUnitChartRay P s q a) := by
  have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Differentiable ℂ f) :
      Differentiable ℂ (fun q => p1Spinor b (f q) j) := by
    unfold p1Spinor
    split <;> first | exact differentiable_const _ | exact hf
  exact (spin _ _ _ differentiable_fst.neg).mul (spin _ _ _ differentiable_snd.neg)

theorem S_c_1_local_primitive_v1.c1RayOnVariable (k : Index → ℂ) (a : Index) (ha : k a = 1) :
    wRayD k (X a) = 1 := by
  have unpack (f : D5Poly) : wRayD k f = ∑ j, k j • pderiv j f := by
    change ((∑ j, k j • pderiv j : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) f = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  rw [unpack, Finset.sum_eq_single a]
  · simp [ha]
  · intro j _ hja
    rw [pderiv_X_of_ne (Ne.symm hja), smul_zero]
  · simp

theorem S_c_1_local_primitive_v1.c1CechBidisc (R : ℝ) :
    p1p1ChartDomain R = ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R := by
  ext q
  simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]

theorem S_c_1_local_primitive_v1.c1SignSquared (i : K5Chart) : generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  unfold generationHilbertFrameSign
  split <;> norm_num

theorem S_c_1_local_primitive_v1.c1ScaleDerivative (c : ℂ) (k : Index → ℂ) :
    wRayD (c • k) = c • wRayD k := by
  simp [wRayD, Finset.smul_sum, smul_smul]

theorem S_c_1_local_primitive_v1.c1ScaleNullTensor (c : ℂ) (k : Index → ℂ) (h : D5Tensor) :
    wTensorValue h (c • k) = (c*c) • wTensorValue h k := by
  have scalars (i j : Index) : (c * k i) * (c * k j) = (c*c) * (k i * k j) := by ring
  simp only [wTensorValue, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, scalars, smul_smul]

theorem S_c_1_local_primitive_v1.appendixCConstructedPrimitivesSpec (circleDiff : T_holo_circle_integral_differentiable)
    (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (P : GenerationPresentation) (R : ℝ≥0) (hR : 0 < R) (δ : ℝ) (m : ℕ)
    (h₀ : d5SymTF m) (A : WChart0)
    (hA : ∀ s e, ContinuousOn (fun q => (A s q).coeff e) (sphere (0 : ℂ) R ×ˢ sphere 0 R))
    (dA : ∀ s, ∀ q ∈ p1p1ChartDomain R, wRayD (appendixCUnitChartRay P s q) (A s q) =
      ((m : ℂ) + 1) • appendixCUnitChartInput P m h₀ s q) :
    let a := appendixCConstructedPrimitives P R m h₀ A
    WScalar0 R (m + 1) a ∧
    ∀ i, ∀ z ∈ k5Tube δ R, let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2,z 4)) = (1 / 2 : ℂ) • wTensorValue h₀.1 k := by
  intro a
  let U : Set (ℂ × ℂ) := ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R
  have holB (s : P1P1Chart) : appendixCAngularHolomorphic U (appendixCUnitChartInput P m h₀ s) := by
    intro e
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change DifferentiableOn ℂ (fun q => read (appendixCUnitChartInput P m h₀ s q)) U
    simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
    have sums : DifferentiableOn ℂ (fun q => ∑ i, ∑ j,
        (appendixCUnitChartRay P s q i * appendixCUnitChartRay P s q j) * read (h₀.1 i j)) U :=
      DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      ((S_c_1_local_primitive_v1.c1UnitRayHol P s i).differentiableOn.mul (S_c_1_local_primitive_v1.c1UnitRayHol P s j).differentiableOn).mul
        (differentiableOn_const (read (h₀.1 i j)))
    exact sums.const_mul _
  have hDeg (i j : Index) : h₀.1 i j ∈ d5Hom m :=
    Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h₀.2.1.1 i) j)
  have degB (s : P1P1Chart) (q : ℂ × ℂ) : appendixCUnitChartInput P m h₀ s q ∈ d5Hom m := by
    apply (d5Hom m).smul_mem
    exact (d5Hom m).sum_mem fun i _ => (d5Hom m).sum_mem fun j _ => (d5Hom m).smul_mem _ (hDeg i j)
  have chartSpec (s : P1P1Chart) := S_c_1_local_primitive_v1.appendixCCorrectedPrimitiveSpec circleDiff twice lower
    R R hR hR m (appendixCUnitChartPivot P s) (appendixCUnitChartRay P s)
    (fun _ => X (appendixCUnitChartPivot P s)) (A s) (appendixCUnitChartInput P m h₀ s) (hA s)
    (fun i => (S_c_1_local_primitive_v1.c1UnitRayHol P s i).differentiableOn)
    (fun e => differentiableOn_const ((X (appendixCUnitChartPivot P s) : D5Poly).coeff e)) (holB s)
    (fun q hq => ⟨S_c_1_local_primitive_v1.c1UnitPivot P s q, isHomogeneous_X ℂ _,
      S_c_1_local_primitive_v1.c1RayOnVariable _ _ (S_c_1_local_primitive_v1.c1UnitPivot P s q), degB s q, dA s q ((S_c_1_local_primitive_v1.c1CechBidisc R).symm ▸ hq)⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e s
    change DifferentiableOn ℂ (fun q => (a s q).coeff e) (p1p1ChartDomain R)
    rw [S_c_1_local_primitive_v1.c1CechBidisc]
    exact (chartSpec s).1 e
  · intro s q hq
    exact ((chartSpec s).2 q (S_c_1_local_primitive_v1.c1CechBidisc R ▸ hq)).1
  · intro i z hz k
    let q := (z 2,z 4)
    let s := i.swap
    let c := generationHilbertFrameSign i
    let n : ℂ := (m : ℂ) + 1
    let k₀ := appendixCUnitChartRay P s q
    have hn : n ≠ 0 := by
      dsimp [n]
      exact_mod_cast Nat.succ_ne_zero m
    have hp : q ∈ U := by
      change dist (z 2) 0 < (R : ℝ) ∧ dist (z 4) 0 < (R : ℝ)
      simpa only [dist_zero_right] using And.intro hz.2.2.2.1 hz.2.2.2.2
    have frame : k = c • k₀ := by
      obtain ⟨i₁,i₂⟩ := i
      rfl
    have ds : wRayD k₀ (a s q) = n • ((c / (2*n)) • wTensorValue h₀.1 k₀) := by
      simpa only [appendixCUnitChartInput, s, Prod.swap_swap] using! ((chartSpec s).2 q hp).2.1
    change wRayD k (a s q) = (1 / 2 : ℂ) • wTensorValue h₀.1 k
    rw [frame, S_c_1_local_primitive_v1.c1ScaleDerivative, Derivation.smul_apply, ds, S_c_1_local_primitive_v1.c1ScaleNullTensor, S_c_1_local_primitive_v1.c1SignSquared i,
      one_smul]
    simp only [smul_smul]
    have hfactor : c * (n * (c / (2*n))) = (1 / 2 : ℂ) := by
      calc
        _ = (c*c) * (n / (2*n)) := by ring
        _ = _ := by rw [S_c_1_local_primitive_v1.c1SignSquared i, one_mul]; field_simp
    rw [hfactor]

end

section

open FixedTangent MvPolynomial Complex MeasureTheory Metric Set
open scoped NNReal

theorem S_c_1_local_primitive_v1.c1CauchyNonzero {R : ℝ} {z w : ℂ}
    (hz : z ∈ sphere 0 R) (hw : w ∈ ball 0 R) : z - w ≠ 0 := by
  intro eq
  have same := sub_eq_zero.mp eq
  subst z
  exact (ne_of_lt (mem_ball.mp hw)) (mem_sphere.mp hz)

theorem S_c_1_local_primitive_v1.c1BoundaryCauchyCombine (R : ℝ≥0) (f g : ℂ → ℂ) (α w : ℂ)
    (wf : Continuous f) (wg : Continuous g) (inside : w ∈ ball 0 R) :
    appendixCBoundaryCauchy R (fun z => f z + α • g z) w =
      appendixCBoundaryCauchy R f w + α • appendixCBoundaryCauchy R g w := by
  have kernel : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 R) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ (fun _ hz => S_c_1_local_primitive_v1.c1CauchyNonzero hz inside)
  let F := fun z : ℂ => (z - w)⁻¹ • f z
  let G := fun z : ℂ => (z - w)⁻¹ • g z
  have fInt : CircleIntegrable F 0 R := (kernel.smul wf.continuousOn).circleIntegrable R.coe_nonneg
  have gInt : CircleIntegrable (fun z => α • G z) 0 R :=
    ((kernel.smul wg.continuousOn).fun_const_smul α).circleIntegrable R.coe_nonneg
  have integrand : (fun z : ℂ => (z - w)⁻¹ • (f z + α • g z)) = (fun z => F z + α • G z) := by
    funext z
    rw [smul_add, smul_comm (z - w)⁻¹ α]
  let n : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  change n • circleIntegral (fun z : ℂ => (z - w)⁻¹ • (f z + α • g z)) 0 R =
    n • circleIntegral F 0 R + α • (n • circleIntegral G 0 R)
  rw [integrand, circleIntegral.integral_add fInt gInt, circleIntegral.integral_smul, smul_add, smul_comm n α]

theorem S_c_1_local_primitive_v1.c1InnerCauchyParameterContinuous (R : ℝ≥0) (f : ℂ × ℂ → ℂ) (hf : Continuous f)
    (w : ℂ) (inside : w ∈ ball 0 R) :
    Continuous (fun x : ℂ => appendixCBoundaryCauchy R (fun z => f (x, z)) w) := by
  let γ : ℂ × ℝ → ℂ := fun p => circleMap 0 R p.2
  let G : ℂ → ℝ → ℂ := fun x t => deriv (circleMap 0 R) t • (circleMap 0 R t - w)⁻¹ •
    f (x, circleMap 0 R t)
  have hγ : Continuous γ := (continuous_circleMap 0 R).comp continuous_snd
  have hDenom : Continuous (fun p : ℂ × ℝ => (γ p - w)⁻¹) :=
    (hγ.sub continuous_const).inv₀ fun p => S_c_1_local_primitive_v1.c1CauchyNonzero
      (circleMap_mem_sphere 0 R.coe_nonneg p.2) inside
  have hVel : Continuous (fun p : ℂ × ℝ => deriv (circleMap 0 R) p.2) := by
    simp only [deriv_circleMap]
    exact hγ.mul continuous_const
  have hg : Continuous (Function.uncurry G) :=
    hVel.smul (hDenom.smul (hf.comp (continuous_fst.prodMk hγ)))
  have integral := continuous_parametric_integral_of_continuous (μ := volume) hg
    (s := Icc 0 (2 * Real.pi)) isCompact_Icc
  have cauchy : Continuous (fun x => circleIntegral (fun z => (z - w)⁻¹ • f (x, z)) 0 R) := by
    simpa only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Icc_eq_integral_Ioc, G] using integral
  exact (continuous_const (y := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).smul cauchy

theorem S_c_1_local_primitive_v1.appendixCProductCauchyCombine (R₁ R₂ : ℝ≥0) (f g : ℂ × ℂ → ℂ) (α : ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂) :
    appendixCProductCauchy R₁ R₂ (fun z => f z + α • g z) q =
      appendixCProductCauchy R₁ R₂ f q + α • appendixCProductCauchy R₁ R₂ g q := by
  have inner (z : ℂ) := S_c_1_local_primitive_v1.c1BoundaryCauchyCombine R₂ (fun u => f (z, u)) (fun u => g (z, u)) α q.2
    (hf.comp (continuous_const.prodMk continuous_id)) (hg.comp (continuous_const.prodMk continuous_id)) hq.2
  simp only [appendixCProductCauchy, inner]
  exact S_c_1_local_primitive_v1.c1BoundaryCauchyCombine R₁ _ _ α q.1 (S_c_1_local_primitive_v1.c1InnerCauchyParameterContinuous R₂ f hf q.2 hq.2)
    (S_c_1_local_primitive_v1.c1InnerCauchyParameterContinuous R₂ g hg q.2 hq.2) hq.1

theorem S_c_1_local_primitive_v1.appendixCProjectPolynomialCombine (R₁ R₂ : ℝ≥0) (m : ℕ) (A B : ℂ × ℂ → D5Poly) (α : ℂ)
    (hA : ∀ e : Index →₀ ℕ, Continuous (fun z => (A z).coeff e))
    (hB : ∀ e : Index →₀ ℕ, Continuous (fun z => (B z).coeff e))
    (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂) :
    appendixCProjectPolynomial R₁ R₂ m (fun z => A z + α • B z) q =
      appendixCProjectPolynomial R₁ R₂ m A q + α • appendixCProjectPolynomial R₁ R₂ m B q := by
  ext e
  have coeffAdd (F G : D5Poly) : (F + G).coeff e = F.coeff e + G.coeff e := by
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    exact map_add read F G
  by_cases he : e.degree = m
  · simpa only [coeffAdd, MvPolynomial.coeff_smul, S_c_1_local_primitive_v1.appendixCProjectPolynomialCoeff, ite_eq_left he]
      using S_c_1_local_primitive_v1.appendixCProductCauchyCombine R₁ R₂ (fun z => (A z).coeff e) (fun z => (B z).coeff e) α
        (hA e) (hB e) q hq
  · simp only [coeffAdd, MvPolynomial.coeff_smul, S_c_1_local_primitive_v1.appendixCProjectPolynomialCoeff, ite_eq_right he,
      smul_zero, add_zero]

theorem S_c_1_local_primitive_v1.c1FixedPrimitiveCombine (m : ℕ) (i : Index) (k : Index → ℂ) (L b d : D5Poly) (α : ℂ) :
    c1FixedPrimitive m i k L (b + α • d) = c1FixedPrimitive m i k L b + α • c1FixedPrimitive m i k L d := by
  simp only [c1FixedPrimitive, wRayI2, map_add, map_smul, Derivation.map_smul]
  module

theorem S_c_1_local_primitive_v1.appendixCCorrectedPrimitiveCombine (R₁ R₂ : ℝ≥0) (m : ℕ) (i : Index)
    (k : ℂ × ℂ → Index → ℂ) (L A B b d : ℂ × ℂ → D5Poly) (α : ℂ)
    (hA : ∀ e : Index →₀ ℕ, Continuous (fun z => (A z).coeff e))
    (hB : ∀ e : Index →₀ ℕ, Continuous (fun z => (B z).coeff e))
    (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂) :
    appendixCCorrectedPrimitive R₁ R₂ m i k L (fun z => A z + α • B z) (fun z => b z + α • d z) q =
      appendixCCorrectedPrimitive R₁ R₂ m i k L A b q + α • appendixCCorrectedPrimitive R₁ R₂ m i k L B d q := by
  let PA := appendixCProjectPolynomial R₁ R₂ (m + 1) A q
  let PB := appendixCProjectPolynomial R₁ R₂ (m + 1) B q
  let n : ℂ := (m : ℂ) + 1
  have diff : (b q + α • d q) - n⁻¹ • wRayD (k q) (PA + α • PB) =
      (b q - n⁻¹ • wRayD (k q) PA) + α • (d q - n⁻¹ • wRayD (k q) PB) := by
    simp only [map_add, Derivation.map_smul]
    module
  simp only [appendixCCorrectedPrimitive, S_c_1_local_primitive_v1.appendixCProjectPolynomialCombine R₁ R₂ _ A B α hA hB q hq]
  change (PA + α • PB) + c1FixedPrimitive m i (k q) (L q)
      ((b q + α • d q) - n⁻¹ • wRayD (k q) (PA + α • PB)) = _
  rw [diff, S_c_1_local_primitive_v1.c1FixedPrimitiveCombine]
  change (PA + α • PB) + (_ + α • _) = (PA + _) + α • (PB + _)
  module

end

theorem S_c_1_local_primitive_v1 (circleDiff : T_holo_circle_integral_differentiable)
    (twice : T_5_double_primitive) (lower : T_5_poly_pderiv_hom) : T_c_1_local_primitive :=
  ⟨S_c_1_local_primitive_v1.appendixCConstructedPrimitivesSpec circleDiff twice lower,
    S_c_1_local_primitive_v1.appendixCCorrectedPrimitiveCombine,
    S_c_1_local_primitive_v1.appendixCCorrectedPrimitiveSpec circleDiff twice lower⟩

end ProjectiveTwistorEinsteinGerms.Cards
