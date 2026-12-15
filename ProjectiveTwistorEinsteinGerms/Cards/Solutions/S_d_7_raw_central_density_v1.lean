module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_bilinear_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem rawBilinearRechart_involutive (a b : Bool) (v : RawCentralBilinear) :
    rawBilinearRechart a b (rawBilinearRechart a b v) = v := by
  funext i
  cases a <;> cases b <;> fin_cases i <;> rfl

private theorem rawBilinearValue_section (bilinear : T_p1p1_bilinear_section) (v : RawCentralBilinear) :
    (∀ a b, Differentiable ℂ (rawBilinearValue a b v)) ∧
    (∀ b (z : ℂ × ℂ), z.1 ≠ 0 → rawBilinearValue false b v z = z.1 * rawBilinearValue true b v (z.1⁻¹,z.2)) ∧
    ∀ a (z : ℂ × ℂ), z.2 ≠ 0 → rawBilinearValue a false v z = z.2 * rawBilinearValue a true v (z.1,z.2⁻¹) :=
  bilinear (v 0) (v 1) (v 2) (v 3) (fun a b => rawBilinearValue a b v)
    (fun _ => ⟨rfl,rfl,rfl,rfl⟩)

private theorem rawBilinearJet_apply (a b : Bool) (z : ℂ × ℂ) (v : RawCentralBilinear) :
    rawBilinearJet a b z v = ![rawBilinearValue a b v z,
      (rawBilinearRechart a b v) 1 + (rawBilinearRechart a b v) 3 * z.2,
      (rawBilinearRechart a b v) 2 + (rawBilinearRechart a b v) 3 * z.1] := rfl

private theorem rawBilinearValue_fderiv (a b : Bool) (v : RawCentralBilinear) (z t : ℂ × ℂ) :
    fderiv ℂ (rawBilinearValue a b v) z t =
      rawBilinearJet a b z v 1 * t.1 + rawBilinearJet a b z v 2 * t.2 := by
  let d := rawBilinearRechart a b v
  have D₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have D₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have D :=
    (((hasFDerivAt_const (d 0) z).add (D₁.const_mul (d 1))).add (D₂.const_mul (d 2))).add
      ((D₁.fun_mul D₂).const_mul (d 3))
  change (fderiv ℂ (fun w : ℂ × ℂ => d 0 + d 1 * w.1 + d 2 * w.2 + d 3 * (w.1 * w.2)) z) t =
    (d 1 + d 3 * z.2) * t.1 + (d 2 + d 3 * z.1) * t.2
  have e := D.fderiv
  change fderiv ℂ (fun w : ℂ × ℂ => d 0 + d 1 * w.1 + d 2 * w.2 + d 3 * (w.1 * w.2)) z = _ at e
  rw [e]
  change 0 + d 1 * t.1 + d 2 * t.2 + d 3 * (z.1 * t.2 + z.2 * t.1) = _
  ring

private theorem rawBilinearKernelGen_leading (a b : Bool) (z : ℂ × ℂ) :
    rawBilinearLeading a b (rawBilinearKernelGen a b z) = 1 := by
  unfold rawBilinearLeading rawBilinearKernelGen
  rw [rawBilinearRechart_involutive]
  rfl

private theorem rawBilinearKernelGen_ne (a b : Bool) (z : ℂ × ℂ) :
    rawBilinearKernelGen a b z ≠ 0 := by
  intro h
  have e := rawBilinearKernelGen_leading a b z
  rw [h] at e
  exact zero_ne_one e

private theorem rawBilinearJet_onto (a b : Bool) (z : ℂ × ℂ) :
    Function.Surjective (rawBilinearJet a b z) := by
  intro q
  let d : RawCentralBilinear := ![q 0 - q 1 * z.1 - q 2 * z.2,q 1,q 2,0]
  refine ⟨rawBilinearRechart a b d,?_⟩
  rw [rawBilinearJet_apply,rawBilinearValue,rawBilinearRechart_involutive]
  funext j
  fin_cases j
  · change (q 0 - q 1 * z.1 - q 2 * z.2) + q 1 * z.1 + q 2 * z.2 + 0 * (z.1 * z.2) = q 0
    ring
  · change q 1 + 0 * z.2 = q 1
    simp
  · change q 2 + 0 * z.1 = q 2
    simp

private theorem rawBilinearJet_eq_zero (a b : Bool) (z : ℂ × ℂ) (v : RawCentralBilinear) :
    rawBilinearJet a b z v = 0 ↔
      v = rawBilinearLeading a b v • rawBilinearKernelGen a b z := by
  let d := rawBilinearRechart a b v
  have leading : rawBilinearLeading a b v = d 3 := rfl
  constructor
  · intro h
    have h₀ : d 0 + d 1 * z.1 + d 2 * z.2 + d 3 * (z.1 * z.2) = 0 := congrFun h 0
    have h₁ : d 1 = -(d 3 * z.2) := eq_neg_of_add_eq_zero_left (congrFun h 1)
    have h₂ : d 2 = -(d 3 * z.1) := eq_neg_of_add_eq_zero_left (congrFun h 2)
    have h₃ : d 0 = d 3 * (z.1 * z.2) := by
      rw [h₁,h₂] at h₀
      linear_combination h₀
    have eq : d = d 3 • (![z.1*z.2,-z.2,-z.1,1] : RawCentralBilinear) := by
      funext j
      fin_cases j
      · exact h₃
      · change d 1 = d 3 * -z.2
        rw [h₁,mul_neg]
      · change d 2 = d 3 * -z.1
        rw [h₂,mul_neg]
      · exact (mul_one _).symm
    rw [leading,rawBilinearKernelGen,← map_smul,← eq]
    exact (rawBilinearRechart_involutive a b v).symm
  · intro h
    have hK : rawBilinearJet a b z (rawBilinearKernelGen a b z) = 0 := by
      rw [rawBilinearJet_apply,rawBilinearValue,rawBilinearKernelGen,rawBilinearRechart_involutive]
      funext j
      fin_cases j
      · change z.1 * z.2 + (-z.2) * z.1 + (-z.1) * z.2 + 1 * (z.1 * z.2) = 0
        ring
      · change -z.2 + 1 * z.2 = 0
        ring
      · change -z.1 + 1 * z.1 = 0
        ring
    conv_lhs => rw [h]
    rw [map_smul,hK,smul_zero]

private theorem rawBilinearKernel_fst (b : Bool) (z : ℂ × ℂ) (hn : z.1 ≠ 0) :
    rawBilinearKernelGen true b (z.1⁻¹,z.2) = (-z.1⁻¹) • rawBilinearKernelGen false b z := by
  funext j
  cases b <;> fin_cases j <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hn,
    mul_assoc,mul_comm]
  all_goals
    calc
      z.2 = (z.1 * z.1⁻¹) * z.2 := by simp [hn]
      _ = _ := by ring

private theorem rawBilinearKernel_snd (a : Bool) (z : ℂ × ℂ) (hn : z.2 ≠ 0) :
    rawBilinearKernelGen a true (z.1,z.2⁻¹) = (-z.2⁻¹) • rawBilinearKernelGen a false z := by
  funext j
  cases a <;> fin_cases j <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hn,mul_comm]

private theorem rawCentralPolar_symmetric (v w : RawCentralBilinear) :
    rawCentralPolar v w = rawCentralPolar w v := by
  unfold rawCentralPolar
  ring

private theorem rawCentralPolar_nondegenerate (v : RawCentralBilinear)
    (h : ∀ w : RawCentralBilinear, rawCentralPolar v w = 0) : v = 0 := by
  funext j
  fin_cases j
  · simpa [rawCentralPolar] using h ![0,0,0,1]
  · simpa [rawCentralPolar] using h ![0,0,1,0]
  · simpa [rawCentralPolar] using h ![0,1,0,0]
  · simpa [rawCentralPolar] using h ![1,0,0,0]

private theorem rawCentralPolar_read (a b : Bool) (z : ℂ × ℂ) (v : RawCentralBilinear) :
    rawCentralPolar (rawBilinearKernelGen a b z) v =
      rawCentralOrientation a b * rawBilinearValue a b v z := by
  cases a <;> cases b <;> simp [rawCentralPolar,rawBilinearKernelGen,rawBilinearRechart,
    rawBilinearIndex,rawCentralOrientation,rawBilinearValue] <;> ring

private theorem rawCentralSame (a b : Bool) (z : ℂ × ℂ) : P1P1Same a b z a b z :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem rawCentralSame_fst (b : Bool) (z : ℂ × ℂ) (h : z.1 ≠ 0) :
    P1P1Same false b z true b (z.1⁻¹,z.2) :=
  ⟨Or.inr ⟨by decide,h,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem rawCentralSame_snd (a : Bool) (z : ℂ × ℂ) (h : z.2 ≠ 0) :
    P1P1Same a false z a true (z.1,z.2⁻¹) :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,h,rfl⟩⟩

private theorem rawCentralOwnChart {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) : AtlasInChart seed.O (seed.sky a b z) (seed.sky a b z).1 :=
  (seed.compatible a b z a b z (rawCentralSame a b z)).1

private theorem rawCentralChartOfSame {ι : Type} (seed : RawCentralContactSeed ι)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {A : ι} (h : P1P1Same a b z a' b' z')
    (vis : AtlasInChart seed.O (seed.sky a' b' z') A) :
    AtlasInChart seed.O (seed.sky a b z) A := by
  let p := seed.sky a b z
  let q := seed.sky a' b' z'
  have e : AtlasSame seed.O seed.phi p q := seed.compatible a b z a' b' z' h
  exact (seed.atlas.2.2.2.2.2.2.1 p.1 q.1 A p.2 e.1 (by rwa [e.2])).1

private theorem rawCentralChartNear (rechart : T_4_2_ray_atlas_chart) {ι : Type}
    (seed : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    ∀ᶠ y in 𝓝 z, AtlasInChart seed.O (seed.sky a b y) A := by
  obtain ⟨B,hB⟩ := seed.holomorphic a b z (Set.mem_univ z)
  exact (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A B seed.atlas hB vis).1.1

private theorem RawCentralPolarization.contactValue_regular (rechart : T_4_2_ray_atlas_chart)
    (bilinear : T_p1p1_bilinear_section) {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (v : RawCentralBilinear) :
    seed.IsContactH0 (pol.contactValue v) := by
  obtain ⟨df,hfirst,hsecond⟩ := rawBilinearValue_section bilinear v
  refine ⟨fun _ _ _ _ h => pol.contactValue_off v h,?_,?_,?_,?_⟩
  · intro a b A z vis
    have near := rawCentralChartNear rechart seed a b z A vis
    exact (((pol.frame.1 a b A).differentiableAt near).mul (df a b z)).congr_of_eventuallyEq
      (near.mono fun _ h => pol.contactValue_of v h) |>.differentiableWithinAt
  · intro a b z A B va vb
    rw [pol.contactValue_of v va,pol.contactValue_of v vb,pol.frame.2.1 a b z A B va vb,mul_assoc]
  · intro b z A hn va vb
    rw [zpow_zero,one_mul,pol.contactValue_of v va,pol.contactValue_of v vb,
      pol.frame.2.2.1 b z A hn va vb,hfirst b z hn,zpow_neg_one]
    field_simp [hn]
  · intro a z A hn va vb
    rw [zpow_zero,one_mul,pol.contactValue_of v va,pol.contactValue_of v vb,
      pol.frame.2.2.2 a z A hn va vb,hsecond a z hn,zpow_neg_one]
    field_simp [hn]

private theorem RawCentralPolarization.contactValue_classifies
    (rechart : T_4_2_ray_atlas_chart) (coeff : T_p1p1_section_O11)
    {ι : Type} {seed : RawCentralContactSeed ι} (pol : RawCentralPolarization seed)
    (l : RawCentralContactValues ι) (hl : seed.IsContactH0 l) : ∃ v, l = pol.contactValue v := by
  let home (a b : Bool) (z : ℂ × ℂ) := (seed.sky a b z).1
  let f (a b : Bool) (z : ℂ × ℂ) := l a b z (home a b z) / pol.mu a b z (home a b z)
  have read a b z A (vis : AtlasInChart seed.O (seed.sky a b z) A) : f a b z = l a b z A / pol.mu a b z A := by
    let B := home a b z
    have vb := rawCentralOwnChart seed a b z
    have hf := hl.2.2.1 a b z B A vb vis
    have hm := pol.frame.2.1 a b z B A vb vis
    have hn : seed.c B A (atlasCoord seed.phi (seed.sky a b z) B) ≠ 0 := by
      intro hz
      exact pol.unit a b z A vis (by rw [hm,hz,zero_mul])
    change l a b z B / pol.mu a b z B = _
    rw [hf,hm,mul_div_mul_left _ _ hn]
  have dh a b : Differentiable ℂ (f a b) := by
    intro z
    let A := home a b z
    have va := rawCentralOwnChart seed a b z
    have near := rawCentralChartNear rechart seed a b z A va
    have dinv := (hasDerivAt_inv (pol.unit a b z A va)).differentiableAt.comp z
      ((pol.frame.1 a b A).differentiableAt near)
    apply (((hl.2.1 a b A).differentiableAt near).mul dinv).congr_of_eventuallyEq
    exact near.mono fun y hy => (read a b y A hy).trans (div_eq_mul_inv _ _)
  have first b (z : ℂ × ℂ) (hn : z.1 ≠ 0) : f false b z = z.1 * f true b (z.1⁻¹,z.2) := by
    let w : ℂ × ℂ := (z.1⁻¹,z.2)
    let A := home true b w
    have vb := rawCentralOwnChart seed true b w
    have va := rawCentralChartOfSame seed (rawCentralSame_fst b z hn) vb
    have lEq := hl.2.2.2.1 b z A hn va vb
    have mEq := pol.frame.2.2.1 b z A hn va vb
    change l false b z A = z.1 ^ (0 : ℤ) * l true b w A at lEq
    change pol.mu false b z A = z.1 ^ (-1 : ℤ) * pol.mu true b w A at mEq
    change f false b z = z.1 * f true b w
    rw [read false b z A va,read true b w A vb,lEq,mEq,zpow_zero,one_mul,zpow_neg_one]
    field_simp [hn,pol.unit true b w A vb]
  have second a (z : ℂ × ℂ) (hn : z.2 ≠ 0) : f a false z = z.2 * f a true (z.1,z.2⁻¹) := by
    let w : ℂ × ℂ := (z.1,z.2⁻¹)
    let A := home a true w
    have vb := rawCentralOwnChart seed a true w
    have va := rawCentralChartOfSame seed (rawCentralSame_snd a z hn) vb
    have lEq := hl.2.2.2.2 a z A hn va vb
    have mEq := pol.frame.2.2.2 a z A hn va vb
    change l a false z A = z.2 ^ (0 : ℤ) * l a true w A at lEq
    change pol.mu a false z A = z.2 ^ (-1 : ℤ) * pol.mu a true w A at mEq
    change f a false z = z.2 * f a true w
    rw [read a false z A va,read a true w A vb,lEq,mEq,zpow_zero,one_mul,zpow_neg_one]
    field_simp [hn,pol.unit a true w A vb]
  obtain ⟨α,β,γ,δ,h⟩ := coeff f dh first second
  let v : RawCentralBilinear := ![α,β,γ,δ]
  have reads a b z : f a b z = rawBilinearValue a b v z := by
    cases a <;> cases b
    · exact (h z).1
    · exact (h z).2.2.1
    · exact (h z).2.1
    · exact (h z).2.2.2
  refine ⟨v,?_⟩
  funext a b z A
  by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
  · rw [pol.contactValue_of v vis,mul_comm,← reads]
    exact (div_eq_iff (pol.unit a b z A vis)).mp (read a b z A vis).symm
  · exact (hl.1 a b z A vis).trans (pol.contactValue_off v vis).symm

private theorem RawCentralPolarization.contactValue_injective {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : Function.Injective pol.contactValue := by
  intro v w h
  have e (z : ℂ × ℂ) : rawBilinearValue false false v z = rawBilinearValue false false w z := by
    let A := (seed.sky false false z).1
    have hv := rawCentralOwnChart seed false false z
    have e := congrFun (congrFun (congrFun (congrFun h false) false) z) A
    rw [pol.contactValue_of v hv,pol.contactValue_of w hv] at e
    exact mul_left_cancel₀ (pol.unit false false z A hv) e
  have e₀ := e (0,0)
  have e₁ := e (1,0)
  have e₂ := e (0,1)
  have e₃ := e (1,1)
  norm_num [rawBilinearValue,rawBilinearRechart,rawBilinearIndex] at e₀ e₁ e₂ e₃
  funext j
  fin_cases j
  · exact e₀
  · change v 1 = w 1
    linear_combination e₁ - e₀
  · change v 2 = w 2
    linear_combination e₂ - e₀
  · change v 3 = w 3
    linear_combination e₃ - e₁ - e₂ + e₀

private def RawCentralPolarization.contactEquiv {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0 :=
  LinearEquiv.ofInjective pol.contactMap pol.contactValue_injective

private theorem RawCentralPolarization.contactH0_mem (rechart : T_4_2_ray_atlas_chart)
    (bilinear : T_p1p1_bilinear_section) (coeff : T_p1p1_section_O11)
    {ι : Type} {seed : RawCentralContactSeed ι} (pol : RawCentralPolarization seed)
    (l : RawCentralContactValues ι) : l ∈ pol.contactH0 ↔ seed.IsContactH0 l := by
  constructor
  · rintro ⟨v,rfl⟩
    exact pol.contactValue_regular rechart bilinear v
  · intro hl
    obtain ⟨v,h⟩ := pol.contactValue_classifies rechart coeff l hl
    exact ⟨v,h.symm⟩

/-- The polynomial kernel is exactly the zero of the first jet of the
actual contact-line section in every visible ambient frame. -/
private theorem RawCentralPolarization.contactValue_jet_zero (rechart : T_4_2_ray_atlas_chart)
    (bilinear : T_p1p1_bilinear_section) {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (v : RawCentralBilinear)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    (pol.contactValue v a b z A = 0 ∧ ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ↔
      rawBilinearJet a b z v = 0 := by
  let m := fun y => pol.mu a b y A
  let p := rawBilinearValue a b v
  let J := rawBilinearJet a b z v
  have near := rawCentralChartNear rechart seed a b z A vis
  have dm : DifferentiableAt ℂ m z := (pol.frame.1 a b A).differentiableAt near
  have dp : DifferentiableAt ℂ p z := (rawBilinearValue_section bilinear v).1 a b z
  have hD := dm.hasFDerivAt.fun_mul dp.hasFDerivAt
  have clos : (fun y => pol.contactValue v a b y A) =ᶠ[𝓝 z] fun y => m y * p y :=
    near.mono fun _ h => pol.contactValue_of v h
  have zn : m z ≠ 0 := pol.unit a b z A vis
  have d (t : ℂ × ℂ) (h : p z = 0) :
      fderiv ℂ (fun y => pol.contactValue v a b y A) z t = m z * (J 1 * t.1 + J 2 * t.2) := by
    rw [clos.fderiv_eq,hD.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,h,zero_mul,add_zero]
    exact congrArg (m z * ·) (rawBilinearValue_fderiv a b v z t)
  constructor
  · rintro ⟨h₀,h⟩
    have hv : p z = 0 := (mul_eq_zero.mp ((pol.contactValue_of v vis).symm.trans h₀)).resolve_left zn
    have h₁ : J 1 = 0 := by
      have r := (d (1,0) hv).symm.trans (h (1,0))
      simpa using (mul_eq_zero.mp r).resolve_left zn
    have h₂ : J 2 = 0 := by
      have r := (d (0,1) hv).symm.trans (h (0,1))
      simpa using (mul_eq_zero.mp r).resolve_left zn
    funext i
    fin_cases i
    · exact hv
    · exact h₁
    · exact h₂
  · intro h
    have hv : p z = 0 := congrFun h 0
    refine ⟨(pol.contactValue_of v vis).trans (by simp [p,hv]),?_⟩
    intro t
    rw [d t hv,show J = 0 from h]
    simp

private theorem rawBilinearKernelGen_zero (a b : Bool) (z : ℂ × ℂ) :
    rawBilinearJet a b z (rawBilinearKernelGen a b z) = 0 := by
  apply (rawBilinearJet_eq_zero a b z _).2
  rw [rawBilinearKernelGen_leading,one_smul]

private theorem rawBilinearLeading_smul (a b : Bool) (c : ℂ) (v : RawCentralBilinear) :
    rawBilinearLeading a b (c • v) = c * rawBilinearLeading a b v := by
  rw [rawBilinearLeading,map_smul]
  rfl

private theorem rawCentralScalarMatrix (c : ℂ) (v : RawCentralBilinear) :
    (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)).mulVec v = c • v := by
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]

private theorem RawCentralPolarization.densityFactor_ne {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) : pol.densityFactor a b z A ≠ 0 := by
  have h : rawCentralOrientation a b ≠ 0 := by cases a <;> cases b <;> simp [rawCentralOrientation]
  exact mul_ne_zero h (pol.unit a b z A vis)

private theorem RawCentralPolarization.densityFrame_of {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    pol.densityFrame a b z A = pol.densityFactor a b z A • rawBilinearKernelGen a b z := ite_eq_left vis

private theorem RawCentralPolarization.densityFrame_off {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (h : ¬ AtlasInChart seed.O (seed.sky a b z) A) : pol.densityFrame a b z A = 0 := ite_eq_right h

private theorem RawCentralPolarization.densityFrame_leading {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    rawBilinearLeading a b (pol.densityFrame a b z A) = pol.densityFactor a b z A := by
  rw [pol.densityFrame_of vis,rawBilinearLeading_smul,rawBilinearKernelGen_leading,mul_one]

private theorem RawCentralPolarization.densityFrame_kernel {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    rawBilinearJet a b z (pol.densityFrame a b z A) = 0 := by
  rw [pol.densityFrame_of vis,map_smul,rawBilinearKernelGen_zero,smul_zero]

private theorem rawBilinearKernelGen_holo (a b : Bool) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (rawBilinearKernelGen a b) z := by
  have h : DifferentiableAt ℂ (fun y : ℂ × ℂ => (![y.1*y.2,-y.2,-y.1,1] : RawCentralBilinear)) z := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j
    · exact differentiableAt_fst.mul differentiableAt_snd
    · exact differentiableAt_snd.neg
    · exact differentiableAt_fst.neg
    · exact differentiableAt_const 1
  exact differentiableAt_pi.mpr (fun j => (differentiableAt_pi.mp h) (rawBilinearIndex a b j))

private theorem RawCentralPolarization.densityFrame_fst {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (b : Bool) (z : ℂ × ℂ) (A : ι) (hn : z.1 ≠ 0)
    (va : AtlasInChart seed.O (seed.sky false b z) A)
    (vb : AtlasInChart seed.O (seed.sky true b (z.1⁻¹,z.2)) A) :
    pol.densityFrame false b z A = pol.densityFrame true b (z.1⁻¹,z.2) A := by
  rw [pol.densityFrame_of va,pol.densityFrame_of vb,rawBilinearKernel_fst b z hn,smul_smul]
  apply congrArg (· • rawBilinearKernelGen false b z)
  unfold RawCentralPolarization.densityFactor
  rw [pol.frame.2.2.1 b z A hn va vb,zpow_neg_one]
  cases b <;> simp [rawCentralOrientation,mul_comm]

private theorem RawCentralPolarization.densityFrame_snd {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a : Bool) (z : ℂ × ℂ) (A : ι) (hn : z.2 ≠ 0)
    (va : AtlasInChart seed.O (seed.sky a false z) A)
    (vb : AtlasInChart seed.O (seed.sky a true (z.1,z.2⁻¹)) A) :
    pol.densityFrame a false z A = pol.densityFrame a true (z.1,z.2⁻¹) A := by
  rw [pol.densityFrame_of va,pol.densityFrame_of vb,rawBilinearKernel_snd a z hn,smul_smul]
  apply congrArg (· • rawBilinearKernelGen a false z)
  unfold RawCentralPolarization.densityFactor
  rw [pol.frame.2.2.2 a z A hn va vb,zpow_neg_one]
  cases a <;> simp [rawCentralOrientation,mul_comm]

private theorem RawCentralPolarization.densityFrame_regular (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} {seed : RawCentralContactSeed ι} (pol : RawCentralPolarization seed) (c₀ : ℂ) :
    seed.IsDensityH0 (c₀ • pol.densityFrame) := by
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro a b z A h
    change c₀ • pol.densityFrame a b z A = 0
    rw [pol.densityFrame_off h,smul_zero]
  · intro a b A z vis
    have near := rawCentralChartNear rechart seed a b z A vis
    have d := ((pol.frame.1 a b A).differentiableAt near).const_mul (rawCentralOrientation a b)
    have h : DifferentiableAt ℂ (fun y => pol.densityFrame a b y A) z :=
      (d.smul (rawBilinearKernelGen_holo a b z)).congr_of_eventuallyEq
        (near.mono fun _ h => pol.densityFrame_of h)
    exact (h.const_smul c₀).differentiableWithinAt
  · intro a b z A B va vb
    rw [rawCentralScalarMatrix]
    change c₀ • pol.densityFrame a b z B =
      seed.c A B (atlasCoord seed.phi (seed.sky a b z) A) • (c₀ • pol.densityFrame a b z A)
    rw [pol.densityFrame_of va,pol.densityFrame_of vb]
    unfold RawCentralPolarization.densityFactor
    rw [pol.frame.2.1 a b z A B va vb,smul_smul,smul_smul,smul_smul]
    apply congrArg (· • rawBilinearKernelGen a b z)
    ring
  · intro b z A hn va vb
    rw [zpow_zero,one_smul]
    exact congrArg (c₀ • ·) (pol.densityFrame_fst b z A hn va vb)
  · intro a z A hn va vb
    rw [zpow_zero,one_smul]
    exact congrArg (c₀ • ·) (pol.densityFrame_snd a z A hn va vb)
  · intro a b z A vis
    change rawBilinearJet a b z (c₀ • pol.densityFrame a b z A) = 0
    rw [map_smul,pol.densityFrame_kernel vis,smul_zero]

/-- In the chosen polarization, every global density section is a constant
multiple of the actual frame. -/
private theorem RawCentralPolarization.densityFrame_classifies (rechart : T_4_2_ray_atlas_chart)
    (constant : T_p1p1_section_O00) {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (s : RawCentralDensityValues ι) (hs : seed.IsDensityH0 s) :
    ∃ c₀ : ℂ, s = c₀ • pol.densityFrame := by
  let home (a b : Bool) (z : ℂ × ℂ) := (seed.sky a b z).1
  let f (a b : Bool) (z : ℂ × ℂ) :=
    rawBilinearLeading a b (s a b z (home a b z)) / pol.densityFactor a b z (home a b z)
  have read a b z A (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      f a b z = rawBilinearLeading a b (s a b z A) / pol.densityFactor a b z A := by
    let B := home a b z
    have vb := rawCentralOwnChart seed a b z
    let m := seed.c B A (atlasCoord seed.phi (seed.sky a b z) B)
    have he : s a b z A = m • s a b z B :=
      (hs.2.1.2.1 a b z B A vb vis).trans (rawCentralScalarMatrix _ _)
    have eq : pol.densityFactor a b z A = m * pol.densityFactor a b z B := by
      unfold RawCentralPolarization.densityFactor
      rw [pol.frame.2.1 a b z B A vb vis]
      change rawCentralOrientation a b * (m * pol.mu a b z B) =
        m * (rawCentralOrientation a b * pol.mu a b z B)
      ring
    have hn : m ≠ 0 := by
      intro h
      exact pol.densityFactor_ne a b z A vis (by rw [eq,h,zero_mul])
    change rawBilinearLeading a b (s a b z B) / pol.densityFactor a b z B = _
    rw [he,eq,rawBilinearLeading_smul,mul_div_mul_left _ _ hn]
  have repr a b z A (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      s a b z A = f a b z • pol.densityFrame a b z A := by
    rw [read a b z A vis,pol.densityFrame_of vis,smul_smul,
      div_mul_cancel₀ _ (pol.densityFactor_ne a b z A vis)]
    exact (rawBilinearJet_eq_zero a b z _).1 (hs.2.2 a b z A vis)
  have diff a b : Differentiable ℂ (f a b) := by
    intro z
    let A := home a b z
    have va := rawCentralOwnChart seed a b z
    have near := rawCentralChartNear rechart seed a b z A va
    have h := ((differentiableAt_pi.mp ((hs.2.1.1 a b A).differentiableAt near))
      (rawBilinearIndex a b 3))
    have d : DifferentiableAt ℂ (fun y => pol.densityFactor a b y A) z :=
      ((pol.frame.1 a b A).differentiableAt near).const_mul _
    have hInv := (hasDerivAt_inv (pol.densityFactor_ne a b z A va)).differentiableAt.comp z d
    exact (h.mul hInv).congr_of_eventuallyEq
      (near.mono fun y hy => (read a b y A hy).trans (div_eq_mul_inv _ _))
  have first b (z : ℂ × ℂ) (hn : z.1 ≠ 0) : f false b z = f true b (z.1⁻¹,z.2) := by
    let w : ℂ × ℂ := (z.1⁻¹,z.2)
    let A := home true b w
    have vb := rawCentralOwnChart seed true b w
    have va := rawCentralChartOfSame seed (rawCentralSame_fst b z hn) vb
    have he := hs.2.1.2.2.1 b z A hn va vb
    change s false b z A = z.1 ^ (0 : ℤ) • s true b w A at he
    rw [zpow_zero,one_smul,repr false b z A va,repr true b w A vb,pol.densityFrame_fst b z A hn va vb] at he
    have e := congrArg (rawBilinearLeading true b) he
    rw [rawBilinearLeading_smul,rawBilinearLeading_smul,pol.densityFrame_leading vb] at e
    exact mul_right_cancel₀ (pol.densityFactor_ne true b w A vb) e
  have second a (z : ℂ × ℂ) (hn : z.2 ≠ 0) : f a false z = f a true (z.1,z.2⁻¹) := by
    let w : ℂ × ℂ := (z.1,z.2⁻¹)
    let A := home a true w
    have vb := rawCentralOwnChart seed a true w
    have va := rawCentralChartOfSame seed (rawCentralSame_snd a z hn) vb
    have he := hs.2.1.2.2.2 a z A hn va vb
    change s a false z A = z.2 ^ (0 : ℤ) • s a true w A at he
    rw [zpow_zero,one_smul,repr a false z A va,repr a true w A vb,pol.densityFrame_snd a z A hn va vb] at he
    have e := congrArg (rawBilinearLeading a true) he
    rw [rawBilinearLeading_smul,rawBilinearLeading_smul,pol.densityFrame_leading vb] at e
    exact mul_right_cancel₀ (pol.densityFactor_ne a true w A vb) e
  obtain ⟨c₀,hc⟩ := constant f diff first second
  refine ⟨c₀,?_⟩
  funext a b z A
  change s a b z A = c₀ • pol.densityFrame a b z A
  by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
  · rw [repr a b z A vis,hc a b z]
  · rw [hs.1 a b z A vis,pol.densityFrame_off vis,smul_zero]

private theorem RawCentralPolarization.densityMap_injective {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : Function.Injective pol.densityMap := by
  intro x y h
  let z : ℂ × ℂ := (0,0)
  let A := (seed.sky false false z).1
  have va := rawCentralOwnChart seed false false z
  have d := congrArg (fun s : RawCentralDensityValues ι => rawBilinearLeading false false (s false false z A)) h
  change rawBilinearLeading false false (x • pol.densityFrame false false z A) =
    rawBilinearLeading false false (y • pol.densityFrame false false z A) at d
  rw [rawBilinearLeading_smul,rawBilinearLeading_smul,pol.densityFrame_leading va] at d
  exact mul_right_cancel₀ (pol.densityFactor_ne false false z A va) d

private def RawCentralPolarization.densityEquiv {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : ℂ ≃ₗ[ℂ] pol.densityH0 :=
  LinearEquiv.ofInjective pol.densityMap pol.densityMap_injective

private theorem RawCentralPolarization.densityH0_mem (rechart : T_4_2_ray_atlas_chart)
    (constant : T_p1p1_section_O00) {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (s : RawCentralDensityValues ι) :
    s ∈ pol.densityH0 ↔ seed.IsDensityH0 s := by
  constructor
  · rintro ⟨c₀,rfl⟩
    exact pol.densityFrame_regular rechart c₀
  · intro hs
    obtain ⟨c₀,he⟩ := pol.densityFrame_classifies rechart constant s hs
    exact ⟨c₀,he.symm⟩

private def RawCentralPolarization.densityEval {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) : pol.densityH0 →ₗ[ℂ] (rawBilinearJet a b z).ker where
  toFun s := ⟨s.val a b z A,by
    obtain ⟨c₀,eq⟩ := s.property
    change rawBilinearJet a b z (s.val a b z A) = 0
    rw [← eq]
    change rawBilinearJet a b z (c₀ • pol.densityFrame a b z A) = 0
    rw [map_smul,pol.densityFrame_kernel vis,smul_zero]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem RawCentralPolarization.densityEval_bijective {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    Function.Bijective (pol.densityEval a b z A vis) := by
  constructor
  · intro s t h
    obtain ⟨u,rfl⟩ := pol.densityEquiv.surjective s
    obtain ⟨v,rfl⟩ := pol.densityEquiv.surjective t
    have d := congrArg (fun w : (rawBilinearJet a b z).ker => rawBilinearLeading a b w.val) h
    change rawBilinearLeading a b (u • pol.densityFrame a b z A) =
      rawBilinearLeading a b (v • pol.densityFrame a b z A) at d
    rw [rawBilinearLeading_smul,rawBilinearLeading_smul,pol.densityFrame_leading vis] at d
    exact congrArg pol.densityEquiv (mul_right_cancel₀ (pol.densityFactor_ne a b z A vis) d)
  · intro t
    let c₀ := rawBilinearLeading a b t.val / pol.densityFactor a b z A
    refine ⟨pol.densityEquiv c₀,Subtype.ext ?_⟩
    change c₀ • pol.densityFrame a b z A = t.val
    rw [pol.densityFrame_of vis,smul_smul,show c₀ * pol.densityFactor a b z A =
      rawBilinearLeading a b t.val from div_mul_cancel₀ _ (pol.densityFactor_ne a b z A vis)]
    exact ((rawBilinearJet_eq_zero a b z _).1 t.property).symm

private def RawCentralPolarization.densityCalibration {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) : pol.densityH0 ≃ₗ[ℂ] (rawBilinearJet a b z).ker :=
  LinearEquiv.ofBijective (pol.densityEval a b z A vis) (pol.densityEval_bijective a b z A vis)

/-- At the central sky the contact evaluation pairing takes values in the
same calibrated density line. -/
private theorem RawCentralPolarization.densityEval_polar {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A)
    (k : (rawBilinearJet a b z).ker) (v : RawCentralBilinear) :
    (pol.densityEval a b z A vis (pol.densityEquiv (rawCentralPolar k.val v))).val =
      pol.contactValue v a b z A • k.val := by
  let p := rawBilinearValue a b v z
  let g := rawBilinearKernelGen a b z
  let l := rawBilinearLeading a b k.val
  have hK : k.val = l • g := (rawBilinearJet_eq_zero a b z _).1 k.property
  have hG : rawCentralPolar k.val v = l * (rawCentralOrientation a b * p) := by
    calc
      rawCentralPolar k.val v = rawCentralPolar (l • g) v := congrArg (rawCentralPolar · v) hK
      _ = l * rawCentralPolar g v := by simp only [rawCentralPolar,Pi.smul_apply,smul_eq_mul]; ring
      _ = _ := congrArg (l * ·) (rawCentralPolar_read a b z v)
  change rawCentralPolar k.val v • pol.densityFrame a b z A = pol.contactValue v a b z A • k.val
  rw [hG,pol.densityFrame_of vis,pol.contactValue_of v vis,hK,smul_smul,smul_smul]
  have hs : rawCentralOrientation a b * rawCentralOrientation a b = 1 := by
    cases a <;> cases b <;> simp [rawCentralOrientation]
  apply congrArg (· • g)
  change l * (rawCentralOrientation a b * p) * (rawCentralOrientation a b * pol.mu a b z A) =
    pol.mu a b z A * p * l
  calc
    _ = rawCentralOrientation a b * rawCentralOrientation a b * (pol.mu a b z A * p * l) := by ring
    _ = _ := by rw [hs,one_mul]

theorem S_d_7_raw_central_density_v1 (rechart : T_4_2_ray_atlas_chart)
    (bilinear : T_p1p1_bilinear_section) (coeff : T_p1p1_section_O11) (constant : T_p1p1_section_O00) :
    T_d_7_raw_central_density := by
  intro ι seed pol
  refine ⟨pol.contactH0_mem rechart bilinear coeff,pol.densityH0_mem rechart constant,
    rawCentralPolar_symmetric,rawCentralPolar_nondegenerate,rawBilinearKernel_fst,rawBilinearKernel_snd,
    pol.contactEquiv,pol.densityEquiv,?_,?_,?_⟩
  · intro v
    rfl
  · intro c
    rfl
  · intro a b z A vis
    refine ⟨rawBilinearJet_onto a b z,rawBilinearKernelGen_ne a b z,
      rawBilinearJet_eq_zero a b z,?_,?_,pol.densityCalibration a b z A vis,?_,?_⟩
    · intro v
      exact (pol.contactValue_jet_zero rechart bilinear v a b z A vis).symm
    · change (1 : ℂ) • pol.densityFrame a b z A = _
      rw [one_smul]
      exact pol.densityFrame_of vis
    · intro s
      rfl
    · intro k v
      exact pol.densityEval_polar a b z A vis k v

end ProjectiveTwistorEinsteinGerms.Cards
