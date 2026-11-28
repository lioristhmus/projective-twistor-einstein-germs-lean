module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_target_hamiltonian_kernel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_affine_operator_and_cauchy_translation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_directional_exp_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

private theorem moserTargetKer_contactCoordinateSum (f : P9Pt → ℂ) (x v : P9Pt) :
    fderiv ℂ f x v = v 0 * p9D 0 f x + v 1 * p9D 1 f x + v 2 * p9D 2 f x +
      v 3 * p9D 3 f x + v 4 * p9D 4 f x := by
  calc
    fderiv ℂ f x v = ∑ i : Fin 5, v i * p9D i f x := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [p9D, map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change v 0 * p9D 0 f x + (v 1 * p9D 1 f x + (v 2 * p9D 2 f x +
        (v 3 * p9D 3 f x + v 4 * p9D 4 f x))) = _
      ring

private theorem moserTargetKer_tangentLogContactAction (h f : P9Pt → ℂ) (x : P9Pt) :
    fderiv ℂ f x (p81ContactVector h x) = p9ContactField h f x := by
  rw [moserTargetKer_contactCoordinateSum]
  simp [p81ContactVector, p9ContactField]
  ring

private theorem moserTargetKer_tangentLogCoordinateDerivative (h f : P9Pt → ℂ) (x v : P9Pt)
    (af : AnalyticAt ℂ f x) (dh : DifferentiableAt ℂ (p81ContactVector h) x) :
    let X := p81ContactVector h
    fderiv ℂ (fun z : P9Pt × P9Pt => fderiv ℂ f z.1 z.2) (x, v) (X x, fderiv ℂ X x v) =
      fderiv ℂ (p9ContactField h f) x v := by
  intro X
  have E : (fun z => fderiv ℂ f z (X z)) = p9ContactField h f :=
    funext fun z => moserTargetKer_tangentLogContactAction h f z
  rw [← E]
  have L := af.fderiv.differentiableAt.hasFDerivAt
  have first := L.comp (x, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (x, v)))
  have both := first.clm_apply (hasFDerivAt_snd (𝕜 := ℂ) (p := (x, v)))
  have field := L.clm_apply dh.hasFDerivAt
  have lhs := congrArg (fun A : (P9Pt × P9Pt) →L[ℂ] ℂ => A (X x, fderiv ℂ X x v)) both.fderiv
  have rhs := congrArg (fun A : P9Pt →L[ℂ] ℂ => A v) field.fderiv
  change fderiv ℂ (fun z : P9Pt × P9Pt => fderiv ℂ f z.1 z.2) (x, v) _ = _ at lhs
  rw [lhs, rhs]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  change fderiv ℂ f x (fderiv ℂ X x v) + fderiv ℂ (fderiv ℂ f) x (X x) v =
    fderiv ℂ f x (fderiv ℂ X x v) + fderiv ℂ (fderiv ℂ f) x v (X x)
  rw [(ContDiffAt.isSymmSndFDerivAt_of_omega af.contDiffAt) (X x) v]

private theorem moserTargetKer_contactTangentRate
    (lie : T_8_1_affine_operator_and_cauchy_translation)
    (h : P9Pt → ℂ) (x v : P9Pt) (diff : DifferentiableAt ℂ (p81ContactVector h) x) :
    let X := p81ContactVector h x
    let dX := fderiv ℂ (p81ContactVector h) x v
    dX 0 + x 2 * dX 1 + x 3 * dX 4 + X 2 * v 1 + X 3 * v 4 =
      p9D 0 h x * (v 0 + x 2 * v 1 + x 3 * v 4) := by
  intro X dX
  have proj (j : Fin 5) :=
    (hasFDerivAt_apply (𝕜 := ℂ) j (p81ContactVector h x)).comp x diff.hasFDerivAt
  have coord (j : Fin 5) := hasFDerivAt_apply (𝕜 := ℂ) j x
  have H := (proj 0).add ((coord 2).mul (proj 1))
  have HH := H.add ((coord 3).mul (proj 4))
  have derivative := congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) HH.fderiv
  have eq := lie.1 h x v
  change fderiv ℂ (fun y => p81ContactVector h y 0 + y 2 * p81ContactVector h y 1 +
    y 3 * p81ContactVector h y 4) x v + (X 2 * v 1 - v 2 * X 1) +
    (X 3 * v 4 - v 3 * X 4) = p9D 0 h x * (v 0 + x 2 * v 1 + x 3 * v 4) at eq
  change fderiv ℂ (fun y => p81ContactVector h y 0 + y 2 * p81ContactVector h y 1 +
    y 3 * p81ContactVector h y 4) x v = _ at derivative
  rw [derivative] at eq
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply] at eq
  dsimp only [X, dX] at eq ⊢
  linear_combination eq

private theorem moserTargetKer_contactTangentKernelStep
    (lie : T_8_1_affine_operator_and_cauchy_translation)
    (U : Set P9Pt) (op : IsOpen U) (f : P9Pt × P9Pt → ℂ) (h : P9Pt → ℂ)
    (zero : ∀ x ∈ U, ∀ v, k5Alpha x v = 0 → f (x, v) = 0) (x : P9Pt) (hx : x ∈ U)
    (v : P9Pt) (ker : k5Alpha x v = 0) (diff : DifferentiableAt ℂ (p81ContactVector h) x) :
    fderiv ℂ f (x, v) (p81ContactVector h x, fderiv ℂ (p81ContactVector h) x v) = 0 := by
  by_cases smooth : DifferentiableAt ℂ f (x, v)
  · let X := p81ContactVector h x
    let dX := fderiv ℂ (p81ContactVector h) x v
    let c := X 2 * dX 1 + X 3 * dX 4
    let e : P9Pt := Pi.single 0 1
    let base := fun s : ℂ => x + s • X
    let vel := fun s : ℂ => (v + s • dX) - (s * s * c) • e
    have rate := moserTargetKer_contactTangentRate lie h x v diff
    change v 0 + x 2 * v 1 + x 3 * v 4 = 0 at ker
    change dX 0 + x 2 * dX 1 + x 3 * dX 4 + X 2 * v 1 + X 3 * v 4 = _ at rate
    rw [ker, mul_zero] at rate
    have stays (s : ℂ) : k5Alpha (base s) (vel s) = 0 := by
      simp [k5Alpha, base, vel, c, e, smul_eq_mul]
      linear_combination ker + s * rate
    have db : HasDerivAt base X 0 := by
      simpa [base] using (hasDerivAt_const (0 : ℂ) x).fun_add ((hasDerivAt_id (0 : ℂ)).smul_const X)
    have dv : HasDerivAt vel dX 0 := by
      have lin := (hasDerivAt_const (0 : ℂ) v).fun_add ((hasDerivAt_id (0 : ℂ)).smul_const dX)
      have quad := (((hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_id (0 : ℂ))).mul_const c).smul_const e
      simpa [vel] using lin.fun_sub quad
    have b₀ : base 0 = x := by simp [base]
    have v₀ : vel 0 = v := by simp [vel]
    have path : HasDerivAt (fun s : ℂ => (base s, vel s)) (X, dX) 0 := by
      simpa using (db.hasFDerivAt.prodMk dv.hasFDerivAt).hasDerivAt
    have along := smooth.hasFDerivAt.comp_hasDerivAt_of_eq 0 path
      (show (x, v) = (base 0, vel 0) from Prod.ext b₀.symm v₀.symm)
    have inU := db.continuousAt.tendsto.eventually (op.mem_nhds (b₀.symm ▸ hx))
    have vanish : (fun s : ℂ => f (base s, vel s)) =ᶠ[𝓝 0] fun _ => 0 :=
      inU.mono fun s hs => zero _ hs _ (stays s)
    exact along.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq vanish)
  · rw [fderiv_zero_of_not_differentiableAt smooth]
    rfl

private theorem moserTargetKer_iteratesOnContact
    (lie : T_8_1_affine_operator_and_cauchy_translation)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (smooth : ∀ n < N, ∀ x ∈ U, DifferentiableAt ℂ (p81ContactVector (h (n + 1))) x)
    (m : ℕ) (x : P9Pt) (hx : x ∈ U) (v : P9Pt) (ker : k5Alpha x v = 0) :
    ((generationTangentLog N h)^[m])
      (fun z => algebraMap ℂ (JetAlgebra N) (k5Alpha z.1 z.2)) (x, v) = 0 := by
  induction m generalizing x v with
  | zero => simp only [Function.iterate_zero_apply, ker, map_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro l _
    have z := moserTargetKer_contactTangentKernelStep lie U op
      (fun p => jetCoeff N (((generationTangentLog N h)^[m])
        (fun z => algebraMap ℂ (JetAlgebra N) (k5Alpha z.1 z.2)) p) l)
      (h (k + 1)) (fun y hy w hw => by rw [ih y hy w hw]; simp [jetCoeff]) x hx v ker
      (smooth k (Finset.mem_range.mp hk) x hx)
    rw [z, map_zero, zero_mul]

private theorem moserTargetKer_contactTangentLift_step
    (osgood : T_holo_osgood) (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (vh : ∀ i < N, ∀ x ∈ U, DifferentiableAt ℂ (p81ContactVector (h (i + 1))) x)
    (f : P9Pt → JetAlgebra N) (g : P9Pt × P9Pt → JetAlgebra N)
    (lifted : IsContactTangentLift N U f g) :
    IsContactTangentLift N U (generationLogAction N h f) (generationTangentLog N h g) := by
  intro r hr x hx
  let c := fun j (z : P9Pt) => jetCoeff N (f z) j
  let b := fun i j => p9ContactField (h (i + 1)) (c j)
  have smooth (i : ℕ) (hi : i < N) (j : ℕ) (hj : j ≤ N) : AnalyticAt ℂ (b i j) x := by
    apply osgood _ U (b i j) op _ x hx
    intro y hy
    have eqn : b i j = fun w => fderiv ℂ (c j) w (p81ContactVector (h (i + 1)) w) :=
      funext fun w => (moserTargetKer_tangentLogContactAction _ _ _).symm
    rw [eqn]
    exact (((lifted j hj y hy).1.fderiv.differentiableAt).clm_apply (vh i hi y hy)).differentiableWithinAt
  have read : (fun y => jetCoeff N (generationLogAction N h f y) r) =
      fun y => hamiltonianLogSlice N r (fun i j => b i j y) := by
    funext y
    exact dirExp.2.1 N r hr _
  rw [read]
  refine ⟨(dirExp.2.2.1 N r b x 0 smooth).1, ?_⟩
  intro v
  rw [(dirExp.2.2.1 N r b x v smooth).2]
  let t := fun i j => fderiv ℂ (fun z => jetCoeff N (g z) j) (x, v)
    (p81ContactVector (h (i + 1)) x, fderiv ℂ (p81ContactVector (h (i + 1))) x v)
  change jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
    algebraMap ℂ _ (t i j) * parameter N ^ (i + 1 + j)) r = _
  rw [dirExp.2.1 N r hr t]
  unfold hamiltonianLogSlice
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have same : (fun z : P9Pt × P9Pt => jetCoeff N (g z) j) =ᶠ[𝓝 (x, v)]
      fun z => fderiv ℂ (c j) z.1 z.2 := by
    filter_upwards [continuousAt_fst.tendsto.eventually (op.mem_nhds hx)] with z hz
    exact (lifted j hj' z.1 hz).2 z.2
  by_cases degree : r = i + 1 + j
  · simp only [ite_eq_left degree, t, same.fderiv_eq]
    exact moserTargetKer_tangentLogCoordinateDerivative _ _ x v (lifted j hj' x hx).1 (vh i hi' x hx)
  · simp only [ite_eq_right degree]

private theorem moserTargetKer_logTangentDifferentiates
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood) (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (vh : ∀ i < N, ∀ x ∈ U, DifferentiableAt ℂ (p81ContactVector (h (i + 1))) x)
    (d : Fin 5) (m : ℕ) :
    IsContactTangentLift N U
      (((generationLogAction N h)^[m]) (fun x => algebraMap ℂ _ (x d)))
      (((generationTangentLog N h)^[m]) (fun z => algebraMap ℂ _ (z.2 d))) := by
  induction m with
  | zero =>
    intro j _ x _
    simp only [Function.iterate_zero_apply, (basic N).2.2.2.1]
    by_cases body : j = 0
    · simp only [ite_eq_left body]
      exact ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) d).analyticAt _,
        fun v => (congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) (hasFDerivAt_apply (𝕜 := ℂ) d x).fderiv).symm⟩
    · simp only [ite_eq_right body]
      exact ⟨analyticAt_const, fun _ => by simp⟩
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact moserTargetKer_contactTangentLift_step osgood dirExp N h U op vh _ _ ih

private theorem moserTargetKer_tangentBaseCoordinates
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood) (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (vh : ∀ i < N, ∀ x ∈ U, DifferentiableAt ℂ (p81ContactVector (h (i + 1))) x)
    (d : Fin 5) (m : ℕ) (x : P9Pt) (hx : x ∈ U) (v : P9Pt) :
    ((generationTangentLog N h)^[m]) (fun z => algebraMap ℂ _ (z.1 d)) (x, v) =
      ((generationLogAction N h)^[m]) (fun y => algebraMap ℂ _ (y d)) x := by
  induction m generalizing x v with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', generationTangentLog, generationLogAction]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    let f := ((generationLogAction N h)^[m]) (fun y => algebraMap ℂ _ (y d))
    let g := ((generationTangentLog N h)^[m]) (fun z => algebraMap ℂ _ (z.1 d))
    let X := p81ContactVector (h (i + 1))
    let c := fun y : P9Pt => jetCoeff N (f y) j
    have hol : AnalyticAt ℂ c x := (moserTargetKer_logTangentDifferentiates basic osgood dirExp N h U op vh d m j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x hx).1
    have near : ∀ᶠ z : P9Pt × P9Pt in 𝓝 (x, v), z.1 ∈ U :=
      (continuous_fst : Continuous (@Prod.fst P9Pt P9Pt)).continuousAt.tendsto.eventually (op.mem_nhds hx)
    have agree : (fun z => jetCoeff N (g z) j) =ᶠ[𝓝 (x, v)] c ∘ Prod.fst :=
      near.mono fun z hz => congrArg (fun a => jetCoeff N a j) (ih z.1 hz z.2)
    have chain := hol.differentiableAt.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (x, v)))
    have rate : fderiv ℂ (fun z => jetCoeff N (g z) j) (x, v) (X x, fderiv ℂ X x v) =
        p9ContactField (h (i + 1)) c x := by
      rw [agree.fderiv_eq, chain.fderiv]
      exact moserTargetKer_tangentLogContactAction _ _ _
    exact congrArg (fun w : ℂ => algebraMap ℂ (JetAlgebra N) w * parameter N ^ (i + 1 + j)) rate

private theorem moserTargetKer_tangentLog_read (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) :
    finiteDirectionalLog N (tangentHamiltonianField h) = generationTangentLog N h := by
  funext f x
  exact dirExp.2.2.2.1 N _ _ _

private theorem moserTargetKer_weightedJetCoeff (basic : T_5_jet_coeff_basic)
    (N k : ℕ) (c : ℕ → ℂ) (f : ℕ → JetAlgebra N) :
    jetCoeff N (∑ m ∈ Finset.range (N + 1), c m • f m) k =
      ∑ m ∈ Finset.range (N + 1), c m * jetCoeff N (f m) k := by
  have sum (s : Finset ℕ) (a : ℕ → JetAlgebra N) :
      jetCoeff N (∑ m ∈ s, a m) k = ∑ m ∈ s, jetCoeff N (a m) k := by
    simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
  simp only [sum, (basic N).2.1]

private theorem moserTargetKer_coordinates_tangent
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood) (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (vh : ∀ i < N, ∀ y ∈ U, DifferentiableAt ℂ (p81ContactVector (h (i + 1))) y)
    (x : P9Pt) (hx : x ∈ U) (v : P9Pt) (d : Fin 5) :
    let E := finiteDirectionalExp N (tangentHamiltonianField h)
    E (fun z => algebraMap ℂ _ (z.1 d)) (x, v) = targetHamiltonianCoordinates N h d x ∧
    E (fun z => algebraMap ℂ _ (z.2 d)) (x, v) =
      generatedPointDifferential N (targetHamiltonianCoordinates N h d) x v := by
  intro E
  let c := fun m : ℕ => (-1 : ℂ) ^ m / (m.factorial : ℂ)
  let f := fun m => ((generationLogAction N h)^[m]) (fun z => algebraMap ℂ _ (z d))
  constructor
  · unfold E finiteDirectionalExp targetHamiltonianCoordinates
    rw [moserTargetKer_tangentLog_read dirExp]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun a : JetAlgebra N => c m • a)
      (moserTargetKer_tangentBaseCoordinates basic osgood dirExp N h U op vh d m x hx v)
  · apply (basic N).2.2.2.2.2
    intro k hk
    change jetCoeff N (∑ m ∈ Finset.range (N + 1), c m • ((finiteDirectionalLog N (tangentHamiltonianField h))^[m])
      (fun z => algebraMap ℂ _ (z.2 d)) (x, v)) k =
      jetCoeff N (finiteSpatialJetDerivative N (targetHamiltonianCoordinates N h d) x v) k
    rw [moserTargetKer_tangentLog_read dirExp, moserTargetKer_weightedJetCoeff basic,
      dirExp.1 N _ x v k hk]
    have read (y : P9Pt) : jetCoeff N (targetHamiltonianCoordinates N h d y) k =
        ∑ m ∈ Finset.range (N + 1), c m * jetCoeff N (f m y) k := moserTargetKer_weightedJetCoeff basic N k c _
    simp only [read]
    have lift (m : ℕ) := moserTargetKer_logTangentDifferentiates basic osgood dirExp N h U op vh d m k hk x hx
    have DF := (HasFDerivAt.fun_sum (u := Finset.range (N + 1)) (fun m _ =>
      (lift m).1.differentiableAt.hasFDerivAt.const_smul (c m))).fderiv
    change fderiv ℂ (fun y => ∑ m ∈ Finset.range (N + 1), c m * jetCoeff N (f m y) k) x = _ at DF
    rw [DF, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (fun a : ℂ => c m * a) ((lift m).2 v)

private theorem moserTargetKer_hamiltonianVectorAnalytic {h : P9Pt → ℂ} {y : P9Pt} (hol : AnalyticAt ℂ h y) :
    AnalyticAt ℂ (p81ContactVector h) y := by
  have partialA (d : Fin 5) : AnalyticAt ℂ (p9D d h) y :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp hol.fderiv
  have xy (d : Fin 5) : AnalyticAt ℂ (fun w : P9Pt => w d) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) d).analyticAt y
  apply AnalyticAt.pi
  intro d
  fin_cases d
  · exact (hol.fun_sub ((xy 2).fun_mul (partialA 2))).fun_sub ((xy 3).fun_mul (partialA 3))
  · exact partialA 2
  · exact ((xy 2).fun_mul (partialA 0)).fun_sub (partialA 1)
  · exact ((xy 3).fun_mul (partialA 0)).fun_sub (partialA 4)
  · exact partialA 3

private theorem moserTargetKer_kernelProof
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood)
    (lie : T_8_1_affine_operator_and_cauchy_translation) (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (hol : ∀ m < N, ∀ x ∈ U, AnalyticAt ℂ (h (m + 1)) x)
    (x : P9Pt) (hx : x ∈ U) :
    (∀ d j, j ≤ N → DifferentiableAt ℂ (fun y => jetCoeff N (targetHamiltonianCoordinates N h d y) j) x) ∧
    ∀ v, k5Alpha x v = 0 →
      let a := fun d => targetHamiltonianCoordinates N h d x
      let b := fun d => generatedPointDifferential N (targetHamiltonianCoordinates N h d) x v
      b 0 + a 2 * b 1 + a 3 * b 4 = 0 := by
  let V := tangentHamiltonianField h
  have field (i : ℕ) (hi : i < N) (y : P9Pt) (hy : y ∈ U) :=
    moserTargetKer_hamiltonianVectorAnalytic (hol i hi y hy)
  have smooth (i : ℕ) (hi : i < N) (y : P9Pt) (hy : y ∈ U) := (field i hi y hy).differentiableAt
  constructor
  · intro d j hj
    let f := fun m => ((generationLogAction N h)^[m]) (fun y => algebraMap ℂ _ (y d))
    let c := fun m : ℕ => (-1 : ℂ) ^ m / (m.factorial : ℂ)
    have eq (y : P9Pt) : jetCoeff N (targetHamiltonianCoordinates N h d y) j =
        ∑ m ∈ Finset.range (N + 1), c m * jetCoeff N (f m y) j := by
      simp only [targetHamiltonianCoordinates, jetCoeff, map_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro m _
      exact (basic N).2.1 _ _ _
    simp only [eq]
    apply DifferentiableAt.fun_sum
    intro m _
    exact (differentiableAt_const _).mul
      (moserTargetKer_logTangentDifferentiates basic osgood dirExp N h U op smooth d m j hj x hx).1.differentiableAt
  · intro v ker a b
    let z := (x, v)
    let E := fun f => finiteDirectionalExp N V f z
    let c := fun (f : P9Pt × P9Pt → ℂ) (y : P9Pt × P9Pt) => algebraMap ℂ (JetAlgebra N) (f y)
    let Vc := fun (d : Fin 5) (y : P9Pt × P9Pt) => y.2 d
    let Xc := fun (d : Fin 5) (y : P9Pt × P9Pt) => y.1 d
    have vh (i : ℕ) (hi : i < N) : AnalyticAt ℂ (V i) z := by
      let X := p81ContactVector (h (i + 1))
      have hX : AnalyticAt ℂ X x := field i hi x hx
      let D := fun y : P9Pt × P9Pt => fderiv ℂ X y.1
      have left : AnalyticAt ℂ (fun y : P9Pt × P9Pt => X y.1) z :=
        AnalyticAt.comp (g := X) (f := Prod.fst) hX analyticAt_fst
      have ha : AnalyticAt ℂ D z :=
        AnalyticAt.comp (g := fderiv ℂ X) (f := Prod.fst) hX.fderiv analyticAt_fst
      let arg := fun y : P9Pt × P9Pt => (D y, y.2)
      have harg : AnalyticAt ℂ arg z := ha.prod analyticAt_snd
      let ev := fun q : (P9Pt →L[ℂ] P9Pt) × P9Pt => q.1 q.2
      have hev : AnalyticAt ℂ ev (arg z) :=
        (ContinuousLinearMap.id ℂ (P9Pt →L[ℂ] P9Pt)).analyticAt_bilinear (arg z)
      exact left.prod (AnalyticAt.comp (g := ev) (f := arg) hev harg)
    have reg {f : P9Pt × P9Pt → ℂ} (hf : AnalyticAt ℂ f z) (j : ℕ) (_hj : j ≤ N) :
        AnalyticAt ℂ (fun y => jetCoeff N (c f y) j) z := by
      simp only [c, (basic N).2.2.2.1]
      by_cases hj : j = 0
      · simpa [hj] using hf
      · simpa [hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : P9Pt × P9Pt => (0 : ℂ)) z)
    have add {f g : P9Pt × P9Pt → ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
        E (c (f + g)) = E (c f) + E (c g) := by
      have eq : c (f + g) = c f + c g := funext fun y => map_add _ _ _
      rw [eq]
      exact dirExp.2.2.2.2.1 N V z vh _ _ (reg hf) (reg hg)
    have mul {f g : P9Pt × P9Pt → ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
        E (c (f * g)) = E (c f) * E (c g) := by
      have eq : c (f * g) = c f * c g := funext fun y => map_mul _ _ _
      rw [eq]
      exact dirExp.2.2.2.2.2 N V z vh _ _ (reg hf) (reg hg)
    have coord (d : Fin 5) := moserTargetKer_coordinates_tangent basic osgood dirExp N h U op smooth x hx v d
    have av (d : Fin 5) : AnalyticAt ℂ (Vc d) z := (analyticAt_pi_iff.mp analyticAt_snd) d
    have ax (d : Fin 5) : AnalyticAt ℂ (Xc d) z := (analyticAt_pi_iff.mp analyticAt_fst) d
    have vanish : E (c (Vc 0 + Xc 2 * Vc 1 + Xc 3 * Vc 4)) = 0 := by
      unfold E finiteDirectionalExp
      rw [show finiteDirectionalLog N V = generationTangentLog N h from moserTargetKer_tangentLog_read dirExp N h]
      apply Finset.sum_eq_zero
      intro m _
      change _ • ((generationTangentLog N h)^[m]) (fun y => algebraMap ℂ _ (k5Alpha y.1 y.2)) (x, v) = 0
      rw [moserTargetKer_iteratesOnContact lie N h U op smooth m x hx v ker, smul_zero]
    rw [add ((av 0).add ((ax 2).mul (av 1))) ((ax 3).mul (av 4)),
      add (av 0) ((ax 2).mul (av 1)), mul (ax 2) (av 1), mul (ax 3) (av 4)] at vanish
    exact (show E (c (Vc 0)) + E (c (Xc 2)) * E (c (Vc 1)) + E (c (Xc 3)) * E (c (Vc 4)) =
      b 0 + a 2 * b 1 + a 3 * b 4 by
        rw [show E (c (Vc 0)) = b 0 from (coord 0).2,
          show E (c (Xc 2)) = a 2 from (coord 2).1, show E (c (Vc 1)) = b 1 from (coord 1).2,
          show E (c (Xc 3)) = a 3 from (coord 3).1, show E (c (Vc 4)) = b 4 from (coord 4).2]).symm.trans vanish

private theorem moserTargetKer_coordinatesResidue (N : ℕ) (h : ℕ → P9Pt → ℂ) (d : Fin 5) (y : P9Pt) :
    residue N (targetHamiltonianCoordinates N h d y) = y d := by
  have positive (m : ℕ) (f : P9Pt → JetAlgebra N) :
      residue N (((generationLogAction N h)^[m + 1]) f y) = 0 := by
    rw [Function.iterate_succ_apply']
    simp [generationLogAction, map_sum, residue_parameter]
  unfold targetHamiltonianCoordinates
  rw [map_sum, Finset.sum_eq_single 0]
  · simp [Algebra.smul_def]
    exact (residue N).commutes (y d)
  · intro m hm ne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    simp only [Algebra.smul_def, map_mul, positive, mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

private theorem moserTargetKer_constantDifferential (N : ℕ) (g : P9Pt → JetAlgebra N) (z v : P9Pt) :
    residue N (generatedPointDifferential N g z v) = fderiv ℂ (fun y => residue N (g y)) z v := by
  have coeff (a : JetAlgebra N) : jetCoeff N a 0 = residue N a := by
    have eq := congrArg (residue N) (coefficientPolynomial_represents N a)
    rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero] at eq
    exact eq
  change residue N (∑ k ∈ Finset.range (N + 1), fderiv ℂ (fun y => jetCoeff N (g y) k) z v • parameter N ^ k) = _
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, residue_parameter]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, coeff]
    rfl
  · intro b _ ne
    rw [zero_pow ne, mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

private theorem moserTargetKer_targetCoords_read (N : ℕ) (h : ℕ → P9Pt → ℂ)
    (i j : K5Chart) (z : P9Pt) (d : Fin 5) :
    generationPointFromLog N h i j z d = targetHamiltonianCoordinates N h d (k5Transition i j z) := by
  simp only [generationPointFromLog, targetHamiltonianCoordinates, Algebra.smul_def]

private theorem moserTargetKer_contactOfSingleLog
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood)
    (lie : T_8_1_affine_operator_and_cauchy_translation) (flat : T_5_flat_charts_contact)
    (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (reg : z ∈ k5Overlap i j)
    (U : Set P9Pt) (op : IsOpen U) (inside : k5Transition i j z ∈ U)
    (hol : ∀ m < N, ∀ y ∈ U, AnalyticAt ℂ (h (m + 1)) y) :
    let L := singleLogContactForm N h i j z
    let c := L (Pi.single 0 1)
    IsUnit c ∧ residue N c = k5Multiplier i j z ∧ ∀ v, L v = k5Alpha z v • c := by
  intro L c
  let T := k5Transition i j
  let g := generationPointFromLog N h i j
  let e : P9Pt := Pi.single 0 1
  obtain ⟨dT, pull⟩ := flat.1 i j z reg
  obtain ⟨smooth, zero⟩ := moserTargetKer_kernelProof basic osgood lie dirExp N h U op hol (T z) inside
  have val (x : P9Pt) (d : Fin 5) : residue N (g x d) = T x d := by
    rw [show g x d = targetHamiltonianCoordinates N h d (T x) from moserTargetKer_targetCoords_read N h i j x d,
      moserTargetKer_coordinatesResidue]
  have dl (v : P9Pt) (d : Fin 5) : residue N (generatedPointDifferential N (fun y => g y d) z v) =
      fderiv ℂ T z v d := by
    rw [moserTargetKer_constantDifferential]
    simp only [val]
    rw [fderiv_apply dT d]
    rfl
  have residueRead (v : P9Pt) : residue N (L v) = k5Multiplier i j z * k5Alpha z v := by
    change residue N (_ + g z 2 * generatedPointDifferential N (fun y => g y 1) z v +
      g z 3 * generatedPointDifferential N (fun y => g y 4) z v) = _
    rw [map_add, map_add, map_mul, map_mul, dl, dl, dl, val, val]
    exact pull v
  have reeb : k5Alpha z e = 1 := by simp [e, k5Alpha]
  have rc : residue N c = k5Multiplier i j z := (residueRead e).trans (by rw [reeb, mul_one])
  have unit : IsUnit c := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N), ← residue_kernel]
    change residue N c ≠ 0
    rw [rc]
    unfold k5Multiplier
    apply mul_ne_zero
    · split_ifs with a
      · exact one_ne_zero
      · exact inv_ne_zero (reg.1 a)
    · split_ifs with a
      · exact one_ne_zero
      · exact inv_ne_zero (reg.2 a)
  have ker (v : P9Pt) (null : k5Alpha z v = 0) : L v = 0 := by
    let w := fderiv ℂ T z v
    have dw (d : Fin 5) : generatedPointDifferential N (fun y => g y d) z v =
        generatedPointDifferential N (targetHamiltonianCoordinates N h d) (T z) w := by
      change (∑ l ∈ Finset.range (N + 1), fderiv ℂ (fun y => jetCoeff N (g y d) l) z v • parameter N ^ l) = _
      apply Finset.sum_congr rfl; intro l hl
      have eq : (fun y => jetCoeff N (g y d) l) =
          (fun y => jetCoeff N (targetHamiltonianCoordinates N h d y) l) ∘ T :=
        funext fun y => congrArg (fun b => jetCoeff N b l) (moserTargetKer_targetCoords_read N h i j y d)
      rw [eq, fderiv_comp z (smooth d l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) dT]
      rfl
    have killed := zero w ((pull v).trans (by rw [null, mul_zero]))
    change generatedPointDifferential N (fun y => g y 0) z v +
      g z 2 * generatedPointDifferential N (fun y => g y 1) z v +
      g z 3 * generatedPointDifferential N (fun y => g y 4) z v = 0
    rw [dw, dw, dw]
    simpa only [g, moserTargetKer_targetCoords_read, T] using killed
  refine ⟨unit, rc, ?_⟩
  intro v
  have null : k5Alpha z (v - k5Alpha z v • e) = 0 := by
    simp [e, k5Alpha, smul_eq_mul]
    ring
  have eq := ker (v - k5Alpha z v • e) null
  rw [map_sub, map_smul] at eq
  exact sub_eq_zero.mp eq

theorem S_5_moser_target_hamiltonian_kernel_v1_v1
    (basic : T_5_jet_coeff_basic)
    (osgood : T_holo_osgood)
    (lie : T_8_1_affine_operator_and_cauchy_translation)
    (flat : T_5_flat_charts_contact)
    (dirExp : T_5_moser_directional_exp_v1) :
    T_5_moser_target_hamiltonian_kernel_v1 :=
  ⟨moserTargetKer_kernelProof basic osgood lie dirExp,
   moserTargetKer_contactOfSingleLog basic osgood lie flat dirExp⟩

end ProjectiveTwistorEinsteinGerms.Cards
