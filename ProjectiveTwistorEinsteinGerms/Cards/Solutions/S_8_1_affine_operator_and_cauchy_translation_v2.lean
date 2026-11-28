module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_affine_operator_and_cauchy_translation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_field_commutator
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_projective_coordinate_law
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_8_1_affine_operator_and_cauchy_translation_v2.direction (f : P9Pt → ℂ) (x v : P9Pt) :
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

theorem S_8_1_affine_operator_and_cauchy_translation_v2.contactAction
    (h f : P9Pt → ℂ) (x : P9Pt) :
    fderiv ℂ f x (p81ContactVector h x) = p9ContactField h f x := by
  rw [S_8_1_affine_operator_and_cauchy_translation_v2.direction]
  simp [p81ContactVector, p9ContactField]
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.contactScaling
    (h : P9Pt → ℂ) (x v : P9Pt) :
    p81ContactLieDerivative h x v = p9D 0 h x * p81ContactForm x v := by
  have heq : (fun y => p81ContactForm y (p81ContactVector h y)) = h := by
    funext y
    simp [p81ContactForm, p81ContactVector]
    ring
  unfold p81ContactLieDerivative
  rw [heq, S_8_1_affine_operator_and_cauchy_translation_v2.direction]
  simp [p81ContactForm, p81ContactVector]
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.coordinate
    (i : Fin 5) (U : Set P9Pt) :
    AnalyticOnNhd ℂ (fun x : P9Pt => x i) U :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticOnNhd U

theorem S_8_1_affine_operator_and_cauchy_translation_v2.partial
    (i : Fin 5) (g : P9Pt → ℂ) (U : Set P9Pt) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (p9D i g) U :=
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).comp_analyticOnNhd hg.fderiv

theorem S_8_1_affine_operator_and_cauchy_translation_v2.vectorDifferentiable
    (h : P9Pt → ℂ) (U : Set P9Pt) (hh : AnalyticOnNhd ℂ h U) (x : P9Pt) (hx : x ∈ U) :
    DifferentiableAt ℂ (p81ContactVector h) x := by
  have d (i : Fin 5) :=
    (S_8_1_affine_operator_and_cauchy_translation_v2.partial i h U hh x hx).differentiableAt
  have c (i : Fin 5) :=
    (S_8_1_affine_operator_and_cauchy_translation_v2.coordinate i U x hx).differentiableAt
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((hh x hx).differentiableAt.fun_sub ((c 2).fun_mul (d 2))).fun_sub
      ((c 3).fun_mul (d 3))
  · exact d 2
  · exact ((c 2).fun_mul (d 0)).fun_sub (d 1)
  · exact ((c 3).fun_mul (d 0)).fun_sub (d 4)
  · exact d 3

theorem S_8_1_affine_operator_and_cauchy_translation_v2.liftDifferentiable
    (h χ : P9Pt → ℂ) (U : Set P9Pt) (hh : AnalyticOnNhd ℂ h U)
    (hχ : AnalyticOnNhd ℂ χ U) (p : P9Pt × ℂ) (hp : p.1 ∈ U) :
    DifferentiableAt ℂ (p81AffineVector h χ) p := by
  have dx := S_8_1_affine_operator_and_cauchy_translation_v2.vectorDifferentiable h U hh p.1 hp
  have dr := (S_8_1_affine_operator_and_cauchy_translation_v2.partial 0 h U hh p.1 hp).differentiableAt
  have da := (hχ p.1 hp).differentiableAt
  exact (dx.comp p differentiableAt_fst).prodMk
    ((da.comp p differentiableAt_fst).fun_sub
      ((dr.comp p differentiableAt_fst).fun_mul differentiableAt_snd))

theorem S_8_1_affine_operator_and_cauchy_translation_v2.basePull
    (f : P9Pt → ℂ) (p v : P9Pt × ℂ) (hf : DifferentiableAt ℂ f p.1) :
    fderiv ℂ (fun q : P9Pt × ℂ => f q.1) p v = fderiv ℂ f p.1 v.1 := by
  have h := (hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℂ) (p := p))).fderiv
  simp only [Function.comp_def] at h
  rw [h]
  rfl

theorem S_8_1_affine_operator_and_cauchy_translation_v2.baseComponent
    (h : P9Pt → ℂ) (x : P9Pt) (i : Fin 5) :
    p81ContactVector h x i = p9ContactField h (fun z => z i) x := by
  rw [← S_8_1_affine_operator_and_cauchy_translation_v2.contactAction,
    (hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
  rfl

theorem S_8_1_affine_operator_and_cauchy_translation_v2.verticalDirection
    (a r : P9Pt → ℂ) (p v : P9Pt × ℂ)
    (ha : DifferentiableAt ℂ a p.1) (hr : DifferentiableAt ℂ r p.1) :
    fderiv ℂ (fun q : P9Pt × ℂ => a q.1 - r q.1 * q.2) p v =
      fderiv ℂ a p.1 v.1 - fderiv ℂ r p.1 v.1 * p.2 - r p.1 * v.2 := by
  have da := ha.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℂ) (p := p))
  have dr := hr.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℂ) (p := p))
  have dt := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  have h := (da.fun_sub (dr.fun_mul dt)).fderiv
  simp only [Function.comp_def] at h
  rw [h]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  change fderiv ℂ a p.1 v.1 - (r p.1 * v.2 + p.2 * fderiv ℂ r p.1 v.1) = _
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.onePartial (i : Fin 5) (x : P9Pt) :
    p9D i (fun _ => 1) x = 0 := by simp [p9D]

theorem S_8_1_affine_operator_and_cauchy_translation_v2.bracketOne (h : P9Pt → ℂ) :
    p9Bracket h (fun _ => 1) = fun x => -p9D 0 h x := by
  funext x
  simp [p9Bracket, p9ContactField, S_8_1_affine_operator_and_cauchy_translation_v2.onePartial]

theorem S_8_1_affine_operator_and_cauchy_translation_v2.oneBracket (h : P9Pt → ℂ) :
    p9Bracket (fun _ => 1) h = p9D 0 h := by
  funext x
  simp [p9Bracket, p9ContactField, S_8_1_affine_operator_and_cauchy_translation_v2.onePartial]

theorem S_8_1_affine_operator_and_cauchy_translation_v2.negBracket (h k : P9Pt → ℂ) (x : P9Pt) :
    p9Bracket h (fun y => -k y) x = -p9Bracket h k x := by
  have hn (i : Fin 5) : p9D i (fun y => -k y) x = -p9D i k x := by
    simp [p9D, fderiv_fun_neg]
  simp only [p9Bracket, p9ContactField, hn]
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.rateBracket
    (hJac : T_5_contact_bracket_jacobi) (U : Set P9Pt) (hU : IsOpen U) (h k : P9Pt → ℂ)
    (hh : AnalyticOnNhd ℂ h U) (hk : AnalyticOnNhd ℂ k U) (x : P9Pt) (hx : x ∈ U) :
    p9D 0 (p9Bracket h k) x = p9ContactField h (p9D 0 k) x - p9ContactField k (p9D 0 h) x := by
  have hone : AnalyticOnNhd ℂ (fun _ : P9Pt => (1 : ℂ)) U := analyticOnNhd_const
  have ej := (hJac U hU h k (fun _ => 1) hh hk hone x hx).2
  rw [S_8_1_affine_operator_and_cauchy_translation_v2.bracketOne k,
    S_8_1_affine_operator_and_cauchy_translation_v2.oneBracket h,
    S_8_1_affine_operator_and_cauchy_translation_v2.oneBracket (p9Bracket h k),
    S_8_1_affine_operator_and_cauchy_translation_v2.negBracket] at ej
  simp only [p9Bracket] at ej ⊢
  linear_combination ej

theorem S_8_1_affine_operator_and_cauchy_translation_v2.scalarBracket
    (V W F : P9Pt × ℂ → P9Pt × ℂ) (p : P9Pt × ℂ)
    (hV : DifferentiableAt ℂ V p) (hW : DifferentiableAt ℂ W p)
    (hbr : fderiv ℂ W p (V p) - fderiv ℂ V p (W p) = F p)
    (f : P9Pt × ℂ → ℂ) (hf : AnalyticAt ℂ f p) :
    fderiv ℂ (fun q => fderiv ℂ f q (W q)) p (V p) -
      fderiv ℂ (fun q => fderiv ℂ f q (V q)) p (W p) = fderiv ℂ f p (F p) := by
  have df := hf.fderiv.differentiableAt.hasFDerivAt
  rw [(df.clm_apply hW.hasFDerivAt).fderiv, (df.clm_apply hV.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [(ContDiffAt.isSymmSndFDerivAt_of_omega hf.contDiffAt) (V p) (W p), ← hbr, map_sub]
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.curveProd
    {x : ℂ → P9Pt} {y : ℂ → ℂ} {dx : P9Pt} {dy s : ℂ}
    (hx : HasDerivAt x dx s) (hy : HasDerivAt y dy s) :
    HasDerivAt (fun t => (x t, y t)) (dx,dy) s := by
  apply (hx.hasFDerivAt.prodMk hy.hasFDerivAt).hasDerivAt.congr_deriv
  change ((1 : ℂ) • dx, (1 : ℂ) • dy) = (dx,dy)
  simp

theorem S_8_1_affine_operator_and_cauchy_translation_v2.timeLine (z : P9Pt) (s : ℂ) :
    HasDerivAt (fun t : ℂ => (z, t)) ((0 : P9Pt), (1 : ℂ)) s :=
  S_8_1_affine_operator_and_cauchy_translation_v2.curveProd (hasDerivAt_const s z) (hasDerivAt_id s)

theorem S_8_1_affine_operator_and_cauchy_translation_v2.splitDerivative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : P9Pt × ℂ → E) (z v : P9Pt) (s t : ℂ)
    (hf : DifferentiableAt ℂ F (z,s)) :
    fderiv ℂ F (z,s) (v,t) =
      fderiv ℂ (fun y => F (y,s)) z v + t • deriv (fun r => F (z,r)) s := by
  have hs := (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℂ) z s)).fderiv
  have ht := (hf.hasFDerivAt.comp_hasDerivAt s
    (S_8_1_affine_operator_and_cauchy_translation_v2.timeLine z s)).deriv
  simp only [Function.comp_def] at hs ht
  rw [hs, ht]
  have heq : (v,t) = (v,0) + t • ((0 : P9Pt),(1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [heq, map_add, map_smul]
  rfl

/-- The time derivative of the spatial derivative equals the spatial derivative of the
initial velocity. Both sides are restrictions of the same symmetric complex Hessian. -/
theorem S_8_1_affine_operator_and_cauchy_translation_v2.mixedAtIdentity
    (φ : ℂ → P9Pt → P9Pt) (V : P9Pt → P9Pt) (z v : P9Pt)
    (hφ : AnalyticAt ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) (z,0))
    (hV : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => φ s y) (V y) 0) :
    HasDerivAt (fun s => fderiv ℂ (φ s) z v) (fderiv ℂ V z v) 0 := by
  let F : P9Pt × ℂ → P9Pt := fun p => φ p.2 p.1
  let et : P9Pt × ℂ := (0,1)
  let ev : P9Pt × ℂ := (v,0)
  have atZero := S_8_1_affine_operator_and_cauchy_translation_v2.timeLine z 0
  have hslice := (hasFDerivAt_prodMk_left (𝕜 := ℂ) z (0 : ℂ)).continuousAt
  have hnear := atZero.continuousAt.eventually hφ.eventually_analyticAt
  have hnearSpatial := hslice.eventually hφ.eventually_analyticAt
  have eSpatial : (fun s : ℂ => fderiv ℂ F (z,s) ev) =ᶠ[𝓝 0]
      fun s => fderiv ℂ (φ s) z v := by
    filter_upwards [hnear] with s hs
    have H := (hs.differentiableAt.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) z s)).fderiv
    exact (congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) H).symm
  have eTime : V =ᶠ[𝓝 z] fun y => fderiv ℂ F (y,0) et := by
    filter_upwards [hV, hnearSpatial] with y hy hyA
    exact hy.unique (hyA.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      (S_8_1_affine_operator_and_cauchy_translation_v2.timeLine y 0))
  have dF := hφ.fderiv.differentiableAt.hasFDerivAt
  have dV := (ContinuousLinearMap.apply ℂ P9Pt et).hasFDerivAt.comp z
    (dF.comp z (hasFDerivAt_prodMk_left (𝕜 := ℂ) z (0 : ℂ)))
  have hv : fderiv ℂ V z v = fderiv ℂ (fderiv ℂ F) (z,0) ev et := by
    rw [eTime.fderiv_eq]
    exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) dV.fderiv
  have htime := (ContinuousLinearMap.apply ℂ P9Pt ev).hasFDerivAt.comp_hasDerivAt 0
    (dF.comp_hasDerivAt 0 atZero)
  rw [hv, ← (ContDiffAt.isSymmSndFDerivAt_of_omega hφ.contDiffAt) et ev]
  exact htime.congr_of_eventuallyEq eSpatial.symm

theorem S_8_1_affine_operator_and_cauchy_translation_v2.formCurve
    (x v : ℂ → P9Pt) (dx dv : P9Pt)
    (hx : HasDerivAt x dx 0) (hv : HasDerivAt v dv 0) :
    HasDerivAt (fun s => p81ContactForm (x s) (v s))
      (p81ContactForm (x 0) dv + dx 2 * v 0 1 + dx 3 * v 0 4) 0 := by
  have proj (w : ℂ → P9Pt) (dw : P9Pt) (hw : HasDerivAt w dw 0) (i : Fin 5) :
      HasDerivAt (fun s => w s i) (dw i) 0 := by
    let L : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact L.hasFDerivAt.comp_hasDerivAt 0 hw
  have hd := ((proj v dv hv 0).fun_add ((proj x dx hx 2).fun_mul (proj v dv hv 1))).fun_add
    ((proj x dx hx 3).fun_mul (proj v dv hv 4))
  apply hd.congr_deriv
  unfold p81ContactForm
  ring

theorem S_8_1_affine_operator_and_cauchy_translation_v2.contactMultiplier
    (h : P9Pt → ℂ) (φ : ℂ → P9Pt → P9Pt) (C : ℂ → P9Pt → ℂ) (z : P9Pt)
    (hh : AnalyticAt ℂ h z)
    (hφ : AnalyticAt ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) (z,0))
    (hId : (φ 0) =ᶠ[𝓝 z] id)
    (hV : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => φ s y) (-p81ContactVector h y) 0)
    (hPull : ∀ᶠ p : P9Pt × ℂ in 𝓝 (z,0), ∀ v : P9Pt,
      p81ContactForm (φ p.2 p.1) (fderiv ℂ (φ p.2) p.1 v) =
        C p.2 p.1 * p81ContactForm p.1 v) :
    HasDerivAt (fun s => C s z) (-p9D 0 h z) 0 := by
  let e : P9Pt := Pi.single 0 1
  let V : P9Pt → P9Pt := fun y => -p81ContactVector h y
  have e1 : e 1 = 0 := by simp [e]
  have e2 : e 2 = 0 := by simp [e]
  have e3 : e 3 = 0 := by simp [e]
  have e4 : e 4 = 0 := by simp [e]
  have αe : p81ContactForm z e = 1 := by simp [p81ContactForm, e]
  have hD : fderiv ℂ (φ 0) z e = e := by
    rw [hId.fderiv_eq, fderiv_id]
    rfl
  have hzero : φ 0 z = z := hId.self_of_nhds
  have hαV : (fun y => p81ContactForm y (V y)) = fun y => -h y := by
    funext y
    simp [V, p81ContactForm, p81ContactVector]
    ring
  let ℓ : ℂ → P9Pt := fun s => z + s • e
  have hℓ : HasDerivAt ℓ e 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add z
  have ℓ0 : ℓ 0 = z := by simp [ℓ]
  have hVec : DifferentiableAt ℂ (p81ContactVector h) z :=
    S_8_1_affine_operator_and_cauchy_translation_v2.vectorDifferentiable h
      {y | AnalyticAt ℂ h y} (fun _ hy => hy) z hh
  have hVD : DifferentiableAt ℂ V z := hVec.fun_neg
  have hVℓ := hVD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ ℓ0.symm
  have hc1 := S_8_1_affine_operator_and_cauchy_translation_v2.formCurve ℓ
    (fun s => V (ℓ s)) _ _ hℓ hVℓ
  have hc2 := hh.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ ℓ0.symm
  have αV : p81ContactForm z (fderiv ℂ V z e) = -p9D 0 h z := by
    have hc1' : HasDerivAt (fun s => p81ContactForm (ℓ s) (V (ℓ s)))
        (p81ContactForm z (fderiv ℂ V z e)) 0 := by
      simpa [ℓ0, e2, e3, Function.comp_def] using hc1
    have hc2' : HasDerivAt (fun s => p81ContactForm (ℓ s) (V (ℓ s)))
        (-p9D 0 h z) 0 := by
      have he : (fun s => p81ContactForm (ℓ s) (V (ℓ s))) = fun s => -h (ℓ s) :=
        funext fun s => congrFun hαV (ℓ s)
      rw [he]
      change HasDerivAt (fun s => -h (ℓ s)) (-(fderiv ℂ h z e)) 0
      apply hc2.neg.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun _ => rfl
    exact hc1'.unique hc2'
  have hP := S_8_1_affine_operator_and_cauchy_translation_v2.mixedAtIdentity φ V z e hφ hV
  have hd := S_8_1_affine_operator_and_cauchy_translation_v2.formCurve (fun s => φ s z)
    (fun s => fderiv ℂ (φ s) z e) _ _ hV.self_of_nhds hP
  have hh' : HasDerivAt (fun s => p81ContactForm (φ s z) (fderiv ℂ (φ s) z e))
      (-p9D 0 h z) 0 := by
    simpa [hzero, hD, e1, e4, αV] using hd
  apply hh'.congr_of_eventuallyEq
  filter_upwards [(S_8_1_affine_operator_and_cauchy_translation_v2.timeLine z 0).continuousAt.eventually hPull]
    with s hs
  simpa [αe] using (hs e).symm

/-- The inverse of the parameter-preserving chart fixes the parameter. At the identity
its differential is the inverse of the triangular map `(v,t) ↦ (v+t•V,t)`. -/
theorem S_8_1_affine_operator_and_cauchy_translation_v2.baseInverse
    (φ : ℂ → P9Pt → P9Pt) (z V : P9Pt)
    (hφ : AnalyticAt ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) (z,0))
    (hId : φ 0 =ᶠ[𝓝 z] id) (hV : HasDerivAt (fun s => φ s z) V 0) :
    ∃ q : P9Pt × ℂ → P9Pt, DifferentiableAt ℂ q (z,0) ∧ q (z,0) = z ∧
      (∀ v : P9Pt, ∀ t : ℂ, fderiv ℂ q (z,0) (v,t) = v - t • V) ∧
      ∀ᶠ p : P9Pt × ℂ in 𝓝 (z,0),
        q (φ p.2 p.1, p.2) = p.1 ∧ φ p.2 (q p) = p.1 := by
  let p₀ : P9Pt × ℂ := (z,0)
  let fst := ContinuousLinearMap.fst ℂ P9Pt ℂ
  let snd := ContinuousLinearMap.snd ℂ P9Pt ℂ
  let L := fst + snd.smulRight V
  let M := L.prod snd
  let G : P9Pt × ℂ → P9Pt × ℂ := fun p => (φ p.2 p.1, p.2)
  have hLeft (v : P9Pt) (t : ℂ) : L (v,t) = v + t • V := rfl
  have hValue (v : P9Pt) (t : ℂ) : M (v,t) = (v + t • V,t) := rfl
  have h₀ : G p₀ = p₀ := Prod.ext hId.self_of_nhds rfl
  have eqL : fderiv ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) p₀ = L := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,t⟩
    rw [hLeft, S_8_1_affine_operator_and_cauchy_translation_v2.splitDerivative _ z v 0 t
      hφ.differentiableAt, hId.fderiv_eq, fderiv_id, hV.deriv]
    rfl
  have hf : HasFDerivAt (fun p : P9Pt × ℂ => φ p.2 p.1) L p₀ :=
    eqL ▸ hφ.differentiableAt.hasFDerivAt
  have hg : HasFDerivAt G M p₀ := hf.prodMk hasFDerivAt_snd
  have hi : Function.Injective M := by
    rintro ⟨x,s⟩ ⟨y,t⟩ e
    simp only [hValue] at e
    have ht : s = t := congrArg Prod.snd e
    subst t
    exact Prod.ext (add_right_cancel (congrArg Prod.fst e)) rfl
  have hs : Function.Surjective M := by
    rintro ⟨x,s⟩
    exact ⟨(x - s • V,s), by rw [hValue, sub_add_cancel]⟩
  let D := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hgD : HasFDerivAt G (D : (P9Pt × ℂ) →L[ℂ] (P9Pt × ℂ)) p₀ := by
    rw [show (D : (P9Pt × ℂ) →L[ℂ] (P9Pt × ℂ)) = M from
      ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hg
  have hgC : ContDiffAt ℂ 1 G p₀ :=
    hφ.contDiffAt.prodMk snd.contDiff.contDiffAt
  have ht := hgC.hasStrictFDerivAt' hgD (by decide)
  let e := ht.toOpenPartialHomeomorph G
  have hsource : p₀ ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have he0 : e p₀ = p₀ := h₀
  have htarget : p₀ ∈ e.target := he0 ▸ e.map_source hsource
  have hl : ∀ᶠ p in 𝓝 p₀, e.symm (G p) = p := by
    filter_upwards [e.open_source.mem_nhds hsource] with p hp
    exact e.left_inv hp
  have hr : ∀ᶠ p in 𝓝 p₀, G (e.symm p) = p := by
    filter_upwards [e.open_target.mem_nhds htarget] with p hp
    exact e.right_inv hp
  have hpback : e.symm p₀ = p₀ :=
    (congrArg e.symm he0.symm).trans (e.left_inv hsource)
  have heC : ContDiffAt ℂ 1 e.symm p₀ := by
    apply e.contDiffAt_symm (f₀' := D) htarget <;> rw [hpback]
    · exact hgD
    · exact hgC
  have hEd : DifferentiableAt ℂ e.symm p₀ := heC.differentiableAt (by decide)
  have hcom := (show HasFDerivAt e.symm (fderiv ℂ e.symm p₀) (G p₀) by
    rw [h₀]
    exact hEd.hasFDerivAt).comp p₀ hg
  have heq := hcom.unique ((hasFDerivAt_id p₀).congr_of_eventuallyEq hl)
  have hE (v : P9Pt) (t : ℂ) :
      fderiv ℂ e.symm p₀ (v,t) = (v - t • V,t) := by
    have H := congrArg (fun A : (P9Pt × ℂ) →L[ℂ] (P9Pt × ℂ) => A (v - t • V,t)) heq
    change fderiv ℂ e.symm p₀ (M (v - t • V,t)) = (v - t • V,t) at H
    rwa [hValue, sub_add_cancel] at H
  let q : P9Pt × ℂ → P9Pt := fun p => (e.symm p).1
  have hq := (hasFDerivAt_fst (𝕜 := ℂ) (p := e.symm p₀)).comp p₀ hEd.hasFDerivAt
  refine ⟨q, hq.differentiableAt, congrArg Prod.fst hpback, ?_, ?_⟩
  · intro v t
    have h := hq.fderiv
    simp only [Function.comp_def] at h
    change fderiv ℂ (fun p => (e.symm p).1) p₀ (v,t) = _
    rw [h]
    exact congrArg Prod.fst (hE v t)
  · filter_upwards [hl, hr] with p hp ht'
    refine ⟨congrArg Prod.fst hp, ?_⟩
    change (φ (e.symm p).2 (e.symm p).1, (e.symm p).2) = p at ht'
    have hs' := congrArg (fun w : P9Pt × ℂ => w.2) ht'
    change (e.symm p).2 = p.2 at hs'
    change φ p.2 (e.symm p).1 = p.1
    rw [← hs']
    have hf' := congrArg (fun w : P9Pt × ℂ => w.1) ht'
    exact hf'

theorem S_8_1_affine_operator_and_cauchy_translation_v2
    (hCom : T_5_contact_field_commutator) (hJac : T_5_contact_bracket_jacobi)
    (hMat : T_5_7_affine_transition_matrix) (hProj : T_5_7_projective_coordinate_law) :
    T_8_1_affine_operator_and_cauchy_translation := by
  refine ⟨S_8_1_affine_operator_and_cauchy_translation_v2.contactScaling, ?_, ?_, ?_⟩
  · intro U hU h k χ ψ hh hk hχ hψ p hp V W F
    have hV := S_8_1_affine_operator_and_cauchy_translation_v2.liftDifferentiable h χ U hh hχ p hp
    have hW := S_8_1_affine_operator_and_cauchy_translation_v2.liftDifferentiable k ψ U hk hψ p hp
    have d0h :=
      (S_8_1_affine_operator_and_cauchy_translation_v2.partial 0 h U hh p.1 hp).differentiableAt
    have d0k :=
      (S_8_1_affine_operator_and_cauchy_translation_v2.partial 0 k U hk p.1 hp).differentiableAt
    have hbr : fderiv ℂ W p (V p) - fderiv ℂ V p (W p) = F p := by
      apply Prod.ext
      · funext i
        change (fderiv ℂ W p (V p)).1 i - (fderiv ℂ V p (W p)).1 i = p81ContactVector (p9Bracket h k) p.1 i
        have dw := ((hasFDerivAt_apply (𝕜 := ℂ) i (W p).1).comp p
          ((hasFDerivAt_fst (𝕜 := ℂ) (p := W p)).comp p hW.hasFDerivAt)).fderiv
        have dv := ((hasFDerivAt_apply (𝕜 := ℂ) i (V p).1).comp p
          ((hasFDerivAt_fst (𝕜 := ℂ) (p := V p)).comp p hV.hasFDerivAt)).fderiv
        simp only [Function.comp_def] at dw dv
        have hw : (fderiv ℂ W p (V p)).1 i =
            fderiv ℂ (fun q : P9Pt × ℂ => p81ContactVector k q.1 i) p (V p) := by
          change _ = fderiv ℂ (fun q => (W q).1 i) p (V p)
          rw [dw]
          rfl
        have hv : (fderiv ℂ V p (W p)).1 i =
            fderiv ℂ (fun q : P9Pt × ℂ => p81ContactVector h q.1 i) p (W p) := by
          change _ = fderiv ℂ (fun q => (V q).1 i) p (W p)
          rw [dv]
          rfl
        rw [hw, hv]
        have dxk := differentiableAt_pi.mp
          (S_8_1_affine_operator_and_cauchy_translation_v2.vectorDifferentiable k U hk p.1 hp) i
        have dxh := differentiableAt_pi.mp
          (S_8_1_affine_operator_and_cauchy_translation_v2.vectorDifferentiable h U hh p.1 hp) i
        rw [S_8_1_affine_operator_and_cauchy_translation_v2.basePull _ p _ dxk,
          S_8_1_affine_operator_and_cauchy_translation_v2.basePull _ p _ dxh]
        change fderiv ℂ (fun x => p81ContactVector k x i) p.1 (p81ContactVector h p.1) -
          fderiv ℂ (fun x => p81ContactVector h x i) p.1 (p81ContactVector k p.1) = _
        simp only [S_8_1_affine_operator_and_cauchy_translation_v2.contactAction,
          S_8_1_affine_operator_and_cauchy_translation_v2.baseComponent]
        exact hCom U hU h k (fun z => z i) hh hk
          (S_8_1_affine_operator_and_cauchy_translation_v2.coordinate i U) p.1 hp
      · change (fderiv ℂ W p (V p)).2 - (fderiv ℂ V p (W p)).2 =
          p81AffineBracketTranslation h k χ ψ p.1 - p9D 0 (p9Bracket h k) p.1 * p.2
        have dw := ((hasFDerivAt_snd (𝕜 := ℂ) (p := W p)).comp p hW.hasFDerivAt).fderiv
        have dv := ((hasFDerivAt_snd (𝕜 := ℂ) (p := V p)).comp p hV.hasFDerivAt).fderiv
        simp only [Function.comp_def] at dw dv
        have hw : (fderiv ℂ W p (V p)).2 =
            fderiv ℂ (fun q : P9Pt × ℂ => ψ q.1 - p9D 0 k q.1 * q.2) p (V p) := by
          change _ = fderiv ℂ (fun q => (W q).2) p (V p)
          rw [dw]
          rfl
        have hv : (fderiv ℂ V p (W p)).2 =
            fderiv ℂ (fun q : P9Pt × ℂ => χ q.1 - p9D 0 h q.1 * q.2) p (W p) := by
          change _ = fderiv ℂ (fun q => (V q).2) p (W p)
          rw [dv]
          rfl
        rw [hw, hv,
          S_8_1_affine_operator_and_cauchy_translation_v2.verticalDirection _ _ _ _ (hψ p.1 hp).differentiableAt d0k,
          S_8_1_affine_operator_and_cauchy_translation_v2.verticalDirection _ _ _ _ (hχ p.1 hp).differentiableAt d0h]
        dsimp only [V, W, p81AffineVector, p81AffineBracketTranslation]
        rw [S_8_1_affine_operator_and_cauchy_translation_v2.rateBracket hJac U hU h k hh hk p.1 hp]
        simp only [S_8_1_affine_operator_and_cauchy_translation_v2.contactAction]
        ring
    exact ⟨hbr, S_8_1_affine_operator_and_cauchy_translation_v2.scalarBracket V W F p hV hW hbr⟩
  · intro φ si sj B c z T b C K a χ hB hb hC hC0 ha0
    have pa (s : ℂ) : a s = p57Translation (b s) (c s z) := by
      change (↑(c s z)⁻¹ : ℂ) * 0 + p57Translation (b s) (c s z) = _
      simp
    have a_div (s : ℂ) : a s = -(b s) / C s := by
      rw [pa, p57Translation, Units.val_inv_eq_inv_val, div_eq_mul_inv]
      change -((C s)⁻¹) * b s = _
      ring
    have inverseOrigin (s : ℂ) : -(C s) * a s = b s := by
      have inv : C s * (↑(c s z)⁻¹ : ℂ) = 1 := by
        change (c s z : ℂ) * (↑(c s z)⁻¹ : ℂ) = 1
        simp
      rw [pa, p57Translation]
      calc -(C s) * (-(↑(c s z)⁻¹ : ℂ) * b s) = (C s * (↑(c s z)⁻¹ : ℂ)) * b s := by ring
        _ = b s := by rw [inv, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hB] with s hs
      obtain ⟨hT, -, hAff⟩ :=
        (hMat ℂ P9Pt P9Pt (φ s) (si s) (sj s) (B s) z).2.2.2.2.2 (c s z) hs.1 hs.2
      refine ⟨a_div s, fun τj τi => ⟨?_, ?_⟩⟩
      · have detT : (T s).det = C s := by
          change (p57Adapt (φ s) (si s) (sj s) (B s) z).det = (c s z : ℂ)
          rw [hT]
          simp [p57Triangle, Matrix.det_fin_two_of]
        have den : (c s z : ℂ) = T s 1 1 - T s 1 0 * τj := by
          change (c s z : ℂ) =
            p57Adapt (φ s) (si s) (sj s) (B s) z 1 1 -
              p57Adapt (φ s) (si s) (sj s) (B s) z 1 0 * τj
          rw [hT]
          simp [p57Triangle]
        rw [(hProj ℂ (T s) (c s z) detT).2.1 τj τi (c s z) den]
        change (τi = (↑(c s z)⁻¹ : ℂ) *
          (p57Adapt (φ s) (si s) (sj s) (B s) z 0 0 * τj -
            p57Adapt (φ s) (si s) (sj s) (B s) z 0 1)) ↔
          τi = (↑(c s z)⁻¹ : ℂ) * τj + p57Translation (b s) (c s z)
        rw [hT]
        simp [p57Triangle, p57Translation, b, T]
        rw [mul_sub, sub_eq_add_neg]
      · rw [inverseOrigin]
        change (τi = (↑(c s z)⁻¹ : ℂ) * τj + p57Translation (b s) (c s z)) ↔
          τj = b s + C s * τi
        exact (hAff τi τj).symm
    · have heq : a = fun s => -(b s) / C s := funext a_div
      have da : DifferentiableAt ℂ a 0 := by
        rw [heq]
        have hc0 : C 0 ≠ 0 := hC0 ▸ one_ne_zero
        simpa using ((hb.hasDerivAt.const_mul (-1)).fun_div hC.hasDerivAt hc0).differentiableAt
      change deriv (fun s => -(C s) * a s) 0 = -deriv a 0
      simpa [hC0, ha0] using ((hC.hasDerivAt.const_mul (-1)).fun_mul da.hasDerivAt).deriv
    · change deriv (fun s => -(C s) * a s) 0 = deriv b 0
      rw [show (fun s => -(C s) * a s) = b from funext inverseOrigin]

  · intro h φ si sj B c z T b C a K χ p₀ hh hφ hb hc hInit hData
    have hId : φ 0 =ᶠ[𝓝 z] id := hInit.mono fun _ hy => hy.1
    have hC0 : C 0 =ᶠ[𝓝 z] fun _ => 1 := hInit.mono fun _ hy => hy.2.1
    have hA0 : a 0 =ᶠ[𝓝 z] fun _ => 0 := hInit.mono fun _ hy => hy.2.2.1
    have hV : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s => φ s y) (-p81ContactVector h y) 0 :=
      hInit.mono fun _ hy => hy.2.2.2
    have hPull : ∀ᶠ p : P9Pt × ℂ in 𝓝 p₀, ∀ v : P9Pt,
        p81ContactForm (φ p.2 p.1) (fderiv ℂ (φ p.2) p.1 v) =
          C p.2 p.1 * p81ContactForm p.1 v :=
      hData.mono fun _ hp => hp.2.2
    have hCrate := S_8_1_affine_operator_and_cauchy_translation_v2.contactMultiplier
      h φ C z hh hφ hId hV hPull
    obtain ⟨q, hq, hq0, hqD, hqinv⟩ :=
      S_8_1_affine_operator_and_cauchy_translation_v2.baseInverse
        φ z (-p81ContactVector h z) hφ hId hV.self_of_nhds
    let J := fun s (p : P9Pt × ℂ) =>
      let y := q (p.1,s)
      (y, b s y + C s y * p.2)
    have forward (s : ℂ) (y : P9Pt) (τ : ℂ) : (K s (y,τ)).2 = (τ - b s y) / C s y := by
      change (↑(c s y)⁻¹ : ℂ) * τ + p57Translation (b s y) (c s y) =
        (τ - b s y) / (c s y : ℂ)
      rw [p57Translation, Units.val_inv_eq_inv_val, div_eq_mul_inv]
      ring
    have aEq (s : ℂ) (y : P9Pt) : a s y = -(b s y) / C s y := by
      simpa [K, p57AffineMap] using forward s y 0
    have hB0 : b 0 =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hC0, hA0] with y hyC hyA
      rw [aEq, hyC] at hyA
      simpa using hyA
    have hBtime : HasDerivAt (fun s => b s z) (χ z) 0 :=
      (hb.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        (S_8_1_affine_operator_and_cauchy_translation_v2.timeLine z 0)).differentiableAt.hasDerivAt
    have χanalytic : AnalyticAt ℂ χ z := by
      let l : P9Pt × ℂ := (0,1)
      have slice : AnalyticAt ℂ (fun y : P9Pt => (y,(0 : ℂ))) z :=
        analyticAt_id.prod analyticAt_const
      let bJ : P9Pt × ℂ → ℂ := fun p => b p.2 p.1
      have he : χ =ᶠ[𝓝 z] fun y => fderiv ℂ bJ (y,0) l := by
        filter_upwards [slice.continuousAt.eventually hb.eventually_analyticAt] with y hy
        exact (hy.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
          (S_8_1_affine_operator_and_cauchy_translation_v2.timeLine y 0)).deriv
      have hbJ : AnalyticAt ℂ bJ (z,0) := hb
      have dbJ : AnalyticAt ℂ (fun y => fderiv ℂ bJ (y,0)) z :=
        hbJ.fderiv.comp_of_eq slice rfl
      have A : AnalyticAt ℂ (fun y => fderiv ℂ bJ (y,0) l) z :=
        ((ContinuousLinearMap.apply ℂ ℂ l).analyticAt _).comp dbJ
      exact A.congr he.symm
    have hC0ne : C 0 z ≠ 0 := by rw [hC0.self_of_nhds]; exact one_ne_zero
    have hArate : HasDerivAt (fun s => a s z) (-χ z) 0 := by
      have d := (hBtime.const_mul (-1)).fun_div hCrate hC0ne
      have d' : HasDerivAt (fun s => -(b s z) / C s z) (-χ z) 0 := by
        simpa [hB0.self_of_nhds, hC0.self_of_nhds] using d
      exact d'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => aEq s z)
    have motion (τ : ℂ) (γ : ℂ → P9Pt × ℂ) (v : P9Pt × ℂ)
        (hγ0 : γ 0 = (z,τ)) (hγ : HasDerivAt γ v 0) :
        HasDerivAt (fun s => K s (γ s)) (v - p81AffineVector h χ (z,τ)) 0 ∧
        HasDerivAt (fun s => J s (γ s)) (v + p81AffineVector h χ (z,τ)) 0 := by
      have hbase0 : (γ 0).1 = z := congrArg Prod.fst hγ0
      have ht0 : (γ 0).2 = τ := congrArg Prod.snd hγ0
      have hγ₁ : HasDerivAt (fun s => (γ s).1) v.1 0 :=
        (hasFDerivAt_fst (𝕜 := ℂ) (p := γ 0)).comp_hasDerivAt 0 hγ
      have hγ₂ : HasDerivAt (fun s => (γ s).2) v.2 0 :=
        (hasFDerivAt_snd (𝕜 := ℂ) (p := γ 0)).comp_hasDerivAt 0 hγ
      have line : HasDerivAt (fun s : ℂ => ((γ s).1,s)) (v.1,1) 0 :=
        S_8_1_affine_operator_and_cauchy_translation_v2.curveProd hγ₁ (hasDerivAt_id 0)
      have line0 : ((γ 0).1,(0 : ℂ)) = p₀ := Prod.ext hbase0 rfl
      have φD : HasDerivAt (fun s => φ s (γ s).1) (v.1 - p81ContactVector h z) 0 := by
        have h := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 line line0.symm
        rw [S_8_1_affine_operator_and_cauchy_translation_v2.splitDerivative _ z v.1 0 1 hφ.differentiableAt,
          hId.fderiv_eq, fderiv_id, hV.self_of_nhds.deriv] at h
        simpa [sub_eq_add_neg, Function.comp_def] using h
      have qD : HasDerivAt (fun s => q ((γ s).1,s)) (v.1 + p81ContactVector h z) 0 := by
        have h := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 line line0.symm
        rw [hqD] at h
        simpa [Function.comp_def] using h
      have q0 : q ((γ 0).1,0) = z := by rw [line0]; exact hq0
      have bd (y : ℂ → P9Pt) (w : P9Pt) (hy : HasDerivAt y w 0) (hy0 : y 0 = z) :
          HasDerivAt (fun s => b s (y s)) (χ z) 0 := by
        have hl := S_8_1_affine_operator_and_cauchy_translation_v2.curveProd hy (hasDerivAt_id (0 : ℂ))
        have h := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (Prod.ext hy0.symm rfl)
        rw [S_8_1_affine_operator_and_cauchy_translation_v2.splitDerivative _ z w 0 1 hb.differentiableAt,
          hB0.fderiv_eq] at h
        simpa [Function.comp_def] using h
      have cd (y : ℂ → P9Pt) (w : P9Pt) (hy : HasDerivAt y w 0) (hy0 : y 0 = z) :
          HasDerivAt (fun s => C s (y s)) (-p9D 0 h z) 0 := by
        have hl := S_8_1_affine_operator_and_cauchy_translation_v2.curveProd hy (hasDerivAt_id (0 : ℂ))
        have h := hc.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (Prod.ext hy0.symm rfl)
        rw [S_8_1_affine_operator_and_cauchy_translation_v2.splitDerivative _ z w 0 1 hc.differentiableAt,
          hC0.fderiv_eq, hCrate.deriv] at h
        simpa [Function.comp_def] using h
      have bd0 := bd _ _ hγ₁ hbase0
      have cd0 := cd _ _ hγ₁ hbase0
      have hnz : C 0 (γ 0).1 ≠ 0 := by rw [hbase0]; exact hC0ne
      have kd := (hγ₂.fun_sub bd0).fun_div cd0 hnz
      have kd' : HasDerivAt (fun s => (K s (γ s)).2)
          (v.2 - (χ z - p9D 0 h z * τ)) 0 := by
        have kd'' : HasDerivAt (fun s => ((γ s).2 - b s (γ s).1) / C s (γ s).1)
            (v.2 - (χ z - p9D 0 h z * τ)) 0 := by
          apply kd.congr_deriv
          rw [hbase0, ht0, hB0.self_of_nhds, hC0.self_of_nhds]
          ring
        exact kd''.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
          show (K s (γ s)).2 = _ from forward s (γ s).1 (γ s).2)
      have bdi := bd _ _ qD q0
      have cdi := cd _ _ qD q0
      have jd := bdi.fun_add (cdi.fun_mul hγ₂)
      have jd' : HasDerivAt (fun s => (J s (γ s)).2)
          (v.2 + (χ z - p9D 0 h z * τ)) 0 := by
        apply jd.congr_deriv
        rw [q0, ht0, hC0.self_of_nhds]
        ring
      exact ⟨S_8_1_affine_operator_and_cauchy_translation_v2.curveProd φD kd',
        S_8_1_affine_operator_and_cauchy_translation_v2.curveProd qD jd'⟩
    refine ⟨hCrate, hArate, χanalytic, q, ?_, ?_, ?_⟩
    · filter_upwards [hData, hqinv] with p hp hqP
      intro τ
      obtain ⟨hT, -, _⟩ := (hMat ℂ P9Pt P9Pt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1).2.2.2.2.2
        (c p.2 p.1) hp.1 hp.2.1
      have hd : (T p.2 p.1).det = C p.2 p.1 := by
        change (p57Adapt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1).det = (c p.2 p.1 : ℂ)
        rw [hT]
        simp [p57Triangle, Matrix.det_fin_two_of]
      have den : (c p.2 p.1 : ℂ) = T p.2 p.1 1 1 - T p.2 p.1 1 0 * τ := by
        change (c p.2 p.1 : ℂ) = p57Adapt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1 1 1 -
          p57Adapt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1 1 0 * τ
        rw [hT]
        simp [p57Triangle]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hProj ℂ (T p.2 p.1) (c p.2 p.1) hd).2.1 _ _ _ den, forward]
        change (τ - b p.2 p.1) / (c p.2 p.1 : ℂ) = (↑(c p.2 p.1)⁻¹ : ℂ) *
          (p57Adapt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1 0 0 * τ -
            p57Adapt (φ p.2) (si p.2) (sj p.2) (B p.2) p.1 0 1)
        rw [hT]
        simp [p57Triangle, div_eq_mul_inv, Units.val_inv_eq_inv_val, b, T, mul_comm]
      · change J p.2 (K p.2 (p.1,τ)) = (p.1,τ)
        apply Prod.ext
        · exact hqP.1
        · change b p.2 (q (φ p.2 p.1,p.2)) + C p.2 (q (φ p.2 p.1,p.2)) *
            (K p.2 (p.1,τ)).2 = τ
          rw [hqP.1, forward]
          have hnz : C p.2 p.1 ≠ 0 := Units.ne_zero _
          field_simp [hnz]
          ring
      · change K p.2 (J p.2 (p.1,τ)) = (p.1,τ)
        apply Prod.ext
        · exact hqP.2
        · change (K p.2 (q p, b p.2 (q p) + C p.2 (q p) * τ)).2 = τ
          rw [forward]
          have hnz : C p.2 (q p) ≠ 0 := Units.ne_zero _
          field_simp [hnz]
          ring
    · exact motion
    · intro τ f hf
      have jD : HasDerivAt (fun s => J s (z,τ)) (p81AffineVector h χ (z,τ)) 0 := by
        simpa using (motion τ (fun _ => (z,τ)) 0 rfl (hasDerivAt_const 0 (z,τ))).2
      have j0 : J 0 (z,τ) = (z,τ) := by
        change (q (z,0), b 0 (q (z,0)) + C 0 (q (z,0)) * τ) = (z,τ)
        simp [hq0, hB0.self_of_nhds, hC0.self_of_nhds]
      simpa only [Function.comp_def, p81AffineOperator] using
        hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 jD j0.symm

end ProjectiveTwistorEinsteinGerms.Cards
