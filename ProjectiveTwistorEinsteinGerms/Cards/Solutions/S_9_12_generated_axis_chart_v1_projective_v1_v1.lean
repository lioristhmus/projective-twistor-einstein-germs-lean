module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_axis_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_ray_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

-- The fixed exchange of the generated sky, in the (1,4) base variables.
private def gsJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gsL (y : P9Pt) : P9Pt := ![y 0 + y 1 * y 2, y 2, -y 1, y 3, y 4]
private def gsY (w : ℂ × ℂ) : P9Pt := ![0, 0, w.1, 0, w.2]

private abbrev gsProj (i : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

private theorem gsJA (z : P9Pt) : AnalyticAt ℂ gsJ z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact ((gsProj 2).analyticAt z).neg
  · exact (gsProj 1).analyticAt z
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLA (z : P9Pt) : AnalyticAt ℂ gsL z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact (gsProj 2).analyticAt z
  · exact ((gsProj 1).analyticAt z).neg
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLJ (z : P9Pt) : gsL (gsJ z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsJL (z : P9Pt) : gsJ (gsL z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsStrictExchange (z w : P9Pt) :
    p81ContactForm (gsJ z) (fderiv ℂ gsJ z w) = p81ContactForm z w ∧
    p81ContactForm (gsL z) (fderiv ℂ gsL z w) = p81ContactForm z w := by
  have d (f : P9Pt → P9Pt) (hf : AnalyticAt ℂ f z) (j : Fin 5)
      {g : P9Pt → ℂ} (e : gsProj j ∘ f = g) {g' : P9Pt →L[ℂ] ℂ}
      (hg : HasFDerivAt g g' z) : fderiv ℂ f z w j = g' w := by
    have df := (gsProj j).hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
    rw [e] at df
    exact congrArg (fun l : P9Pt →L[ℂ] ℂ => l w) (df.unique hg)
  have p (i : Fin 5) : HasFDerivAt (fun z : P9Pt => z i) (gsProj i) z := (gsProj i).hasFDerivAt
  have dz := (p 0).add ((p 1).mul (p 2))
  constructor
  · change fderiv ℂ gsJ z w 0 + z 1 * fderiv ℂ gsJ z w 1 +
      z 3 * fderiv ℂ gsJ z w 4 = _
    rw [d gsJ (gsJA z) 0 rfl dz, d gsJ (gsJA z) 1 rfl (p 2).neg,
      d gsJ (gsJA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring
  · change fderiv ℂ gsL z w 0 + -z 1 * fderiv ℂ gsL z w 1 +
      z 3 * fderiv ℂ gsL z w 4 = _
    rw [d gsL (gsLA z) 0 rfl dz, d gsL (gsLA z) 1 rfl (p 2),
      d gsL (gsLA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring

private def gsZ (q : H3ModQ) : P9Pt := ![0,q 0,0,0,q 1]

private def gsD (a b : Bool) (q t : ℂ) := if a = b then t else -(q^2) * t

private def gsH (σ τ : P1P1Chart) (x : P9Pt) : P9Pt :=
  ![x 0, p1FactorCoord σ.1 τ.1 (x 1), gsD σ.1 τ.1 (x 1) (x 2),
    gsD σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]

private def gsGood (σ τ : P1P1Chart) (x : P9Pt) : Prop :=
  (σ.1 ≠ τ.1 → x 1 ≠ 0) ∧ (σ.2 ≠ τ.2 → x 4 ≠ 0)

private theorem gsEv (σ τ : P1P1Chart) {x : P9Pt} (h : gsGood σ τ x) :
    ∀ᶠ y in 𝓝 x, gsGood σ τ y := by
  have e (a b : Bool) (j : Fin 5) (hn : a ≠ b → x j ≠ 0) :
      ∀ᶠ y : P9Pt in 𝓝 x, a ≠ b → y j ≠ 0 := by
    by_cases he : a = b
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    · exact ((continuous_apply j).continuousAt.eventually_ne (hn he)).mono fun _ hy _ => hy
  exact (e _ _ _ h.1).and (e _ _ _ h.2)

private theorem gsHA (σ τ : P1P1Chart) {x : P9Pt} (h : gsGood σ τ x) :
    AnalyticAt ℂ (gsH σ τ) x := by
  have hq (a b : Bool) (j : Fin 5) (hn : a ≠ b → x j ≠ 0) :
      AnalyticAt ℂ (fun y : P9Pt => p1FactorCoord a b (y j)) x := by
    by_cases he : a = b
    · simp only [p1FactorCoord,ite_eq_left he]
      exact (gsProj j).analyticAt x
    · simp only [p1FactorCoord,ite_eq_right he]
      exact ((gsProj j).analyticAt x).inv (hn he)
  have hd (a b : Bool) (i j : Fin 5) :
      AnalyticAt ℂ (fun y : P9Pt => gsD a b (y i) (y j)) x := by
    by_cases he : a = b
    · simp only [gsD,ite_eq_left he]
      exact (gsProj j).analyticAt x
    · simp only [gsD,ite_eq_right he,pow_two]
      exact (((gsProj i).analyticAt x).fun_mul ((gsProj i).analyticAt x)).neg.fun_mul
        ((gsProj j).analyticAt x)
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact (gsProj 0).analyticAt x
  · exact hq _ _ _ h.1
  · exact hd σ.1 τ.1 1 2
  · exact hd σ.2 τ.2 4 3
  · exact hq _ _ _ h.2

private theorem gsCancel (σ τ : P1P1Chart) {x : P9Pt} (h : gsGood σ τ x) :
    gsGood τ σ (gsH σ τ x) ∧ gsH τ σ (gsH σ τ x) = x := by
  have e (a b : Bool) (q t : ℂ) (hn : a ≠ b → q ≠ 0) :
      (b ≠ a → p1FactorCoord a b q ≠ 0) ∧ p1FactorCoord b a (p1FactorCoord a b q) = q ∧
      gsD b a (p1FactorCoord a b q) (gsD a b q t) = t := by
    by_cases he : a = b
    · simp [gsD,p1FactorCoord,he]
    · have h0 := hn he
      simp [gsD,p1FactorCoord,he,Ne.symm he,h0]
  have h1 := e _ _ _ (x 2) h.1
  have h2 := e _ _ _ (x 3) h.2
  refine ⟨⟨h1.1,h2.1⟩,?_⟩
  funext i
  fin_cases i
  · rfl
  · exact h1.2.1
  · exact h1.2.2
  · exact h2.2.2
  · exact h2.2.1

-- In an inverted coordinate the two minus signs and the two powers
-- of q cancel in the product of the momentum and the derivative.
private theorem gsHStrict (σ τ : P1P1Chart) {x : P9Pt} (h : gsGood σ τ x) (v : P9Pt) :
    p81ContactForm (gsH σ τ x) (fderiv ℂ (gsH σ τ) x v) = p81ContactForm x v := by
  have d (i : Fin 5) :
      fderiv ℂ (gsH σ τ) x v i = fderiv ℂ (fun y => gsH σ τ y i) x v := by
    have hd := (gsProj i).hasFDerivAt.comp x (gsHA _ _ h).differentiableAt.hasFDerivAt
    exact congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) hd.fderiv.symm
  have p (i : Fin 5) : HasFDerivAt (fun y : P9Pt => y i) (gsProj i) x := (gsProj i).hasFDerivAt
  have e (a b : Bool) (i : Fin 5) (t : ℂ) (hn : a ≠ b → x i ≠ 0) :
      gsD a b (x i) t * fderiv ℂ (fun y : P9Pt => p1FactorCoord a b (y i)) x v = t * v i := by
    by_cases he : a = b
    · simp only [gsD,p1FactorCoord,ite_eq_left he,(p i).fderiv]
      rfl
    · have hi := hn he
      have hd : HasFDerivAt (fun y : P9Pt => (y i)⁻¹) ((-(x i ^ 2)⁻¹) • gsProj i) x :=
        (hasDerivAt_inv hi).comp_hasFDerivAt x (p i)
      simp only [gsD,p1FactorCoord,ite_eq_right he,hd.fderiv]
      change -(x i ^ 2) * t * (-(x i ^ 2)⁻¹ * v i) = _
      field_simp
  unfold p81ContactForm
  rw [d 0,d 1,d 4]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) (p 0).fderiv) (e _ _ _ (x 2) h.1))
    (e _ _ _ (x 3) h.2)

private def gsK (σ τ : P1P1Chart) := gsJ ∘ gsH σ τ
private def gsR (σ τ : P1P1Chart) := gsH τ σ ∘ gsL

private theorem gsAxis (σ τ : P1P1Chart) (q : H3ModQ) :
    gsK σ τ (gsZ q) = gsY (p1p1Coord σ τ (q 0,q 1)) := by
  funext i
  fin_cases i <;> simp [gsK,gsZ,gsJ,gsH,gsD,gsY,p1p1Coord]

private theorem gsStrict (σ τ : P1P1Chart) {x : P9Pt} (h : gsGood σ τ x) :
    AnalyticAt ℂ (gsK σ τ) x ∧ AnalyticAt ℂ (gsR σ τ) (gsK σ τ x) ∧
    gsR σ τ (gsK σ τ x) = x ∧
    (∀ v, p81ContactForm (gsK σ τ x) (fderiv ℂ (gsK σ τ) x v) = p81ContactForm x v) ∧
    ∀ᶠ y in 𝓝 (gsK σ τ x), gsK σ τ (gsR σ τ y) = y := by
  obtain ⟨hn,he⟩ := gsCancel _ _ h
  have ha := gsHA _ _ h
  have hi : gsL (gsK σ τ x) = gsH σ τ x := gsLJ _
  refine ⟨(gsJA _).comp ha,(gsHA _ _ hn).comp_of_eq (gsLA _) hi,
    by unfold gsR; rw [Function.comp_apply,hi,he],?_,?_⟩
  · intro v
    unfold gsK
    rw [fderiv_comp x (gsJA _).differentiableAt ha.differentiableAt,
      Function.comp_apply,ContinuousLinearMap.comp_apply,(gsStrictExchange _ _).1,gsHStrict _ _ h]
  · have h' : gsGood τ σ (gsL (gsK σ τ x)) := hi.symm ▸ hn
    filter_upwards [(gsLA _).continuousAt.eventually (gsEv _ _ h')] with y hy
    simp only [gsK,gsR,Function.comp_apply,(gsCancel _ _ hy).2,gsJL]

private theorem gs_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem gs_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem gs_analytic_phase {k : ℕ}
    (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (u : H1PassiveParameterV1 k × F1PhasePt) (hu : u.2.2 0 ≠ 0)
    (hΦ : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => Φ v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hc : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => c v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hne : (f1ContactSymplect (Φ u.1) (c u.1) u.2).2 0 ≠ 0) :
    AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt =>
      f1ContactSymplect (Φ v.1) (c v.1) v.2) u := by
  have hn : c u.1 (f1PhaseToContact u.2) ≠ 0 := by
    intro h
    change (c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0 ≠ 0 at hne
    simp [h] at hne
  let P := fun v : H1PassiveParameterV1 k × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hP : AnalyticAt ℂ P u :=
    analyticAt_fst.prod ((gs_project_analytic u.2 hu).comp analyticAt_snd)
  have hMomentum : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)).analyticAt u
  have hY : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => Φ v.1 (f1PhaseToContact v.2)) u := hΦ.comp_of_eq hP rfl
  have hM : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => c v.1 (f1PhaseToContact v.2)) u := hc.comp_of_eq hP rfl
  exact (gs_lift_analytic _).comp (hY.prod ((hM.inv hn).mul hMomentum))

private theorem gsBox {B : Type} [NormedAddCommGroup B]
    (z : B × P9Pt) {P : B × P9Pt → Prop} (h : ∀ᶠ t in 𝓝 z, P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball z.1 r ×ˢ Metric.ball z.2 r, P t := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,fun t ht => hb ?_⟩
  exact (show dist t z < r by
    rw [Prod.dist_eq]
    exact max_lt ht.1 ht.2)

private theorem gsChart
    (hRay : T_9_12_generated_ray_germ_v1) (hL : T_9_7_contact_lift_liouville_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k} {ℓ ℓMax K Cc : ℝ}
    (hW : IsCartanGenerationWitness P a W) (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    {μ : H1PassiveParameterV1 k} (hμ : μ ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc)
    {M : Set (H1PassiveParameterV1 k)} (hMo : IsOpen M) (hm : μ ∈ M)
    (I j : K5Chart) (σ τ : P1P1Chart) (x₀ : P9Pt) (hx : gsGood σ τ x₀)
    (hs : ModelSkyIn B.D (gsK σ τ x₀))
    (hz : gsK σ τ x₀ ∈ (B.ray μ.1 μ.2).2.1 I j) :
    let E := H1PassiveParameterV1 k
    let K := gsK σ τ
    let Φ := fun (ν : E) x => storedPoint (B.Y ν.1 ν.2) I j (K x)
    let ΦInv := fun (ν : E) x => gsR σ τ (storedPoint (B.Y ν.1 ν.2) j I x)
    let c := fun (ν : E) x => B.Y ν.1 ν.2 (.multiplier I j false) (K x)
    let ψ := fun ν => f1ContactSymplect (Φ ν) (c ν)
    ∃ (U : Set E) (ρ : ℝ), IsOpen U ∧ μ ∈ U ∧ 0 < ρ ∧
      AnalyticOnNhd ℂ (fun x : E × P9Pt => Φ x.1 x.2) (U ×ˢ ball x₀ ρ) ∧
      AnalyticOnNhd ℂ (fun x : E × P9Pt => ΦInv x.1 x.2) (U ×ˢ ball (Φ μ x₀) ρ) ∧
      AnalyticOnNhd ℂ (fun x : E × P9Pt => c x.1 x.2) (U ×ˢ ball x₀ ρ) ∧
      c μ x₀ ≠ 0 ∧
      (∀ ν ∈ U, ∀ x ∈ ball x₀ ρ, ∀ b,
        p81ContactForm (Φ ν x) (fderiv ℂ (Φ ν) x b) = c ν x * p81ContactForm x b) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (μ,x₀), ΦInv x.1 (Φ x.1 x.2) = x.2) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (μ,Φ μ x₀), Φ x.1 (ΦInv x.1 x.2) = x.2) ∧
      U ⊆ M ∧
      (∀ ν ∈ U, ∀ x ∈ ball x₀ ρ,
        let R := B.ray ν.1 ν.2
        K x ∈ R.2.1 I j ∧ R.2.2.1 I j (K x) = Φ ν x ∧
        R.2.2.2.2.1 I j (K x) = c ν x ∧ c ν x ≠ 0 ∧ ΦInv ν (Φ ν x) = x) ∧
      ∀ ν ∈ U, h1ChosenStraighteningLiouvilleV1 (ψ ν)
        {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball x₀ ρ} := by
  intro E K Φ ΦInv c ψ
  let F := fun (ν : E) => storedPoint (B.Y ν.1 ν.2) I j
  let G := fun (ν : E) => storedPoint (B.Y ν.1 ν.2) j I
  obtain ⟨h1,h2⟩ := hRay hW hB μ hμ I j _ hs hz
  obtain ⟨hK,hR,_,_,hRI⟩ := gsStrict _ _ hx
  have hl₀ : G μ (Φ μ x₀) = K x₀ := h1.self_of_nhds.2.2.2.2.2.2.2.1
  have hG : AnalyticAt ℂ (fun p : E × P9Pt => G p.1 p.2) (μ,Φ μ x₀) := h2.self_of_nhds.2.1
  have hI : AnalyticAt ℂ (fun p : E × P9Pt => ΦInv p.1 p.2) (μ,Φ μ x₀) :=
    hR.comp_of_eq hG hl₀
  have hRight : ∀ᶠ x : E × P9Pt in 𝓝 (μ,Φ μ x₀), Φ x.1 (ΦInv x.1 x.2) = x.2 := by
    have hBack : ∀ᶠ x in 𝓝 (G μ (Φ μ x₀)), K (gsR σ τ x) = x := by rw [hl₀]; exact hRI
    filter_upwards [h2,hG.continuousAt.eventually hBack] with x h h'
    change F x.1 (K (gsR σ τ (G x.1 x.2))) = x.2
    rw [h']
    exact h.2.2
  have hK₀ : AnalyticAt ℂ (fun x : E × P9Pt => (x.1,K x.2)) (μ,x₀) :=
    analyticAt_fst.prod (hK.comp_of_eq (analyticAt_snd :
      AnalyticAt ℂ (fun x : E × P9Pt => x.2) (μ,x₀)) rfl)
  have hFor : ∀ᶠ x : E × P9Pt in 𝓝 (μ,x₀),
      AnalyticAt ℂ (fun p : E × P9Pt => Φ p.1 p.2) x ∧
      AnalyticAt ℂ (fun p : E × P9Pt => c p.1 p.2) x ∧
      (∀ b, p81ContactForm (Φ x.1 x.2) (fderiv ℂ (Φ x.1) x.2 b) =
        c x.1 x.2 * p81ContactForm x.2 b) ∧
      (let R := B.ray x.1.1 x.1.2
       K x.2 ∈ R.2.1 I j ∧ R.2.2.1 I j (K x.2) = Φ x.1 x.2 ∧
       R.2.2.2.2.1 I j (K x.2) = c x.1 x.2 ∧ c x.1 x.2 ≠ 0 ∧
       ΦInv x.1 (Φ x.1 x.2) = x.2) := by
    filter_upwards [hK₀.continuousAt.eventually h1,hK₀.eventually_analyticAt,
      (continuous_snd.continuousAt : ContinuousAt (@Prod.snd E P9Pt) (μ,x₀)).eventually
        (gsEv _ _ hx)] with x h hA hgood
    obtain ⟨hO,he,hc,hF,hcA,hn,_,hInv,hD⟩ := h
    obtain ⟨ha,_,hl,hd,_⟩ := gsStrict _ _ hgood
    refine ⟨hF.comp_of_eq hA rfl,hcA.comp_of_eq hA rfl,?_,hO,he,hc,hn,?_⟩
    · intro b
      have hf : AnalyticAt ℂ (F x.1) (K x.2) :=
        hF.comp_of_eq (analyticAt_const.prod analyticAt_id :
          AnalyticAt ℂ (fun y : P9Pt => (x.1,y)) (K x.2)) rfl
      change p81ContactForm (F x.1 (K x.2)) (fderiv ℂ (F x.1 ∘ K) x.2 b) = _
      rw [fderiv_comp x.2 hf.differentiableAt ha.differentiableAt, ContinuousLinearMap.comp_apply]
      exact (hD _).trans (congrArg (c x.1 x.2 * ·) (hd b))
    · exact (congrArg (gsR σ τ) hInv).trans hl
  obtain ⟨r,hr,hf⟩ := gsBox _ hFor
  obtain ⟨s,hsp,hg⟩ := gsBox _ hI.eventually_analyticAt
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hsp
  let U := M ∩ ball μ ρ
  have h₀ : μ ∈ U := ⟨hm,mem_ball_self hρ⟩
  have hv (x : E × P9Pt) (h : x ∈ U ×ˢ ball x₀ ρ) :=
    hf x ⟨ball_subset_ball (min_le_left _ _) h.1.2,ball_subset_ball (min_le_left _ _) h.2⟩
  refine ⟨U,ρ,hMo.inter isOpen_ball,h₀,hρ,fun x h => (hv x h).1,
    fun x h => hg x ⟨ball_subset_ball (min_le_right _ _) h.1.2,ball_subset_ball (min_le_right _ _) h.2⟩,
    fun x h => (hv x h).2.1,hFor.self_of_nhds.2.2.2.2.2.2.1,
    fun ν hν x hx => (hv (ν,x) ⟨hν,hx⟩).2.2.1, hFor.mono fun _ h => h.2.2.2.2.2.2.2,
    hRight,inter_subset_left,fun ν hν x hx => (hv (ν,x) ⟨hν,hx⟩).2.2.2,?_⟩
  intro ν hν q hq
  obtain ⟨ha,hc,hd,_,_,_,hn,_⟩ := hv (ν,f1PhaseToContact q) ⟨hν,hq.2⟩
  have ht : q.2 0 ≠ 0 := hq.1
  have hψ := gs_analytic_phase Φ c (ν,q) ht ha hc (mul_ne_zero (inv_ne_zero hn) ht)
  have hdΦ : AnalyticAt ℂ (Φ ν) (f1PhaseToContact q) :=
    ha.comp_of_eq (analyticAt_const.prod analyticAt_id :
      AnalyticAt ℂ (fun y : P9Pt => (ν,y)) (f1PhaseToContact q)) rfl
  have hdψ : AnalyticAt ℂ (ψ ν) q :=
    hψ.comp_of_eq (analyticAt_const.prod analyticAt_id :
      AnalyticAt ℂ (fun y : F1PhasePt => (ν,y)) q) rfl
  exact hL _ _ q hq.1 hdΦ.differentiableAt hdψ.differentiableAt hn hd

private theorem gen912_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private theorem gen912_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

-- Use the open direction buffer here. In particular a point on either
-- unit circle has an honest neighborhood in the same compact label.
private theorem gsSky {S : RayTuple K5Chart} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {Λ : ℂ} (hc : IsActualCentralStorage D Y S)
    (hRay : IsRayObjectT Λ S) (hR : 1 < D.directionRadius)
    (σ : P1P1Chart) (I : K5Chart) (w z : ℂ × ℂ) (h : P1P1Same σ.1 σ.2 w I.2 I.1 z)
    (hz : ‖z.1‖ ≤ 1) (hz' : ‖z.2‖ ≤ 1) :
    let τ := (I.2,I.1)
    let q₀ : H3ModQ := ![w.1,w.2]
    let χ := fun q : H3ModQ => p1p1Coord σ τ (q 0,q 1)
    χ q₀ = z ∧ gsGood σ τ (gsZ q₀) ∧
    ∀ᶠ q in 𝓝 q₀,
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (χ q) ∧
      ModelSkyIn D (gsY (χ q)) ∧
      AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 0 σ.1 σ.2 (q 0,q 1)) (I,gsY (χ q)) := by
  intro τ q₀ χ
  have hn : gsGood σ τ (gsZ q₀) :=
    ⟨fun h' => h.1.elim (fun e => (h' e.1).elim) (fun e => e.2.1),
     fun h' => h.2.elim (fun e => (h' e.1).elim) (fun e => e.2.1)⟩
  have eq : χ q₀ = z := by
    have he (a b : Bool) (u v : ℂ) (hu : P1Same a u b v) : p1FactorCoord a b u = v := by
      rcases hu with ⟨e,hu⟩ | ⟨e,_,hu⟩
      · simpa [p1FactorCoord,e] using hu
      · simpa [p1FactorCoord,e] using hu.symm
    exact Prod.ext (he _ _ _ _ h.1) (he _ _ _ _ h.2)
  refine ⟨eq,hn,?_⟩
  have hZ : Continuous gsZ := continuous_pi fun i => by fin_cases i <;> simp [gsZ] <;> fun_prop
  have hK : ContinuousAt (fun q => gsK σ τ (gsZ q)) q₀ :=
    (gsStrict _ _ hn).1.continuousAt.comp hZ.continuousAt
  have hY : ContinuousAt (fun q => gsY (χ q)) q₀ := by
    simpa only [gsAxis,χ] using hK
  have hA (l : Fin 5) (h : ‖gsY z l‖ ≤ 1) :
      ∀ᶠ q in 𝓝 q₀, ‖gsY (χ q) l‖ < D.directionRadius :=
    ((continuous_apply l).continuousAt.comp hY).norm.eventually
      (gt_mem_nhds (show ‖gsY (χ q₀) l‖ < D.directionRadius by rw [eq]; exact h.trans_lt hR))
  filter_upwards [hZ.continuousAt.eventually (gsEv _ _ hn),hA 2 hz,hA 4 hz'] with q hq h₁ h₂
  have hs : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (χ q) := by
    constructor
    · by_cases e : σ.1 = τ.1
      · exact Or.inl ⟨e,by simp [χ,p1p1Coord,p1FactorCoord,e]⟩
      · exact Or.inr ⟨e,hq.1 e,by simp [χ,p1p1Coord,p1FactorCoord,e]⟩
    · by_cases e : σ.2 = τ.2
      · exact Or.inl ⟨e,by simp [χ,p1p1Coord,p1FactorCoord,e]⟩
      · exact Or.inr ⟨e,hq.2 e,by simp [χ,p1p1Coord,p1FactorCoord,e]⟩
  have hd : ‖(![(χ q).1,(χ q).2] : K5Dir)‖ < D.directionRadius := by
    refine (pi_norm_lt_iff (zero_lt_one.trans hR)).mpr fun i => ?_
    fin_cases i
    · exact h₁
    · exact h₂
  obtain ⟨hi,he⟩ := hc.2.2.2.2.1 I _ hd
  have hQ := hRay.1.1.2.2.2.self_of_nhds.1 σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (χ q) hs
  exact ⟨hs,⟨⟨rfl,rfl,rfl⟩,h₁,h₂⟩,gen912_atlas_same_trans hRay.1.1.1 hQ ⟨hi,he⟩⟩

private theorem gsPhase (q : H3ModQ) (t : ℂ) :
    f1PhaseToContact (h1ChosenStraighteningAxisV1 q t) = gsZ q := by
  funext i
  fin_cases i <;> simp [gsZ,f1PhaseToContact,h1ChosenStraighteningAxisV1]

-- Keep the ancestor map explicit. The incidence part of either refinement
-- is all that is required to apply the same formula to the actual label.
theorem S_9_12_generated_axis_chart_v1_projective_v1_v1
    (hInc : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (hRay : T_9_12_generated_ray_germ_v1)
    (hL : T_9_7_contact_lift_liouville_v1) : T_9_12_generated_axis_chart_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E Z Y J L d H p hp μ out O S y fits
  obtain ⟨hΩ,_,hΩB,_,hm,_,_,_,_,_,_,_,_,hAt⟩ := hInc src a ha u v
  obtain ⟨_,_,_,_,ref,ref',_,_,_,_,_,_,_,hInd,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,hOp,_,_,_,hAtlas,hModel,_⟩ := hAt p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨U,hU,_,hM,_⟩,_⟩ := hInd
  have hO : OpIsLocallyStandardModuleAtV2 O 0 := hM _ (mem_of_mem_nhds hU)
  constructor
  · refine ⟨ref ∘ ref',?_,hOp⟩
    intro i w hw
    exact ((hAtlas.self_of_nhds _ _ w).2.1 i ((hO.2.1 i w 1).mp hw).2).1
  intro r hr i w hw σ q₀ valid
  constructor
  · obtain ⟨I,z,hs,h1,h2,_⟩ := hModel σ.1 σ.2 w
    exact ⟨I,z,hs,h1,h2⟩
  intro I z hv τ χ K Φ ΦInv c ψ
  obtain ⟨_,_,_,_,_,hW,_,_,hB,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hμ : μ ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc :=
    ⟨hΩB hp,by change (1 : ℂ) ∈ ball (0 : ℂ) B.Tc
               rw [mem_ball,dist_zero_right,norm_one]
               exact hB.1.2.2.1⟩
  obtain ⟨_,_,_,_,hG,_,hc,_,hS,_⟩ :=
    hB.1.2.2.2.2.2.2.2.2 _ hμ.1 1 (ball_subset_closedBall hμ.2)
  obtain ⟨hχ,hgood,hq⟩ := gsSky hc hS hB.1.2.1.2.1 σ I w z hv.1 hv.2.1 hv.2.2
  have hKK (q : H3ModQ) : K (Z q) = Y (χ q) := gsAxis σ τ q
  have hg : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := hG.2.2.2.2.2.2.2.1
  have hDom : Continuous (fun q : H3ModQ => ((q 0,q 1),(1 : ℂ))) :=
    ((continuous_apply _).prodMk (continuous_apply _)).prodMk continuous_const
  have hh : ∀ᶠ q in 𝓝 q₀,
      let b := (q 0,q 1)
      (b,(1 : ℂ)) ∈ O.modDom 0 i ∧ P1P1Same σ.1 σ.2 b τ.1 τ.2 (χ q) ∧
      ModelSkyIn B.D (Y (χ q)) ∧ AtlasSame S.2.1 S.2.2.1 (I,Y (χ q)) (r i,y i b) ∧
      Φ μ (Z q) = y i b := by
    have hw' : ((q₀ 0,q₀ 1),(1 : ℂ)) ∈ O.modDom 0 i := hw
    filter_upwards [hq,hDom.continuousAt.eventually ((hO.1 i).1.eventually_mem hw')] with q h ht
    have hA : AtlasSame S.2.1 S.2.2.1 (I,Y (χ q)) (r i,y i (q 0,q 1)) :=
      gen912_atlas_same_symm hg (gen912_atlas_same_trans hg (hr i _ ht) h.2.2)
    refine ⟨ht,h.1,h.2.1,hA,?_⟩
    change storedPoint (B.Y p 1) I (r i) (K (Z q)) = _
    rw [hKK]
    exact (hG.2.2.2.2.2.2.2.2.2 I (r i) _ hA.1).1.symm.trans hA.2
  obtain ⟨_,_,hs₀,he₀,hΦ₀⟩ := hh.self_of_nhds
  have hsky : ModelSkyIn B.D (gsK σ τ (gsZ q₀)) := by rw [gsAxis]; exact hs₀
  have hmem : gsK σ τ (gsZ q₀) ∈ S.2.1 I (r i) := by rw [gsAxis]; exact he₀.1
  have hparent : μ ∈ Ω ×ˢ ball (0 : ℂ) v.Re := ⟨hp,(hm p hp).1⟩
  obtain ⟨U',ρ,hu,hm',hρ,h1,h2,h3,hn,hd,hl,hri,hs,he,hli⟩ :=
    gsChart hRay hL hW hB hμ (hΩ.prod isOpen_ball) hparent I (r i) σ τ (Z q₀) hgood hsky hmem
  refine ⟨hχ,(hKK q₀).trans (congrArg Y hχ),hΦ₀,U',ρ,hu,hm',hρ,h1,h2,h3,hn,
    hd,hl,hri,hs,he,hli,?_⟩
  have hZ : Continuous Z := continuous_pi fun i => by fin_cases i <;> simp [Z] <;> fun_prop
  filter_upwards [hh,hZ.continuousAt.eventually (ball_mem_nhds (Z q₀) hρ)] with q h hq'
  intro b hval
  obtain ⟨hmq,hcoord,hsky,hA,hΦ⟩ := h
  have hnq : hval ≠ 0 := (he μ hm' _ hq').2.2.2.1
  refine ⟨hq',hmq,hcoord,hsky,hKK q,hA,hΦ,hnq,?_⟩
  intro t ht
  have hfull (s : ℂ) (hs : s ≠ 0) : f1ContactToPhase (y i b) s ∈ O.UOp i :=
    hO.2.2.1 i (b,s) ((hO.2.1 i _ _).mpr ⟨hs,((hO.2.1 i _ 1).mp hmq).2⟩)
  have hne := mul_ne_zero (inv_ne_zero hnq) ht
  have heq : ψ μ (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (y i b) (hval⁻¹ * t) := by
    change f1ContactSymplect (Φ μ) (c μ) _ = _
    unfold f1ContactSymplect
    rw [gsPhase]
    exact congrArg (fun u => f1ContactToPhase u (hval⁻¹ * t)) hΦ
  exact ⟨hne,hfull t ht,heq,heq.symm ▸ hfull _ hne⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
