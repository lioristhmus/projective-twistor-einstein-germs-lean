module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_start_jet_of_components
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_coeff_sub_of_jet_trunc_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr3HitBase_analyticAt (c : Bool × Bool) (w : P9Pt) : AnalyticAt ℂ (hitBase c) w := by
  refine AnalyticAt.pi (f := fun p (y : P9Pt) => hitBase c y p) fun p => ?_
  by_cases h0 : p = (p1Hat c.1, p1Hat c.2)
  · simpa only [hitBase, ite_eq_left h0] using
      (analyticAt_const (v := (0 : ℂ)) : AnalyticAt ℂ (fun _ : P9Pt => (0 : ℂ)) w)
  by_cases h1 : p = (p1Other c.1, p1Hat c.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_left h1]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
  by_cases h2 : p = (p1Hat c.1, p1Other c.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w

private theorem tr3CoeffsOf (reads : T_6_jet_coeff_trunc_formula) (N : ℕ) {f g : ℂ → ℂ}
    (h : jetTrunc N f = jetTrunc N g) (k : ℕ) (hk : k ≤ N) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  have e := congrArg (fun z => jetCoeff N z k) h
  simp only [reads N f k, reads N g k] at e
  simpa [hk] using e

/-- `startJet` from the jets of the forward Moser maps and of the forward evaluation. -/
private theorem tr3_startJet_of_components (tr3_coeff_sub_of_jetTruncVec : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr3_coeff_sub_of_jet_trunc_vec) (comp : T_6_jet_multivariate_comp_vec)
    (clm : T_6_jet_coeff_clm_comp) (reads : T_6_jet_coeff_trunc_formula)
    {P : GenerationPresentation} {N : ℕ} {YF YB : ℂ → StoredRayTuple ℂ} {i : K5Chart}
    {z₀ : P9Pt}
    (hMF : ∀ s, AnalyticAt ℂ (fun v : ℂ × P9Pt => YF v.1 (.moser i false s) v.2) ((0 : ℂ), z₀))
    (hMB : ∀ s, AnalyticAt ℂ (fun v : ℂ × P9Pt => YB v.1 (.moser i false s) v.2) ((0 : ℂ), z₀))
    (hEF : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => YF v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀)))
    (hEB : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => YB v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀)))
    (MJ : ∀ᶠ z in 𝓝 z₀, ∀ s, jetTrunc N (fun ε => YF ε (.moser i false s) z) =
      jetTrunc N (fun ε => YB ε (.moser i false s) z))
    (EJ : ∀ᶠ x in 𝓝 (hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀)), ∀ s,
      jetTrunc N (fun ε => YF ε (.evaluation false s) x) =
        jetTrunc N (fun ε => YB ε (.evaluation false s) x)) :
    ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (YF ε) i z - launchRayStart P (YB ε) i z) k = 0 := by
  have hMFa : AnalyticAt ℂ (fun v : ℂ × P9Pt => storedMoser (YF v.1) i false v.2)
      ((0 : ℂ), z₀) := AnalyticAt.pi hMF
  have hM0 : AnalyticAt ℂ (fun z : P9Pt => storedMoser (YF 0) i false z) z₀ :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => storedMoser (YF v.1) i false v.2)
      (f := fun z : P9Pt => ((0 : ℂ), z)) hMFa (analyticAt_const.prod analyticAt_id)
  have hx : ContinuousAt
      (fun z : P9Pt => hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)) z₀ :=
    ContinuousAt.comp (g := hitBase (P.physicalChart i))
      (f := fun z : P9Pt => storedMoser (YF 0) i false z)
      (tr3HitBase_analyticAt _ _).continuousAt hM0.continuousAt
  have htz : Tendsto (fun z : P9Pt =>
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z))) (𝓝 z₀)
      (𝓝 ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z₀))) :=
    tendsto_const_nhds.prodMk_nhds hx.tendsto
  have hz : Tendsto (fun z : P9Pt => ((0 : ℂ), z)) (𝓝 z₀) (𝓝 ((0 : ℂ), z₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hEFv : ∀ᶠ z in 𝓝 z₀, ∀ s, AnalyticAt ℂ
      (fun v : ℂ × MPt => YF v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)) :=
    eventually_all.2 fun s => htz.eventually (hEF s).eventually_analyticAt
  have hEBv : ∀ᶠ z in 𝓝 z₀, ∀ s, AnalyticAt ℂ
      (fun v : ℂ × MPt => YB v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)) :=
    eventually_all.2 fun s => htz.eventually (hEB s).eventually_analyticAt
  have hEJv := hx.tendsto.eventually EJ.eventually_nhds
  have hMFv : ∀ᶠ z in 𝓝 z₀, ∀ s, AnalyticAt ℂ
      (fun v : ℂ × P9Pt => YF v.1 (.moser i false s) v.2) ((0 : ℂ), z) :=
    eventually_all.2 fun s => hz.eventually (hMF s).eventually_analyticAt
  have hMBv : ∀ᶠ z in 𝓝 z₀, ∀ s, AnalyticAt ℂ
      (fun v : ℂ × P9Pt => YB v.1 (.moser i false s) v.2) ((0 : ℂ), z) :=
    eventually_all.2 fun s => hz.eventually (hMB s).eventually_analyticAt
  filter_upwards [MJ, hEFv, hEBv, hEJv, hMFv, hMBv] with z hMJ hEFz hEBz hEJz hMFz hMBz
  have hYF : AnalyticAt ℂ (fun ε : ℂ => storedMoser (YF ε) i false z) 0 :=
    AnalyticAt.pi fun s => AnalyticAt.comp
      (g := fun v : ℂ × P9Pt => YF v.1 (.moser i false s) v.2) (f := fun ε : ℂ => (ε, z))
      (hMFz s) (analyticAt_id.prod analyticAt_const)
  have hYB : AnalyticAt ℂ (fun ε : ℂ => storedMoser (YB ε) i false z) 0 :=
    AnalyticAt.pi fun s => AnalyticAt.comp
      (g := fun v : ℂ × P9Pt => YB v.1 (.moser i false s) v.2) (f := fun ε : ℂ => (ε, z))
      (hMBz s) (analyticAt_id.prod analyticAt_const)
  have hHa : AnalyticAt ℂ (fun q : ℂ × P9Pt => hitBase (P.physicalChart i) q.2)
      ((0 : ℂ), storedMoser (YF 0) i false z) :=
    AnalyticAt.comp (g := hitBase (P.physicalChart i)) (f := fun q : ℂ × P9Pt => q.2)
      (tr3HitBase_analyticAt _ _) analyticAt_snd
  have hH : jetTruncVec N (fun ε => hitBase (P.physicalChart i) (storedMoser (YF ε) i false z)) =
      jetTruncVec N (fun ε => hitBase (P.physicalChart i) (storedMoser (YB ε) i false z)) :=
    comp (Fin 5) Index N (fun q : ℂ × P9Pt => hitBase (P.physicalChart i) q.2)
      (fun q : ℂ × P9Pt => hitBase (P.physicalChart i) q.2)
      (fun ε => storedMoser (YF ε) i false z) (fun ε => storedMoser (YB ε) i false z)
      hYF hYB hHa hHa (Filter.Eventually.of_forall fun _ => rfl) (funext fun s => hMJ s)
  have hM0eq : storedMoser (YB 0) i false z = storedMoser (YF 0) i false z := by
    funext s
    have e := tr3CoeffsOf reads N (hMJ s) 0 (Nat.zero_le N)
    simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero] at e
    exact e.symm
  have hHF : AnalyticAt ℂ
      (fun ε => hitBase (P.physicalChart i) (storedMoser (YF ε) i false z)) 0 :=
    AnalyticAt.comp (g := hitBase (P.physicalChart i))
      (f := fun ε => storedMoser (YF ε) i false z) (tr3HitBase_analyticAt _ _) hYF
  have hHB : AnalyticAt ℂ
      (fun ε => hitBase (P.physicalChart i) (storedMoser (YB ε) i false z)) 0 :=
    AnalyticAt.comp (g := hitBase (P.physicalChart i))
      (f := fun ε => storedMoser (YB ε) i false z) (tr3HitBase_analyticAt _ _) hYB
  have hOF : AnalyticAt ℂ (fun q : ℂ × MPt => storedEval (YF q.1) false q.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)) :=
    AnalyticAt.pi hEFz
  have hOB : AnalyticAt ℂ (fun q : ℂ × MPt => storedEval (YB q.1) false q.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)) :=
    AnalyticAt.pi hEBz
  have hOB' : AnalyticAt ℂ (fun q : ℂ × MPt => storedEval (YB q.1) false q.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (YB 0) i false z)) := by
    rw [hM0eq]
    exact hOB
  have hEJz' : ∀ᶠ x in 𝓝 (hitBase (P.physicalChart i) (storedMoser (YF 0) i false z)),
      jetTruncVec N (fun ε => storedEval (YF ε) false x) =
        jetTruncVec N (fun ε => storedEval (YB ε) false x) :=
    hEJz.mono fun _ hx => funext fun s => hx s
  have hS : jetTruncVec N (fun ε => storedEval (YF ε) false
      (hitBase (P.physicalChart i) (storedMoser (YF ε) i false z))) =
      jetTruncVec N (fun ε => storedEval (YB ε) false
        (hitBase (P.physicalChart i) (storedMoser (YB ε) i false z))) :=
    comp Index Index N (fun q : ℂ × MPt => storedEval (YF q.1) false q.2)
      (fun q : ℂ × MPt => storedEval (YB q.1) false q.2)
      (fun ε => hitBase (P.physicalChart i) (storedMoser (YF ε) i false z))
      (fun ε => hitBase (P.physicalChart i) (storedMoser (YB ε) i false z))
      hHF hHB hOF hOB hEJz' hH
  have hLF : AnalyticAt ℂ (fun ε => launchRayStart P (YF ε) i z) 0 :=
    AnalyticAt.comp (g := fun q : ℂ × MPt => storedEval (YF q.1) false q.2)
      (f := fun ε => (ε, hitBase (P.physicalChart i) (storedMoser (YF ε) i false z)))
      hOF (analyticAt_id.prod hHF)
  have hLB : AnalyticAt ℂ (fun ε => launchRayStart P (YB ε) i z) 0 :=
    AnalyticAt.comp (g := fun q : ℂ × MPt => storedEval (YB q.1) false q.2)
      (f := fun ε => (ε, hitBase (P.physicalChart i) (storedMoser (YB ε) i false z)))
      hOB' (analyticAt_id.prod hHB)
  exact tr3_coeff_sub_of_jetTruncVec clm reads N hLF hLB hS

/-- The card `T_6_3_tr3_start_jet_of_components`. -/
theorem S_6_3_tr3_start_jet_of_components_v1
    (h1 : T_6_3_tr3_coeff_sub_of_jet_trunc_vec)
    (h2 : T_6_jet_multivariate_comp_vec)
    (h3 : T_6_jet_coeff_clm_comp)
    (h4 : T_6_jet_coeff_trunc_formula) :
    T_6_3_tr3_start_jet_of_components := by
  unfold T_6_3_tr3_start_jet_of_components
  intro P N YF YB i z₀ hMF hMB hEF hEB MJ EJ
  exact @tr3_startJet_of_components (fun _ _ => h1) h2 h3 h4 P N YF YB i z₀ hMF hMB hEF hEB MJ EJ

end ProjectiveTwistorEinsteinGerms.Cards
