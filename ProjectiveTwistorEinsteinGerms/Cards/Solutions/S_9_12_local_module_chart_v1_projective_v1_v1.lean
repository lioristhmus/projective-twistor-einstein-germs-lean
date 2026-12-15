module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_local_module_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_independent_sky_central_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_subchart_quant_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part A: Continuous linear projections, Darboux `p9 ↔ h2` equivalence, and contact symplecticity -/

private abbrev s33b1a_p2 (j : Fin 2) : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j
private abbrev s33b1a_p3 (j : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) j
private abbrev s33b1a_p5 (j : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (ι := Fin 5) (φ := fun _ => ℂ) j
private abbrev s33b1a_q3 (j : Fin 3) : F1PhasePt →L[ℂ] ℂ := (s33b1a_p3 j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
private abbrev s33b1a_r3 (j : Fin 3) : F1PhasePt →L[ℂ] ℂ := (s33b1a_p3 j).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
private def s33b1a_qCoord : H2ContactPt →L[ℂ] H3ModQ := (ContinuousLinearMap.fst ℂ H3ModQ H3ModQ).comp (ContinuousLinearMap.snd ℂ ℂ (H3ModQ × H3ModQ))
private def s33b1a_pCoord : H2ContactPt →L[ℂ] H3ModQ := (ContinuousLinearMap.snd ℂ H3ModQ H3ModQ).comp (ContinuousLinearMap.snd ℂ ℂ (H3ModQ × H3ModQ))

private def s33b1a_p9ToH2CLM : P9Pt →L[ℂ] H2ContactPt :=
  (s33b1a_p5 0).prod
    ((ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => s33b1a_p5 1 | 1 => s33b1a_p5 4).prod
      (ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => s33b1a_p5 2 | 1 => s33b1a_p5 3))

private def s33b1a_h2ToP9CLM : H2ContactPt →L[ℂ] P9Pt := ContinuousLinearMap.pi fun j : Fin 5 =>
  match j with | 0 => ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ) | 1 => (s33b1a_p2 0).comp s33b1a_qCoord | 2 => (s33b1a_p2 0).comp s33b1a_pCoord | 3 => (s33b1a_p2 1).comp s33b1a_pCoord | 4 => (s33b1a_p2 1).comp s33b1a_qCoord
private lemma s33b1a_p9ToH2_eq : p9ToH2Pt = s33b1a_p9ToH2CLM := by
  funext x; exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
private lemma s33b1a_h2ToP9_eq : h2ToP9Pt = s33b1a_h2ToP9CLM := by ext x j; fin_cases j <;> rfl
private lemma s33b1a_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩; exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
private lemma s33b1a_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by ext j; fin_cases j <;> rfl
private lemma s33b1a_phaseToContact_an (z : F1PhasePt) (hz : z.2 0 ≠ 0) : AnalyticAt ℂ f1PhaseToContact z := by
  have hEq : f1PhaseToContact = fun q : F1PhasePt => (fun j : Fin 5 =>
      match j with | 0 => q.1 0 | 1 => q.1 1 | 2 => q.2 1 / q.2 0 | 3 => q.2 2 / q.2 0 | 4 => q.1 2) := by
    ext q j; fin_cases j <;> rfl
  rw [hEq]; refine AnalyticAt.pi fun j => ?_
  fin_cases j <;> first | exact (s33b1a_q3 _).analyticAt z | exact ((s33b1a_r3 _).analyticAt z).div ((s33b1a_r3 0).analyticAt z) hz
private lemma s33b1a_contactToPhase_an (yt : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) yt := by
  have h1 : AnalyticAt ℂ (fun x : P9Pt × ℂ => fun j : Fin 3 => match j with | 0 => x.1 0 | 1 => x.1 1 | 2 => x.1 4) yt :=
    AnalyticAt.pi fun j => by fin_cases j <;> exact ((s33b1a_p5 _).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt
  have h2 : AnalyticAt ℂ (fun x : P9Pt × ℂ => fun j : Fin 3 => match j with | 0 => x.2 | 1 => x.2 * x.1 2 | 2 => x.2 * x.1 3) yt :=
    AnalyticAt.pi fun j => by
      fin_cases j
      · exact (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt
      · exact ((ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt).mul (((s33b1a_p5 2).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt)
      · exact ((ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt yt).mul (((s33b1a_p5 3).comp (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt yt)
  have hEq : (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) = fun x =>
      (fun j : Fin 3 => match j with | 0 => x.1 0 | 1 => x.1 1 | 2 => x.1 4,
       fun j : Fin 3 => match j with | 0 => x.2 | 1 => x.2 * x.1 2 | 2 => x.2 * x.1 3) := by ext x j <;> (fin_cases j <;> rfl)
  rw [hEq]; exact h1.prod h2
private lemma s33b1a_contactSymplect_an {Phi : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ}
    {z : F1PhasePt} (hz : z.2 0 ≠ 0) (hPhi : AnalyticAt ℂ Phi (p9ToH2Pt (f1PhaseToContact z)))
    (hc : AnalyticAt ℂ c (p9ToH2Pt (f1PhaseToContact z))) (hc0 : c (p9ToH2Pt (f1PhaseToContact z)) ≠ 0) :
    AnalyticAt ℂ (f1ContactSymplect (fun y => h2ToP9Pt (Phi (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y))) z := by
  have hP9 : AnalyticAt ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z := by
    rw [s33b1a_p9ToH2_eq]; exact (s33b1a_p9ToH2CLM.analyticAt _).comp (s33b1a_phaseToContact_an z hz)
  have h1 : AnalyticAt ℂ (fun q => h2ToP9Pt (Phi (p9ToH2Pt (f1PhaseToContact q)))) z := by
    rw [s33b1a_h2ToP9_eq]; exact (s33b1a_h2ToP9CLM.analyticAt _).comp (f := fun q => Phi (p9ToH2Pt (f1PhaseToContact q))) (hPhi.comp (f := fun q => p9ToH2Pt (f1PhaseToContact q)) hP9)
  have h2 : AnalyticAt ℂ (fun q => (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0) z :=
    ((hc.comp (f := fun q => p9ToH2Pt (f1PhaseToContact q)) hP9).inv hc0).mul ((s33b1a_r3 0).analyticAt z)
  exact (s33b1a_contactToPhase_an _).comp (f := fun q => (h2ToP9Pt (Phi (p9ToH2Pt (f1PhaseToContact q))), (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0)) (h1.prod h2)
private lemma s33b1a_contactSymplect_joint_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Phi : E → H2ContactPt → H2ContactPt} {c : E → H2ContactPt → ℂ} {p : E} {z : F1PhasePt}
    (hz : z.2 0 ≠ 0)
    (hPhi : AnalyticAt ℂ (fun x : E × H2ContactPt => Phi x.1 x.2) (p, p9ToH2Pt (f1PhaseToContact z)))
    (hc : AnalyticAt ℂ (fun x : E × H2ContactPt => c x.1 x.2) (p, p9ToH2Pt (f1PhaseToContact z)))
    (hc0 : c p (p9ToH2Pt (f1PhaseToContact z)) ≠ 0) :
    AnalyticAt ℂ (fun x : E × F1PhasePt =>
      f1ContactSymplect (fun y => h2ToP9Pt (Phi x.1 (p9ToH2Pt y))) (fun y => c x.1 (p9ToH2Pt y)) x.2) (p, z) := by
  have hP9z : AnalyticAt ℂ (fun q : F1PhasePt => p9ToH2Pt (f1PhaseToContact q)) z := by
    rw [s33b1a_p9ToH2_eq]; exact (s33b1a_p9ToH2CLM.analyticAt _).comp (f := f1PhaseToContact) (s33b1a_phaseToContact_an z hz)
  have hZ : AnalyticAt ℂ (fun x : E × F1PhasePt => (x.1, p9ToH2Pt (f1PhaseToContact x.2))) (p, z) :=
    analyticAt_fst.prod (AnalyticAt.comp (f := fun x : E × F1PhasePt => x.2)
      (g := fun q : F1PhasePt => p9ToH2Pt (f1PhaseToContact q)) hP9z analyticAt_snd)
  have hP9 : AnalyticAt ℂ (fun x : E × F1PhasePt => h2ToP9Pt (Phi x.1 (p9ToH2Pt (f1PhaseToContact x.2)))) (p, z) := by
    rw [s33b1a_h2ToP9_eq]; exact (s33b1a_h2ToP9CLM.analyticAt _).comp
      (f := fun x : E × F1PhasePt => Phi x.1 (p9ToH2Pt (f1PhaseToContact x.2)))
      (AnalyticAt.comp (g := fun y : E × H2ContactPt => Phi y.1 y.2)
        (f := fun x : E × F1PhasePt => (x.1, p9ToH2Pt (f1PhaseToContact x.2))) hPhi hZ)
  have hT2 : AnalyticAt ℂ (fun x : E × F1PhasePt => (c x.1 (p9ToH2Pt (f1PhaseToContact x.2)))⁻¹ * x.2.2 0) (p, z) :=
    ((AnalyticAt.comp (g := fun y : E × H2ContactPt => c y.1 y.2)
        (f := fun x : E × F1PhasePt => (x.1, p9ToH2Pt (f1PhaseToContact x.2))) hc hZ).inv hc0).mul
      (AnalyticAt.comp (f := fun x : E × F1PhasePt => x.2) (g := fun q : F1PhasePt => q.2 0)
        ((s33b1a_r3 0).analyticAt z) analyticAt_snd)
  exact (s33b1a_contactToPhase_an _).comp
    (f := fun x : E × F1PhasePt => (h2ToP9Pt (Phi x.1 (p9ToH2Pt (f1PhaseToContact x.2))),
      (c x.1 (p9ToH2Pt (f1PhaseToContact x.2)))⁻¹ * x.2.2 0)) (hP9.prod hT2)
private lemma s33b1a_contactSymplect_symp {Phi : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ}
    {z : F1PhasePt} (hz : z.2 0 ≠ 0) (hPhi : AnalyticAt ℂ Phi (p9ToH2Pt (f1PhaseToContact z)))
    (hc : AnalyticAt ℂ c (p9ToH2Pt (f1PhaseToContact z))) (hc0 : c (p9ToH2Pt (f1PhaseToContact z)) ≠ 0)
    (hAlpha : ∀ w : H2ContactPt, h2Alpha (Phi (p9ToH2Pt (f1PhaseToContact z))) (fderiv ℂ Phi (p9ToH2Pt (f1PhaseToContact z)) w) =
      c (p9ToH2Pt (f1PhaseToContact z)) * h2Alpha (p9ToH2Pt (f1PhaseToContact z)) w) (v : F1PhasePt) :
    let Φ_sym := f1ContactSymplect (fun y => h2ToP9Pt (Phi (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y))
    ∑ a : Fin 3, (Φ_sym z).2 a * (fderiv ℂ Φ_sym z v).1 a = ∑ a : Fin 3, z.2 a * v.1 a := by
  let Φ_sym := f1ContactSymplect (fun y => h2ToP9Pt (Phi (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y))
  let x0 : H2ContactPt := p9ToH2Pt (f1PhaseToContact z)
  have hP9H2 : DifferentiableAt ℂ (fun q : F1PhasePt => p9ToH2Pt (f1PhaseToContact q)) z := by
    rw [s33b1a_p9ToH2_eq]; exact s33b1a_p9ToH2CLM.differentiableAt.comp z (s33b1a_phaseToContact_an z hz).differentiableAt
  let Lbase : H2ContactPt →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.pi fun j =>
    match j with | 0 => ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ) | 1 => (s33b1a_p2 0).comp s33b1a_qCoord | 2 => (s33b1a_p2 1).comp s33b1a_qCoord
  have hFstL : (fun q : F1PhasePt => (Φ_sym q).1) = fun q => Lbase (Phi (p9ToH2Pt (f1PhaseToContact q))) := by
    ext q j; fin_cases j <;> rfl
  have hSymDiff : DifferentiableAt ℂ Φ_sym z := (s33b1a_contactSymplect_an hz hPhi hc hc0).differentiableAt
  have hDeriv1 : (fderiv ℂ Φ_sym z v).1 =
      Lbase (fderiv ℂ Phi x0 (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v)) := by
    have hd1 : HasFDerivAt (fun q : F1PhasePt => (Φ_sym q).1)
        ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp (fderiv ℂ Φ_sym z)) z :=
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).hasFDerivAt.comp z hSymDiff.hasFDerivAt
    have hd2 : HasFDerivAt (fun q : F1PhasePt => Lbase (Phi (p9ToH2Pt (f1PhaseToContact q))))
        (Lbase.comp ((fderiv ℂ Phi x0).comp (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z))) z :=
      Lbase.hasFDerivAt.comp z (hPhi.differentiableAt.hasFDerivAt.comp z hP9H2.hasFDerivAt)
    rw [hFstL] at hd1
    exact congr_arg (fun A : F1PhasePt →L[ℂ] (Fin 3 → ℂ) => A v) (hd1.unique hd2)
  have hDerivP9 : (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v).1 = v.1 0 ∧
      (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v).2.1 0 = v.1 1 ∧
      (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v).2.1 1 = v.1 2 := by
    have h0 := ((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt.comp z hP9H2.hasFDerivAt).unique (s33b1a_q3 0).hasFDerivAt
    have h1 := (((s33b1a_p2 0).comp s33b1a_qCoord).hasFDerivAt.comp z hP9H2.hasFDerivAt).unique (s33b1a_q3 1).hasFDerivAt
    have h2 := (((s33b1a_p2 1).comp s33b1a_qCoord).hasFDerivAt.comp z hP9H2.hasFDerivAt).unique (s33b1a_q3 2).hasFDerivAt
    exact ⟨congr_arg (fun A : F1PhasePt →L[ℂ] ℂ => A v) h0, congr_arg (fun A : F1PhasePt →L[ℂ] ℂ => A v) h1,
      congr_arg (fun A : F1PhasePt →L[ℂ] ℂ => A v) h2⟩
  change ∑ a : Fin 3, (Φ_sym z).2 a * (fderiv ℂ Φ_sym z v).1 a = ∑ a : Fin 3, z.2 a * v.1 a
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hDeriv1]
  have hLHS : (Φ_sym z).2 0 * (Lbase (fderiv ℂ Phi x0 (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v))) 0 +
      (Φ_sym z).2 1 * (Lbase (fderiv ℂ Phi x0 (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v))) 1 +
      (Φ_sym z).2 2 * (Lbase (fderiv ℂ Phi x0 (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v))) 2 =
      ((c x0)⁻¹ * z.2 0) * h2Alpha (Phi x0) (fderiv ℂ Phi x0 (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) z v)) := by
    dsimp only [Φ_sym, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt, Lbase, s33b1a_qCoord, s33b1a_p2, x0, h2Alpha]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hLHS, hAlpha, h2Alpha, hDerivP9.1, hDerivP9.2.1, hDerivP9.2.2]
  simp only [x0, p9ToH2Pt, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hc0 ⊢
  field_simp [hc0, hz]

/-! ### Part B: Sky-graph contact map `s33b1a_graph` and 2×2 explicit cotangent lift `L_Q` -/

private def s33b1a_graph {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × H3ModQ → ℂ) (s : ℂ) (μ : E) (x : H2ContactPt) : H2ContactPt :=
  (x.1 + s * f (μ, x.2.1), x.2.1, fun j => x.2.2 j - s * fderiv ℂ f (μ, x.2.1) (0, Pi.single j 1))

private lemma s33b1a_graph_joint_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × H3ModQ → ℂ} {μ : E} {x : H2ContactPt} (hf : AnalyticAt ℂ f (μ, x.2.1)) (s : ℂ) :
    AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_graph f s z.1 z.2) (μ, x) := by
  have hBase : AnalyticAt ℂ (fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) (μ, x) :=
    analyticAt_fst.prod ((s33b1a_qCoord.analyticAt x).comp (f := Prod.snd) analyticAt_snd)
  have hz : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.1) (μ, x) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => z.2) (analyticAt_fst (𝕜 := ℂ)) analyticAt_snd
  have hZ : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.1 + s * f (z.1, z.2.2.1)) (μ, x) :=
    hz.add (analyticAt_const.mul (AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) hf hBase))
  have hQ : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.1) (μ, x) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => z.2) (g := fun y : H2ContactPt => s33b1a_qCoord y)
      (s33b1a_qCoord.analyticAt x) analyticAt_snd
  have hP : AnalyticAt ℂ (fun z : E × H2ContactPt =>
      fun j => z.2.2.2 j - s * fderiv ℂ f (z.1, z.2.2.1) (0, Pi.single j 1)) (μ, x) := by
    apply analyticAt_pi_iff.mpr; intro j
    have hp : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.2 j) (μ, x) :=
      AnalyticAt.comp (g := fun y : H2ContactPt => ((s33b1a_p2 j).comp s33b1a_pCoord) y)
        (f := fun z : E × H2ContactPt => z.2) (((s33b1a_p2 j).comp s33b1a_pCoord).analyticAt x) analyticAt_snd
    let w : E × H3ModQ := (0, Pi.single j 1)
    have hf' : AnalyticAt ℂ (fun y : E × H3ModQ => fderiv ℂ f y w) (μ, x.2.1) :=
      AnalyticAt.comp (f := fderiv ℂ f) (g := fun A : (E × H3ModQ) →L[ℂ] ℂ => A w)
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt (fderiv ℂ f (μ, x.2.1))) hf.fderiv
    exact hp.sub (analyticAt_const.mul
      (AnalyticAt.comp (g := fun y : E × H3ModQ => fderiv ℂ f y w)
        (f := fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) hf' hBase))
  exact hZ.prod (hQ.prod hP)

private lemma s33b1a_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext j; fin_cases j <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s33b1a_graph_contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × H3ModQ → ℂ} {μ : E} {x : H2ContactPt} (hf : AnalyticAt ℂ f (μ, x.2.1)) (s : ℂ) (v : H2ContactPt) :
    h2Alpha (s33b1a_graph f s μ x) (fderiv ℂ (s33b1a_graph f s μ) x v) = h2Alpha x v := by
  let P := s33b1a_graph f s μ
  have hPf : AnalyticAt ℂ P x :=
    AnalyticAt.comp (f := fun y : H2ContactPt => (μ, y)) (s33b1a_graph_joint_at hf s) (analyticAt_const.prod analyticAt_id)
  have hD := hPf.differentiableAt.hasFDerivAt
  have hF := hf.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const μ x).prodMk (s33b1a_qCoord.hasFDerivAt (x := x)))
  have hz : (fderiv ℂ P x v).1 = v.1 + s * fderiv ℂ f (μ, x.2.1) (0, v.2.1) :=
    congrArg (fun A : H2ContactPt →L[ℂ] ℂ => A v)
      ((((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt (x := P x)).comp x hD).fderiv.symm.trans
        (((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt (x := x)).add (hF.const_mul s)).fderiv)
  have hq : (fderiv ℂ P x v).2.1 = v.2.1 :=
    congrArg (fun A : H2ContactPt →L[ℂ] H3ModQ => A v)
      (((s33b1a_qCoord.hasFDerivAt (x := P x)).comp x hD).fderiv.symm.trans (s33b1a_qCoord.hasFDerivAt (x := x)).fderiv)
  have he : ((0 : E), v.2.1) = (v.2.1 0) • ((0 : E), Pi.single (0 : Fin 2) (1 : ℂ)) +
      (v.2.1 1) • ((0 : E), Pi.single (1 : Fin 2) (1 : ℂ)) :=
    Prod.ext (by simp) (by ext j; fin_cases j <;> simp)
  change (fderiv ℂ P x v).1 +
    (x.2.2 0 - s * fderiv ℂ f (μ, x.2.1) (0, Pi.single (0 : Fin 2) (1 : ℂ))) * (fderiv ℂ P x v).2.1 0 +
    (x.2.2 1 - s * fderiv ℂ f (μ, x.2.1) (0, Pi.single (1 : Fin 2) (1 : ℂ))) * (fderiv ℂ P x v).2.1 1 =
    v.1 + x.2.2 0 * v.2.1 0 + x.2.2 1 * v.2.1 1
  rw [hz, hq, he, map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring

private lemma s33b1a_graph_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × H3ModQ → ℂ) (μ : E) (s : ℂ) (x : H2ContactPt) :
    s33b1a_graph f (-s) μ (s33b1a_graph f s μ x) = x := by
  rcases x with ⟨z, q, p⟩
  exact Prod.ext (by simp [s33b1a_graph]) (Prod.ext rfl (by ext j; simp [s33b1a_graph]))

private def s33b1a_jac {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E × H3ModQ → H3ModQ) (j k : Fin 2) (p : E × H3ModQ) : ℂ :=
  fderiv ℂ Q p (0, Pi.single k 1) j

private def s33b1a_jacDet {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E × H3ModQ → H3ModQ) (p : E × H3ModQ) : ℂ :=
  s33b1a_jac Q 0 0 p * s33b1a_jac Q 1 1 p - s33b1a_jac Q 0 1 p * s33b1a_jac Q 1 0 p

private def s33b1a_cotLift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E × H3ModQ → H3ModQ) (μ : E) (x : H2ContactPt) : H2ContactPt :=
  let Δ := s33b1a_jacDet Q (μ, x.2.1)
  (x.1, Q (μ, x.2.1), ![
    (s33b1a_jac Q 1 1 (μ, x.2.1) * x.2.2 0 - s33b1a_jac Q 1 0 (μ, x.2.1) * x.2.2 1) / Δ,
    (-s33b1a_jac Q 0 1 (μ, x.2.1) * x.2.2 0 + s33b1a_jac Q 0 0 (μ, x.2.1) * x.2.2 1) / Δ])

private def s33b1a_cotLiftInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q U : E × H3ModQ → H3ModQ) (μ : E) (y : H2ContactPt) : H2ContactPt :=
  let u := U (μ, y.2.1)
  (y.1, u, ![
    s33b1a_jac Q 0 0 (μ, u) * y.2.2 0 + s33b1a_jac Q 1 0 (μ, u) * y.2.2 1,
    s33b1a_jac Q 0 1 (μ, u) * y.2.2 0 + s33b1a_jac Q 1 1 (μ, u) * y.2.2 1])

private lemma s33b1a_jac_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E × H3ModQ → H3ModQ} {p : E × H3ModQ} (hQ : AnalyticAt ℂ Q p) (j k : Fin 2) :
    AnalyticAt ℂ (s33b1a_jac Q j k) p := by
  let w : E × H3ModQ := (0, Pi.single k 1)
  have h1 : AnalyticAt ℂ (fun y : E × H3ModQ => fderiv ℂ Q y w) p :=
    AnalyticAt.comp (f := fderiv ℂ Q) (g := fun A : (E × H3ModQ) →L[ℂ] H3ModQ => A w)
      ((ContinuousLinearMap.apply ℂ H3ModQ w).analyticAt (fderiv ℂ Q p)) hQ.fderiv
  exact ((s33b1a_p2 j).analyticAt _).comp h1

private lemma s33b1a_cotLift_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E × H3ModQ → H3ModQ} {μ : E} {x : H2ContactPt}
    (hQ : AnalyticAt ℂ Q (μ, x.2.1)) (hΔ : s33b1a_jacDet Q (μ, x.2.1) ≠ 0) :
    AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_cotLift Q z.1 z.2) (μ, x) := by
  have hBase : AnalyticAt ℂ (fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) (μ, x) :=
    analyticAt_fst.prod ((s33b1a_qCoord.analyticAt x).comp (f := Prod.snd) analyticAt_snd)
  have hZ : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.1) (μ, x) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => z.2) (analyticAt_fst (𝕜 := ℂ)) analyticAt_snd
  have hQ' : AnalyticAt ℂ (fun z : E × H2ContactPt => Q (z.1, z.2.2.1)) (μ, x) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) hQ hBase
  have hJ (j k : Fin 2) : AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_jac Q j k (z.1, z.2.2.1)) (μ, x) :=
    AnalyticAt.comp (g := s33b1a_jac Q j k) (f := fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2))
      (s33b1a_jac_an hQ j k) hBase
  have hDet : AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_jacDet Q (z.1, z.2.2.1)) (μ, x) :=
    ((hJ 0 0).mul (hJ 1 1)).sub ((hJ 0 1).mul (hJ 1 0))
  have hP0 : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.2 0) (μ, x) :=
    AnalyticAt.comp (g := fun y : H2ContactPt => ((s33b1a_p2 0).comp s33b1a_pCoord) y)
      (f := fun z : E × H2ContactPt => z.2) (((s33b1a_p2 0).comp s33b1a_pCoord).analyticAt x) analyticAt_snd
  have hP1 : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.2 1) (μ, x) :=
    AnalyticAt.comp (g := fun y : H2ContactPt => ((s33b1a_p2 1).comp s33b1a_pCoord) y)
      (f := fun z : E × H2ContactPt => z.2) (((s33b1a_p2 1).comp s33b1a_pCoord).analyticAt x) analyticAt_snd
  have hθ : AnalyticAt ℂ (fun z : E × H2ContactPt => (s33b1a_cotLift Q z.1 z.2).2.2) (μ, x) := by
    have hEq : (fun z : E × H2ContactPt => (s33b1a_cotLift Q z.1 z.2).2.2) = fun z j =>
        match j with
        | 0 => (s33b1a_jac Q 1 1 (z.1, z.2.2.1) * z.2.2.2 0 - s33b1a_jac Q 1 0 (z.1, z.2.2.1) * z.2.2.2 1) / s33b1a_jacDet Q (z.1, z.2.2.1)
        | 1 => (-s33b1a_jac Q 0 1 (z.1, z.2.2.1) * z.2.2.2 0 + s33b1a_jac Q 0 0 (z.1, z.2.2.1) * z.2.2.2 1) / s33b1a_jacDet Q (z.1, z.2.2.1) := by
      ext z j; fin_cases j <;> rfl
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact (((hJ 1 1).mul hP0).sub ((hJ 1 0).mul hP1)).div hDet hΔ
    · exact ((((hJ 0 1).neg).mul hP0).add ((hJ 0 0).mul hP1)).div hDet hΔ
  exact hZ.prod (hQ'.prod hθ)

private lemma s33b1a_cotLiftInv_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q U : E × H3ModQ → H3ModQ} {μ : E} {y : H2ContactPt}
    (hU : AnalyticAt ℂ U (μ, y.2.1)) (hQ : AnalyticAt ℂ Q (μ, U (μ, y.2.1))) :
    AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_cotLiftInv Q U z.1 z.2) (μ, y) := by
  have hBase : AnalyticAt ℂ (fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) (μ, y) :=
    analyticAt_fst.prod ((s33b1a_qCoord.analyticAt y).comp (f := Prod.snd) analyticAt_snd)
  have hU' : AnalyticAt ℂ (fun z : E × H2ContactPt => U (z.1, z.2.2.1)) (μ, y) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, s33b1a_qCoord z.2)) hU hBase
  have hZ : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.1) (μ, y) :=
    AnalyticAt.comp (f := fun z : E × H2ContactPt => z.2) (analyticAt_fst (𝕜 := ℂ)) analyticAt_snd
  have hJ (j k : Fin 2) : AnalyticAt ℂ (fun z : E × H2ContactPt => s33b1a_jac Q j k (z.1, U (z.1, z.2.2.1))) (μ, y) :=
    AnalyticAt.comp (g := s33b1a_jac Q j k) (f := fun z : E × H2ContactPt => (z.1, U (z.1, z.2.2.1)))
      (s33b1a_jac_an hQ j k) (analyticAt_fst.prod hU')
  have hP0 : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.2 0) (μ, y) :=
    AnalyticAt.comp (g := fun w : H2ContactPt => ((s33b1a_p2 0).comp s33b1a_pCoord) w)
      (f := fun z : E × H2ContactPt => z.2) (((s33b1a_p2 0).comp s33b1a_pCoord).analyticAt y) analyticAt_snd
  have hP1 : AnalyticAt ℂ (fun z : E × H2ContactPt => z.2.2.2 1) (μ, y) :=
    AnalyticAt.comp (g := fun w : H2ContactPt => ((s33b1a_p2 1).comp s33b1a_pCoord) w)
      (f := fun z : E × H2ContactPt => z.2) (((s33b1a_p2 1).comp s33b1a_pCoord).analyticAt y) analyticAt_snd
  have hθ : AnalyticAt ℂ (fun z : E × H2ContactPt => (s33b1a_cotLiftInv Q U z.1 z.2).2.2) (μ, y) := by
    have hEq : (fun z : E × H2ContactPt => (s33b1a_cotLiftInv Q U z.1 z.2).2.2) = fun z j =>
        match j with
        | 0 => s33b1a_jac Q 0 0 (z.1, U (z.1, z.2.2.1)) * z.2.2.2 0 + s33b1a_jac Q 1 0 (z.1, U (z.1, z.2.2.1)) * z.2.2.2 1
        | 1 => s33b1a_jac Q 0 1 (z.1, U (z.1, z.2.2.1)) * z.2.2.2 0 + s33b1a_jac Q 1 1 (z.1, U (z.1, z.2.2.1)) * z.2.2.2 1 := by
      ext z j; fin_cases j <;> rfl
    rw [hEq]; refine AnalyticAt.pi fun j => ?_; fin_cases j
    · exact ((hJ 0 0).mul hP0).add ((hJ 1 0).mul hP1)
    · exact ((hJ 0 1).mul hP0).add ((hJ 1 1).mul hP1)
  exact hZ.prod (hU'.prod hθ)

private lemma s33b1a_cotLift_contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E × H3ModQ → H3ModQ} {μ : E} {x : H2ContactPt}
    (hQ : AnalyticAt ℂ Q (μ, x.2.1)) (hΔ : s33b1a_jacDet Q (μ, x.2.1) ≠ 0) (v : H2ContactPt) :
    h2Alpha (s33b1a_cotLift Q μ x) (fderiv ℂ (s33b1a_cotLift Q μ) x v) = h2Alpha x v := by
  let L := s33b1a_cotLift Q μ
  have hD := (AnalyticAt.comp (f := fun y : H2ContactPt => (μ, y)) (s33b1a_cotLift_an hQ hΔ)
    (analyticAt_const.prod analyticAt_id)).differentiableAt.hasFDerivAt
  have hz : (fderiv ℂ L x v).1 = v.1 :=
    congrArg (fun A : H2ContactPt →L[ℂ] ℂ => A v)
      ((((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt (x := L x)).comp x hD).fderiv.symm.trans
        ((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt (x := x)).fderiv)
  have hq : (fderiv ℂ L x v).2.1 = fderiv ℂ Q (μ, x.2.1) (0, v.2.1) :=
    congrArg (fun A : H2ContactPt →L[ℂ] H3ModQ => A v)
      (((s33b1a_qCoord.hasFDerivAt (x := L x)).comp x hD).fderiv.symm.trans
        (hQ.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_const μ x).prodMk (s33b1a_qCoord.hasFDerivAt (x := x)))).fderiv)
  have he : ((0 : E), v.2.1) = (v.2.1 0) • ((0 : E), Pi.single (0 : Fin 2) (1 : ℂ)) +
      (v.2.1 1) • ((0 : E), Pi.single (1 : Fin 2) (1 : ℂ)) :=
    Prod.ext (by simp) (by ext j; fin_cases j <;> simp)
  have hq0 : (fderiv ℂ L x v).2.1 0 = s33b1a_jac Q 0 0 (μ, x.2.1) * v.2.1 0 + s33b1a_jac Q 0 1 (μ, x.2.1) * v.2.1 1 := by
    rw [hq, he, map_add, map_smul, map_smul]; simp [s33b1a_jac, mul_comm]
  have hq1 : (fderiv ℂ L x v).2.1 1 = s33b1a_jac Q 1 0 (μ, x.2.1) * v.2.1 0 + s33b1a_jac Q 1 1 (μ, x.2.1) * v.2.1 1 := by
    rw [hq, he, map_add, map_smul, map_smul]; simp [s33b1a_jac, mul_comm]
  change (fderiv ℂ L x v).1 + (s33b1a_cotLift Q μ x).2.2 0 * (fderiv ℂ L x v).2.1 0 +
      (s33b1a_cotLift Q μ x).2.2 1 * (fderiv ℂ L x v).2.1 1 = v.1 + x.2.2 0 * v.2.1 0 + x.2.2 1 * v.2.1 1
  rw [hz, hq0, hq1]
  simp only [s33b1a_cotLift, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hΔ]; simp only [s33b1a_jacDet]; ring

private lemma s33b1a_cotLift_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q U : E × H3ModQ → H3ModQ} {μ : E} {x : H2ContactPt}
    (hUQ : U (μ, Q (μ, x.2.1)) = x.2.1) (hΔ : s33b1a_jacDet Q (μ, x.2.1) ≠ 0) :
    s33b1a_cotLiftInv Q U μ (s33b1a_cotLift Q μ x) = x := by
  rcases x with ⟨z, u, θ⟩
  refine Prod.ext rfl (Prod.ext hUQ ?_)
  ext j; fin_cases j
  · change s33b1a_jac Q 0 0 (μ, U (μ, Q (μ, u))) * ((s33b1a_jac Q 1 1 (μ, u) * θ 0 - s33b1a_jac Q 1 0 (μ, u) * θ 1) / s33b1a_jacDet Q (μ, u)) +
      s33b1a_jac Q 1 0 (μ, U (μ, Q (μ, u))) * ((-s33b1a_jac Q 0 1 (μ, u) * θ 0 + s33b1a_jac Q 0 0 (μ, u) * θ 1) / s33b1a_jacDet Q (μ, u)) = θ 0
    rw [hUQ]; field_simp [hΔ]; simp only [s33b1a_jacDet]; ring
  · change s33b1a_jac Q 0 1 (μ, U (μ, Q (μ, u))) * ((s33b1a_jac Q 1 1 (μ, u) * θ 0 - s33b1a_jac Q 1 0 (μ, u) * θ 1) / s33b1a_jacDet Q (μ, u)) +
      s33b1a_jac Q 1 1 (μ, U (μ, Q (μ, u))) * ((-s33b1a_jac Q 0 1 (μ, u) * θ 0 + s33b1a_jac Q 0 0 (μ, u) * θ 1) / s33b1a_jacDet Q (μ, u)) = θ 1
    rw [hUQ]; field_simp [hΔ]; simp only [s33b1a_jacDet]; ring

private lemma s33b1a_cotLift_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q U : E × H3ModQ → H3ModQ} {μ : E} {y : H2ContactPt}
    (hQU : Q (μ, U (μ, y.2.1)) = y.2.1) (hΔ : s33b1a_jacDet Q (μ, U (μ, y.2.1)) ≠ 0) :
    s33b1a_cotLift Q μ (s33b1a_cotLiftInv Q U μ y) = y := by
  rcases y with ⟨z, q, θ⟩
  refine Prod.ext rfl (Prod.ext hQU ?_)
  ext j; fin_cases j
  · change (s33b1a_jac Q 1 1 (μ, U (μ, q)) * (s33b1a_jac Q 0 0 (μ, U (μ, q)) * θ 0 + s33b1a_jac Q 1 0 (μ, U (μ, q)) * θ 1) -
      s33b1a_jac Q 1 0 (μ, U (μ, q)) * (s33b1a_jac Q 0 1 (μ, U (μ, q)) * θ 0 + s33b1a_jac Q 1 1 (μ, U (μ, q)) * θ 1)) /
      s33b1a_jacDet Q (μ, U (μ, q)) = θ 0
    field_simp [hΔ]; simp only [s33b1a_jacDet]; ring
  · change (-s33b1a_jac Q 0 1 (μ, U (μ, q)) * (s33b1a_jac Q 0 0 (μ, U (μ, q)) * θ 0 + s33b1a_jac Q 1 0 (μ, U (μ, q)) * θ 1) +
      s33b1a_jac Q 0 0 (μ, U (μ, q)) * (s33b1a_jac Q 0 1 (μ, U (μ, q)) * θ 0 + s33b1a_jac Q 1 1 (μ, U (μ, q)) * θ 1)) /
      s33b1a_jacDet Q (μ, U (μ, q)) = θ 1
    field_simp [hΔ]; simp only [s33b1a_jacDet]; ring

/-! ### Part C: Contact translation `h2ContactTransPhase` & `h2ContactTransOpLift` helpers -/

private lemma s33b1a_trans_phase_q0 (q₀ : H3ModQ) (pt : F1PhasePt) :
    h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ)) pt = (![pt.1 0, pt.1 1 + q₀ 0, pt.1 2 + q₀ 1], pt.2) :=
  Prod.ext (by ext j; fin_cases j <;> simp [h2ContactTransPhase, h2ContactTransBase]) (by ext j; fin_cases j <;> simp [h2ContactTransPhase])
private lemma s33b1a_trans_phase_eq (q₀ : H3ModQ) :
    h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ)) = fun z : F1PhasePt => z + (![0, q₀ 0, q₀ 1], ![0, 0, 0]) := by
  ext z j <;> (fin_cases j <;> simp [s33b1a_trans_phase_q0])
private lemma s33b1a_trans_phase_an (q₀ : H3ModQ) (pt : F1PhasePt) :
    AnalyticAt ℂ (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ))) pt := by
  rw [s33b1a_trans_phase_eq]; exact analyticAt_id.add analyticAt_const
private lemma s33b1a_trans_phase_fderiv (q₀ : H3ModQ) (pt : F1PhasePt) :
    fderiv ℂ (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ))) pt = ContinuousLinearMap.id ℂ F1PhasePt := by
  rw [s33b1a_trans_phase_eq]; exact ((hasFDerivAt_id pt).add_const _).fderiv
private lemma s33b1a_trans_phase_hom (q₀ : H3ModQ) (pt : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ)) (pt.1, c • pt.2) =
      ((h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ)) pt).1, c • (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ)) pt).2) := by
  simp [s33b1a_trans_phase_q0]

private lemma s33b1a_f1Z_mono {m : ℤ} {U1 U2 : Set F1PhasePt} {P : F1ZSym}
    (h1o : IsOpen U1) (h1c : f1IsConic U1) (hSub : U1 ⊆ U2) (hP : f1ZIsAnalytic m U2 P) :
    f1ZIsAnalytic m U1 P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), h1o, h1c,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hSub)⟩

private lemma s33b1a_trans_sheaf (hH2f : T_h_2_contact_factor_v1) (q₀ : H3ModQ)
    (D_src D_tgt : Set F1PhasePt) (hD_src : D_src ⊆ f1ConicSector)
    (_hMapD : Set.MapsTo (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ))) D_tgt D_src) :
    f1IsSheafLocalOpMap D_src D_tgt (h2ContactTransOpLift ((0 : ℂ), q₀, fun _ => (0 : ℂ)))
      (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ))) := by
  let a : H2ContactPt := ((0 : ℂ), q₀, fun _ => (0 : ℂ))
  intro V1 V2 hV1o hV1c hV1 hV2o hV2c _ hMap
  have hLoc := (hH2f.1 a).2.2.2.2.2 V1 hV1o hV1c (hV1.trans hD_src) |>.2.2.2.1
  have hSub : V2 ⊆ h2ContactTransPhase a ⁻¹' V1 := hMap
  refine ⟨fun P Q hPQ d q hq => hLoc.1 P Q hPQ d q (hSub hq),
    fun d q hq => hLoc.2.1 d q (hSub hq), fun P Q d q hq => hLoc.2.2.1 P Q d q (hSub hq),
    fun c P d q hq => hLoc.2.2.2.1 c P d q (hSub hq),
    fun m P hP => let h := hLoc.2.2.2.2.1 m P hP
      ⟨s33b1a_f1Z_mono hV2o hV2c hSub h.1, fun q hq => h.2 q (hSub hq)⟩,
    fun m n P Q hP hQ d q hq => hLoc.2.2.2.2.2.1 m n P Q hP hQ d q (hSub hq),
    fun m P hP d q hq => hLoc.2.2.2.2.2.2 m P hP d q (hSub hq)⟩

private lemma s33b1a_trans_family_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q₀ : H3ModQ) {m : ℤ} {Ω : Set E} {V1 V2 : Set F1PhasePt} {P : E → F1ZSym}
    (hV2o : IsOpen V2) (hV2c : f1IsConic V2)
    (hMap : Set.MapsTo (h2ContactTransPhase ((0 : ℂ), q₀, fun _ => (0 : ℂ))) V2 V1)
    (hP : f4FamilyIsAnalytic m Ω V1 P) :
    f4FamilyIsAnalytic m Ω V2 (fun μ => h2ContactTransOpLift ((0 : ℂ), q₀, fun _ => (0 : ℂ)) (P μ)) := by
  let a : H2ContactPt := ((0 : ℂ), q₀, fun _ => (0 : ℂ))
  have hTAn : AnalyticOnNhd ℂ (h2ContactTransPhase a) Set.univ := fun pt _ => s33b1a_trans_phase_an q₀ pt
  refine ⟨⟨hP.1.1, hV2o, hV2c,
    fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hMap hq), fun r => ?_⟩, ?_⟩
  · refine ⟨fun x ⟨hxΩ, hxV⟩ => ((hP.1.2.2.2.2 r).1 (x.1, h2ContactTransPhase a x.2) ⟨hxΩ, hMap hxV⟩).comp
        (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase a z.2))
        (analyticAt_fst.prod ((hTAn x.2 trivial).comp analyticAt_snd)),
      fun μ hμ q hq c hc => ?_⟩
    change P μ (m - r) (h2ContactTransPhase a (q.1, c • q.2)).1 (h2ContactTransPhase a (q.1, c • q.2)).2 = _
    rw [s33b1a_trans_phase_hom q₀ q c]
    exact (hP.1.2.2.2.2 r).2 μ hμ (h2ContactTransPhase a q) (hMap hq) c hc
  · intro S K hSc hSΩ hKc hKV
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S (h2ContactTransPhase a '' K) hSc hSΩ
      (hKc.image_of_continuousOn (hTAn.continuousOn.mono (subset_univ _))) (fun _ ⟨q, hq, hEq⟩ => hEq ▸ hMap (hKV hq))
    exact ⟨M, A, hM, hA, fun μ hμ => ⟨(hG μ hμ).1, (hG μ hμ).2.1, fun r q hq =>
      (hG μ hμ).2.2 r (h2ContactTransPhase a q) ⟨q, hq, rfl⟩⟩⟩

private lemma s33b1a_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma s33b1a_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma s33b1a_conicTube_open (a0 : H2ContactPt) (r : ℝ) : IsOpen (h2ConicTube a0 r) := by
  refine isOpen_iff_mem_nhds.mpr fun q ⟨hq0, hlt⟩ => ?_
  have hS : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have hCont : ContinuousAt (fun z : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact z) - a0‖) q :=
    (((by rw [s33b1a_p9ToH2_eq]; exact s33b1a_p9ToH2CLM.continuous.continuousAt : ContinuousAt p9ToH2Pt _).comp
      (s33b1a_phaseToContact_an q hq0).continuousAt).sub continuousAt_const).norm
  exact Filter.inter_mem (hS.mem_nhds hq0) (hCont.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))

private lemma s33b1a_conicTube_conic (a0 : H2ContactPt) (r : ℝ) : f1IsConic (h2ConicTube a0 r) := by
  rintro q ⟨hq0, hlt⟩ c hc
  have hEq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
    ext j; fin_cases j <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  exact ⟨mul_ne_zero hc hq0, by rwa [hEq]⟩

private lemma s33b1a_family_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U1 U2 : Set F1PhasePt} {P : E → F1ZSym}
    (h1o : IsOpen U1) (h1c : f1IsConic U1) (hSub : U1 ⊆ U2) (hP : f4FamilyIsAnalytic m Ω U2 P) :
    f4FamilyIsAnalytic m Ω U1 P :=
  ⟨⟨hP.1.1, h1o, h1c, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd q (hSub hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono Subset.rfl hSub),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ hμ q (hSub hq) c hc⟩⟩,
   fun S K hSc hS hKc hK => hP.2 S K hSc hS hKc (hK.trans hSub)⟩

/-! ### Part D: Straightening from one recentered fibre -/

set_option maxHeartbeats 1200000 in
/-- Adapt the construction of S3.3b1a to the full H.1 family. Only the
fixed Darboux chart is obtained from a single reindexed fibre. -/
private lemma localSkyStraightening
    (hRead : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hCent : T_h_4c2c_actual_independent_sky_central_graph_v1)
    (hInv : T_6_3_compact_parameter_inverse)
    (hQuant : T_h_4a_sheaf_contact_quant_v1)
    (hH2f : T_h_2_contact_factor_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt),
    let i := F.base.rootAtlas.index c
    let σ₀ := (O p₀.1.1 p₀.1.2).modPatch i
    (∃ e : MPt ≃L[ℂ] MPt,
      let P := thm912MarkInV1 p₀.2 e
      P 0 = p₀.2 ∧
      IsIndependentOperatorObjectV2 (L p₀.1.1 p₀.1.2) (h4ReindexPointV1 (O p₀.1.1 p₀.1.2) P)) →
    p₀ ∈ F.base.rootAtlas.X c →
    q₀ ∈ F.base.rootAtlas.V c →
    IsOpen Ω_in → p₀ ∈ Ω_in → Ω_in ⊆ F.skyParent →
    IsOpen U_parent → f1IsConic U_parent →
    (∀ p ∈ Ω_in, U_parent ⊆ (O p.1.1 p.1.2).UOp i) →
    f1ContactToPhase
      (atlasCoord (O p₀.1.1 p₀.1.2).phiY ((O p₀.1.1 p₀.1.2).Q p₀.2 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i) 1 ∈ U_parent →
    ∃ (Ω' : Set (H1PassivePointV1 k)) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
      (phi_st phiInv_st : H1PassivePointV1 k → F1PhasePt → F1PhasePt)
      (straight straightInv : H1PassivePointV1 k → F1ZSym → F1ZSym),
      let V_mod := Metric.ball q₀ rV
      let T_mod := h3Tube V_mod rZ rTh
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
      (∀ p ∈ Ω', p ∈ F.base.rootAtlas.X c) ∧
      0 < rV ∧ V_mod ⊆ F.base.rootAtlas.V c ∧ 0 < rZ ∧ 0 < rTh ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
      AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
      AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
      (∀ p ∈ Ω',
        let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T_mod
        Set.MapsTo (phi_st p) T_mod U_rev ∧
        (∀ pt ∈ T_mod, phiInv_st p (phi_st p pt) = pt) ∧
        (∀ z ∈ U_rev, phi_st p (phiInv_st p z) = z) ∧
        (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 →
          phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
        (∀ z ∈ U_rev, ∀ c' : ℂ, c' ≠ 0 →
          phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
        (∀ pt ∈ T_mod, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ pt ∈ T_mod ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
          ∃ t' : ℂ, t' ≠ 0 ∧
            phi_st p pt = f1ContactToPhase
              (atlasCoord (O p.1.1 p.1.2).phiY
                ((O p.1.1 p.1.2).Q p.2 ((O p.1.1 p.1.2).modPatch i).1 ((O p.1.1 p.1.2).modPatch i).2 q2) i) t') ∧
        f1IsSheafLocalOpMap ((O p.1.1 p.1.2).UOp i) T_mod (straight p) (phi_st p) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassivePointV1 k → F1ZSym),
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω', V_src ⊆ (O p.1.1 p.1.2).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        (∀ p ∈ Ω', Set.MapsTo (phi_st p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω' V_src P →
        f4FamilyIsAnalytic m Ω' V_tgt (fun p => straight p (P p))) ∧
      (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : H1PassivePointV1 k → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ p ∈ Ω', Set.MapsTo (phiInv_st p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω' V_tgt Q →
        f4FamilyIsAnalytic m Ω' V_rev (fun p => straightInv p (Q p))) := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F c p₀ q₀ Ω_in U_parent
    i σ₀ hRecenter hp0X hq0V hΩo hp0Ω hΩparam hUpo hUpc hUpSub hUpMem
  -- 1. Keep the original moving root chart and its locally constant angular patch.
  have hXopen : IsOpen (F.base.rootAtlas.X c) := F.base.rootAtlas.open_base c
  have hVopen : IsOpen (F.base.rootAtlas.V c) := F.base.rootAtlas.open_angle c
  have hSliceO := hXopen
  have hPatchEv : ∀ᶠ p in 𝓝 p₀, (O p.1.1 p.1.2).modPatch i = σ₀ :=
    F.modPatch_locally_constant c p₀ hp0X
  obtain ⟨Ω1_p, hΩ1_pSub, hΩ1_po, hp0Ω1_p⟩ := mem_nhds_iff.mp hPatchEv
  let Ω1 := (Ω_in ∩ F.base.rootAtlas.X c) ∩ Ω1_p
  have hΩ1o : IsOpen Ω1 := (hΩo.inter hSliceO).inter hΩ1_po
  have hp0Ω1 : p₀ ∈ Ω1 := ⟨⟨hp0Ω, hp0X⟩, hp0Ω1_p⟩
  have hΩ1X : ∀ p ∈ Ω1, p ∈ F.base.rootAtlas.X c := fun _ h => h.1.2
  have hΩ1Patch : ∀ p ∈ Ω1, (O p.1.1 p.1.2).modPatch i = σ₀ := fun _ h => hΩ1_pSub h.2
  have hΩ1Fibre : ∀ p ∈ Ω1, IsIndependentOperatorObjectV2 (L p.1.1 p.1.2) (O p.1.1 p.1.2) := fun p hp =>
    F.base.fibre p.1 (F.param_subset (F.skyParent_subset (hΩparam hp.1.1)).2.1)
  let Y : H1PassivePointV1 k × H3ModQ → P9Pt := fun x =>
    atlasCoord (O x.1.1.1 x.1.1.2).phiY ((O x.1.1.1 x.1.1.2).Q x.1.2 σ₀.1 σ₀.2 (x.2 0, x.2 1)) i
  have hYAn : AnalyticOnNhd ℂ Y (Ω1 ×ˢ F.base.rootAtlas.V c) := by
    have hR2 := (hRead a Tin Rrad D L O sites F.base).2 c |>.2.1
    intro x ⟨hxΩ1, hxV⟩
    have hDenAn := hR2.1 x ⟨hΩ1X x.1 hxΩ1, hxV⟩
    have hDenNe := (hR2.2 x ⟨hΩ1X x.1 hxΩ1, hxV⟩).1
    apply AnalyticAt.pi
    intro j
    refine ((F.coord_action_an c j x ⟨hΩ1X x.1 hxΩ1, hxV⟩).div hDenAn hDenNe).congr ?_
    filter_upwards [(hΩ1o.prod hVopen).mem_nhds ⟨hxΩ1, hxV⟩] with z ⟨hzΩ1, hzV⟩
    simpa only [Pi.div_apply, Y, i, h1CoordSymbolActionReadV2, hΩ1Patch z.1 hzΩ1] using
      (hR2.2 z ⟨hΩ1X z.1 hzΩ1, hzV⟩).2 j
  -- 2. Pick the graph chart at the specified old sky, keeping the original angle.
  obtain ⟨e, he0, hRe⟩ := hRecenter
  let O0 := O p₀.1.1 p₀.1.2
  let P := thm912MarkInV1 p₀.2 e
  obtain ⟨W_sky, hW_skyNhds, _, hCentAt⟩ :=
    hCent ι _ (h4ReindexPointV1 O0 P) hRe
  have hOQ0 : (h4ReindexPointV1 O0 P).Q 0 = (O p₀.1.1 p₀.1.2).Q p₀.2 := congrArg O0.Q he0
  have hCentAt0 := hCentAt 0 (mem_of_mem_nhds hW_skyNhds) σ₀.1 σ₀.2 q₀ i
  have hOphi : (h4ReindexPointV1 O0 P).phiY = (O p₀.1.1 p₀.1.2).phiY := rfl
  simp only [hOQ0, hOphi] at hCentAt0
  have hInChart0 : AtlasInChart (O p₀.1.1 p₀.1.2).OY ((O p₀.1.1 p₀.1.2).Q p₀.2 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i := by
    obtain ⟨_, _, _, _, _, _, hSt0⟩ := F.base.atlas_standard c p₀ hp0X
    exact (((F.base.locally_standard p₀ (F.base.rootParent_inside c hp0X)).2.1 i (q₀ 0, q₀ 1) 1).mp
      (hSt0.2.2.2.2.2.1 q₀ hq0V 1 one_ne_zero)).2
  obtain ⟨W_c, V_old, V_new, C_new, C_old, J, JInv, c_J, U_0, f_0,
    _, h0Wc, _, hVoldo, hq0Vold, hVnewo, h0Vnew, hCnewo, h0Cnew, hColdo, hY0Cold, _,
    hJ0, hJInv0, hJAn, hJInvAn, hcJAn, _, _, hJLeft, hJRight, hcJProp, hcJInvProp,
    _, _, _, _, _, _, hU0_2, hU0_3, _⟩ :=
    hCentAt0 hInChart0
  have hAt0 := hU0_2 0 h0Wc
  simp only [hOQ0] at hAt0
  -- 3. `Z(p, u) := JInv (p9ToH2Pt (Y(p, u)))` and jointly holomorphic inverse `U_map(p, q)` via `T_6_3`.
  let Z : H1PassivePointV1 k × H3ModQ → H2ContactPt := fun x => JInv (p9ToH2Pt (Y x))
  let Q_new : H1PassivePointV1 k × H3ModQ → H3ModQ := fun x => (Z x).2.1
  have hYCont : ContinuousOn (fun x => p9ToH2Pt (Y x)) (Ω1 ×ˢ F.base.rootAtlas.V c) := by
    rw [s33b1a_p9ToH2_eq]; exact s33b1a_p9ToH2CLM.continuous.comp_continuousOn hYAn.continuousOn
  have hColdNhds : (fun x => p9ToH2Pt (Y x)) ⁻¹' C_old ∈ 𝓝 (p₀, q₀) :=
    (hYCont.continuousAt ((hΩ1o.prod hVopen).mem_nhds ⟨hp0Ω1, hq0V⟩)).preimage_mem_nhds (hColdo.mem_nhds hY0Cold)
  obtain ⟨s_c, hs_c, t_c, ht_c, hst_c⟩ :=
    mem_nhds_prod_iff.mp (Filter.inter_mem ((hΩ1o.prod hVopen).mem_nhds ⟨hp0Ω1, hq0V⟩) hColdNhds)
  obtain ⟨Ω2, hΩ2s, hΩ2o, hp0Ω2⟩ := mem_nhds_iff.mp hs_c
  obtain ⟨V2, hV2t, hV2o, hq0V2⟩ := mem_nhds_iff.mp ht_c
  have hSubCold : ∀ x ∈ Ω2 ×ˢ V2, x ∈ (Ω1 ×ˢ F.base.rootAtlas.V c) ∧ p9ToH2Pt (Y x) ∈ C_old :=
    fun x hx => hst_c ⟨hΩ2s hx.1, hV2t hx.2⟩
  have hΩ2_1 : Ω2 ⊆ Ω1 := fun p hp => (hSubCold (p, q₀) ⟨hp, hq0V2⟩).1.1
  have hV2_V : V2 ⊆ F.base.rootAtlas.V c := fun u hu => (hSubCold (p₀, u) ⟨hp0Ω2, hu⟩).1.2
  have hZAn : AnalyticOnNhd ℂ Z (Ω2 ×ˢ V2) := fun x hx => by
    have hP9 : AnalyticAt ℂ (fun z => p9ToH2Pt (Y z)) x := by
      rw [s33b1a_p9ToH2_eq]; exact (s33b1a_p9ToH2CLM.analyticAt _).comp (f := Y) (hYAn x (hSubCold x hx).1)
    exact (hJInvAn _ (hSubCold x hx).2).comp (f := fun z => p9ToH2Pt (Y z)) hP9
  have hQnewAn : AnalyticOnNhd ℂ Q_new (Ω2 ×ˢ V2) := fun x hx => (s33b1a_qCoord.analyticAt _).comp (f := Z) (hZAn x hx)
  have hQnew0 : Q_new (p₀, q₀) = 0 := by show (JInv (p9ToH2Pt (Y (p₀, q₀)))).2.1 = 0; rw [hJInv0]; rfl
  have hQnewDeriv : HasFDerivAt (fun u : H3ModQ => Q_new (p₀, u)) (ContinuousLinearMap.id ℂ H3ModQ) q₀ := by
    have hEv : (fun u : H3ModQ => Q_new (p₀, u)) =ᶠ[𝓝 q₀] (fun u => u - q₀) := by
      have hCont : ContinuousAt (fun u : H3ModQ => Q_new (p₀, u)) q₀ :=
        ((hQnewAn (p₀, q₀) ⟨hp0Ω2, hq0V2⟩).comp (f := fun u : H3ModQ => (p₀, u)) (analyticAt_const.prod analyticAt_id)).continuousAt
      filter_upwards [hVoldo.mem_nhds hq0Vold, hCont.preimage_mem_nhds (hVnewo.mem_nhds (by rwa [hQnew0]))] with u huVold huQnew
      exact eq_sub_of_add_eq ((hU0_3 (Q_new (p₀, u)) huQnew).2.symm.trans (hAt0 u huVold huQnew).1)
    exact ((hasFDerivAt_id q₀).sub_const q₀).congr_of_eventuallyEq hEv
  obtain ⟨U_inv, V_inv, U_map, hUinvo, hCSubU, hVinvo, hHCSubV, _, hULeft, hURight, hUAn⟩ :=
    hInv Q_new {(p₀, q₀)} isCompact_singleton (Set.injOn_singleton _ _)
      (fun z hz => by rcases hz with rfl; exact hQnewAn (p₀, q₀) ⟨hp0Ω2, hq0V2⟩)
      (fun z hz => by rcases hz with rfl; exact ⟨ContinuousLinearEquiv.refl ℂ H3ModQ, hQnewDeriv⟩)
  -- 4. Shifted angular map `Q_sh`, inverse `U_sh`, and generating function `f`.
  let Q_sh : H1PassivePointV1 k × H3ModQ → H3ModQ := fun x => Q_new (x.1, q₀ + x.2)
  let U_sh : H1PassivePointV1 k × H3ModQ → H3ModQ := fun x => U_map x - q₀
  let f : H1PassivePointV1 k × H3ModQ → ℂ := fun x => (Z (x.1, U_map x)).1
  have hQsh0 : Q_sh (p₀, 0) = 0 := by simp [Q_sh, hQnew0]
  have hU0_eq : U_map (p₀, 0) = q₀ := by have h1 := hULeft (p₀, q₀) (hCSubU rfl); simpa [hQnew0] using h1
  have hUsh0 : U_sh (p₀, 0) = 0 := by simp [U_sh, hU0_eq]
  have hVinv0 : (p₀, (0 : H3ModQ)) ∈ V_inv := hHCSubV ⟨(p₀, q₀), rfl, by simp [hQnew0]⟩
  have hQshAn0 : AnalyticAt ℂ Q_sh (p₀, 0) :=
    AnalyticAt.comp (g := Q_new) (f := fun x : H1PassivePointV1 k × H3ModQ => (x.1, q₀ + x.2))
      (by simpa only [add_zero] using hQnewAn (p₀, q₀) ⟨hp0Ω2, hq0V2⟩)
      (analyticAt_fst.prod (analyticAt_const.add analyticAt_snd))
  have hUshAn0 : AnalyticAt ℂ U_sh (p₀, 0) := (hUAn (p₀, 0) hVinv0).sub analyticAt_const
  have hfAn0 : AnalyticAt ℂ f (p₀, 0) := by
    have hZ0 : AnalyticAt ℂ Z (p₀, U_map (p₀, 0)) := by rw [hU0_eq]; exact hZAn (p₀, q₀) ⟨hp0Ω2, hq0V2⟩
    exact (analyticAt_fst (𝕜 := ℂ)).comp (f := fun z : H1PassivePointV1 k × H3ModQ => Z (z.1, U_map z))
      (AnalyticAt.comp (g := Z) (f := fun z : H1PassivePointV1 k × H3ModQ => (z.1, U_map z))
        hZ0 (analyticAt_fst.prod (hUAn (p₀, 0) hVinv0)))
  have hJac0 : ∀ j l : Fin 2, s33b1a_jac Q_sh j l (p₀, 0) = if j = l then 1 else 0 := fun j l => by
    have hD1 := hQshAn0.differentiableAt.hasFDerivAt.comp 0 ((hasFDerivAt_const p₀ 0).prodMk (hasFDerivAt_id 0))
    have hD2 : HasFDerivAt (fun v : H3ModQ => Q_new (p₀, q₀ + v)) (ContinuousLinearMap.id ℂ H3ModQ) 0 := by
      have hAdd : HasFDerivAt (fun v : H3ModQ => q₀ + v) (ContinuousLinearMap.id ℂ H3ModQ) 0 := (hasFDerivAt_id 0).const_add q₀
      have hQ0 : HasFDerivAt (fun u => Q_new (p₀, u)) (ContinuousLinearMap.id ℂ H3ModQ) (q₀ + 0) := by rwa [add_zero]
      simpa using hQ0.comp 0 hAdd
    simpa [s33b1a_jac, Pi.single_apply, eq_comm] using congr_arg (fun A : H3ModQ →L[ℂ] H3ModQ => A (Pi.single l 1) j) (hD1.unique hD2)
  have hDet0 : s33b1a_jacDet Q_sh (p₀, 0) = 1 := by simp [s33b1a_jacDet, hJac0]
  -- 5. Legendrianity of `Y(p, u)` gives `h4SkyGraphContactV1 f 1 p (0, Q_new (p, u), 0) = Z (p, u)` uniformly!
  have hLeg : ∀ p ∈ Ω2, ∀ u ∈ V2, ∀ w : H3ModQ,
      h2Alpha (p9ToH2Pt (Y (p, u))) (fderiv ℂ (fun u' => p9ToH2Pt (Y (p, u'))) u w) = 0 := by
    intro p hp u hu w
    have hOp := hΩ1Fibre p (hΩ2_1 hp)
    have hSky0 := F.sky_at p (hΩparam (hΩ2_1 hp).1.1)
    obtain ⟨_, _, _, _, _, _, hStp⟩ := F.base.atlas_standard c p (hΩ1X p (hΩ2_1 hp))
    have hIn : AtlasInChart (O p.1.1 p.1.2).OY ((O p.1.1 p.1.2).Q p.2 σ₀.1 σ₀.2 (u 0, u 1)) i := by
      have hIn' := (((F.base.locally_standard p (F.base.rootParent_inside c (hΩ1X p (hΩ2_1 hp)))).2.1 i (u 0, u 1) 1).mp
        (hStp.2.2.2.2.2.1 u (hV2_V hu) 1 one_ne_zero)).2
      rwa [hΩ1Patch p (hΩ2_1 hp)] at hIn'
    have hAlp0 := hSky0.2.2.1 σ₀.1 σ₀.2 (u 0, u 1) i hIn (w 0, w 1)
    have hAtl := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hInUY : Y (p, u) ∈ (O p.1.1 p.1.2).UY i := (hAtl.2.1 i _).2 (hAtl.2.2.2.2.1 _ i hIn)
    rw [show atlasCoord (O p.1.1 p.1.2).phiY ((O p.1.1 p.1.2).Q p.2 σ₀.1 σ₀.2 (u 0, u 1)) i = Y (p, u) from rfl,
      hOp.2.2.2.1 i (Y (p, u)) hInUY] at hAlp0
    let L2 : H3ModQ →L[ℂ] (ℂ × ℂ) := (s33b1a_p2 0).prod (s33b1a_p2 1)
    let L2Inv : (ℂ × ℂ) →L[ℂ] H3ModQ := ContinuousLinearMap.pi fun j =>
      match j with | 0 => ContinuousLinearMap.fst ℂ ℂ ℂ | 1 => ContinuousLinearMap.snd ℂ ℂ ℂ
    let gY : ℂ × ℂ → P9Pt := fun z' => atlasCoord (O p.1.1 p.1.2).phiY ((O p.1.1 p.1.2).Q p.2 σ₀.1 σ₀.2 z') i
    have hCompY : (fun u' : H3ModQ => Y (p, u')) = gY ∘ L2 := by ext u' j; rfl
    have hDiffY : DifferentiableAt ℂ (fun u' : H3ModQ => Y (p, u')) u :=
      ((hYAn (p, u) ⟨hΩ2_1 hp, hV2_V hu⟩).comp (f := fun u' : H3ModQ => (p, u')) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDiffgY : DifferentiableAt ℂ gY (u 0, u 1) := by
      have hEq : gY = (fun u' : H3ModQ => Y (p, u')) ∘ L2Inv := by ext z' j; simp [gY, Y, L2Inv]
      have hL2u : L2Inv (u 0, u 1) = u := by ext j; fin_cases j <;> rfl
      rw [hEq]; exact (by rwa [hL2u] : DifferentiableAt ℂ (fun u' : H3ModQ => Y (p, u')) (L2Inv (u 0, u 1))).comp (u 0, u 1) L2Inv.differentiableAt
    have hFd1 : fderiv ℂ (fun u' => p9ToH2Pt (Y (p, u'))) u w = p9ToH2Pt (fderiv ℂ gY (u 0, u 1) (w 0, w 1)) := by
      rw [s33b1a_p9ToH2_eq]
      have h1 := (s33b1a_p9ToH2CLM.hasFDerivAt.comp u (hDiffgY.hasFDerivAt.comp u L2.hasFDerivAt)).fderiv
      have hComp2 : (fun u' : H3ModQ => s33b1a_p9ToH2CLM (Y (p, u'))) = s33b1a_p9ToH2CLM ∘ gY ∘ L2 :=
        funext fun u' => congrArg s33b1a_p9ToH2CLM (congrFun hCompY u')
      rw [hComp2]; simpa [L2] using congr_arg (fun A : H3ModQ →L[ℂ] H2ContactPt => A w) h1
    rw [hFd1]; exact hAlp0
  have hSkyEq : ∀ p ∈ Ω2, ∀ u ∈ V2, (p, u) ∈ U_inv → (p, Q_new (p, u)) ∈ V_inv →
      AnalyticAt ℂ f (p, Q_new (p, u)) → s33b1a_graph f 1 p (0, Q_new (p, u), 0) = Z (p, u) := by
    intro p hp u hu huU hqV hfAnq
    have hUeq : U_map (p, Q_new (p, u)) = u := hULeft (p, u) huU
    have hGrad : ∀ j : Fin 2, fderiv ℂ f (p, Q_new (p, u)) (0, Pi.single j 1) = -(Z (p, u)).2.2 j := by
      intro j
      have hUAnq : AnalyticAt ℂ (fun q : H3ModQ => U_map (p, q)) (Q_new (p, u)) :=
        (hUAn (p, Q_new (p, u)) hqV).comp (f := fun q : H3ModQ => (p, q)) (analyticAt_const.prod analyticAt_id)
      have hZcomp : AnalyticAt ℂ (fun q : H3ModQ => Z (p, U_map (p, q))) (Q_new (p, u)) :=
        AnalyticAt.comp (g := Z) (f := fun q : H3ModQ => (p, U_map (p, q)))
          (by rw [hUeq]; exact hZAn (p, u) ⟨hp, hu⟩) (analyticAt_const.prod hUAnq)
      have hY0 : DifferentiableAt ℂ (fun u' => p9ToH2Pt (Y (p, u'))) u := by
        rw [s33b1a_p9ToH2_eq]
        exact s33b1a_p9ToH2CLM.differentiableAt.comp u ((hYAn (p, u) ⟨hΩ2_1 hp, hV2_V hu⟩).comp
          (f := fun u' : H3ModQ => (p, u')) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hAlpZ : h2Alpha (Z (p, u)) (fderiv ℂ (fun q => Z (p, U_map (p, q))) (Q_new (p, u)) (Pi.single j 1)) = 0 := by
        have hYC := (hSubCold (p, u) ⟨hp, hu⟩).2
        have hY0' : DifferentiableAt ℂ (fun u' => p9ToH2Pt (Y (p, u'))) (U_map (p, Q_new (p, u))) := by rw [hUeq]; exact hY0
        have hYcomp : DifferentiableAt ℂ (fun q => p9ToH2Pt (Y (p, U_map (p, q)))) (Q_new (p, u)) :=
          DifferentiableAt.comp (Q_new (p, u)) (g := fun u' => p9ToH2Pt (Y (p, u'))) (f := fun q => U_map (p, q)) hY0' hUAnq.differentiableAt
        have hJInvD : DifferentiableAt ℂ JInv (p9ToH2Pt (Y (p, U_map (p, Q_new (p, u))))) := by
          rw [hUeq]; exact (hJInvAn _ hYC).differentiableAt
        have hA := congr_arg (fun A : H3ModQ →L[ℂ] H2ContactPt => A (Pi.single j 1))
          (hJInvD.hasFDerivAt.comp (Q_new (p, u)) hYcomp.hasFDerivAt).fderiv
        have hB := congr_arg (fun A : H3ModQ →L[ℂ] H2ContactPt => A (Pi.single j 1))
          (hY0'.hasFDerivAt.comp (Q_new (p, u)) hUAnq.differentiableAt.hasFDerivAt).fderiv
        rw [hUeq] at hA hB
        have h1 : fderiv ℂ (fun q => Z (p, U_map (p, q))) (Q_new (p, u)) (Pi.single j 1) =
            fderiv ℂ JInv (p9ToH2Pt (Y (p, u))) (fderiv ℂ (fun u' => p9ToH2Pt (Y (p, u'))) u
              (fderiv ℂ (fun q => U_map (p, q)) (Q_new (p, u)) (Pi.single j 1))) :=
          hA.trans (congrArg (fderiv ℂ JInv (p9ToH2Pt (Y (p, u)))) hB)
        rw [h1, hcJInvProp _ hYC, hLeg p hp u hu, mul_zero]
      have hQid : (fun q => (Z (p, U_map (p, q))).2.1) =ᶠ[𝓝 (Q_new (p, u))] id := by
        filter_upwards [(hVinvo.preimage (continuous_const.prodMk continuous_id)).mem_nhds hqV] with q hq
        exact hURight (p, q) hq
      have hFq : (fderiv ℂ (fun q => Z (p, U_map (p, q))) (Q_new (p, u)) (Pi.single j 1)).2.1 = Pi.single j 1 :=
        congr_arg (fun A : H3ModQ →L[ℂ] H3ModQ => A (Pi.single j 1))
          ((s33b1a_qCoord.hasFDerivAt.comp _ hZcomp.differentiableAt.hasFDerivAt).fderiv.symm.trans
            (hQid.fderiv_eq.trans (hasFDerivAt_id _).fderiv))
      have hFz : (fderiv ℂ (fun q => Z (p, U_map (p, q))) (Q_new (p, u)) (Pi.single j 1)).1 =
          fderiv ℂ f (p, Q_new (p, u)) (0, Pi.single j 1) :=
        congr_arg (fun A : H3ModQ →L[ℂ] ℂ => A (Pi.single j 1))
          (((ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)).hasFDerivAt.comp _ hZcomp.differentiableAt.hasFDerivAt).fderiv.symm.trans
            (hfAnq.differentiableAt.hasFDerivAt.comp _ ((hasFDerivAt_const p _).prodMk (hasFDerivAt_id _))).fderiv)
      simp only [h2Alpha, hFz, hFq] at hAlpZ
      fin_cases j
      · simp at hAlpZ ⊢; linear_combination hAlpZ
      · simp at hAlpZ ⊢; linear_combination hAlpZ
    exact Prod.ext (by simp [s33b1a_graph, f, hUeq])
      (Prod.ext rfl (by ext j; simp [s33b1a_graph, hGrad j]))
  -- 6. Build `Phi0, Phi0Inv, cPhi` and open neighborhoods around `(p₀, 0)` and `(p₀, Phi0 p₀ 0)`.
  let Phi0 : H1PassivePointV1 k → H2ContactPt → H2ContactPt := fun p x =>
    J (s33b1a_graph f 1 p (s33b1a_cotLift Q_sh p x))
  let Phi0Inv : H1PassivePointV1 k → H2ContactPt → H2ContactPt := fun p y =>
    s33b1a_cotLiftInv Q_sh U_sh p (s33b1a_graph f (-1) p (JInv y))
  let cPhi : H1PassivePointV1 k → H2ContactPt → ℂ := fun p x =>
    c_J (s33b1a_graph f 1 p (s33b1a_cotLift Q_sh p x))
  have hGraph0 : s33b1a_graph f 1 p₀ 0 = 0 := by
    have h1 := hSkyEq p₀ hp0Ω2 q₀ hq0V2 (hCSubU rfl) (by rwa [hQnew0]) (by rwa [hQnew0])
    rw [hQnew0] at h1
    exact h1.trans hJInv0
  have hCot0 : s33b1a_cotLift Q_sh p₀ 0 = 0 :=
    Prod.ext rfl (Prod.ext hQsh0 (by ext j; fin_cases j <;> simp [s33b1a_cotLift]))
  have hPhi0_0 : Phi0 p₀ 0 = p9ToH2Pt (Y (p₀, q₀)) := by simp only [Phi0, hCot0, hGraph0]; exact hJ0
  have hcPhi0_ne : cPhi p₀ 0 ≠ 0 := by simp only [cPhi, hCot0, hGraph0]; exact (hcJProp 0 h0Cnew).1
  let Gf : H1PassivePointV1 k × H2ContactPt → H2ContactPt := fun z => s33b1a_graph f 1 z.1 (s33b1a_cotLift Q_sh z.1 z.2)
  have hCotAn0 : AnalyticAt ℂ (fun z : H1PassivePointV1 k × H2ContactPt => s33b1a_cotLift Q_sh z.1 z.2) (p₀, 0) :=
    s33b1a_cotLift_an (x := (0 : H2ContactPt)) hQshAn0 (show s33b1a_jacDet Q_sh (p₀, 0) ≠ 0 by rw [hDet0]; exact one_ne_zero)
  have hGfAn0 : AnalyticAt ℂ Gf (p₀, 0) :=
    AnalyticAt.comp (g := fun w : H1PassivePointV1 k × H2ContactPt => s33b1a_graph f 1 w.1 w.2)
      (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, s33b1a_cotLift Q_sh z.1 z.2))
      (by rw [hCot0]; exact s33b1a_graph_joint_at (μ := p₀) (x := (0 : H2ContactPt)) hfAn0 1)
      (analyticAt_fst.prod hCotAn0)
  have hPhi0An0 : AnalyticAt ℂ (fun z : H1PassivePointV1 k × H2ContactPt => Phi0 z.1 z.2) (p₀, 0) :=
    AnalyticAt.comp (g := J) (f := Gf) (by simp only [Gf, hCot0, hGraph0]; exact hJAn 0 h0Cnew) hGfAn0
  have hcPhiAn0 : AnalyticAt ℂ (fun z : H1PassivePointV1 k × H2ContactPt => cPhi z.1 z.2) (p₀, 0) :=
    AnalyticAt.comp (g := c_J) (f := Gf) (by simp only [Gf, hCot0, hGraph0]; exact hcJAn 0 h0Cnew) hGfAn0
  have hJ0' : JInv (Phi0 p₀ 0) = 0 := by rw [hPhi0_0]; exact hJInv0
  have hPhi0InvAn0 : AnalyticAt ℂ (fun z : H1PassivePointV1 k × H2ContactPt => Phi0Inv z.1 z.2) (p₀, Phi0 p₀ 0) := by
    have hGm_at : AnalyticAt ℂ (fun z : H1PassivePointV1 k × H2ContactPt => s33b1a_graph f (-1) z.1 (JInv z.2)) (p₀, Phi0 p₀ 0) :=
      AnalyticAt.comp (g := fun w : H1PassivePointV1 k × H2ContactPt => s33b1a_graph f (-1) w.1 w.2)
        (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, JInv z.2))
        (by rw [hJ0']; exact s33b1a_graph_joint_at (μ := p₀) (x := (0 : H2ContactPt)) hfAn0 (-1))
        (analyticAt_fst.prod (AnalyticAt.comp (g := JInv) (f := Prod.snd) (hJInvAn _ (by rw [hPhi0_0]; exact hY0Cold)) analyticAt_snd))
    have hGm0 : s33b1a_graph f (-1) p₀ (JInv (Phi0 p₀ 0)) = 0 := by
      rw [hJ0']; conv_lhs => rw [← hGraph0]
      exact s33b1a_graph_inv f p₀ 1 0
    exact AnalyticAt.comp (g := fun w : H1PassivePointV1 k × H2ContactPt => s33b1a_cotLiftInv Q_sh U_sh w.1 w.2)
      (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, s33b1a_graph f (-1) z.1 (JInv z.2)))
      (by rw [hGm0]; exact s33b1a_cotLiftInv_an (y := (0 : H2ContactPt)) hUshAn0 (show AnalyticAt ℂ Q_sh (p₀, U_sh (p₀, 0)) by rw [hUsh0]; exact hQshAn0))
      (analyticAt_fst.prod hGm_at)
  have hGood_fwd : ∀ᶠ z : H1PassivePointV1 k × H2ContactPt in 𝓝 (p₀, 0),
      z.1 ∈ Ω2 ∧ (q₀ + z.2.2.1) ∈ V2 ∧ (z.1, q₀ + z.2.2.1) ∈ U_inv ∧ (z.1, Q_sh (z.1, z.2.2.1)) ∈ V_inv ∧
      AnalyticAt ℂ Q_sh (z.1, z.2.2.1) ∧ s33b1a_jacDet Q_sh (z.1, z.2.2.1) ≠ 0 ∧
      AnalyticAt ℂ f (z.1, Q_sh (z.1, z.2.2.1)) ∧ Gf z ∈ C_new ∧
      AnalyticAt ℂ (fun w : H1PassivePointV1 k × H2ContactPt => Phi0 w.1 w.2) z ∧
      AnalyticAt ℂ (fun w : H1PassivePointV1 k × H2ContactPt => cPhi w.1 w.2) z ∧
      Phi0Inv z.1 (Phi0 z.1 z.2) = z.2 := by
    have hPqCont : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => (z.1, z.2.2.1)) (p₀, 0) :=
      continuousAt_fst.prodMk (s33b1a_qCoord.continuous.continuousAt.comp continuousAt_snd)
    have hQshCont : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => (z.1, Q_sh (z.1, z.2.2.1))) (p₀, 0) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := Q_sh) (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, z.2.2.1))
        hQshAn0.continuousAt hPqCont)
    have hDetCont : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => s33b1a_jacDet Q_sh (z.1, z.2.2.1)) (p₀, 0) :=
      ContinuousAt.comp (g := s33b1a_jacDet Q_sh) (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, z.2.2.1))
        (((s33b1a_jac_an hQshAn0 0 0).mul (s33b1a_jac_an hQshAn0 1 1)).sub
          ((s33b1a_jac_an hQshAn0 0 1).mul (s33b1a_jac_an hQshAn0 1 0))).continuousAt hPqCont
    filter_upwards [continuous_fst.continuousAt.eventually (hΩ2o.mem_nhds hp0Ω2),
      (continuous_const.add (s33b1a_qCoord.continuous.comp continuous_snd)).continuousAt.eventually (hV2o.mem_nhds (by simpa using hq0V2)),
      (continuous_fst.prodMk (continuous_const.add (s33b1a_qCoord.continuous.comp continuous_snd))).continuousAt.eventually (hUinvo.mem_nhds (by simpa using hCSubU rfl)),
      hQshCont.eventually (hVinvo.mem_nhds (by simpa [hQsh0] using hVinv0)),
      hPqCont.eventually hQshAn0.eventually_analyticAt,
      hDetCont.eventually ((isOpen_ne (x := (0 : ℂ))).mem_nhds (show s33b1a_jacDet Q_sh (p₀, 0) ≠ 0 by rw [hDet0]; exact one_ne_zero)),
      hQshCont.eventually (by simpa [hQsh0] using hfAn0.eventually_analyticAt),
      hGfAn0.continuousAt.eventually (hCnewo.mem_nhds (by simpa [Gf, hCot0, hGraph0] using h0Cnew)),
      hPhi0An0.eventually_analyticAt, hcPhiAn0.eventually_analyticAt] with z hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10
    refine ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, ?_⟩
    show s33b1a_cotLiftInv Q_sh U_sh z.1 (s33b1a_graph f (-1) z.1 (JInv (J (Gf z)))) = z.2
    rw [hJLeft hz8, s33b1a_graph_inv]
    have hz3' : (z.1, q₀ + z.2.2.1) ∈ U_inv := hz3
    exact s33b1a_cotLift_left (by show U_map (z.1, Q_new (z.1, q₀ + z.2.2.1)) - q₀ = z.2.2.1; rw [hULeft _ hz3']; simp) hz6
  have hGood_inv : ∀ᶠ z : H1PassivePointV1 k × H2ContactPt in 𝓝 (p₀, Phi0 p₀ 0),
      AnalyticAt ℂ (fun w : H1PassivePointV1 k × H2ContactPt => Phi0Inv w.1 w.2) z ∧
      Phi0 z.1 (Phi0Inv z.1 z.2) = z.2 := by
    have hGm_cont : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => (z.1, (JInv z.2).2.1)) (p₀, Phi0 p₀ 0) :=
      continuousAt_fst.prodMk (s33b1a_qCoord.continuous.continuousAt.comp ((hJInvAn _ (by rw [hPhi0_0]; exact hY0Cold)).continuousAt.comp continuousAt_snd))
    have hUshC : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => (z.1, U_sh (z.1, (JInv z.2).2.1))) (p₀, Phi0 p₀ 0) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := U_sh) (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, (JInv z.2).2.1))
        (by rw [hJ0']; exact hUshAn0.continuousAt) hGm_cont)
    have hDetInv : ContinuousAt (fun z : H1PassivePointV1 k × H2ContactPt => s33b1a_jacDet Q_sh (z.1, U_sh (z.1, (JInv z.2).2.1))) (p₀, Phi0 p₀ 0) :=
      ContinuousAt.comp (g := s33b1a_jacDet Q_sh) (f := fun z : H1PassivePointV1 k × H2ContactPt => (z.1, U_sh (z.1, (JInv z.2).2.1)))
        (by rw [hJ0', show ((0 : H2ContactPt)).2.1 = 0 from rfl, hUsh0]
            exact (((s33b1a_jac_an hQshAn0 0 0).mul (s33b1a_jac_an hQshAn0 1 1)).sub
              ((s33b1a_jac_an hQshAn0 0 1).mul (s33b1a_jac_an hQshAn0 1 0))).continuousAt) hUshC
    filter_upwards [continuous_snd.continuousAt.eventually (hColdo.mem_nhds (by rw [hPhi0_0]; exact hY0Cold)),
      hGm_cont.eventually (hVinvo.mem_nhds (by dsimp only; rw [hJ0']; exact hVinv0)),
      hDetInv.eventually ((isOpen_ne (x := (0 : ℂ))).mem_nhds (show s33b1a_jacDet Q_sh (p₀, U_sh (p₀, (JInv (Phi0 p₀ 0)).2.1)) ≠ 0 by
        rw [hJ0', show ((0 : H2ContactPt)).2.1 = 0 from rfl, hUsh0, hDet0]; exact one_ne_zero)),
      hPhi0InvAn0.eventually_analyticAt] with z hz1 hz2 hz3 hz4
    refine ⟨hz4, ?_⟩
    show J (s33b1a_graph f 1 z.1 (s33b1a_cotLift Q_sh z.1 (s33b1a_cotLiftInv Q_sh U_sh z.1 (s33b1a_graph f (-1) z.1 (JInv z.2))))) = z.2
    have hQU : Q_sh (z.1, U_sh (z.1, (JInv z.2).2.1)) = (JInv z.2).2.1 := by
      show Q_new (z.1, q₀ + (U_map (z.1, (JInv z.2).2.1) - q₀)) = (JInv z.2).2.1
      rw [add_sub_cancel]; exact hURight (z.1, (JInv z.2).2.1) hz2
    rw [s33b1a_cotLift_right (y := s33b1a_graph f (-1) z.1 (JInv z.2)) hQU hz3]
    have hG1 : s33b1a_graph f 1 z.1 (s33b1a_graph f (-1) z.1 (JInv z.2)) = JInv z.2 := by
      simpa only [neg_neg] using s33b1a_graph_inv f z.1 (-1) (JInv z.2)
    rw [hG1, hJRight hz1]
  -- Ensure `h2ConicTube (Phi0 p₀ 0) rP ⊆ U_parent`.
  obtain ⟨rP, hrP, hTubeParent⟩ : ∃ rP : ℝ, 0 < rP ∧ h2ConicTube (Phi0 p₀ 0) rP ⊆ U_parent := by
    have hCont : ContinuousAt (fun x : H2ContactPt => f1ContactToPhase (h2ToP9Pt x) 1) (Phi0 p₀ 0) :=
      (s33b1a_contactToPhase_an _).continuousAt.comp
        ((by rw [s33b1a_h2ToP9_eq]; exact s33b1a_h2ToP9CLM.continuous.continuousAt : ContinuousAt h2ToP9Pt _).prodMk continuousAt_const)
    obtain ⟨rP, hrP, hBallP⟩ := Metric.mem_nhds_iff.mp (hCont.preimage_mem_nhds (hUpo.mem_nhds (by rw [hPhi0_0, s33b1a_h2ToP9_p9ToH2]; exact hUpMem)))
    refine ⟨rP, hrP, fun q ⟨hq0, hlt⟩ => ?_⟩
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ U_parent := by
      have hB := hBallP (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt))
      simp only [Set.mem_preimage, s33b1a_h2ToP9_p9ToH2] at hB
      exact hB
    have hEq : q = ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) :=
      Prod.ext (by ext j; fin_cases j <;> rfl)
        (by ext j; fin_cases j <;> simp [f1ContactToPhase, f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq0])
    rw [hEq]; exact hUpc _ h1 (q.2 0) hq0
  obtain ⟨s1, hs1, t1, ht1, hst1⟩ := mem_nhds_prod_iff.mp hGood_fwd
  obtain ⟨s2, hs2, t2, ht2, hst2⟩ := mem_nhds_prod_iff.mp hGood_inv
  obtain ⟨Ω3, hΩ3s, hΩ3o, hp0Ω3⟩ := mem_nhds_iff.mp (Filter.inter_mem hs1 hs2)
  obtain ⟨r1, hr1, hr1t⟩ := Metric.mem_nhds_iff.mp ht1
  obtain ⟨r2, hr2, hr2t⟩ := Metric.mem_nhds_iff.mp ht2
  let r0 := min (min r1 r2) rP
  have hr0 : 0 < r0 := lt_min (lt_min hr1 hr2) hrP
  have hBall1 : Metric.ball (0 : H2ContactPt) r0 ⊆ t1 := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr1t
  have hBall2 : Metric.ball (Phi0 p₀ 0) r0 ⊆ t2 := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr2t
  have hPhi0Contact : ∀ p ∈ Ω3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi0 p x) (fderiv ℂ (Phi0 p) x v) = cPhi p x * h2Alpha x v := by
    intro p hp x hx v
    have hG := hst1 (Set.mk_mem_prod (hΩ3s hp).1 (hBall1 hx))
    have hL_at : AnalyticAt ℂ (s33b1a_cotLift Q_sh p) x :=
      (s33b1a_cotLift_an hG.2.2.2.2.1 hG.2.2.2.2.2.1).comp (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id)
    have hGr_at : AnalyticAt ℂ (s33b1a_graph f 1 p) (s33b1a_cotLift Q_sh p x) :=
      (s33b1a_graph_joint_at (x := s33b1a_cotLift Q_sh p x) hG.2.2.2.2.2.2.1 1).comp
        (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id)
    have hD := congr_arg (fun A : H2ContactPt →L[ℂ] H2ContactPt => A v)
      ((hJAn _ hG.2.2.2.2.2.2.2.1).differentiableAt.hasFDerivAt.comp x
        (hGr_at.differentiableAt.hasFDerivAt.comp x hL_at.differentiableAt.hasFDerivAt)).fderiv
    change h2Alpha (J (Gf (p, x))) (fderiv ℂ (J ∘ s33b1a_graph f 1 p ∘ s33b1a_cotLift Q_sh p) x v) = _
    rw [hD]; simp only [ContinuousLinearMap.comp_apply]
    rw [(hcJProp _ hG.2.2.2.2.2.2.2.1).2]
    dsimp only [Gf]
    rw [s33b1a_graph_contact (x := s33b1a_cotLift Q_sh p x) hG.2.2.2.2.2.2.1 1,
      s33b1a_cotLift_contact hG.2.2.2.2.1 hG.2.2.2.2.2.1]
  -- 7. ONE call to `T_h_4a_sheaf_contact_quant_v1.1` on `(Phi0, Phi0Inv, cPhi)`!
  obtain ⟨Ω', r_src, r_tgt, r_rev, r_inv, kOp, kInvOp, hΩ'o, hp0Ω', hΩ'Sub,
    hr_rev, hr_rev_le, hr_src_le, hr_inv, hr_inv_le, hr_tgt_le,
    hMaps1, hMaps2, hMaps3, hSheaf1, hSheaf2, hInv1, hInv2, hFam1, hFam2⟩ :=
    hQuant.1 (H1PassivePointV1 k) Ω3 p₀ r0 Phi0 Phi0Inv cPhi hΩ3o hp0Ω3 hr0
      (fun z ⟨hz1, hz2⟩ => (hst1 (Set.mk_mem_prod (hΩ3s hz1).1 (hBall1 hz2))).2.2.2.2.2.2.2.2.1)
      (fun z ⟨hz1, hz2⟩ => (hst2 (Set.mk_mem_prod (hΩ3s hz1).2 (hBall2 hz2))).1)
      (fun z ⟨hz1, hz2⟩ => (hst1 (Set.mk_mem_prod (hΩ3s hz1).1 (hBall1 hz2))).2.2.2.2.2.2.2.2.2.1)
      hcPhi0_ne hPhi0Contact
      (Filter.eventually_of_mem hGood_fwd fun _ h => h.2.2.2.2.2.2.2.2.2.2)
      (Filter.eventually_of_mem hGood_inv fun _ h => h.2)
  -- 8. Unshift by `a_neg := (0, -q₀, 0)` / `a_pos := (0, q₀, 0)` and choose `rV, rZ, rTh > 0`!
  let a_neg : H2ContactPt := (0, fun j => -q₀ j, fun _ => 0)
  let a_pos : H2ContactPt := (0, q₀, fun _ => 0)
  have hAnegInv : ((-a_neg.1 - (a_neg.2.2 0 * a_neg.2.1 0 + a_neg.2.2 1 * a_neg.2.1 1),
      fun j => -a_neg.2.1 j, fun j => -a_neg.2.2 j) : H2ContactPt) = a_pos :=
    Prod.ext (by simp [a_neg, a_pos]) (Prod.ext (by ext j; simp [a_neg, a_pos]) (by ext j; simp [a_neg, a_pos]))
  have hAposInv : ((-a_pos.1 - (a_pos.2.2 0 * a_pos.2.1 0 + a_pos.2.2 1 * a_pos.2.1 1),
      fun j => -a_pos.2.1 j, fun j => -a_pos.2.2 j) : H2ContactPt) = a_neg :=
    Prod.ext (by simp [a_neg, a_pos]) (Prod.ext (by ext j; simp [a_neg, a_pos]) (by ext j; simp [a_neg, a_pos]))
  let Φ0_sym : H1PassivePointV1 k → F1PhasePt → F1PhasePt := fun p =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi0 p (p9ToH2Pt y))) (fun y => cPhi p (p9ToH2Pt y))
  let Φ0Inv_sym : H1PassivePointV1 k → F1PhasePt → F1PhasePt := fun p =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi0Inv p (p9ToH2Pt y))) (fun y => (cPhi p (Phi0Inv p (p9ToH2Pt y)))⁻¹)
  let phi_st : H1PassivePointV1 k → F1PhasePt → F1PhasePt := fun p pt => Φ0_sym p (h2ContactTransPhase a_neg pt)
  let phiInv_st : H1PassivePointV1 k → F1PhasePt → F1PhasePt := fun p z => h2ContactTransPhase a_pos (Φ0Inv_sym p z)
  let straight : H1PassivePointV1 k → F1ZSym → F1ZSym := fun p P => h2ContactTransOpLift a_neg (kOp p P)
  let straightInv : H1PassivePointV1 k → F1ZSym → F1ZSym := fun p Q => kInvOp p (h2ContactTransOpLift a_pos Q)
  obtain ⟨rVc, hrVc, hBallVc⟩ := Metric.isOpen_iff.mp hVopen q₀ hq0V
  let rV := min (r_inv / 2) rVc
  let rZ := r_inv / 2
  let rTh := r_inv / 2
  have hrV : 0 < rV := lt_min (half_pos hr_inv) hrVc
  have hrZ : 0 < rZ := half_pos hr_inv
  have hrTh : 0 < rTh := half_pos hr_inv
  let V_mod := Metric.ball q₀ rV
  let T_mod := h3Tube V_mod rZ rTh
  let U_src := h2ConicTube (Phi0 p₀ 0) r_src
  let U_tgt := h2ConicTube 0 r_tgt
  let U_rev := h2ConicTube (Phi0 p₀ 0) r_rev
  let U_inv_t := h2ConicTube 0 r_inv
  have hTmod_maps_Uinv : Set.MapsTo (h2ContactTransPhase a_neg) T_mod U_inv_t := by
    intro pt ⟨hp0, hqB, hz, h1, h2⟩
    refine ⟨by change (h2ContactTransPhase a_neg pt).2 0 ≠ 0; simp [a_neg, s33b1a_trans_phase_q0]; exact hp0, ?_⟩
    rw [sub_zero, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff]
    have hptEq : p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)) =
        (pt.1 0, ![pt.1 1 - q₀ 0, pt.1 2 - q₀ 1], ![pt.2 1 / pt.2 0, pt.2 2 / pt.2 0]) :=
      Prod.ext (by simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact])
        (Prod.ext (by ext j; fin_cases j <;> simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact, sub_eq_add_neg])
          (by ext j; fin_cases j <;> simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact]))
    rw [hptEq]
    refine ⟨lt_trans hz (half_lt_self hr_inv), ?_, ?_⟩
    · rw [pi_norm_lt_iff hr_inv]; intro j; fin_cases j
      · change ‖pt.1 1 - q₀ 0‖ < r_inv; rw [← dist_eq_norm]
        exact lt_trans (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q₀ 0) (Metric.mem_ball.mp hqB))
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_inv))
      · change ‖pt.1 2 - q₀ 1‖ < r_inv; rw [← dist_eq_norm]
        exact lt_trans (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q₀ 1) (Metric.mem_ball.mp hqB))
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_inv))
    · rw [pi_norm_lt_iff hr_inv]; intro j; fin_cases j
      · exact lt_trans h1 (half_lt_self hr_inv)
      · exact lt_trans h2 (half_lt_self hr_inv)
  have hTmod_maps_Utgt : Set.MapsTo (h2ContactTransPhase a_neg) T_mod U_tgt :=
    fun pt hpt => ⟨(hTmod_maps_Uinv hpt).1, lt_of_lt_of_le (hTmod_maps_Uinv hpt).2 hr_inv_le⟩
  have hUsrc_sub_Up : U_src ⊆ U_parent := fun q ⟨hq0, hlt⟩ =>
    hTubeParent ⟨hq0, lt_of_lt_of_le hlt (hr_src_le.trans (min_le_right _ _))⟩
  have hUrev_sub_Usrc : U_rev ⊆ U_src := fun q ⟨hq0, hlt⟩ => ⟨hq0, lt_of_lt_of_le hlt hr_rev_le⟩
  have hTransCancel : ∀ pt : F1PhasePt,
      h2ContactTransPhase a_pos (h2ContactTransPhase a_neg pt) = pt ∧
      h2ContactTransPhase a_neg (h2ContactTransPhase a_pos pt) = pt := fun pt =>
    ⟨Prod.ext (by ext j; fin_cases j <;> simp [a_pos, a_neg, s33b1a_trans_phase_q0])
      (by ext j; fin_cases j <;> simp [a_pos, a_neg, s33b1a_trans_phase_q0]),
     Prod.ext (by ext j; fin_cases j <;> simp [a_pos, a_neg, s33b1a_trans_phase_q0])
      (by ext j; fin_cases j <;> simp [a_pos, a_neg, s33b1a_trans_phase_q0])⟩
  have hΩ'2 : Ω' ⊆ Ω2 := fun p hp => (hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 (Metric.mem_ball_self hr0)))).1
  have hΩ'1 : Ω' ⊆ Ω1 := hΩ'2.trans hΩ2_1
  have hΦ0Sym_an : ∀ p ∈ Ω', AnalyticOnNhd ℂ (Φ0_sym p) U_tgt := fun p hp q hq => by
    have hBallQ : p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball (0 : H2ContactPt) r0 := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hq.2 hr_tgt_le
    have hG := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallQ))
    exact s33b1a_contactSymplect_an hq.1
      (hG.2.2.2.2.2.2.2.2.1.comp (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id))
      (hG.2.2.2.2.2.2.2.2.2.1.comp (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id))
      (hcJProp _ hG.2.2.2.2.2.2.2.1).1
  have hPhiInvSt_an : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) := by
    intro ⟨p, z⟩ ⟨hp, hz⟩
    have hBallZ : p9ToH2Pt (f1PhaseToContact z) ∈ Metric.ball (Phi0 p₀ 0) r0 := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le (lt_of_lt_of_le hz.2 hr_rev_le) hr_src_le
    have hG2 := hst2 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).2 (hBall2 hBallZ))
    have hImg := hMaps2 p hp hz
    have hBallImg : Phi0Inv p (p9ToH2Pt (f1PhaseToContact z)) ∈ Metric.ball (0 : H2ContactPt) r0 := by
      have hPC : f1PhaseToContact (Φ0Inv_sym p z) = h2ToP9Pt (Phi0Inv p (p9ToH2Pt (f1PhaseToContact z))) :=
        s33b1a_phaseToContact_contactToPhase _ hImg.1
      have hlt : ‖Phi0Inv p (p9ToH2Pt (f1PhaseToContact z)) - 0‖ < r_tgt := by have := hImg.2; rwa [hPC, s33b1a_p9ToH2_h2ToP9] at this
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hlt hr_tgt_le
    have hG1 := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallImg))
    have hcInvAn : AnalyticAt ℂ (fun x : H1PassivePointV1 k × H2ContactPt => (cPhi x.1 (Phi0Inv x.1 x.2))⁻¹)
        (p, p9ToH2Pt (f1PhaseToContact z)) :=
      (AnalyticAt.comp (g := fun y : H1PassivePointV1 k × H2ContactPt => cPhi y.1 y.2)
        (f := fun x : H1PassivePointV1 k × H2ContactPt => (x.1, Phi0Inv x.1 x.2))
        hG1.2.2.2.2.2.2.2.2.2.1 (analyticAt_fst.prod hG2.1)).inv (hcJProp _ hG1.2.2.2.2.2.2.2.1).1
    exact (s33b1a_trans_phase_an q₀ _).comp (f := fun x : H1PassivePointV1 k × F1PhasePt => Φ0Inv_sym x.1 x.2)
      (s33b1a_contactSymplect_joint_an (c := fun p' w => (cPhi p' (Phi0Inv p' w))⁻¹) hz.1 hG2.1 hcInvAn
        (inv_ne_zero (hcJProp _ hG1.2.2.2.2.2.2.2.1).1))
  -- Assemble all conclusions cleanly!
  refine ⟨Ω', rV, rZ, rTh, U_src, U_rev, phi_st, phiInv_st, straight, straightInv,
    hΩ'o, hp0Ω', hΩ'1.trans (fun _ h => h.1.1), fun p hp => hΩ1X p (hΩ'1 hp),
    hrV, (Metric.ball_subset_ball (min_le_right _ _)).trans hBallVc, hrZ, hrTh,
    s33b1a_conicTube_open _ _, s33b1a_conicTube_conic _ _, hUsrc_sub_Up,
    s33b1a_conicTube_open _ _, s33b1a_conicTube_conic _ _, hUrev_sub_Usrc, ?_, hPhiInvSt_an, ?_, ?_, ?_⟩
  · -- Joint analyticity of `phi_st` on `Ω' ×ˢ T_mod`
    intro ⟨p, pt⟩ ⟨hp, hpt⟩
    have hTr := hTmod_maps_Utgt hpt
    have hBallPt : p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)) ∈ Metric.ball (0 : H2ContactPt) r0 := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hTr.2 hr_tgt_le
    have hG := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallPt))
    have hSym := s33b1a_contactSymplect_joint_an hTr.1 hG.2.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.1
      (hcJProp _ hG.2.2.2.2.2.2.2.1).1
    exact hSym.comp (f := fun x : H1PassivePointV1 k × F1PhasePt => (x.1, h2ContactTransPhase a_neg x.2))
      (analyticAt_fst.prod (AnalyticAt.comp (f := fun x : H1PassivePointV1 k × F1PhasePt => x.2)
        (g := h2ContactTransPhase a_neg) (s33b1a_trans_phase_an _ pt) analyticAt_snd))
  · -- Fiberwise clauses for all `p ∈ Ω'`
    intro p hp
    have hPhiMaps : Set.MapsTo (phi_st p) T_mod U_rev := fun pt hpt => hMaps3 p hp (hTmod_maps_Uinv hpt)
    have hInvSym_lr : ∀ q ∈ U_tgt, Φ0Inv_sym p (Φ0_sym p q) = q := fun q hq => by
      have hBallQ : p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball (0 : H2ContactPt) r0 := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hq.2 hr_tgt_le
      have hG := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallQ))
      have hcNe := (hcJProp _ hG.2.2.2.2.2.2.2.1).1
      have hPC : f1PhaseToContact (Φ0_sym p q) = h2ToP9Pt (Phi0 p (p9ToH2Pt (f1PhaseToContact q))) :=
        s33b1a_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcNe) hq.1)
      have hInvC : Phi0Inv p (p9ToH2Pt (f1PhaseToContact (Φ0_sym p q))) = p9ToH2Pt (f1PhaseToContact q) := by
        rw [hPC, s33b1a_p9ToH2_h2ToP9]; exact hG.2.2.2.2.2.2.2.2.2.2
      simp only [Φ0Inv_sym, f1ContactSymplect, hInvC, s33b1a_h2ToP9_p9ToH2]
      have hP0 : (Φ0_sym p q).2 0 = (cPhi p (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := rfl
      rw [hP0, inv_inv, mul_inv_cancel_left₀ hcNe]
      exact Prod.ext (by ext j; fin_cases j <;> rfl)
        (by ext j; fin_cases j <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq.1])
    have hInvSym_rl : ∀ z ∈ U_rev, Φ0_sym p (Φ0Inv_sym p z) = z := fun z hz => by
      have hBallZ : p9ToH2Pt (f1PhaseToContact z) ∈ Metric.ball (Phi0 p₀ 0) r0 := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le (lt_of_lt_of_le hz.2 hr_rev_le) hr_src_le
      have hG2 := hst2 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).2 (hBall2 hBallZ))
      have hImg := hMaps2 p hp hz
      have hPC : f1PhaseToContact (Φ0Inv_sym p z) = h2ToP9Pt (Phi0Inv p (p9ToH2Pt (f1PhaseToContact z))) :=
        s33b1a_phaseToContact_contactToPhase _ hImg.1
      have hBallImg : Phi0Inv p (p9ToH2Pt (f1PhaseToContact z)) ∈ Metric.ball (0 : H2ContactPt) r0 := by
        have hlt : ‖Phi0Inv p (p9ToH2Pt (f1PhaseToContact z)) - 0‖ < r_tgt := by have := hImg.2; rwa [hPC, s33b1a_p9ToH2_h2ToP9] at this
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hlt hr_tgt_le
      have hG1 := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallImg))
      have hcNe := (hcJProp _ hG1.2.2.2.2.2.2.2.1).1
      have hFwdC : Phi0 p (p9ToH2Pt (f1PhaseToContact (Φ0Inv_sym p z))) = p9ToH2Pt (f1PhaseToContact z) := by
        rw [hPC, s33b1a_p9ToH2_h2ToP9]; exact hG2.2
      simp only [Φ0_sym, f1ContactSymplect, hFwdC, s33b1a_h2ToP9_p9ToH2]
      have hP0 : (Φ0Inv_sym p z).2 0 = cPhi p (Phi0Inv p (p9ToH2Pt (f1PhaseToContact z))) * z.2 0 := by
        simp [Φ0Inv_sym, f1ContactSymplect, f1ContactToPhase]
      rw [hP0, hPC, s33b1a_p9ToH2_h2ToP9, inv_mul_cancel_left₀ hcNe]
      exact Prod.ext (by ext j; fin_cases j <;> rfl)
        (by ext j; fin_cases j <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hz.1])
    have hSymHom : ∀ (Φc : P9Pt → P9Pt) (cc : P9Pt → ℂ) (q : F1PhasePt) (c' : ℂ), c' ≠ 0 →
        f1ContactSymplect Φc cc (q.1, c' • q.2) = ((f1ContactSymplect Φc cc q).1, c' • (f1ContactSymplect Φc cc q).2) := by
      intro Φc cc q c' hc'
      have hPC : f1PhaseToContact (q.1, c' • q.2) = f1PhaseToContact q := by
        ext j; fin_cases j <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc']
      exact Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hPC])
        (by ext j; fin_cases j <;> simp [f1ContactSymplect, f1ContactToPhase, hPC, Pi.smul_apply, smul_eq_mul] <;> ring)
    have hΦ0InvSym_cont : ContinuousOn (Φ0Inv_sym p) U_rev := by
      have hEq : Φ0Inv_sym p = fun z => h2ContactTransPhase a_neg (phiInv_st p z) := by
        ext z j <;> simp [phiInv_st, (hTransCancel _).2]
      rw [hEq]
      exact (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an _ pt).continuousAt).comp_continuousOn
        (fun z hz => ((hPhiInvSt_an (p, z) ⟨hp, hz⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    have hSheafSt : f1IsSheafLocalOpMap ((O p.1.1 p.1.2).UOp i) T_mod (straight p) (phi_st p) := by
      intro V1 V2 h1o h1c _ h2o h2c h2s hMap
      let V1' := V1 ∩ U_src
      have h1'o : IsOpen V1' := h1o.inter (s33b1a_conicTube_open _ _)
      have h1'c : f1IsConic V1' := fun z hz c' hc' => ⟨h1c z hz.1 c' hc', s33b1a_conicTube_conic _ _ z hz.2 c' hc'⟩
      have hComp := hB2a.2.2.2.2.1 V1' U_tgt V2 (kOp p) (h2ContactTransOpLift a_neg) (Φ0_sym p) (h2ContactTransPhase a_neg)
        (s33b1a_conicTube_open _ _) (s33b1a_conicTube_conic _ _) (hΦ0Sym_an p hp).continuousOn
        (fun q _ c' hc' => hSymHom _ _ q c' hc') (fun pt hpt => hTmod_maps_Utgt (h2s hpt))
        (fun A B hAo hAc hAs hBo hBc hBs hM => hSheaf1 p hp A B hAo hAc (hAs.trans Set.inter_subset_right) hBo hBc hBs hM)
        (s33b1a_trans_sheaf hH2f (fun j => -q₀ j) U_tgt V2 (fun _ h => h.1) (fun pt hpt => hTmod_maps_Utgt (h2s hpt)))
      have hLoc := hComp V1' V2 h1'o h1'c Subset.rfl h2o h2c Subset.rfl
        (fun pt hpt => ⟨hMap hpt, hUrev_sub_Usrc (hPhiMaps (h2s hpt))⟩)
      refine ⟨fun P Q hPQ => hLoc.1 P Q (fun d q hq => hPQ d q hq.1), hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1,
        fun m P hP => hLoc.2.2.2.2.1 m P (s33b1a_f1Z_mono h1'o h1'c Set.inter_subset_left hP),
        fun m n P Q hP hQ => hLoc.2.2.2.2.2.1 m n P Q
          (s33b1a_f1Z_mono h1'o h1'c Set.inter_subset_left hP) (s33b1a_f1Z_mono h1'o h1'c Set.inter_subset_left hQ),
        fun m P hP => hLoc.2.2.2.2.2.2 m P (s33b1a_f1Z_mono h1'o h1'c Set.inter_subset_left hP)⟩
    have hSheafInv : f1IsSheafLocalOpMap T_mod (U_rev ∩ phiInv_st p ⁻¹' T_mod) (straightInv p) (phiInv_st p) := by
      let D2 := h2ContactTransPhase a_pos ⁻¹' T_mod ∩ U_tgt
      have hD2o : IsOpen D2 := ((s33b1a_tube_open Metric.isOpen_ball).preimage
        (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt)).inter (s33b1a_conicTube_open _ _)
      have hD2c : f1IsConic D2 := fun q ⟨hqT, hqU⟩ c' hc' =>
        ⟨by rw [Set.mem_preimage, s33b1a_trans_phase_hom]; exact s33b1a_tube_conic _ _ _ _ hqT c' hc',
         s33b1a_conicTube_conic _ _ q hqU c' hc'⟩
      exact hB2a.2.2.2.2.1 T_mod D2 (U_rev ∩ phiInv_st p ⁻¹' T_mod)
        (h2ContactTransOpLift a_pos) (kInvOp p) (h2ContactTransPhase a_pos) (Φ0Inv_sym p) hD2o hD2c
        (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt).continuousOn
        (fun q _ c' hc' => s33b1a_trans_phase_hom q₀ q c')
        (fun z ⟨hzRev, hzT⟩ => ⟨hzT, hMaps2 p hp hzRev⟩)
        (s33b1a_trans_sheaf hH2f q₀ T_mod D2 (fun _ h => h.1) Set.inter_subset_left)
        (fun A B hAo hAc hAs hBo hBc hBs hM => hSheaf2 p hp A B hAo hAc (hAs.trans Set.inter_subset_right)
          hBo hBc (hBs.trans Set.inter_subset_left) hM)
    refine ⟨hPhiMaps, fun pt hpt => by simp [phi_st, phiInv_st, hInvSym_lr _ (hTmod_maps_Utgt hpt), (hTransCancel pt).1],
      fun z hz => by simp [phi_st, phiInv_st, (hTransCancel _).2, hInvSym_rl z hz],
      fun pt _ c' hc' => by dsimp only [phi_st, Φ0_sym]; rw [s33b1a_trans_phase_hom, hSymHom _ _ _ c' hc'],
      fun z _ c' hc' => by dsimp only [phiInv_st, Φ0Inv_sym]; rw [hSymHom _ _ _ c' hc', s33b1a_trans_phase_hom],
      fun pt hpt v => ?_, fun pt ⟨hptT, hptL⟩ => ?_, hSheafSt, hSheafInv, ?_, ?_⟩
    · -- Symplecticity of `phi_st p` at `pt ∈ T_mod`
      have hTr := hTmod_maps_Utgt hpt
      have hBallPt : p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)) ∈ Metric.ball (0 : H2ContactPt) r0 := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hTr.2 hr_tgt_le
      have hG := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallPt))
      have hFd : fderiv ℂ (phi_st p) pt v = fderiv ℂ (Φ0_sym p) (h2ContactTransPhase a_neg pt) v := by
        have hc := fderiv_comp pt (hΦ0Sym_an p hp _ hTr).differentiableAt (s33b1a_trans_phase_an _ pt).differentiableAt
        rw [s33b1a_trans_phase_fderiv] at hc
        exact congr_arg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) hc
      rw [hFd]
      have hSymp := s33b1a_contactSymplect_symp hTr.1
        (hG.2.2.2.2.2.2.2.2.1.comp (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id))
        (hG.2.2.2.2.2.2.2.2.2.1.comp (f := fun y : H2ContactPt => (p, y)) (analyticAt_const.prod analyticAt_id))
        (hcJProp _ hG.2.2.2.2.2.2.2.1).1 (hPhi0Contact p (hΩ'Sub hp) _ hBallPt) v
      have hP2 : (h2ContactTransPhase a_neg pt).2 = pt.2 := by simp [a_neg, s33b1a_trans_phase_q0]
      simpa [phi_st, hP2] using hSymp
    · -- Exact `h3Lambda0Set` readout at `pt ∈ T_mod ∩ h3Lambda0Set`
      let u : H3ModQ := h3BaseQ pt
      have hTr := hTmod_maps_Utgt hptT
      have hBallPt : p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)) ∈ Metric.ball (0 : H2ContactPt) r0 := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hTr.2 hr_tgt_le
      have hG := hst1 (Set.mk_mem_prod (hΩ3s (hΩ'Sub hp)).1 (hBall1 hBallPt))
      have hPt0 : p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)) = (0, u - q₀, 0) :=
        Prod.ext (by simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact, hptL.1])
          (Prod.ext (by ext j; fin_cases j <;> simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact, u, h3BaseQ, sub_eq_add_neg])
            (by ext j; fin_cases j <;> simp [a_neg, s33b1a_trans_phase_q0, p9ToH2Pt, f1PhaseToContact, hptL.2.1, hptL.2.2.1]))
      have hPhi0_sky : Phi0 p (0, u - q₀, 0) = p9ToH2Pt (Y (p, u)) := by
        have hCot : s33b1a_cotLift Q_sh p (0, u - q₀, 0) = (0, Q_new (p, u), 0) :=
          Prod.ext rfl (Prod.ext (by simp [s33b1a_cotLift, Q_sh, add_sub_cancel]) (by ext j; fin_cases j <;> simp [s33b1a_cotLift]))
        have hGrEq := hSkyEq p (hΩ'2 hp) u (by simpa [hPt0] using hG.2.1) (by simpa [hPt0] using hG.2.2.1)
          (by simpa [hPt0, Q_sh] using hG.2.2.2.1) (by simpa [hPt0, Q_sh] using hG.2.2.2.2.2.2.1)
        show J (s33b1a_graph f 1 p (s33b1a_cotLift Q_sh p (0, u - q₀, 0))) = p9ToH2Pt (Y (p, u))
        rw [hCot, hGrEq]; exact hJRight (hSubCold (p, u) ⟨hΩ'2 hp, by simpa [hPt0] using hG.2.1⟩).2
      refine ⟨(cPhi p (0, u - q₀, 0))⁻¹ * pt.2 0,
        mul_ne_zero (inv_ne_zero (by rw [← hPt0]; exact (hcJProp _ hG.2.2.2.2.2.2.2.1).1)) hptL.2.2.2, ?_⟩
      have hP0 : (h2ContactTransPhase a_neg pt).2 0 = pt.2 0 := by simp [a_neg, s33b1a_trans_phase_q0]
      change f1ContactToPhase (h2ToP9Pt (Phi0 p (p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt)))))
          ((cPhi p (p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_neg pt))))⁻¹ * (h2ContactTransPhase a_neg pt).2 0) = _
      rw [hPt0, hPhi0_sky, s33b1a_h2ToP9_p9ToH2, hP0, hΩ1Patch p (hΩ'1 hp)]
    · -- Left operator inverse on `V1 ⊆ U_rev ∩ phiInv_st p ⁻¹' T_mod`
      intro V1 h1o h1c h1s m P hP
      have h1Usrc : V1 ⊆ U_src := h1s.trans (Set.inter_subset_left.trans hUrev_sub_Usrc)
      let V2_t := h2ContactTransPhase a_pos ⁻¹' T_mod ∩ (U_tgt ∩ Φ0_sym p ⁻¹' V1)
      have hV2o : IsOpen V2_t := ((s33b1a_tube_open Metric.isOpen_ball).preimage
        (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt)).inter
        ((hΦ0Sym_an p hp).continuousOn.isOpen_inter_preimage (s33b1a_conicTube_open _ _) h1o)
      have hV2c : f1IsConic V2_t := fun q ⟨hqT, hqU, hqV⟩ c' hc' =>
        ⟨by rw [Set.mem_preimage, s33b1a_trans_phase_hom]; exact s33b1a_tube_conic _ _ _ _ hqT c' hc',
         s33b1a_conicTube_conic _ _ q hqU c' hc',
         by rw [Set.mem_preimage]; dsimp only [Φ0_sym]; rw [hSymHom _ _ q c' hc']; exact h1c _ hqV c' hc'⟩
      have hV2Sub : V2_t ⊆ U_tgt := fun _ h => h.2.1
      have hMapF : Set.MapsTo (Φ0_sym p) V2_t V1 := fun _ h => h.2.2
      have hMapB : Set.MapsTo (Φ0Inv_sym p) V1 V2_t := fun z hz =>
        ⟨(h1s hz).2, hMaps2 p hp (h1s hz).1, by rw [Set.mem_preimage, hInvSym_rl z (h1s hz).1]; exact hz⟩
      have hKAn : f1ZIsAnalytic m V2_t (kOp p P) :=
        ((hSheaf1 p hp V1 V2_t h1o h1c h1Usrc hV2o hV2c hV2Sub hMapF).2.2.2.2.1 m P hP).1
      have hTrInv : f1ZEqOn V2_t (h2ContactTransOpLift a_pos (h2ContactTransOpLift a_neg (kOp p P))) (kOp p P) := by
        have h := ((hH2f.1 a_neg).2.2.2.2.2 V2_t hV2o hV2c (hV2Sub.trans (fun _ h => h.1))).2.2.2.2.1 m (kOp p P) hKAn
        rwa [hAnegInv] at h
      have hStep1 := (hSheaf2 p hp V2_t V1 hV2o hV2c hV2Sub h1o h1c (h1s.trans Set.inter_subset_left) hMapB).1 _ _ hTrInv
      have hStep2 := hInv1 p hp V1 V2_t V1 h1o h1c h1Usrc hV2o hV2c hV2Sub h1o h1c (h1s.trans Set.inter_subset_left)
        Subset.rfl hMapF hMapB m P hP
      exact fun d z hz => (hStep1 d z hz).trans (hStep2 d z hz)
    · -- Right operator inverse on `V2 ⊆ T_mod`
      intro V2 h2o h2c h2s m Q hQ
      let V_t := h2ContactTransPhase a_pos ⁻¹' V2
      have hVto : IsOpen V_t := h2o.preimage (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt)
      have hVtc : f1IsConic V_t := fun q hq c' hc' => by rw [Set.mem_preimage, s33b1a_trans_phase_hom]; exact h2c _ hq c' hc'
      have hVtInv : V_t ⊆ U_inv_t := fun q hq => by
        have h1 := hTmod_maps_Uinv (h2s hq); rwa [(hTransCancel q).2] at h1
      have hVtTgt : V_t ⊆ U_tgt := fun q hq => ⟨(hVtInv hq).1, lt_of_lt_of_le (hVtInv hq).2 hr_inv_le⟩
      let V_rev := U_rev ∩ Φ0Inv_sym p ⁻¹' V_t
      have hVro : IsOpen V_rev := hΦ0InvSym_cont.isOpen_inter_preimage (s33b1a_conicTube_open _ _) hVto
      have hVrc : f1IsConic V_rev := fun z ⟨hzR, hzT⟩ c' hc' =>
        ⟨s33b1a_conicTube_conic _ _ z hzR c' hc', by rw [Set.mem_preimage]; dsimp only [Φ0Inv_sym]; rw [hSymHom _ _ z c' hc']; exact hVtc _ hzT c' hc'⟩
      have hMapB : Set.MapsTo (Φ0Inv_sym p) V_rev V_t := fun _ h => h.2
      have hMapF : Set.MapsTo (Φ0_sym p) V_t V_rev := fun q hq =>
        ⟨hMaps3 p hp (hVtInv hq), by rw [Set.mem_preimage, hInvSym_lr q (hVtTgt hq)]; exact hq⟩
      have hTrApos := (hH2f.1 a_pos).2.2.2.2.2 V2 h2o h2c (h2s.trans (fun _ h => h.1))
      have hQ'An : f1ZIsAnalytic m V_t (h2ContactTransOpLift a_pos Q) := (hTrApos.2.2.2.1.2.2.2.2.1 m Q hQ).1
      have hTrInv : f1ZEqOn V2 (h2ContactTransOpLift a_neg (h2ContactTransOpLift a_pos Q)) Q := by
        have h := hTrApos.2.2.2.2.1 m Q hQ; rwa [hAposInv] at h
      have hKInv := hInv2 p hp V_t V_rev V_t hVto hVtc hVtTgt hVro hVrc Set.inter_subset_left hVto hVtc hVtInv
        Subset.rfl hMapB hMapF m _ hQ'An
      have hStep1 := (s33b1a_trans_sheaf hH2f (fun j => -q₀ j) V_t V2 (hVtTgt.trans (fun _ h => h.1))
        (fun pt hpt => by rw [Set.mem_preimage, (hTransCancel pt).1]; exact hpt) V_t V2 hVto hVtc Subset.rfl h2o h2c Subset.rfl
        (fun pt hpt => by rw [Set.mem_preimage, (hTransCancel pt).1]; exact hpt)).1 _ _ hKInv
      exact fun d z hz => (hStep1 d z hz).trans (hTrInv d z hz)
  · -- Forward `f4FamilyIsAnalytic` preservation
    intro V_src V_tgt m P h1o h1c _ h2o h2c h2s hMap hP
    let V_src' := V_src ∩ U_src
    let V_tgt' := h2ContactTransPhase a_pos ⁻¹' V_tgt
    have h1'o : IsOpen V_src' := h1o.inter (s33b1a_conicTube_open _ _)
    have h1'c : f1IsConic V_src' := fun z hz c' hc' => ⟨h1c z hz.1 c' hc', s33b1a_conicTube_conic _ _ z hz.2 c' hc'⟩
    have h2'o : IsOpen V_tgt' := h2o.preimage (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt)
    have h2'c : f1IsConic V_tgt' := fun q hq c' hc' => by rw [Set.mem_preimage, s33b1a_trans_phase_hom]; exact h2c _ hq c' hc'
    have h2'Sub : V_tgt' ⊆ U_tgt := fun q hq => by have h1 := hTmod_maps_Utgt (h2s hq); rwa [(hTransCancel q).2] at h1
    have hK := hFam1 V_src' V_tgt' m P h1'o h1'c Set.inter_subset_right h2'o h2'c h2'Sub
      (fun p hp q hq => ⟨by have := hMap p hp (show h2ContactTransPhase a_pos q ∈ V_tgt from hq); simpa [phi_st, (hTransCancel q).2] using this,
                         hMaps1 p hp (h2'Sub hq)⟩)
      (s33b1a_family_mono h1'o h1'c Set.inter_subset_left hP)
    exact s33b1a_trans_family_an (fun j => -q₀ j) h2o h2c
      (fun pt hpt => by rw [Set.mem_preimage, (hTransCancel pt).1]; exact hpt) hK
  · -- Inverse `f4FamilyIsAnalytic` preservation
    intro V_tgt V_rev m Q h1o h1c h1s h2o h2c h2s hMap hQ
    let V_tgt' := h2ContactTransPhase a_pos ⁻¹' V_tgt
    have h1'o : IsOpen V_tgt' := h1o.preimage (continuous_iff_continuousAt.mpr fun pt => (s33b1a_trans_phase_an q₀ pt).continuousAt)
    have h1'c : f1IsConic V_tgt' := fun q hq c' hc' => by rw [Set.mem_preimage, s33b1a_trans_phase_hom]; exact h1c _ hq c' hc'
    have h1'Sub : V_tgt' ⊆ U_tgt := fun q hq => by have h1 := hTmod_maps_Utgt (h1s hq); rwa [(hTransCancel q).2] at h1
    exact hFam2 V_tgt' V_rev m _ h1'o h1'c h1'Sub h2o h2c h2s
      (fun p hp z hz => hMap p hp hz) (s33b1a_trans_family_an q₀ h1'o h1'c (fun _ h => h) hQ)

/- Adapt the tube restrictions and coordinate estimates of H.4c2d to the
full parameter space and arbitrary centres in smaller angular windows. -/
private lemma m912_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma m912_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma m912_f4Family_coordY {k : ℕ} (Ω : Set (H1PassivePointV1 k)) (U : Set F1PhasePt)
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ : H1PassivePointV1 k => f1ZCoordY l) := by
  let projQ : (H1PassivePointV1 k × F1PhasePt) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (H1PassivePointV1 k) F1PhasePt)
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ m hm _ _ => by simp [f1ZCoordY, f1OfDrop, show ¬(m ≤ 0) by omega], fun r => ⟨?_, ?_⟩⟩,
    fun S K _ _ hKq _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr; intro x _
      convert projQ.analyticAt x using 1
      ext u; simp [projQ, f1ZCoordY, f1OfDrop, f1DropQ0]
    · intro x _; convert analyticAt_const (v := (0 : ℂ)) using 1
      ext u; simp [f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · intro _ _ q _ c _
    by_cases hr : r = 0
    · subst hr; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · obtain ⟨M, hM⟩ := (hKq.image (continuous_norm.comp ((continuous_apply l).comp continuous_fst))).bddAbove
    refine ⟨max M 1, 1, by positivity, one_pos, fun _ _ => ⟨by positivity, one_pos, fun r q hq => ?_⟩⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 l‖ ≤ M := hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using le_trans hle (le_max_left M 1)
    · simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]

private lemma m912_h1ChosenStraightening_shrink {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {qBase q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hSt : H1ChosenStraighteningV1 O x i qBase V0 rZ0 rTh0 phi_st straight iso isoInv)
    (hVo : IsOpen V) (hVpc : IsPreconnected V) (hq0 : (![q0.1, q0.2] : H3ModQ) ∈ V)
    (hVsub : V ⊆ V0) (hrZ : 0 < rZ) (hrZle : rZ ≤ rZ0) (hrTh : 0 < rTh) (hrThle : rTh ≤ rTh0) :
    H1ChosenStraighteningV1 O x i q0 V rZ rTh phi_st straight iso isoInv := by
  have hTsub := m912_h3Tube_mono hVsub hrZle hrThle
  refine ⟨hVo, hVpc, hq0, hrZ, hrTh,
    fun q hq t ht => hSt.2.2.2.2.2.1 q (hVsub hq) t ht,
    hSt.2.2.2.2.2.2.1.mono hTsub,
    fun pt hpt => hSt.2.2.2.2.2.2.2.1 (hTsub hpt),
    fun pt hpt c hc => hSt.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) c hc,
    fun pt hpt v => hSt.2.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) v,
    fun pt ⟨hpt, hlam⟩ => hSt.2.2.2.2.2.2.2.2.2.2.1 pt ⟨hTsub hpt, hlam⟩,
    m912_sheaf_restrict hSt.2.2.2.2.2.2.2.2.2.2.2.1 Subset.rfl hTsub,
    fun V' hV'o hV's => ?_⟩
  have hLoc := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o (hV's.trans hVsub)
  exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, hLoc.2.2.2.2.1,
    fun U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le =>
      hLoc.2.2.2.2.2 U' rZ' rTh' hrZ' (hrZ'le.trans hrZle) hrTh' (hrTh'le.trans hrThle)⟩

set_option maxHeartbeats 800000 in
/-- Straighten the given fibres using the same original graded frame on
every subchart. Only the fixed coordinate images are needed to obtain
joint transport of all operator families on the smaller domains. -/
theorem S_9_12_local_module_chart_v1_projective_v1_v1
    (hRead : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hCent : T_h_4c2c_actual_independent_sky_central_graph_v1)
    (hInv : T_6_3_compact_parameter_inverse)
    (hQuant : T_h_4a_sheaf_contact_quant_v1)
    (hH2f : T_h_2_contact_factor_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hStM : T_h_4c2d_lorentz_family_sky_straight_mod_v1)
    (hSub : T_h_4c2d_lorentz_family_subchart_quant_v1) :
    T_9_12_local_module_chart_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F c p₀ q₀ Ω_in U_parent
    i σ₀ hRecenter hp0X hq0V hΩo hp0Ω hΩSky hUpo hUpc hUpSub hUpMem
  obtain ⟨Ω, rV, rZ, rTh, U_src, U_rev, phi_st, phiInv_st, straight, straightInv,
    hΩO, hΩ0, hΩin, hXmem, hrV, hVsub, hrZ, hrTh, _, _, hSrc, hUrevO, hUrevC, hRev,
    hPhiAn, hPhiInvAn, hFib, hFam, _⟩ :=
    localSkyStraightening hRead hCent hInv hQuant hH2f hB2a F c p₀ q₀ Ω_in U_parent hRecenter hp0X hq0V
      hΩo hp0Ω hΩSky hUpo hUpc hUpSub hUpMem
  have hUrevSub : ∀ p ∈ Ω, U_rev ⊆ (O p.1.1 p.1.2).UOp i :=
    fun p hp => hRev.trans (hSrc.trans (hUpSub p (hΩin hp)))
  have hFibre : ∀ p ∈ Ω, IsIndependentOperatorObjectV2 (L p.1.1 p.1.2) (O p.1.1 p.1.2) :=
    fun p hp => F.base.fibre p.1 (F.param_subset (F.skyParent_subset (hΩSky (hΩin hp))).2.1)
  -- Match both module directions against the prescribed standard on the original angle.
  have hPerP : ∀ p : H1PassivePointV1 k, ∃ iso_p isoInv_p : OpModSec → OpModSec,
      p ∈ Ω →
        H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q₀ 0, q₀ 1)
          (Metric.ball q₀ rV) rZ rTh (phi_st p) (straight p) iso_p isoInv_p ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (iso_p v) pt.1 pt.2 =
                opModPrincipal 0 (F.base.rootAtlas.standard c p v) pt.1 pt.2) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (F.base.rootAtlas.standard c p (isoInv_p w)) pt.1 pt.2 =
                opModPrincipal 0 w pt.1 pt.2) := fun p => by
    by_cases hp : p ∈ Ω
    · have hFp := hFib p hp
      have hT0o := s33b1a_tube_open (rZ := rZ) (rTh := rTh) (Metric.isOpen_ball (x := q₀) (ε := rV))
      let T0 := h3Tube (Metric.ball q₀ rV) rZ rTh
      let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T0
      have hPhiP : AnalyticOnNhd ℂ (phi_st p) T0 := fun q hq =>
        AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phi_st x.1 x.2)
          (f := fun q : F1PhasePt => (p, q)) (hPhiAn (p, q) ⟨hp, hq⟩) (analyticAt_const.prod analyticAt_id)
      have hPhiInvP : AnalyticOnNhd ℂ (phiInv_st p) U_rev := fun z hz =>
        AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2)
          (f := fun z : F1PhasePt => (p, z)) (hPhiInvAn (p, z) ⟨hp, hz⟩) (analyticAt_const.prod analyticAt_id)
      have hUstO : IsOpen U_st_p := hPhiInvP.continuousOn.isOpen_inter_preimage hUrevO hT0o
      have hUstC : f1IsConic U_st_p := fun z ⟨hz1, hz2⟩ c' hc' =>
        ⟨hUrevC z hz1 c' hc', by
          simp only [Set.mem_preimage, hFp.2.2.2.2.1 z hz1 c' hc']
          exact s33b1a_tube_conic _ _ _ _ hz2 c' hc'⟩
      obtain ⟨q_c, rZ_c, rTh_c, phi_c, st_c, inv_c, hStC⟩ := F.base.atlas_standard c p (hXmem p hp)
      have hOp := hFibre p hp
      have hq0Eq : (![q₀ 0, q₀ 1] : H3ModQ) = q₀ := funext fun l => by fin_cases l <;> rfl
      obtain ⟨iso_p, isoInv_p, hSt0, hM1, hM2⟩ := hStM.1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c)
        (fun j => (hOp.2.2.2.2.1 j).1)
        (F.base.locally_standard p (F.base.rootParent_inside c (hXmem p hp)))
        q_c (F.base.rootAtlas.V c) rZ_c rTh_c phi_c st_c (F.base.rootAtlas.standard c p) inv_c hStC
        (q₀ 0, q₀ 1) (Metric.ball q₀ rV) rZ rTh U_st_p (phi_st p) (phiInv_st p) (straight p) (straightInv p)
        Metric.isOpen_ball (convex_ball q₀ rV).isPreconnected (hq0Eq.symm ▸ Metric.mem_ball_self hrV) hVsub
        hrZ hrTh hUstO hUstC (Set.inter_subset_left.trans (hUrevSub p hp)) hPhiP
        (hPhiInvP.mono Set.inter_subset_left)
        (fun q hq => ⟨hFp.1 hq, by simp only [Set.mem_preimage, hFp.2.1 q hq]; exact hq⟩)
        (fun z hz => hz.2) hFp.2.1 (fun z hz => hFp.2.2.1 z hz.1) hFp.2.2.2.1
        (fun z hz => hFp.2.2.2.2.1 z hz.1) hFp.2.2.2.2.2.1 hFp.2.2.2.2.2.2.1
        hFp.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.2
      exact ⟨iso_p, isoInv_p, fun _ => ⟨hSt0, hM1, hM2⟩⟩
    · exact ⟨id, id, fun h => (hp h).elim⟩
  choose iso isoInv hRes using hPerP
  -- Joint operator transport in both directions on arbitrary open subdomains.
  let T0 := h3Tube (Metric.ball q₀ rV) rZ rTh
  have hTo : IsOpen T0 := s33b1a_tube_open Metric.isOpen_ball
  have hTc : f1IsConic T0 := s33b1a_tube_conic _ _ _
  have hUrevSector : U_rev ⊆ f1ConicSector :=
    (hUrevSub p₀ hΩ0).trans ((hFibre p₀ hΩ0).2.2.2.2.1 i).1
  have hSubQ := hSub Ω U_rev T0 phi_st phiInv_st straight straightInv
    hΩO hUrevO hUrevC hUrevSector hTo hTc (fun _ h => h.1) hPhiAn hPhiInvAn
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩ := hFib p hp
      exact ⟨h1, h2, h3, h4, h5, h6, m912_sheaf_restrict h8 (hUrevSub p hp) Subset.rfl,
        h9, h10, h11⟩)
    (fun l => hFam U_rev T0 0 (fun _ => f1ZCoordY l) hUrevO hUrevC hUrevSub
      hTo hTc Subset.rfl (fun p hp => (hFib p hp).1)
      (m912_f4Family_coordY Ω U_rev hΩO hUrevO hUrevC l))
  refine ⟨⟨Ω, rV, rZ, rTh, U_rev, phi_st, phiInv_st, straight, straightInv, iso, isoInv,
    hΩO, hΩ0, hΩin, hΩin.trans hΩSky, fun {_} hp => hXmem _ hp,
    hrV, hVsub, hrZ, hrTh, hUrevO, hUrevC, hRev.trans hSrc, hUrevSub, hPhiAn, hPhiInvAn,
    fun p hp => (hFib p hp).1, fun p hp => (hFib p hp).2.2.1,
    fun p hp => (hFib p hp).2.2.2.2.1, fun p hp => (hRes p hp).1, ?_, ?_,
    fun p hp => (hRes p hp).2.1, fun p hp => (hRes p hp).2.2, hSubQ.1, hSubQ.2⟩⟩
  · intro p hp W q z h hWo hWp hq hWs hz hzle hh hhle
    have hqEq : (![q 0,q 1] : H3ModQ) = q := funext fun l => by fin_cases l <;> rfl
    exact m912_h1ChosenStraightening_shrink (hRes p hp).1 hWo hWp
      (hqEq.symm ▸ hq) hWs hz hzle hh hhle
  · intro p hp W z h hWo hWs _ hzle _ hhle
    obtain ⟨h1, h2, h3, _, h5, _, _, h8, h9, h10, h11⟩ := hFib p hp
    let T := h3Tube W z h
    let R := U_rev ∩ phiInv_st p ⁻¹' T
    have hTs : T ⊆ T0 := m912_h3Tube_mono hWs hzle hhle
    have hRs : R ⊆ U_rev ∩ phiInv_st p ⁻¹' T0 := fun _ hu => ⟨hu.1, hTs hu.2⟩
    have hInvP : AnalyticOnNhd ℂ (phiInv_st p) U_rev := fun w hw =>
      AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2)
        (f := fun w : F1PhasePt => (p, w)) (hPhiInvAn (p, w) ⟨hp, hw⟩)
        (analyticAt_const.prod analyticAt_id)
    have hRo : IsOpen R :=
      hInvP.continuousOn.isOpen_inter_preimage hUrevO (s33b1a_tube_open (rZ := z) (rTh := h) hWo)
    have hRc : f1IsConic R := fun u ⟨hu, huT⟩ t ht =>
      ⟨hUrevC u hu t ht, by
        rw [Set.mem_preimage, h5 u hu t ht]
        exact s33b1a_tube_conic _ _ _ _ huT t ht⟩
    let P : H1ChosenStraighteningPhaseInverseV1 W z h (phi_st p) :=
      ⟨R, phiInv_st p, hRo, hRc, hInvP.mono Set.inter_subset_left,
       fun u hu => ⟨h1 (hTs hu), by rw [Set.mem_preimage, h2 u (hTs hu)]; exact hu⟩,
       fun _ hu => hu.2, fun u hu => h2 u (hTs hu), fun u hu => h3 u hu.1,
       fun u hu => h5 u hu.1⟩
    let A : H1ChosenStraighteningOperatorInverseV1 P (straight p) :=
      ⟨straightInv p, m912_sheaf_restrict h8 (Set.inter_subset_left.trans (hUrevSub p hp)) hTs,
       m912_sheaf_restrict h9 hTs hRs,
       fun U' hUo hUc hUs => h10 U' hUo hUc (hUs.trans hRs),
       fun W' hWo' hWc' hWs' => h11 W' hWo' hWc' (hWs'.trans hTs)⟩
    exact ⟨P, rfl, rfl, A, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
