module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix


private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private theorem contact_phase_inverse (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

private theorem p9_contact_contact_inverse (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma contact_linear_equiv :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := p9_contact_contact_inverse
      right_inv := contact_contact_inverse
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv,fun _ => rfl,fun _ => rfl⟩

private lemma alpha_coordinates (y v : P9Pt) :
    h2Alpha (p9ToH2Pt y) (p9ToH2Pt v) = p81ContactForm y v := by
  simp [h2Alpha,p9ToH2Pt,p81ContactForm]

private theorem two_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun w => (![f w,g w] : H3ModQ)) x := by
  have he : (fun w => (![f w,g w] : H3ModQ)) =
      fun w => f w • Pi.single 0 1 + g w • Pi.single 1 1 := by
    funext w k
    fin_cases k <;> simp
  rw [he]
  exact (hf.smul analyticAt_const).add (hg.smul analyticAt_const)

private theorem product_ball_at {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {x : E} {y : F} {D : Set (E × F)} (hD : D ∈ 𝓝 (x,y)) :
    ∃ r > 0, ball x r ×ˢ ball y r ⊆ D := by
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp hD
  exact ⟨r,hr,fun p hp => hrD (by rw [← ball_prod_same]; exact hp)⟩

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem old_contact_edge (hOsgood : T_holo_osgood) {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let C := h2ToP9Pt ⁻¹' O.OY i j
    IsOpen C ∧ AnalyticOnNhd ℂ g C ∧ AnalyticOnNhd ℂ c C ∧
      ∀ y ∈ C, c y ≠ 0 ∧ ∀ v, h2Alpha (g y) (fderiv ℂ g y v) = c y * h2Alpha y v := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hAlpha := hO.2.2.2.1
  obtain ⟨L,hL,hL'⟩ := contact_linear_equiv
  let M := (L : P9Pt →L[ℂ] H2ContactPt)
  let N := (L.symm : H2ContactPt →L[ℂ] P9Pt)
  have hΦa : AnalyticOnNhd ℂ (O.phiY i j) (O.OY i j) := by
    have hc (k : Fin 5) : AnalyticOnNhd ℂ (fun x => O.phiY i j x k) (O.OY i j) := by
      let proj : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj k
      have hd : DifferentiableOn ℂ proj univ := proj.differentiable.differentiableOn
      exact hOsgood P9Pt _ _ (hAt.2.1 i j).1
        (hd.comp (hAt.2.2.2.1 i j) (fun _ _ => mem_univ _))
    intro x hx
    have he : O.phiY i j = fun z =>
        ![O.phiY i j z 0,O.phiY i j z 1,O.phiY i j z 2,O.phiY i j z 3,O.phiY i j z 4] := by
      funext z k
      fin_cases k <;> rfl
    rw [he]
    exact h4s_analyticAt_fin5 (hc 0 x hx) (hc 1 x hx) (hc 2 x hx) (hc 3 x hx) (hc 4 x hx)
  have hcA : AnalyticOnNhd ℂ (O.cY i j) (O.OY i j) :=
    hOsgood P9Pt _ _ (hAt.2.1 i j).1 (hCon.1.1 i j)
  have hMN : (M : P9Pt → H2ContactPt) = p9ToH2Pt := funext hL
  have hNM : (N : H2ContactPt → P9Pt) = h2ToP9Pt := funext hL'
  change IsOpen (h2ToP9Pt ⁻¹' O.OY i j) ∧ _
  rw [← hMN, ← hNM]
  refine ⟨(hAt.2.1 i j).1.preimage N.continuous,?_,?_,?_⟩
  · intro y hy
    exact (M.analyticAt _).comp ((hΦa _ hy).comp (N.analyticAt y))
  · intro y hy
    exact (hcA _ hy).comp (N.analyticAt y)
  · intro y hy
    have hy' : O.phiY i j (N y) ∈ O.OY j i := hAt.2.2.2.2.1 i j hy
    have hmult := hCon.1.2.2 i j i (N y) hy hy'
    rw [hCon.1.2.1 i (N y) ((hAt.2.1 i j).2 hy)] at hmult
    refine ⟨?_,?_⟩
    · intro hz
      change O.cY i j (N y) = 0 at hz
      rw [hz,mul_zero] at hmult
      exact zero_ne_one hmult
    intro v
    have hPhiD := M.hasFDerivAt.comp y
      ((hΦa _ hy).differentiableAt.hasFDerivAt.comp y N.hasFDerivAt)
    have hform := hCon.2.2.2.2 i j (N y) hy (N v)
    rw [hAlpha j _ ((hAt.2.1 j i).2 hy'), hAlpha i _ ((hAt.2.1 i j).2 hy)] at hform
    rw [show fderiv ℂ (fun w => M (O.phiY i j (N w))) y = _ from hPhiD.fderiv]
    change h2Alpha (M (O.phiY i j (N y))) (M (fderiv ℂ (O.phiY i j) (N y) (N v))) =
      O.cY i j (N y) * h2Alpha y v
    have hConv (x w : P9Pt) : h2Alpha (M x) (M w) = p81ContactForm x w := by
      simpa only [hMN] using alpha_coordinates x w
    have hInv (x w : H2ContactPt) : h2Alpha x w = p81ContactForm (N x) (N w) := by
      simpa only [M,N,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] using hConv (N x) (N w)
    rw [hConv,hInv]
    exact hform

variable {ι : Type} {O : IndependentOperatorTuple ι}
  {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}

private theorem point_center (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) :
    G.point x₀ u₀ = 0 := by
  unfold H4CentralLabelledSkyGraphV1.point
  rw [← G.at_center]
  exact G.left_inv G.contact_center_new

private def graph (f : MPt × H3ModQ → ℂ) (x : MPt) (q : H3ModQ) : H2ContactPt :=
  (f (x,q),q,fun k => -(fderiv ℂ (fun w => f (x,w)) q (Pi.single k 1)))

private def contractedGraph (F : ℂ × MPt × H3ModQ → ℂ) (a : ℂ) (μ : MPt) (q : H3ModQ) : H2ContactPt :=
  (F (a,μ,q),q,fun k => -h4ContractionAngularV1 F k (a,μ,q))

private theorem fibre_angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × H3ModQ → ℂ} {x : E} {q v : H3ModQ} (hf : AnalyticAt ℂ f (x,q)) :
    fderiv ℂ (fun w => f (x,w)) q v = fderiv ℂ f (x,q) (0,v) := by
  have hd : HasFDerivAt (fun w : H3ModQ => (x,w))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ H3ModQ)) q :=
    (hasFDerivAt_const x q).prodMk (hasFDerivAt_id q)
  exact congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v)
    (hf.differentiableAt.hasFDerivAt.comp q hd).fderiv

private theorem graph_analytic {f : MPt × H3ModQ → ℂ} {p : MPt × H3ModQ}
    (hf : AnalyticAt ℂ f p) : AnalyticAt ℂ (fun w : MPt × H3ModQ => graph f w.1 w.2) p := by
  have hAngular (k : Fin 2) : AnalyticAt ℂ
      (fun w : MPt × H3ModQ => -(fderiv ℂ f w (0,Pi.single k 1))) p :=
    (analyticAt_directional hf _).neg
  have he : (fun w : MPt × H3ModQ => (graph f w.1 w.2).2.2) =ᶠ[𝓝 p]
      fun w => ![-(fderiv ℂ f w (0,Pi.single 0 1)), -(fderiv ℂ f w (0,Pi.single 1 1))] := by
    filter_upwards [hf.eventually_analyticAt] with w hw
    funext k
    fin_cases k
    · exact congrArg Neg.neg (fibre_angular (x := w.1) (q := w.2) hw)
    · exact congrArg Neg.neg (fibre_angular (x := w.1) (q := w.2) hw)
  exact hf.prod (analyticAt_snd.prod ((two_coordinates (hAngular 0) (hAngular 1)).congr he.symm))

private theorem contraction_map (x₀ : MPt) (p : ℂ × MPt × H3ModQ) :
    AnalyticAt ℂ (fun w : ℂ × MPt × H3ModQ => (x₀ + w.1 • w.2.1,w.2.2)) p :=
  (analyticAt_const.add (analyticAt_fst.smul (analyticAt_fst.comp analyticAt_snd))).prod
    (analyticAt_snd.comp analyticAt_snd)

private theorem time_slice_angular {F : ℂ × MPt × H3ModQ → ℂ}
    {a : ℂ} {μ : MPt} {q v : H3ModQ} (hF : AnalyticAt ℂ F (a,μ,q)) :
    fderiv ℂ (fun w => F (a,μ,w)) q v = fderiv ℂ F (a,μ,q) (0,0,v) := by
  have hd : HasFDerivAt (fun w : H3ModQ => (a,μ,w))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ H3ModQ))) q :=
    (hasFDerivAt_const a q).prodMk ((hasFDerivAt_const μ q).prodMk (hasFDerivAt_id q))
  exact congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v)
    (hF.differentiableAt.hasFDerivAt.comp q hd).fderiv

private theorem contracted_graph_eq (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    {a : ℂ} {μ : MPt} {q : H3ModQ} (hF : AnalyticAt ℂ G.contracted (a,μ,q)) :
    contractedGraph G.contracted a μ q = graph G.f (x₀+a • μ) q := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))
  exact congrArg Neg.neg (time_slice_angular (v := Pi.single k 1) hF).symm

private theorem fixed_label_point_analytic (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    {x : MPt} {u : H3ModQ} (hx : x ∈ G.W) (hu : u ∈ G.VOld)
    (hq : (G.point x u).2.1 ∈ G.VNew) :
    AnalyticAt ℂ (fun w : MPt × H3ModQ => G.point w.1 w.2) (x,u) := by
  let Q := fun w : MPt × H3ModQ => (G.point w.1 w.2).2.1
  have hQ : AnalyticAt ℂ Q (x,u) := G.angle_analytic _ ⟨hx,hu⟩
  have hGraph := (graph_analytic (G.f_analytic (x,Q (x,u)) ⟨hx,hq⟩)).comp
    (f := fun w : MPt × H3ModQ => (w.1,Q w)) (analyticAt_fst.prod hQ)
  apply hGraph.congr
  filter_upwards [(G.open_W.prod G.open_old).mem_nhds (show (x,u) ∈ G.W ×ˢ G.VOld from ⟨hx,hu⟩),
    hQ.continuousAt.preimage_mem_nhds (G.open_new.mem_nhds hq)] with w hw hwq
  exact (G.graph_inv w.1 hw.1 w.2 hw.2 hwq).2.symm

private theorem label_velocity {F : ℂ × MPt × H3ModQ → ℂ} {a : ℂ} {μ : MPt}
    {Q : ℂ → H3ModQ} (hQ : AnalyticAt ℂ Q a) (hF : AnalyticAt ℂ F (a,μ,Q a)) :
    let γ := fun s => contractedGraph F s μ (Q s)
    AnalyticAt ℂ γ a ∧
      h2Alpha (γ a) (fderiv ℂ γ a 1) = h4ContractionSpeedV1 F (a,μ,Q a) := by
  let J : ℂ → ℂ × MPt × H3ModQ := fun s => (s,μ,Q s)
  have hJ : AnalyticAt ℂ J a := analyticAt_id.prod (analyticAt_const.prod hQ)
  have hZ : AnalyticAt ℂ (fun s => F (J s)) a := AnalyticAt.comp (f := J) (g := F) hF hJ
  have hp (k : Fin 2) : AnalyticAt ℂ (fun s => -h4ContractionAngularV1 F k (J s)) a :=
    AnalyticAt.comp (f := J) (g := fun w => -h4ContractionAngularV1 F k w)
      ((analyticAt_directional hF (0,0,Pi.single k 1)).neg) hJ
  have he : (fun s => (![ -h4ContractionAngularV1 F 0 (J s),
      -h4ContractionAngularV1 F 1 (J s)] : H3ModQ)) =
      fun s k => -h4ContractionAngularV1 F k (J s) := by
    funext s k
    fin_cases k <;> rfl
  have hp' := two_coordinates (hp 0) (hp 1)
  rw [he] at hp'
  have hγ : AnalyticAt ℂ (fun s => contractedGraph F s μ (Q s)) a := hZ.prod (hQ.prod hp')
  refine ⟨hγ,?_⟩
  let v : H3ModQ := fderiv ℂ Q a 1
  let DF := fderiv ℂ F (a,μ,Q a)
  have hJd := (hasFDerivAt_id a).prodMk
    ((hasFDerivAt_const μ a).prodMk hQ.differentiableAt.hasFDerivAt)
  have hΓd := hZ.differentiableAt.hasFDerivAt.prodMk
    (hQ.differentiableAt.hasFDerivAt.prodMk hp'.differentiableAt.hasFDerivAt)
  have hz := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (hF.differentiableAt.hasFDerivAt.comp a hJd).fderiv
  change fderiv ℂ (fun s => F (J s)) a 1 = DF (1,0,v) at hz
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    funext k
    fin_cases k <;> simp
  have hSplit : ((1,0,v) : ℂ × MPt × H3ModQ) =
      (1,0,0) + v 0 • (0,0,Pi.single 0 1) + v 1 • (0,0,Pi.single 1 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (1 : ℂ) = 1 + v 0 * 0 + v 1 * 0
      ring
    · change (0 : MPt) = 0 + v 0 • 0 + v 1 • 0
      simp
    · change v = (0 + v 0 • Pi.single 0 1) + v 1 • Pi.single 1 1
      simpa only [zero_add] using hv
  change h2Alpha (contractedGraph F a μ (Q a))
    (fderiv ℂ (fun s => contractedGraph F s μ (Q s)) a 1) = _
  rw [show fderiv ℂ (fun s => contractedGraph F s μ (Q s)) a = _ from hΓd.fderiv]
  change fderiv ℂ (fun s => F (J s)) a 1 + (-DF (0,0,Pi.single 0 1)) * v 0 +
    (-DF (0,0,Pi.single 1 1)) * v 1 = DF (1,0,0)
  rw [hz,hSplit,map_add,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

private theorem moving_label_speed (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    {A : Set ℂ} (hA : IsOpen A) {a : ℂ} (ha : a ∈ A) {μ : MPt} {u q : H3ModQ}
    (hq : (G.point (x₀+a • μ) u).2.1 = q)
    (hGraph : ∀ v ∈ A, x₀+v • μ ∈ G.W ∧ u ∈ G.VOld ∧
      (G.point (x₀+v • μ) u).2.1 ∈ G.VNew)
    (hF : ∀ v ∈ A, AnalyticAt ℂ G.contracted (v,μ,(G.point (x₀+v • μ) u).2.1)) :
    let Y := fun v : ℂ => G.point (x₀+v • μ) u
    AnalyticAt ℂ Y a ∧ h2Alpha (Y a) (fderiv ℂ Y a 1) =
      h4ContractionSpeedV1 G.contracted (a,μ,q) := by
  let x : ℂ → MPt := fun v => x₀+v • μ
  let Q := fun v => (G.point (x v) u).2.1
  have hx : AnalyticAt ℂ (fun v => (x v,u)) a :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const
  have hQ : AnalyticAt ℂ Q a :=
    AnalyticAt.comp (f := fun v => (x v,u)) (g := fun w : MPt × H3ModQ => (G.point w.1 w.2).2.1)
      (G.angle_analytic (x a,u) ⟨(hGraph a ha).1,(hGraph a ha).2.1⟩) hx
  have ht := label_velocity hQ (hF a ha)
  have he : (fun v => G.point (x v) u) =ᶠ[𝓝 a] (fun v => contractedGraph G.contracted v μ (Q v)) := by
    filter_upwards [hA.mem_nhds ha] with v hv
    have h := hGraph v hv
    exact ((G.graph_inv (x v) h.1 u h.2.1 h.2.2).2).trans (contracted_graph_eq G (hF v hv)).symm
  refine ⟨ht.1.congr he.symm,?_⟩
  change h2Alpha (G.point (x a) u) (fderiv ℂ (fun v => G.point (x v) u) a 1) = _
  have he0 : G.point (x a) u = contractedGraph G.contracted a μ (Q a) := he.self_of_nhds
  have hQa : Q a = q := hq
  rw [he.fderiv_eq (𝕜 := ℂ),he0,← hQa]
  exact ht.2

private theorem flat_contraction {F : ℂ × MPt × H3ModQ → ℂ}
    {a : ℂ} {μ : MPt} {q : H3ModQ} {V : Set H3ModQ}
    (h0F : AnalyticAt ℂ F (0,μ,q)) (hV : IsOpen V) (hq : q ∈ V)
    (h0 : ∀ w ∈ V, F (0,μ,w) = 0) (t : ℂ) :
    h4ContractionPhaseV1 F 1 a μ (h4ReferenceSkyPhaseV1 q t) =
        f1ContactToPhase (h2ToP9Pt (contractedGraph F a μ q)) t ∧
    h4ContractionPhaseV1 F (-1) a μ (f1ContactToPhase (h2ToP9Pt (contractedGraph F a μ q)) t) =
        h4ReferenceSkyPhaseV1 q t := by
  have h0A (k : Fin 2) : h4ContractionAngularV1 F k (0,μ,q) = 0 := by
    have he : (fun w => F (0,μ,w)) =ᶠ[𝓝 q] (fun _ => 0) :=
      Filter.eventually_of_mem (hV.mem_nhds hq) h0
    have hd := he.fderiv_eq (𝕜 := ℂ)
    change fderiv ℂ F (0,μ,q) (0,0,Pi.single k 1) = 0
    rw [← time_slice_angular (v := Pi.single k 1) h0F,hd]
    simp
  have hBase (y : H2ContactPt) : h3BaseQ (f1ContactToPhase (h2ToP9Pt y) t) = y.2.1 := by
    funext k
    fin_cases k <;> rfl
  unfold h4ReferenceSkyPhaseV1 h4ContractionPhaseV1 h4ContractionDisplacementV1
  dsimp only
  simp only [hBase]
  constructor <;>
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    fin_cases k <;>
    simp [h0 q hq, h0A, f1ContactToPhase, h2ToP9Pt, contractedGraph]

private theorem principal_contraction {F : ℂ × MPt × H3ModQ → ℂ}
    (a : ℂ) (μ : MPt) (q : H3ModQ) (t : ℂ) :
    f1Principal 1 (h3FlattenGen (fun w => -h4ContractionSpeedV1 F (a,μ,w)))
      (h4ReferenceSkyPhaseV1 q t) = t * h4ContractionSpeedV1 F (a,μ,q) := by
  have hBase : h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
    funext k
    fin_cases k <;> rfl
  have ht : (h4ReferenceSkyPhaseV1 q t).2 0 = t := rfl
  rw [show f1Principal 1 (h3FlattenGen (fun w => -h4ContractionSpeedV1 F (a,μ,w)))
      (h4ReferenceSkyPhaseV1 q t) =
      -(-h4ContractionSpeedV1 F (a,μ,h3BaseQ (h4ReferenceSkyPhaseV1 q t))) *
        (h4ReferenceSkyPhaseV1 q t).2 0 by
      simp [h3FlattenGen,f1Principal,f1OfDrop,f1DropQ0]]
  rw [hBase,ht,neg_neg,mul_comm]

private theorem contraction_window {W : Set MPt} {x₀ : MPt} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (R : ℝ) (hR : 0 < R) :
    ∃ (A : Set ℂ) (Ω : Set MPt), IsOpen A ∧ closedBall (0 : ℂ) R ⊆ A ∧
      IsOpen Ω ∧ 0 ∈ Ω ∧ ∀ a ∈ A, ∀ μ ∈ Ω, x₀ + a • μ ∈ W := by
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  let A := ball (0 : ℂ) (R+1)
  let Ω := ball (0 : MPt) (r/(R+1))
  have hRp : 0 < R+1 := by positivity
  refine ⟨A,Ω,isOpen_ball,closedBall_subset_ball (by linarith),isOpen_ball,
    mem_ball_self (div_pos hr hRp),?_⟩
  intro a ha μ hμ
  apply hrW
  have ha' : ‖a‖ < R+1 := by simpa [A,mem_ball,dist_zero_right] using ha
  have hm' : ‖μ‖ < r/(R+1) := by simpa [Ω,mem_ball,dist_zero_right] using hμ
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  calc
    ‖a‖ * ‖μ‖ ≤ (R+1)*‖μ‖ := mul_le_mul_of_nonneg_right ha'.le (norm_nonneg _)
    _ < (R+1)*(r/(R+1)) := mul_lt_mul_of_pos_left hm' hRp
    _ = r := by field_simp

private theorem package_chart {W_sky : Set MPt}
    (hSky : ∀ (x₀ : MPt), x₀ ∈ W_sky → ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i : ι),
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
        Nonempty (H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i))
    (hx₀ : x₀ ∈ W_sky) (hi : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i) :
    Nonempty (H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) :=
  hSky x₀ hx₀ b₁ b₂ u₀ i hi

theorem S_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4_v1
    (hCentral : T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4)
    (hOsgood : T_holo_osgood) : T_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4 := by
  intro ι Lam O hO
  obtain ⟨Wsky,hWsky,hWskyo,hGraph⟩ := hCentral ι Lam O hO
  have hPack : ∀ x₀ ∈ Wsky, ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i : ι),
      AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
      Nonempty (H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) := by
    intro x₀ hx₀ b₁ b₂ u₀ i hi
    obtain ⟨W,Vo,Vn,Cn,Co,J,Inv,c,U,f,hW,hx,_hWsky,hVo,hu,hVn,hv,hCn,hCn₀,hCo,_hCo₀,
      hCoMap,hJ,_hInv,hJa,hIa,hca,hJm,hIm,hJl,hJr,hC,hI,hVis,hQ,hU,hf,_hMark,hGraph',hInv',hFlat,
      _hContraction⟩ := hGraph x₀ hx₀ b₁ b₂ u₀ i hi
    exact ⟨⟨W,Vo,Vn,Cn,Co,J,Inv,c,U,f,hW,hx,hVo,hu,hVn,hv,hCn,hCn₀,hCo,hCoMap,
      hJ,hJa,hIa,hca,hJm,hIm,hJl,hJr,hC,hI,hVis,hQ,hU,hf,hGraph',hInv',hFlat⟩⟩
  refine ⟨Wsky,hWsky,hWskyo,?_⟩
  intro x₀ hx₀ b₁ b₂ u₀ i j hi hj R hR
  obtain ⟨G⟩ := package_chart hPack hx₀ hi
  obtain ⟨K⟩ := package_chart hPack hx₀ hj
  let g : H2ContactPt → H2ContactPt := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
  let g' := K.JInv ∘ g ∘ G.J
  let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
  let Co := h2ToP9Pt ⁻¹' O.OY i j
  obtain ⟨hCo,hga,hca,hgContact⟩ := old_contact_edge hOsgood hO i j
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hOld (x : MPt) (u : H3ModQ)
      (hi' : AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i)
      (hj' : AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) j) :
      let Yi := p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i)
      let Yj := p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) j)
      Yi ∈ Co ∧ g Yi = Yj := by
    have he := overlap_coords hAt hi' hj'
    exact ⟨by simpa only [Co,mem_preimage,p9_contact_contact_inverse] using he.1,
      by simpa only [g,p9_contact_contact_inverse] using congrArg p9ToH2Pt he.2⟩
  have hJ0m : G.J 0 ∈ Co := by
    rw [G.at_center]
    exact (hOld x₀ u₀ hi hj).1
  have hJ0g : g (G.J 0) = K.J 0 := by rw [G.at_center,K.at_center]; exact (hOld x₀ u₀ hi hj).2
  let C1 := G.CNew ∩ G.J ⁻¹' Co
  have hC1 : IsOpen C1 :=
    G.J_analytic.continuousOn.isOpen_inter_preimage G.contact_open_new hCo
  let C := C1 ∩ (g ∘ G.J) ⁻¹' K.COld
  have hgJa : AnalyticOnNhd ℂ (g ∘ G.J) C1 := fun y hy =>
    (hga _ hy.2).comp (G.J_analytic y hy.1)
  have hC : IsOpen C := hgJa.continuousOn.isOpen_inter_preimage hC1 K.contact_open_old
  have hC0 : (0 : H2ContactPt) ∈ C :=
    ⟨⟨G.contact_center_new,hJ0m⟩,by
      change g (G.J 0) ∈ K.COld
      rw [hJ0g]
      exact K.J_maps K.contact_center_new⟩
  have hg0 : g' 0 = 0 := by
    change K.JInv (g (G.J 0)) = 0
    rw [hJ0g]
    exact K.left_inv K.contact_center_new
  have hg'a : AnalyticOnNhd ℂ g' C := fun y hy =>
    (K.JInv_analytic _ hy.2).comp (hgJa _ hy.1)
  have hg'm : MapsTo g' C K.CNew := fun _ hy => K.JInv_maps hy.2
  have hc'a : AnalyticOnNhd ℂ c' C := by
    intro y hy
    exact (((hca _ hy.1.2).comp (G.J_analytic _ hy.1.1)).mul
      (G.d_analytic _ hy.1.1)).div ((K.d_analytic _ (hg'm hy)).comp (hg'a _ hy))
        (K.contact _ (hg'm hy)).1
  have hc' (y : H2ContactPt) (hy : y ∈ C) :
      c' y ≠ 0 ∧ ∀ v, h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v := by
    have hG := G.contact y hy.1.1
    have hg := hgContact _ hy.1.2
    have hK := K.contact _ (hg'm hy)
    refine ⟨div_ne_zero (mul_ne_zero hg.1 hG.1) hK.1,?_⟩
    intro v
    have hd := (K.JInv_analytic _ hy.2).differentiableAt.hasFDerivAt.comp y
      ((hga _ hy.1.2).differentiableAt.hasFDerivAt.comp y
        (G.J_analytic _ hy.1.1).differentiableAt.hasFDerivAt)
    rw [show fderiv ℂ g' y = _ from hd.fderiv]
    change h2Alpha (g' y) (fderiv ℂ K.JInv (g (G.J y))
      (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v))) = _
    have hinv := K.inverse_contact (g (G.J y)) hy.2 (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v))
    change h2Alpha (g' y) _ = (K.d (g' y))⁻¹ *
      h2Alpha (g (G.J y)) (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v)) at hinv
    have hmid : h2Alpha (g (G.J y)) (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v)) =
        O.cY i j (h2ToP9Pt (G.J y)) * h2Alpha (G.J y) (fderiv ℂ G.J y v) := hg.2 _
    rw [hinv,hmid,hG.2]
    simp only [c',div_eq_mul_inv]
    ring
  let Qi := fun p : MPt × H3ModQ => (G.point p.1 p.2).2.1
  let Qj := fun p : MPt × H3ModQ => (K.point p.1 p.2).2.1
  have hQi : AnalyticAt ℂ Qi (x₀,u₀) := G.angle_analytic _ ⟨G.center_W,G.center_old⟩
  have hQj : AnalyticAt ℂ Qj (x₀,u₀) := K.angle_analytic _ ⟨K.center_W,K.center_old⟩
  have hqi₀ : Qi (x₀,u₀) ∈ G.VNew := by
    change (G.point x₀ u₀).2.1 ∈ G.VNew
    rw [point_center]
    exact G.center_new
  have hqj₀ : Qj (x₀,u₀) ∈ K.VNew := by
    change (K.point x₀ u₀).2.1 ∈ K.VNew
    rw [point_center]
    exact K.center_new
  have hPt := fixed_label_point_analytic G G.center_W G.center_old hqi₀
  have hpt₀ : (fun p : MPt × H3ModQ => G.point p.1 p.2) (x₀,u₀) ∈ C := by
    change G.point x₀ u₀ ∈ C
    rw [point_center]
    exact hC0
  let D := ((G.W ∩ K.W) ×ˢ (G.VOld ∩ K.VOld)) ∩
    (Qi ⁻¹' G.VNew ∩ Qj ⁻¹' K.VNew) ∩ (fun p : MPt × H3ModQ => G.point p.1 p.2) ⁻¹' C
  have hOrigin : (x₀,u₀) ∈ (G.W ∩ K.W) ×ˢ (G.VOld ∩ K.VOld) :=
    ⟨⟨G.center_W,K.center_W⟩,⟨G.center_old,K.center_old⟩⟩
  have hD : D ∈ 𝓝 (x₀,u₀) :=
    inter_mem (inter_mem (((G.open_W.inter K.open_W).prod (G.open_old.inter K.open_old)).mem_nhds hOrigin)
      (inter_mem (hQi.continuousAt.preimage_mem_nhds (G.open_new.mem_nhds hqi₀))
        (hQj.continuousAt.preimage_mem_nhds (K.open_new.mem_nhds hqj₀))))
      (hPt.continuousAt.preimage_mem_nhds (hC.mem_nhds hpt₀))
  obtain ⟨r,hr,hDball⟩ := product_ball_at hD
  let W₀ := ball x₀ r
  let Va := ball u₀ r
  have hW₀ : W₀ ⊆ G.W ∩ K.W := by
    intro x hx
    have h : (x,u₀) ∈ D := hDball ⟨hx,mem_ball_self hr⟩
    exact h.1.1.1
  have hRead (x : MPt) (hx : x ∈ W₀) (u : H3ModQ) (hu : u ∈ Va) :
      u ∈ G.VOld ∩ K.VOld ∧ (G.point x u).2.1 ∈ G.VNew ∧ (K.point x u).2.1 ∈ K.VNew ∧
      G.point x u ∈ C ∧ g' (G.point x u) = K.point x u := by
    have h : (x,u) ∈ D := hDball ⟨hx,hu⟩
    have hVi := G.visible x (hW₀ hx).1 u h.1.1.2.1
    have hVj := K.visible x (hW₀ hx).2 u h.1.1.2.2
    refine ⟨h.1.1.2,h.1.2.1,h.1.2.2,h.2,?_⟩
    have hold := hOld x u hVi.1 hVj.1
    change K.JInv (g (G.J (G.point x u))) = K.point x u
    unfold H4CentralLabelledSkyGraphV1.point
    rw [G.right_inv hVi.2,hold.2]
  have hU₀ : G.U (x₀,0) = u₀ := by simpa using (G.flat _ G.center_new).2
  let D' := (W₀ ×ˢ G.VNew) ∩ G.U ⁻¹' Va
  have hD' : D' ∈ 𝓝 (x₀, (0 : H3ModQ)) :=
    inter_mem ((isOpen_ball.prod G.open_new).mem_nhds ⟨mem_ball_self hr,G.center_new⟩)
      ((G.U_analytic _ ⟨G.center_W,G.center_new⟩).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hU₀.symm ▸ mem_ball_self hr)))
  obtain ⟨s,hs,hSmall⟩ := product_ball_at hD'
  let W := ball x₀ s
  let V := ball (0 : H3ModQ) s
  have hWV (x : MPt) (hx : x ∈ W) (q : H3ModQ) (hq : q ∈ V) :
      x ∈ W₀ ∧ q ∈ G.VNew ∧ G.U (x,q) ∈ Va := by
    have h : (x,q) ∈ D' := hSmall ⟨hx,hq⟩
    exact ⟨h.1.1,h.1.2,h.2⟩
  have hW : W ⊆ W₀ := fun x hx => (hWV x hx 0 (mem_ball_self hs)).1
  have hV : V ⊆ G.VNew := fun q hq => (hWV x₀ (mem_ball_self hs) q hq).2.1
  obtain ⟨A,Ω,hA,hAR,hΩ,hΩ₀,hTime⟩ := contraction_window isOpen_ball (mem_ball_self hs) R hR
  have hTime' (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω) : x₀+a • μ ∈ G.W ∩ K.W :=
    hW₀ (hW (hTime a ha μ hμ))
  have hFa : AnalyticOnNhd ℂ G.contracted (A ×ˢ Ω ×ˢ G.VNew) := by
    intro p hp
    exact AnalyticAt.comp
      (f := fun w : ℂ × MPt × H3ModQ => (x₀+w.1 • w.2.1,w.2.2)) (g := G.f)
      (G.f_analytic (x₀+p.1 • p.2.1,p.2.2) ⟨(hTime' p.1 hp.1 p.2.1 hp.2.1).1,hp.2.2⟩)
      (contraction_map x₀ p)
  have hKa : AnalyticOnNhd ℂ K.contracted (A ×ˢ Ω ×ˢ K.VNew) := by
    intro p hp
    exact AnalyticAt.comp
      (f := fun w : ℂ × MPt × H3ModQ => (x₀+w.1 • w.2.1,w.2.2)) (g := K.f)
      (K.f_analytic (x₀+p.1 • p.2.1,p.2.2) ⟨(hTime' p.1 hp.1 p.2.1 hp.2.1).2,hp.2.2⟩)
      (contraction_map x₀ p)
  refine ⟨G,K,A,Ω,V,C,hA,hAR,hΩ,hΩ₀,isOpen_ball,mem_ball_self hs,hV,hC,hC0,
    fun _ h => h.1.1,fun _ h => h.1.2,fun _ h => h.2,hg'm,hg0,hg'a,hc'a,hc',hTime',hFa,hKa,?_⟩
  intro a ha μ hμ q hq
  let x : ℂ → MPt := fun v => x₀+v • μ
  let u := G.U (x a,q)
  let y := G.point (x a) u
  let y' := K.point (x a) u
  let q' := y'.2.1
  have hxu := hWV _ (hTime a ha μ hμ) _ hq
  have hu (v : ℂ) (hv : v ∈ A) := hRead (x v) (hW (hTime v hv μ hμ)) u hxu.2.2
  have hNow := hu a ha
  have hqEq : y.2.1 = q := (G.graph (x a) (hTime' a ha μ hμ).1 q (hV hq)).2.1
  have hq' : q' ∈ K.VNew := hNow.2.2.1
  have hU' : K.U (x a,q') = u :=
    (K.graph_inv (x a) (hTime' a ha μ hμ).2 u hNow.1.2 hq').1
  have hGvel := moving_label_speed G hA (u := u) (μ := μ) (ha := ha) (hq := hqEq)
    (fun v hv => ⟨(hTime' v hv μ hμ).1,(hu v hv).1.1,(hu v hv).2.1⟩)
    (fun v hv => hFa _ ⟨hv,hμ,(hu v hv).2.1⟩)
  have hKvel := moving_label_speed K hA (u := u) (μ := μ) (ha := ha) (hq := rfl)
    (fun v hv => ⟨(hTime' v hv μ hμ).2,(hu v hv).1.2,(hu v hv).2.2.1⟩)
    (fun v hv => hKa _ ⟨hv,hμ,(hu v hv).2.2.1⟩)
  have hComp : (fun v => K.point (x v) u) =ᶠ[𝓝 a] (g' ∘ fun v => G.point (x v) u) :=
    Filter.eventually_of_mem (hA.mem_nhds ha) (fun v hv => (hu v hv).2.2.2.2.symm)
  have hDer := (hg'a y hNow.2.2.2.1).differentiableAt.hasFDerivAt.comp a
    hGvel.1.differentiableAt.hasFDerivAt
  have hSpeed : h4ContractionSpeedV1 K.contracted (a,μ,q') =
      c' y * h4ContractionSpeedV1 G.contracted (a,μ,q) := by
    rw [← hKvel.2,← hGvel.2,hComp.fderiv_eq (𝕜 := ℂ),hDer.fderiv]
    have hlaw := (hc' y hNow.2.2.2.1).2
      (fderiv ℂ (fun v => G.point (x v) u) a 1)
    rw [show g' y = y' from hNow.2.2.2.2] at hlaw
    exact hlaw
  refine ⟨hNow.1,hNow.2.2.2.1,hqEq,hq',hU',hNow.2.2.2.2,?_⟩
  intro t ht
  let t' := (c' y)⁻¹ * t
  let p := h4ReferenceSkyPhaseV1 q t
  let p' := h4ReferenceSkyPhaseV1 q' t'
  let lift := f1ContactSymplect (h2ToP9Pt ∘ g' ∘ p9ToH2Pt) (c' ∘ p9ToH2Pt)
  have ht' : t' ≠ 0 := mul_ne_zero (inv_ne_zero (hc' y hNow.2.2.2.1).1) ht
  have h0A : (0 : ℂ) ∈ A := hAR (mem_closedBall_self hR.le)
  have hGi : contractedGraph G.contracted a μ q = y :=
    (contracted_graph_eq G (hFa _ ⟨ha,hμ,hV hq⟩)).trans
      (G.graph _ (hTime' a ha μ hμ).1 _ (hV hq)).2.2.2.1.symm
  have hKi : contractedGraph K.contracted a μ q' = y' :=
    (contracted_graph_eq K (hKa _ ⟨ha,hμ,hq'⟩)).trans
      (K.graph_inv _ (hTime' a ha μ hμ).2 _ hNow.1.2 hq').2.symm
  have hFflat (w : H3ModQ) (hw : w ∈ G.VNew) : G.contracted (0,μ,w) = 0 := by
    simpa [H4CentralLabelledSkyGraphV1.contracted] using (G.flat w hw).1
  have hKflat (w : H3ModQ) (hw : w ∈ K.VNew) : K.contracted (0,μ,w) = 0 := by
    simpa [H4CentralLabelledSkyGraphV1.contracted] using (K.flat w hw).1
  have hForward : h4ContractionPhaseV1 G.contracted 1 a μ p =
      f1ContactToPhase (h2ToP9Pt y) t := by
    rw [← hGi]
    exact (flat_contraction (a := a) (hFa _ ⟨h0A,hμ,hV hq⟩) G.open_new (hV hq) hFflat t).1
  have hLift : lift (h4ContractionPhaseV1 G.contracted 1 a μ p) =
      f1ContactToPhase (h2ToP9Pt y') t' := by
    rw [hForward]
    simp only [lift,f1ContactSymplect,contact_phase_inverse _ ht,Function.comp_apply,
      contact_contact_inverse]
    change f1ContactToPhase (h2ToP9Pt (g' y)) t' = _
    rw [hNow.2.2.2.2]
  have hReverse : h4ContractionPhaseV1 K.contracted (-1) a μ
      (lift (h4ContractionPhaseV1 G.contracted 1 a μ p)) = p' := by
    rw [hLift,← hKi]
    exact (flat_contraction (a := a) (hKa _ ⟨h0A,hμ,hq'⟩) K.open_new hq' hKflat t').2
  have hScale : t * h4ContractionSpeedV1 G.contracted (a,μ,q) =
      t' * h4ContractionSpeedV1 K.contracted (a,μ,q') := by
    rw [hSpeed]
    dsimp only [t']
    field_simp [(hc' y hNow.2.2.2.1).1]
  refine ⟨ht',hForward,hLift,hReverse,hScale,?_⟩
  change f1Principal 1 _ p - f1Principal 1 _
    (h4ContractionPhaseV1 K.contracted (-1) a μ (lift (h4ContractionPhaseV1 G.contracted 1 a μ p))) = 0
  rw [hReverse,principal_contraction,principal_contraction,hScale,sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
