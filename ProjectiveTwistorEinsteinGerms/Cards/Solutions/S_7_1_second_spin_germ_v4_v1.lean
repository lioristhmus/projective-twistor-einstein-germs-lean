module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_second_spin_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 1900000

private abbrev Mat44 := Matrix Index Index ℂ
private abbrev Tri71 := Fin 3 → ℂ

private def alt71 (c : ℂ) (v u w : Tri71) :=
  c * (Matrix.of ![v,u,w]).det

private theorem alt71_sum {ι : Type} [Fintype ι] (c : ℂ) (v : Tri71)
    (u w : ι → Tri71) (a b : ι → ℂ) :
    alt71 c v (∑ i, a i • u i) (∑ j, b j • w j) =
      ∑ j, (∑ i, a i * alt71 c v (u i) (w j)) * b j := by
  have hr (w : Tri71) (a : ι → ℂ) :
      alt71 c v (∑ i, a i • u i) w = ∑ i, a i * alt71 c v (u i) w := by
    simp only [alt71, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hl (u' : Tri71) :
      alt71 c v u' (∑ j, b j • w j) = ∑ j, alt71 c v u' (w j) * b j := by
    simp only [alt71, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl]
  simp_rw [hr]

private def skew71 (c : ℂ) (v : Tri71) (L : MPt →L[ℂ] Tri71) : Mat44 :=
  Matrix.of fun i j => alt71 c v (L (Pi.single i 1)) (L (Pi.single j 1))

private lemma skew71_eval (c : ℂ) (v : Tri71) (L : MPt →L[ℂ] Tri71) (E : Mat44) (a b : Index) :
    (Eᵀ * skew71 c v L * E) a b =
      alt71 c v (L (E.mulVec (Pi.single a 1))) (L (E.mulVec (Pi.single b 1))) := by
  have hex (a : Index) : L (E.mulVec (Pi.single a 1)) =
      ∑ i, E i a • L (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
  rw [hex, hex, alt71_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, skew71, Matrix.of_apply]

private def model71 (a : Bool) (z : ℂ) : Mat44 :=
  Matrix.of fun i j : Index =>
    epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2

private lemma skew71_frame (B : ℂ) (V u v : Tri71) (k t : ℂ) (a : Bool) (z : ℂ)
    (L : MPt →L[ℂ] Tri71) (E : Mat44)
    (hcal : k ^ 2 * t = if a then 1 else -1)
    (hroot : alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V) u v = 1)
    (hp : ∀ i : Index, ∃ r : ℂ,
      L (E.mulVec (Pi.single i 1)) = r • V +
        p1LinearCoeff a z i.2 • (if i.1 = 0 then u else v)) :
    t ≠ 0 ∧ Eᵀ * skew71 (B * (t ^ 2)⁻¹) ((if a then (1 : ℂ) else -1) • V) L * E =
      model71 a z := by
  have ht : k ^ 4 * t ^ 2 = 1 := by
    rw [show k ^ 4 * t ^ 2 = (k ^ 2 * t)^2 by ring, hcal]
    split <;> norm_num
  have ht0 : t ≠ 0 := by
    intro he
    simp [he] at ht
  refine ⟨ht0, ?_⟩
  have hi0 : (t ^ 2)⁻¹ = k ^ 4 := by
    calc (t ^ 2)⁻¹ = k ^ 4 * t ^ 2 * (t ^ 2)⁻¹ := by rw [ht,one_mul]
         _ = k ^ 4 := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
  rw [hi0]
  ext i j
  obtain ⟨ri,hi⟩ := hp i
  obtain ⟨rj,hj⟩ := hp j
  rw [skew71_eval, hi, hj]
  change _ = epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2
  suffices alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V)
      (ri • V + p1LinearCoeff a z i.2 • (if i.1 = 0 then u else v))
      (rj • V + p1LinearCoeff a z j.2 • (if j.1 = 0 then u else v)) =
      alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V) u v *
        (epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2) by
    rw [hroot,one_mul] at this
    exact this
  have two (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases two i.1 with hi' | hi' <;> rcases two j.1 with hj' | hj' <;>
    cases a <;> simp [hi', hj', alt71, epsilonLower, Matrix.det_fin_three,
      Matrix.of_apply, -mul_eq_zero, -pow_eq_zero_iff] <;> ring

private abbrev Mat22 := Matrix SpinIndex SpinIndex ℂ

private theorem spin_readout (A B : Mat22) (ha : A.det = 1) (a : Bool) (z : ℂ) (i j : SpinIndex) :
    let P := SpinTransportProduct.productMatrix A B
    let w := fun c => p1LinearCoeff a z 0 * B 0 c + p1LinearCoeff a z 1 * B 1 c
    (Pᵀ * model71 a z * P) (0,i) (1,j) = w i * w j := by
  intro P w
  rw [Matrix.det_fin_two] at ha
  calc
    _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (w i * w j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, model71, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, P, SpinTransportProduct.productMatrix,
        epsilonLower, w]
      norm_num
      ring
    _ = _ := by rw [ha,one_mul]

private theorem spin_chart {ι : Type} (W : OrdinaryTuple ι) (x : MPt) (E : Mat44)
    (u : SpinIndex → Bool → ℂ → ι → Tri71) (k : Bool → ℂ → ι → ℂ)
    (hmark : IsOrdinaryMarking W.O W.φ (fun y => W.ℓ (x + E.mulVec y)) u)
    (hline : IsLineCentralCalibration W.O W.φ W.lam W.τ (W.ℓ x) k)
    (hroot : IsOrdinaryRootCalibration W.O W.φ (fun y => W.ℓ (x + E.mulVec y)) W.aK k u) :
    let F := fun (a : Bool) (z : ℂ) (i : ι) (x : MPt) => atlasCoord W.φ (W.ℓ x a z) i
    let V := fun (a : Bool) (z : ℂ) (i : ι) (x : MPt) => curveVel W.φ (W.ℓ x) a z i
    let c := fun a z i x => W.τ i (F a z i x) (V a z i x)
    let A := fun a z i (x : MPt) =>
      let L := fderiv ℂ (F a z i) x
      let e := fun j : Index => Pi.single j (1 : ℂ)
      Matrix.of (fun j k : Index =>
        (W.aK i (F a z i x) * (c a z i x ^ 2)⁻¹) *
          (Matrix.of ![(if a then (1 : ℂ) else -1) • V a z i x, L (e j), L (e k)]).det)
    ∀ a z i, AtlasInChart W.O (W.ℓ x a z) i → DifferentiableAt ℂ (F a z i) x →
      c a z i x ≠ 0 ∧ Eᵀ * A a z i x * E = model71 a z := by
  intro F V c A a z l hl hD
  have h0 : x + E.mulVec 0 = x := by simp
  have hr' := hroot a z l (by simpa only [h0] using hl)
  have htlin := hline.2.2.2.2 a z l (by simpa only [h0] using hl)
  simp only [h0] at hr' htlin
  refine skew71_frame (W.aK l (F a z l x)) (V a z l x) (u 0 a z l) (u 1 a z l)
    (k a z l) (c a z l x) a z (fderiv ℂ (F a z l) x) E
    htlin hr' ?_
  intro b
  obtain ⟨t,ht⟩ := hmark.2.2 (Pi.single b 1) a z l (by simpa only [h0] using hl)
  simp only [h0] at ht
  let v : MPt := Pi.single b 1
  have hvel : HasDerivAt (fun s : ℂ => x + E.mulVec (s • v)) (E.mulVec v) 0 := by
    simp_rw [Matrix.mulVec_smul]
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const (E.mulVec v)).const_add x)
  have hd0 : HasFDerivAt (F a z l) (fderiv ℂ (F a z l) x) (x + E.mulVec ((0 : ℂ) • v)) := by
    simpa only [zero_smul,h0] using hD.hasFDerivAt
  have hcomp := (hd0.comp_hasDerivAt (0 : ℂ) hvel).deriv
  change deriv (fun s : ℂ => F a z l (x + E.mulVec (s • v))) 0 - _ = _ at ht
  change deriv (fun s : ℂ => F a z l (x + E.mulVec (s • v))) 0 = _ at hcomp
  rw [hcomp] at ht
  refine ⟨t, ?_⟩
  rw [sub_eq_iff_eq_add] at ht
  rw [show Pi.single b (1 : ℂ) = v from rfl, ht]
  congr 1
  rcases b with ⟨b,b'⟩
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two, Pi.single_apply]

private abbrev OJPoint (k : ℕ) := GenerationParam k × MPt
private abbrev OJTri := Fin 3 → ℂ
private abbrev OJMat := Matrix Index Index ℂ

private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

private def ojF {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (i : ι) (y : OJPoint k × ℂ) : OJTri :=
  atlasCoord (W y.1.1).φ ((W y.1.1).ℓ y.1.2 a y.2) i

private def ojV {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) : OJTri :=
  deriv (fun t => ojF W a i (y,t)) z

private def ojL {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) (b : Index) : OJTri :=
  fderiv ℂ (fun x => ojF W a i ((y.1,x),z)) y.2 (Pi.single b 1)

private def ojC {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) :=
  (W y.1).τ i (ojF W a i (y,z)) (ojV W a z i y)

private def ojA {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (z : ℂ) (i : ι) (y : OJPoint k) : OJMat :=
  Matrix.of fun b c =>
    ((W y.1).aK i (ojF W a i (y,z)) * (ojC W a z i y ^ 2)⁻¹) *
      (Matrix.of ![(if a then (1 : ℂ) else -1) • ojV W a z i y,
        ojL W a z i y b, ojL W a z i y c]).det

private lemma ojProbe {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι) (h : IsOrdinaryLineFamilyV4 Ω W)
    {p : GenerationParam k} (hp : p ∈ Ω) (a : Bool) (z : ℂ) :
    ∃ i, (∀ᶠ y in 𝓝 (p,(0 : MPt)), AtlasInChart (W y.1).O ((W y.1).ℓ y.2 a z) i ∧
           DifferentiableAt ℂ (fun x => ojF W a i ((y.1,x),z)) y.2) ∧
      (ojC W a z i (p,0) ≠ 0 →
        ∀ b c, AnalyticAt ℂ (fun y => ojA W a z i y b c) (p,0)) := by
  let y₀ : OJPoint k := (p,0)
  obtain ⟨i,hc,hf,hK,hτ⟩ := h.2.2 p hp a z
  have han : AnalyticAt ℂ (ojF W a i) (y₀,z) := hf
  have hpair : AnalyticAt ℂ (fun y : OJPoint k => (y,z)) y₀ :=
    analyticAt_id.prod analyticAt_const
  have he : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℂ (ojF W a i) (y,z) :=
    hpair.continuousAt.eventually han.eventually_analyticAt
  have hL (y : OJPoint k) (hy : AnalyticAt ℂ (ojF W a i) (y,z)) :
      HasFDerivAt (fun x => ojF W a i ((y.1,x),z))
        ((fderiv ℂ (ojF W a i) (y,z)).comp
          ((ContinuousLinearMap.inl ℂ (OJPoint k) ℂ).comp
            (ContinuousLinearMap.inr ℂ (GenerationParam k) MPt))) y.2 :=
    hy.differentiableAt.hasFDerivAt.comp y.2 (f := fun x : MPt => ((y.1,x),z))
      ((hasFDerivAt_prodMk_left (𝕜 := ℂ) (y.1,y.2) z).comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) y.1 y.2))
  refine ⟨i, ?_, ?_⟩
  · filter_upwards [hpair.continuousAt.eventually hc, he] with y hy hfy
    exact ⟨hy,(hL y hfy).differentiableAt⟩
  intro hn b c
  have hfd : AnalyticAt ℂ (fun y => fderiv ℂ (ojF W a i) (y,z)) y₀ := han.fderiv.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hvel : AnalyticAt ℂ (ojV W a z i) y₀ := by
    refine (ojApply hfd (analyticAt_const (v := ((0 : OJPoint k),(1 : ℂ))))).congr ?_
    filter_upwards [he] with y hy
    exact ((hy.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)).hasDerivAt.deriv).symm
  have hX (l : Index) : AnalyticAt ℂ (fun y => ojL W a z i y l) y₀ := by
    refine (ojApply hfd (analyticAt_const (v := (((0 : GenerationParam k),
      (Pi.single l 1 : MPt)),(0 : ℂ))))).congr ?_
    filter_upwards [he] with y hy
    exact (congrArg (fun T : MPt →L[ℂ] OJTri => T (Pi.single l 1)) (hL y hy).fderiv).symm
  have hT : AnalyticAt ℂ (fun y => (W y.1).τ i (ojF W a i (y,z))) y₀ := hτ.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hA : AnalyticAt ℂ (fun y => (W y.1).aK i (ojF W a i (y,z))) y₀ := hK.comp (f := fun y : OJPoint k => (y,z)) hpair
  have hC : AnalyticAt ℂ (ojC W a z i) y₀ := ojApply hT hvel
  refine (hA.mul ((hC.pow 2).inv (pow_ne_zero _ hn))).mul ?_
  refine AnalyticMatrixInverse.analyticAt_det
    (fun y => Matrix.of ![(if a then (1 : ℂ) else -1) • ojV W a z i y,
      ojL W a z i y b, ojL W a z i y c]) ?_
  intro r j
  let hd := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j)
  fin_cases r
  · exact (analyticAt_const (v := if a then (1 : ℂ) else -1)).mul ((hd.analyticAt _).comp hvel)
  · exact (hd.analyticAt _).comp (hX b)
  · exact (hd.analyticAt _).comp (hX c)


private lemma ojAnalyticProduct {k : ℕ} {p : OJPoint k}
    {A B : OJPoint k → OJMat}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) p)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) p) :
    ∀ i j, AnalyticAt ℂ (fun y => (A y * B y) i j) p := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun l _ => (hA i l).mul (hB l j))

private theorem liftCoeff {k : ℕ} {p : GenerationParam k}
    (f : OJPoint k → ℂ) (b : GenerationParam k → MPt → ℂ)
    (hf : AnalyticAt ℂ f (p,0)) (root : T_d_1_marked_density_frame_comparison)
    (hb : ∀ᶠ q in 𝓝 p, b q 0 = 1 ∧ ContinuousAt (b q) 0 ∧
      ∀ᶠ x in 𝓝 (0 : MPt), f (q,x) = b q x ^ 2) :
    ∃ u : OJPoint k → ℂ, AnalyticAt ℂ u (p,0) ∧ u (p,0) = 1 ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), u (q,x) = b q x := by
  obtain ⟨r,hr,h0,hs,hu⟩ := root (p,0) f (fun _ => 1) 1 hf analyticAt_const one_ne_zero
    one_ne_zero (by rw [hb.self_of_nhds.2.2.self_of_nhds,hb.self_of_nhds.1,mul_one])
  have ht : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 (p,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hn : (r (p,0) + (1 : ℂ)) ≠ 0 := by rw [h0]; norm_num
  refine ⟨r,hr,h0,?_⟩
  filter_upwards [hb,ht.eventually hs.eventually_nhds,ht.eventually hr.eventually_analyticAt,
    ht.eventually ((hr.continuousAt.add continuousAt_const).eventually_ne hn)] with q hq hs' ha hne
  have hc : ContinuousAt (fun x : MPt => (q,x)) 0 := continuousAt_const.prodMk continuousAt_id
  have hc' := (ha.continuousAt.comp hc).add hq.2.1
  filter_upwards [hc.eventually hs',hq.2.2,hc'.eventually_ne (by
    change r (q,0) + b q 0 ≠ 0
    rw [hq.1]
    exact hne)] with x hx eq ne
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r (q,x) - b q x) * ((r ∘ (fun x => (q,x))) x + b q x) = 0 by
    rw [Function.comp_apply,mul_comm,← sq_sub_sq,← eq,← hx.2,mul_one,sub_self])).resolve_right
  exact ne

theorem S_7_1_second_spin_germ_v4_v1
    (root : T_d_1_marked_density_frame_comparison) :
    T_7_1_second_spin_germ_v4 := by
  intro k ι Ω W h p hp χ M B hχ hM hb
  let o : OJPoint k := (p,0)
  let s (t : OJPoint k) : OJPoint k := (t.1,χ t)
  have h0 : s o = o := Prod.ext rfl hb.self_of_nhds.1
  have hs : AnalyticAt ℂ s o := analyticAt_fst.prod hχ
  have hg (a : Bool) (z : ℂ) (i j : SpinIndex) :
      ∃ f : OJPoint k → ℂ, AnalyticAt ℂ f o ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          let w := fun c => p1LinearCoeff a z 0 * B q x 0 c + p1LinearCoeff a z 1 * B q x 1 c
          f (q,x) = w i * w j := by
    obtain ⟨l,hl,hal⟩ := ojProbe W h hp a z
    let A := ojA W a z l
    have hE (q : GenerationParam k) (x : MPt) (E : Mat44) (u : SpinIndex → Bool → ℂ → ι → Tri71)
        (k' : Bool → ℂ → ι → ℂ)
        (hm : IsOrdinaryMarking (W q).O (W q).φ (fun y => (W q).ℓ (χ (q,x) + E.mulVec y)) u)
        (hc : IsLineCentralCalibration (W q).O (W q).φ (W q).lam (W q).τ ((W q).ℓ (χ (q,x))) k')
        (hr : IsOrdinaryRootCalibration (W q).O (W q).φ
          (fun y => (W q).ℓ (χ (q,x) + E.mulVec y)) (W q).aK k' u)
        (hi : AtlasInChart (W q).O ((W q).ℓ (χ (q,x)) a z) l)
        (hd : DifferentiableAt ℂ (fun y => ojF W a l ((q,y),z)) (χ (q,x))) :
        ojC W a z l (s (q,x)) ≠ 0 ∧
          Eᵀ * A (s (q,x)) * E = model71 a z :=
      spin_chart (W q) (χ (q,x)) E u k' hm hc hr a z l hi hd
    have hS : Tendsto s (𝓝 o) (𝓝 o) := by simpa only [h0] using hs.continuousAt.tendsto
    have he := hS.eventually hl
    have hc₀ : ojC W a z l o ≠ 0 := by
      obtain ⟨E,A₀,u,k',_,_,_,hm,hc,hr⟩ := hb.self_of_nhds.2.2.2.self_of_nhds
      have hz := (hE p 0 E u k' hm hc hr he.self_of_nhds.1 he.self_of_nhds.2).1
      rw [h0] at hz
      exact hz
    have ha : ∀ b c, AnalyticAt ℂ (fun t => A (s t) b c) o := by
      intro b c
      have ha' : AnalyticAt ℂ (fun t => A t b c) (s o) := by rw [h0]; exact hal hc₀ b c
      exact ha'.comp hs
    have hm : ∀ b c, AnalyticAt ℂ (fun t => (M t)ᵀ b c) o := fun b c => hM c b
    refine ⟨fun t => ((M t)ᵀ * A (s t) * M t) (0,i) (1,j),
      ojAnalyticProduct (A := fun t => (M t)ᵀ * A (s t)) (B := M)
        (ojAnalyticProduct (A := fun t => (M t)ᵀ) (B := fun t => A (s t)) hm ha) hM _ _,?_⟩
    have ht : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hb,ht.eventually he.eventually_nhds] with q hq he'
    have hq' : ContinuousAt (fun x : MPt => (q,x)) 0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hq.2.2.2,hq'.eventually he'] with x hx hl'
    obtain ⟨E,A₀,u,k',ha,_,hm,hm',hc,hr⟩ := hx
    have hm0 := (hE q x E u k' hm' hc hr hl'.1 hl'.2).2
    have re (P : Mat44) : (E * P)ᵀ * A (s (q,x)) * (E * P) = Pᵀ * model71 a z * P := by
      rw [Matrix.transpose_mul,← hm0]
      simp only [Matrix.mul_assoc]
    dsimp only
    rw [hm,re]
    exact spin_readout A₀ (B q x) ha _ _ i j
  obtain ⟨c,hc,ec⟩ := hg false 0 0 0
  obtain ⟨d,hd,ed⟩ := hg false 0 0 1
  obtain ⟨e,he,ee⟩ := hg true 0 0 0
  obtain ⟨f,hf,ef⟩ := hg false 1 0 0
  norm_num [p1LinearCoeff] at ec ed ee ef
  obtain ⟨r,hr,h0',er⟩ := liftCoeff c (fun q x => B q x 0 0) hc root (by
    filter_upwards [hb,ec] with q hq eq
    exact ⟨by rw [hq.2.1];rfl,hq.2.2.1 0 0,by simpa only [pow_two] using eq⟩)
  have rn : r o ≠ 0 := by rw [h0']; exact one_ne_zero
  let b := fun t => d t / r t
  let u := fun t => (f t - c t - e t) / ((2 : ℂ) * r t)
  let v := fun t => (1 + b t * u t) / r t
  have ha : AnalyticAt ℂ b o := hd.div hr rn
  have hu : AnalyticAt ℂ u o := ((hf.sub hc).sub he).div (analyticAt_const.mul hr)
    (mul_ne_zero (by norm_num) rn)
  have hv : AnalyticAt ℂ v o := (analyticAt_const.add (ha.mul hu)).div hr rn
  refine ⟨fun t => !![r t,b t;u t,v t],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hr
    · exact ha
    · exact hu
    · exact hv
  have ht : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hb,ec,ed,ee,ef,er,ht.eventually (hr.continuousAt.eventually_ne rn).eventually_nhds]
    with q hq gc gd ge gf gr gn
  have hq' : ContinuousAt (fun x : MPt => (q,x)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hq.2.2.2,gc,gd,ge,gf,gr,hq'.eventually gn] with x hx dc dd de df dr dn
  obtain ⟨_,_,_,_,_,det,_⟩ := hx
  rw [Matrix.det_fin_two] at det
  have nd : B q x 0 0 ≠ 0 := by rw [← dr]; exact dn
  have b' : b (q,x) = B q x 0 1 := by
    dsimp only [b]
    rw [dr,dd]
    exact (div_eq_iff nd).mpr (mul_comm _ _)
  have u' : u (q,x) = B q x 1 0 := by
    dsimp only [u]
    rw [dr,df,dc,de]
    apply (div_eq_iff (mul_ne_zero (by norm_num) nd)).mpr
    ring
  have v' : v (q,x) = B q x 1 1 := by
    dsimp only [v]
    rw [b',u',dr]
    apply (div_eq_iff nd).mpr
    linear_combination -det
  rw [dr,b',u',v']
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end ProjectiveTwistorEinsteinGerms.Cards
