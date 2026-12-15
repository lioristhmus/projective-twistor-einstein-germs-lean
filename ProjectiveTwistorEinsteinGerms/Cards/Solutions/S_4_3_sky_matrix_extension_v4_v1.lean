module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_matrix_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_common_spin_buffer_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_near_trivial_cocycle_v4

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix

open H3SkySup
set_option maxHeartbeats 1900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

private abbrev R4End := R4V →L[ℂ] R4V
private abbrev R4Array := Fin 6 → Fin 6 → ℂ

private def readMat : R4Array →L[ℂ] R4End :=
  LinearMap.toContinuousLinearMap (show R4Array →ₗ[ℂ] R4End from
    { toFun := fun a => (Matrix.mulVecLin (Matrix.of a)).toContinuousLinearMap
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.add_mulVec (Matrix.of a) (Matrix.of b) v
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.smul_mulVec c (Matrix.of a) v })

private abbrev act (M : R4Mat) := readMat (fun i j => M i j)

private theorem act_eq (M : R4Mat) (u : R4V) : act M u = M.mulVec u := rfl

private theorem act_id : act 1 = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro x
  exact Matrix.one_mulVec x

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem mm (F G : P → R4Mat) {p : P}
    (hF : ∀ i j, AnalyticAt ℂ (fun q => F q i j) p)
    (hG : ∀ i j, AnalyticAt ℂ (fun q => G q i j) p) :
    ∀ i j, AnalyticAt ℂ (fun q => (F q * G q) i j) p :=
  fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (hF i m).fun_mul (hG m j)

private theorem anaDim [FiniteDimensional ℂ P] (os : T_holo_osgood)
    (f : P → ℂ) (x : P) (h : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f x := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) x hx

variable (V : P → ι → Set SkySpinPoint) (G : P → ι → ι → SkySpinPoint → R4Mat)
    (B : ι → SkySpinPoint → R4Mat)
    (cover : ∀ x, ∃ i, x ∈ V 0 i)
    (vis : ∀ i a b z, skySpinChart a b z ∈ V 0 i →
      ∀ᶠ w : P × R4Z in 𝓝 (0,z), skySpinChart a b w.2 ∈ V w.1 i)
    (coc : ∀ᶠ t in 𝓝 (0 : P), ∀ x i, x ∈ V t i →
      G t i i x = 1 ∧ ∀ j l, x ∈ V t j → x ∈ V t l →
        G t j l x * G t i j x = G t i l x)
    (hg : ∀ i j a b z, skySpinChart a b z ∈ V 0 i → skySpinChart a b z ∈ V 0 j →
      ∀ m n, AnalyticAt ℂ (fun w : P × R4Z => G w.1 i j (skySpinChart a b w.2) m n) (0,z))
    (hb : ∀ i x, x ∈ V 0 i → IsUnit (B i x).det ∧
      ∀ j, x ∈ V 0 j → G 0 i j x * B i x = B j x)
    (ha : ∀ i a b z, skySpinChart a b z ∈ V 0 i → ∀ m n,
      AnalyticAt ℂ (fun y => B i (skySpinChart a b y) m n) z)

private def N (i j : ι) (t : P) (x : SkySpinPoint) :=
  act ((B j x)⁻¹ * (G t i j x * B i x))

omit [NormedSpace ℂ P] in
include hb in
private theorem nzero (i j : ι) (x : SkySpinPoint) (hi : x ∈ V 0 i) (hj : x ∈ V 0 j) :
    N G B i j 0 x = ContinuousLinearMap.id ℂ _ := by
  unfold N
  rw [(hb _ _ hi).2 j hj, Matrix.nonsing_inv_mul _ (hb _ _ hj).1, act_id]

include hg hb ha in
private theorem nreg (i j : ι) (a b : Bool) (z : R4Z)
    (hi : skySpinChart a b z ∈ V 0 i) (hj : skySpinChart a b z ∈ V 0 j) :
    AnalyticAt ℂ (fun w : P × R4Z => N G B i j w.1 (skySpinChart a b w.2)) (0,z) := by
  let C (k : ι) (w : P × R4Z) := B k (skySpinChart a b w.2)
  let H (w : P × R4Z) := G w.1 i j (skySpinChart a b w.2)
  have hc (k : ι) (h : skySpinChart a b z ∈ V 0 k) (m n : Fin 6) : AnalyticAt ℂ (fun w => C k w m n) (0,z) :=
    (ha k a b z h m n).comp (x := ((0 : P),z)) (f := @Prod.snd P R4Z) analyticAt_snd
  have hl m n : AnalyticAt ℂ (fun w => (C j w)⁻¹ m n) (0,z) :=
    AnalyticMatrixInverse.analyticAt_inverse_component (C j) (hc j hj)
      (hb j _ hj).1.ne_zero m n
  have h := AnalyticMatrixInverse.analyticAt_entries (fun w => (C j w)⁻¹ * (H w * C i w))
    (mm (fun w => (C j w)⁻¹) (fun w => H w * C i w) hl (mm H (C i) (hg _ _ _ _ _ hi hj) (hc i hi)))
  exact (readMat.analyticAt _).comp h

private theorem coord {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    ∃ e : ℂ → ℂ, e z = w ∧ DifferentiableAt ℂ e z ∧
      ∀ᶠ u in 𝓝 z, P1Same a u b (e u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · exact ⟨id,rfl,differentiableAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨fun u => u⁻¹,rfl,differentiableAt_id.inv nz,?_⟩
    filter_upwards [eventually_ne_nhds nz] with u hu using Or.inr ⟨ab,hu,rfl⟩

private theorem rechart {f : SkySpinPoint → R4End}
    {a b c d : Bool} {z w : R4Z} (h : skySpinChart c d w = skySpinChart a b z)
    (hf : DifferentiableAt ℂ (fun y => f (skySpinChart a b y)) z) :
    DifferentiableAt ℂ (fun y => f (skySpinChart c d y)) w := by
  have hp : P1P1Same c d w a b z := Quotient.exact (s := skySpinSetoid)
    (a := ((c,d),w)) (b := ((a,b),z)) h
  obtain ⟨e,he,de,pe⟩ := coord hp.1
  obtain ⟨k,hk,dk,pk⟩ := coord hp.2
  let ψ (y : R4Z) := (e y.1,k y.2)
  have hd : DifferentiableAt ℂ ψ w :=
    (de.comp w differentiableAt_fst).prodMk (dk.comp w differentiableAt_snd)
  have hψ : ψ w = z := Prod.ext he hk
  rw [← hψ] at hf
  apply (hf.comp w hd).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := w)).eventually pe,
    (continuousAt_snd (p := w)).eventually pk] with y hy hz
  exact congrArg f (show skySpinChart c d y = skySpinChart a b (ψ y) from
    Quotient.sound (s := skySpinSetoid) (a := ((c,d),y)) (b := ((a,b),ψ y)) ⟨hy,hz⟩)

include cover vis hg hb ha in
private theorem buffered (buffer : T_4_2_common_spin_buffer_v4) :
    ∃ (I : Type) (_ : Fintype I) (A : I → ι) (U : I → Opens SkySpinPoint) (r M : ℝ),
      0 < r ∧ 0 ≤ M ∧
      (∀ i, (U i : Set SkySpinPoint) ⊆ V 0 (A i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ t ∈ ball (0 : P) r, ∀ i j x, x ∈ U i → x ∈ U j →
        x ∈ V t (A i) ∧ AnalyticAt ℂ (fun s => N G B (A i) (A j) s x) t ∧
        (∀ a b z, skySpinChart a b z = x →
          DifferentiableAt ℂ (fun w => N G B (A i) (A j) t (skySpinChart a b w)) z) ∧
        ‖N G B (A i) (A j) t x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖t‖ := by
  let W : ι → Opens SkySpinPoint := fun i => ⟨V 0 i,by
    intro a b
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hh : ContinuousAt (fun w => ((0 : P),w)) z := continuousAt_const.prodMk continuousAt_id
    exact hh.eventually (vis i a b z hz)⟩
  let D (i j : ι) (t : P) (x : SkySpinPoint) :=
    x ∈ V t i ∧ AnalyticAt ℂ (fun s => N G B i j s x) t ∧
      ∀ a b z, skySpinChart a b z = x → DifferentiableAt ℂ (fun w => N G B i j t (skySpinChart a b w)) z
  have ok : ∀ i j a b z, skySpinChart a b z ∈ W i → skySpinChart a b z ∈ W j →
      (∃ L : (P × R4Z) →L[ℂ] R4End, HasStrictFDerivAt
        (fun t : P × R4Z => N G B i j t.1 (skySpinChart a b t.2)) L (0,z)) ∧
      ∀ᶠ t : P × R4Z in 𝓝 (0,z), D i j t.1 (skySpinChart a b t.2) := by
    intro i j a b z hi hj
    have h := nreg V G B hg hb ha i j a b z hi hj
    refine ⟨⟨_,h.hasStrictFDerivAt⟩,?_⟩
    filter_upwards [vis _ _ _ _ hi,h.eventually_analyticAt] with t ht hw
    refine ⟨ht,hw.comp (f := fun s => (s,t.2)) (analyticAt_id.prod analyticAt_const),?_⟩
    intro c d w e
    exact rechart (f := N G B i j t.1) e
      (hw.differentiableAt.comp t.2 (f := fun z => (t.1,z))
        ((differentiableAt_const _).prodMk differentiableAt_id))
  obtain ⟨I,fi,A,U,r,M,hr,hM,sub,cov,h⟩ := buffer W cover (N G B) D ok
  refine ⟨I,fi,A,U,r,M,hr,hM,sub,cov,?_⟩
  intro t ht i j x hi hj
  obtain ⟨⟨h1,h2⟩,h3⟩ := h t ht i j x hi hj
  rw [nzero V G B hb _ _ _ (sub _ hi) (sub _ hj)] at h3
  exact ⟨h1,h2.1,h2.2,h3⟩

private def R (u : Fin 6 → R4V) : R4Mat :=
  Matrix.of (fun m l => ((Pi.single l (1 : ℂ) : R4V) + u l) m)

private theorem Rzero : R 0 = 1 := by
  ext m l
  simp [R,Matrix.one_apply,Pi.single_apply]

private theorem detR :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin 6 → R4V, (∀ i, ‖u i‖ < δ) → IsUnit (R u).det := by
  have h : ContinuousAt (fun u => (R u).det) (0 : Fin 6 → R4V) := by
    refine (AnalyticMatrixInverse.analyticAt_det R ?_).continuousAt
    intro m l
    change AnalyticAt ℂ (fun u : Fin 6 → R4V => (Pi.single l (1 : ℂ) : R4V) m + u l m) 0
    exact analyticAt_const.add (((ContinuousLinearMap.proj m : R4V →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj l : (Fin 6 → R4V) →L[ℂ] R4V)).analyticAt 0)
  have hne : (R 0).det ≠ 0 := by rw [Rzero, Matrix.det_one]; exact one_ne_zero
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (h.eventually (eventually_ne_nhds hne))
  refine ⟨δ,hδ,fun u hu => isUnit_iff_ne_zero.mpr (hδ' ?_)⟩
  rw [dist_zero_right]
  exact (pi_norm_lt_iff hδ).2 hu

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem refineCoc (t : P)
    (ht : ∀ x i, x ∈ V t i →
      G t i i x = 1 ∧ ∀ j l, x ∈ V t j → x ∈ V t l →
        G t j l x * G t i j x = G t i l x)
    (i j k : ι) (x : SkySpinPoint) (hi : x ∈ V t i) (hj : x ∈ V t j) (hk : x ∈ V t k)
    (hj0 : IsUnit (B j x).det) (v : R4V) :
    N G B j k t x (N G B i j t x v) = N G B i k t x v := by
  unfold N
  simp only [act_eq, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (B j x)⁻¹,
      Matrix.mul_assoc (G t j k x), Matrix.mul_nonsing_inv _ hj0,
      Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (G t j k x),
      (ht x i hi).2 j k hj hk]

private theorem multcolumn (M : R4Mat) (u v : Fin 6 → R4V)
    (H : ∀ l, act M ((Pi.single l (1 : ℂ) : R4V) + u l) = (Pi.single l (1 : ℂ) : R4V) + v l) :
    M * R u = R v := by
  ext m l
  exact congrFun (H l) m

private def moment {I : Type} {U : I → Opens SkySpinPoint}
    (s : Fin 6 → P → H3SkySup U 6) (t : P) (i : I) (x : SkySpinPoint) : Fin 6 → R4V :=
  fun l => ev U 6 i x (s l t)

private theorem moments [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {I : Type} {U : I → Opens SkySpinPoint} (s : Fin 6 → P → H3SkySup U 6)
    (reg : ∀ l, ∀ᶠ t in 𝓝 (0 : P), ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun y : P × R4Z => (Pi.single l (1 : ℂ) : R4V) +
        ev U 6 i (skySpinChart a b y.2) (s l y.1)) (t,z))
    (i : I) (a b : Bool) (z : R4Z) (hi : skySpinChart a b z ∈ U i) :
    ∀ m l, AnalyticAt ℂ (fun w : P × R4Z =>
      R (moment s w.1 i (skySpinChart a b w.2)) m l) (0,z) := by
  intro m l
  apply anaDim os
  have pr : ContinuousAt (@Prod.fst P R4Z) (0,z) := continuousAt_fst
  have ps : ContinuousAt (@Prod.snd P R4Z) (0,z) := continuousAt_snd
  filter_upwards [pr.eventually (reg l),ps.eventually ((U i).isOpen a b |>.eventually_mem hi)]
    with w hw h
  exact (ContinuousLinearMap.proj m : R4V →L[ℂ] ℂ).differentiableAt.comp w (hw i a b w.2 h)

omit [NormedSpace ℂ P] in
private theorem moment0 {I : Type} {U : I → Opens SkySpinPoint}
    (s : Fin 6 → P → H3SkySup U 6) (hs : ∀ l, s l 0 = 0) (i : I) (x : SkySpinPoint) :
    R (moment s 0 i x) = 1 := by
  have hz : moment s 0 i x = 0 := by
    funext l
    change ev U 6 i x (s l 0) = 0
    rw [hs]
    rfl
  rw [hz,Rzero]

private theorem small {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y] {g : X → Y}
    {x : X} (hg : ContinuousAt g x) (h0 : g x = 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ‖g y‖ < δ := by
  exact hg.norm.eventually (gt_mem_nhds (show ‖g x‖ < δ by rw [h0,norm_zero]; exact hd))

private theorem momentUnit {I : Type} {U : I → Opens SkySpinPoint}
    (s : Fin 6 → P → H3SkySup U 6)
    (ha : ∀ l, AnalyticAt ℂ (s l) 0) (hs : ∀ l, s l 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : P), ∀ i x, IsUnit (R (moment s t i x)).det := by
  obtain ⟨δ,hδ,h⟩ := detR
  have he : ∀ᶠ t in 𝓝 (0 : P), ∀ l, ‖s l t‖ < δ := by
    refine eventually_all.mpr fun l => ?_
    exact small (Y := H3SkySup U 6) (g := s l) (ha l).continuousAt (hs l) hδ
  filter_upwards [he] with t ht
  exact fun i x => h _ (fun l => lt_of_le_of_lt (ev_le i x (s l t)) (ht l))


private theorem extFrames
    {I : Type} {U : I → Opens SkySpinPoint} {A : I → ι}
    (sub : ∀ i, (U i : Set SkySpinPoint) ⊆ V 0 (A i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (D : P → I → SkySpinPoint → R4Mat)
    (haD : ∀ i a b z, skySpinChart a b z ∈ U i → ∀ m n,
      AnalyticAt ℂ (fun w : P × R4Z => D w.1 i (skySpinChart a b w.2) m n) (0,z))
    (hD0 : ∀ i x, x ∈ U i → D 0 i x = B (A i) x)
    (ok : ∀ᶠ t in 𝓝 (0 : P), ∀ i x, x ∈ U i →
      x ∈ V t (A i) ∧ IsUnit (D t i x).det ∧ ∀ j, x ∈ U j →
        G t (A i) (A j) x * D t i x = D t j x)
    (vis : ∀ i a b z, skySpinChart a b z ∈ V 0 i →
      ∀ᶠ w : P × R4Z in 𝓝 (0,z), skySpinChart a b w.2 ∈ V w.1 i)
    (coc : ∀ᶠ t in 𝓝 (0 : P), ∀ x i, x ∈ V t i →
      G t i i x = 1 ∧ ∀ j l, x ∈ V t j → x ∈ V t l →
        G t j l x * G t i j x = G t i l x)
    (hg : ∀ i j a b z, skySpinChart a b z ∈ V 0 i → skySpinChart a b z ∈ V 0 j →
      ∀ m n, AnalyticAt ℂ (fun w : P × R4Z => G w.1 i j (skySpinChart a b w.2) m n) (0,z))
    (hb : ∀ i x, x ∈ V 0 i → IsUnit (B i x).det ∧
      ∀ j, x ∈ V 0 j → G 0 i j x * B i x = B j x) :
    ∃ E : P → ι → SkySpinPoint → R4Mat,
      (∀ᶠ t in 𝓝 (0 : P), ∀ x i, x ∈ V t i →
        IsUnit (E t i x).det ∧
          ∀ j, x ∈ V t j → G t i j x * E t i x = E t j x) ∧
      (∀ i a b z, skySpinChart a b z ∈ V 0 i → ∀ m n,
        AnalyticAt ℂ (fun w : P × R4Z => E w.1 i (skySpinChart a b w.2) m n) (0,z)) ∧
      ∀ i x, x ∈ V 0 i → E 0 i x = B i x := by
  choose k hk using cov
  let E (t : P) (i : ι) (x : SkySpinPoint) :=
    G t (A (k x)) i x * D t (k x) x
  have alt : ∀ᶠ t in 𝓝 (0 : P), ∀ i j x, x ∈ V t i → x ∈ U j →
      E t i x = G t (A j) i x * D t j x := by
    filter_upwards [ok,coc] with t ht h
    intro i j x hi hj
    obtain ⟨hx,_,hd⟩ := ht (k x) x (hk x)
    rw [← hd j hj,← Matrix.mul_assoc,(h x _ hx).2 _ _ (ht _ x hj).1 hi]
  refine ⟨E,?_,?_,?_⟩
  · filter_upwards [ok,coc] with t ht h
    intro x i hi
    obtain ⟨hx,hu,_⟩ := ht (k x) x (hk x)
    constructor
    · have hh := (h x _ hx).2 _ _ hi hx
      rw [(h x _ hx).1] at hh
      have hd := congrArg Matrix.det hh
      rw [Matrix.det_mul,Matrix.det_one] at hd
      unfold E
      rw [Matrix.det_mul]
      apply IsUnit.mul _ hu
      apply isUnit_of_mul_isUnit_right (x := (G t i (A (k x)) x).det)
      rw [hd]
      exact isUnit_one
    · intro j hj
      unfold E
      rw [← Matrix.mul_assoc,(h x _ hx).2 i j hi hj]
  · intro i a b z hi m n
    let j := k (skySpinChart a b z)
    have hj : skySpinChart a b z ∈ U j := hk _
    have hf := mm (fun w : P × R4Z => G w.1 (A j) i (skySpinChart a b w.2))
      (fun w => D w.1 j (skySpinChart a b w.2)) (hg _ _ _ _ _ (sub _ hj) hi) (haD _ _ _ _ hj) m n
    have pr : ContinuousAt (@Prod.fst P R4Z) (0,z) := continuousAt_fst
    have ps : ContinuousAt (@Prod.snd P R4Z) (0,z) := continuousAt_snd
    apply hf.congr
    filter_upwards [pr.eventually alt, vis i a b z hi,ps.eventually
      (((U j).isOpen a b).eventually_mem hj)] with w hw h1 h2
    exact congrArg (fun M : R4Mat => M m n) (hw i j _ h1 h2).symm
  · intro i x hi
    unfold E
    rw [hD0 _ x (hk x)]
    exact (hb _ _ (sub _ (hk x))).2 _ hi


theorem S_4_3_sky_matrix_extension_v4_v1 (os : T_holo_osgood)
    (buffer : T_4_2_common_spin_buffer_v4)
    (triv : T_4_2_near_trivial_cocycle_v4) :
    T_4_3_sky_matrix_extension_v4 := by
  intro P ι _ _ _ _ V G B cov vis coc hg hb ha
  obtain ⟨I,fi,A,U,r,M,hr,hM,sub,cover,ok⟩ := buffered V G B cov vis hg hb ha buffer
  let x₀ := skySpinChart false false 0
  obtain ⟨i₀,hi₀⟩ := cover x₀
  obtain ⟨R₀,hR₀,hR⟩ := Metric.eventually_nhds_iff.mp (coc.and (ball_mem_nhds (0 : P) hr))
  have h {t : P} (ht : t ∈ ball 0 R₀) := hR (mem_ball.mp ht)
  have mem {t : P} (ht : t ∈ ball 0 R₀) (i : I) (x) (hi : x ∈ U i) : x ∈ V t (A i) :=
    (ok _ (h ht).2 i i x hi hi).1
  let F := fun t i j x => N G B (A i) (A j) t x
  have solve := triv I U 6 i₀ x₀ hi₀ cover F R₀ M hR₀ hM
    (fun t ht i j x hi hj => ⟨(ok t (h ht).2 _ _ x hi hj).2.1,(ok t (h ht).2 _ _ x hi hj).2.2.2⟩)
    (fun t ht i j a b z hi hj => (ok t (h ht).2 _ _ _ hi hj).2.2.1 a b z rfl)
    (fun t ht i j k x hi hj hk =>
      refineCoc V G B t (h ht).1 _ _ _ x (mem ht _ _ hi) (mem ht _ _ hj) (mem ht _ _ hk)
        (hb _ _ (sub _ hj)).1)
  choose s hs using (fun l : Fin 6 => solve ((Pi.single l (1 : ℂ) : R4V)))
  let D (t : P) (i : I) (x : SkySpinPoint) := B (A i) x * R (moment s t i x)
  have reg := moments os s (fun l => (hs l).2.2.mono (fun _ ht => ht.2.2.2))
  refine extFrames V G B sub cover D ?_ ?_ ?_ vis coc hg hb
  · intro i a b z hi
    exact mm (fun w : P × R4Z => B (A i) (skySpinChart a b w.2))
      (fun w => R (moment s w.1 i (skySpinChart a b w.2)))
      (fun m n => (ha _ _ _ _ (sub _ hi) m n).comp (x := ((0 : P),z)) (f := @Prod.snd P R4Z) analyticAt_snd)
      (reg _ _ _ _ hi)
  · intro i x _
    unfold D
    rw [moment0 _ (fun l => (hs l).2.1),Matrix.mul_one]
  · filter_upwards [ball_mem_nhds (0 : P) hR₀,
      momentUnit s (fun l => (hs l).1) (fun l => (hs l).2.1),
      eventually_all.mpr (fun l => (hs l).2.2)] with t ht hu hg'
    intro i x hi
    refine ⟨mem ht i x hi,?_,?_⟩
    · unfold D
      rw [Matrix.det_mul]
      exact IsUnit.mul (hb _ _ (sub _ hi)).1 (hu i x)
    intro j hj
    have hh := multcolumn ((B (A j) x)⁻¹ * (G t (A i) (A j) x * B (A i) x))
      (moment s t i x) (moment s t j x) (fun l => (hg' l).2.2.1 i j x hi hj)
    unfold D
    rw [← hh, ← Matrix.mul_assoc (B (A j) x), ← Matrix.mul_assoc (B (A j) x),
        Matrix.mul_nonsing_inv _ (hb _ _ (sub _ hj)).1, Matrix.one_mul, Matrix.mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
