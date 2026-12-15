module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_sky_constancy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_analytic_graph_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_quotient_neighborhood_agreement
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology TensorProduct BigOperators

/-! ### Basic Algebra & Germ Helpers -/

private lemma d1_asc_chartCenterEquiv_mk {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [DecidableEq κ]
    {x y : E × (κ → ℂ)} (e : x = y) (g : E × (κ → ℂ) → ℂ) (hgx : AnalyticAt ℂ g x) :
    d1_chartCenterEquiv e (d1_analyticGerm_mk g hgx) =
      d1_analyticGerm_mk g (e ▸ hgx) := by
  subst e
  rfl

private lemma d1_asc_center_chartCenterEquiv {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [DecidableEq κ]
    {x y : E × (κ → ℂ)} (e : x = y) (g : D1AnalyticGerm x) :
    d1_analyticGerm_center y (d1_chartCenterEquiv e g) = d1_analyticGerm_center x g := by
  subst e
  rfl

private lemma d1_asc_center_restrict {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [DecidableEq κ]
    {q : E} (g : E → κ → ℂ) (hg : AnalyticAt ℂ g q) (a : D1AnalyticGerm (q, g q)) :
    d1_analyticGerm_center q (d1_analyticGraph_restrict g hg a) =
      d1_analyticGerm_center (q, g q) a := by
  obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
  rfl

private lemma d1_asc_center_restrict_adapted {I X : Type} [TopologicalSpace X]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (i : I) (x : P.patch i) (hx : x.1 ∈ Q)
    (g : H.Stalk x.1) :
    d1_analyticGerm_center (d1_adaptedGraphPoint (H := H) i x.1).point
      ((d1_adaptedGraphPoint (H := H) i x.1).restrict (d1_adaptedStalkEquiv P i x hx g)) =
      d1_analyticGerm_center (H.chart i x.1) (H.chartEquiv i (P.inChart i x.property) g) := by
  rw [D1AnalyticGraphPoint.restrict, d1_asc_center_restrict]
  exact d1_asc_center_chartCenterEquiv
    (Prod.ext (x := H.chart i x.1) (y := ((H.chart i x.1).1, (0 : Fin 3 → ℂ))) rfl ((P.central i x).mp hx))
    (H.chartEquiv i (P.inChart i x.property) g)

private lemma d1_asc_adaptedStalkEquiv_tang {I X : Type} [TopologicalSpace X]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (i : I) (x : P.patch i) (hx : x.1 ∈ Q)
    {U : Set X} (hxU : x.1 ∈ U) (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f (H.chart i x.1).1)
    (rep : H.Representatives U) (hrep : rep.val = fun z => f (H.chart i z).1) :
    d1_adaptedStalkEquiv P i x hx (H.representativeGerm ⟨x.1, hxU⟩ rep) =
      d1_analyticGraph_parameters (d1_adaptedGraphPoint (H := H) i x.1).point
        ((d1_adaptedGraphPoint (H := H) i x.1).graph (d1_adaptedGraphPoint (H := H) i x.1).point)
        (d1_analyticGerm_mk f hf) := by
  have hEv : (rep.val ∘ (H.chart i).symm) =ᶠ[𝓝 (H.chart i x.1)] (fun p : D1SkyAdaptedPoint => f p.1) := by
    filter_upwards [(H.chart i).open_target.mem_nhds ((H.chart i).map_source (P.inChart i x.property))] with p hp
    rw [hrep]
    change f (H.chart i ((H.chart i).symm p)).1 = f p.1
    rw [(H.chart i).right_inv hp]
  have hEqGerm : H.chartEquiv i (P.inChart i x.property) (H.representativeGerm ⟨x.1, hxU⟩ rep) =
      d1_analyticGerm_mk (fun p : D1SkyAdaptedPoint => f p.1)
        (hf.comp (analyticAt_fst : AnalyticAt ℂ Prod.fst (H.chart i x.1))) :=
    Subtype.ext hEv.germ_eq
  change d1_chartCenterEquiv
      (Prod.ext (x := H.chart i x.1) (y := ((H.chart i x.1).1, (0 : Fin 3 → ℂ))) rfl ((P.central i x).mp hx))
      (H.chartEquiv i (P.inChart i x.property) (H.representativeGerm ⟨x.1, hxU⟩ rep)) =
    d1_analyticGraph_parameters (H.chart i x.1).1 (0 : Fin 3 → ℂ) (d1_analyticGerm_mk f hf)
  rw [hEqGerm, d1_asc_chartCenterEquiv_mk]
  rfl

private lemma d1_asc_reduce_eq_lmap {A A₀ B : Type}
    [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀] [CommRing B] [Algebra ℂ B]
    (reduce : A →ₐ[ℂ] A₀) (u : A ⊗[ℂ] B) :
    d1_graphCoefficientReduce reduce B u =
      TensorProduct.map reduce.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) u :=
  u.inductionOn (fun _ _ => rfl) (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])

private lemma d1_asc_qEquiv_const {I X A : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (x : X) (q : E)
    (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] D1AnalyticGerm q)) (a : A) :
    qEquiv (Ideal.Quotient.mk (J x) (a ⊗ₜ[ℂ] (1 : H.Stalk x))) =
      a ⊗ₜ[ℂ] (1 : D1AnalyticGerm q) := by
  have h1 : (a ⊗ₜ[ℂ] (1 : H.Stalk x) : H.ArtinStalk A x) = a • (1 : H.ArtinStalk A x) := by
    change a ⊗ₜ[ℂ] (1 : H.Stalk x) = a • ((1 : A) ⊗ₜ[ℂ] (1 : H.Stalk x))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : Ideal.Quotient.mk (J x) (a • (1 : H.ArtinStalk A x)) =
      a • (1 : H.ArtinQuotientStalk A J x) := by
    change (Ideal.Quotient.mkₐ A (J x)) (a • (1 : H.ArtinStalk A x)) = _
    rw [map_smul, map_one]
  have h3 : a • (1 : A ⊗[ℂ] D1AnalyticGerm q) = a ⊗ₜ[ℂ] (1 : D1AnalyticGerm q) := by
    change a • ((1 : A) ⊗ₜ[ℂ] (1 : D1AnalyticGerm q)) = a ⊗ₜ[ℂ] (1 : D1AnalyticGerm q)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, h2, map_smul, map_one, h3]

private lemma d1_asc_algHom_tmul {A B₁ B₂ : Type*} [CommRing A] [Algebra ℂ A]
    [CommRing B₁] [Algebra ℂ B₁] [CommRing B₂] [Algebra ℂ B₂]
    (F : A ⊗[ℂ] B₁ →ₐ[A] A ⊗[ℂ] B₂) (a : A) (p : B₁) :
    F (a ⊗ₜ[ℂ] p) = (a ⊗ₜ[ℂ] (1 : B₂)) * F (1 ⊗ₜ[ℂ] p) := by
  have hMul : (a ⊗ₜ[ℂ] p : A ⊗[ℂ] B₁) = (a ⊗ₜ[ℂ] (1 : B₁)) * ((1 : A) ⊗ₜ[ℂ] p) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hMul, map_mul]
  congr 1
  exact F.commutes a

private def d1_asc_centerAlgHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    D1AnalyticGerm x →ₐ[ℂ] ℂ :=
  { d1_analyticGerm_center x with commutes' := fun _ => rfl }

private def d1_asc_evalTensor (A : Type) [CommRing A] [Algebra ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : E) :
    A ⊗[ℂ] D1AnalyticGerm q →ₐ[A] A :=
  (Algebra.TensorProduct.rid ℂ A A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id A A) (d1_asc_centerAlgHom q))

private lemma d1_asc_evalTensor_tmul (A : Type) [CommRing A] [Algebra ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : E)
    (a : A) (g : D1AnalyticGerm q) :
    d1_asc_evalTensor A q (a ⊗ₜ[ℂ] g) = (d1_analyticGerm_center q g) • a := by
  change (Algebra.TensorProduct.rid ℂ A A) (a ⊗ₜ[ℂ] d1_analyticGerm_center q g) = _
  rw [Algebra.TensorProduct.rid_tmul]

private lemma d1_asc_ideal_comap_symm_eq_map {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (e : R ≃ₐ[A] S) (I : Ideal R) :
    I.comap e.symm.toRingHom = I.map e.toRingHom := by
  apply Ideal.ext
  intro s
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · intro h
    exact ⟨e.symm s, h, e.apply_symm_apply s⟩
  · rintro ⟨r, hr, rfl⟩
    change e.symm (e r) ∈ I
    rw [e.symm_apply_apply]
    exact hr

private lemma d1_asc_aug_comp_reduce {A A' B : Type}
    [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [CommRing B] [Algebra ℂ B]
    (residue : A →ₐ[ℂ] ℂ) (reduce : A' →ₐ[ℂ] A) :
    (d1_chart_augmentation (B := B) (residue.comp reduce)).toRingHom =
      (d1_chart_augmentation (B := B) residue).toRingHom.comp
        (d1_graphCoefficientReduce reduce B).toRingHom := by
  have hAlg : d1_chart_augmentation (B := B) (residue.comp reduce) =
      (d1_chart_augmentation (B := B) residue).comp (d1_graphCoefficientReduce reduce B) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  exact congrArg AlgHom.toRingHom hAlg

private lemma d1_asc_reduce_comp_congr {A A' B₁ B₂ : Type}
    [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A']
    [CommRing B₁] [Algebra ℂ B₁] [CommRing B₂] [Algebra ℂ B₂]
    (reduce : A' →ₐ[ℂ] A) (f : B₁ ≃ₐ[ℂ] B₂) :
    (d1_graphCoefficientReduce reduce B₂).toRingHom.comp
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A' ≃ₐ[A'] A') f).toRingHom =
      (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) f).toRingHom.comp
        (d1_graphCoefficientReduce reduce B₁).toRingHom := by
  have hAlg : (d1_graphCoefficientReduce reduce B₂).comp
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : A' ≃ₐ[A'] A') f).toAlgHom.restrictScalars ℂ) =
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) f).toAlgHom.restrictScalars ℂ).comp
        (d1_graphCoefficientReduce reduce B₁) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  exact congrArg AlgHom.toRingHom hAlg

private lemma d1_asc_baseChange_chartMap {I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (reduce : A →ₐ[ℂ] A₀)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x)) (i : I) (y : P.patch i) (hy : y.1 ∈ Q) :
    ((D1ArtinDeformBaseChange H reduce J) y.1).map
        (d1_adaptedArtinStalkEquiv A₀ P i y hy).toRingHom =
      ((J y.1).map (d1_adaptedArtinStalkEquiv A P i y hy).toRingHom).map
        (d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i y.1).Ambient).toRingHom := by
  let f1 := (d1_graphCoefficientReduce reduce (H.Stalk y.1)).toRingHom
  let g1 := (d1_adaptedArtinStalkEquiv A₀ P i y hy).toRingHom
  let f2 := (d1_adaptedArtinStalkEquiv A P i y hy).toRingHom
  let g2 := (d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i y.1).Ambient).toRingHom
  change ((J y.1).map f1).map g1 = ((J y.1).map f2).map g2
  rw [Ideal.map_map (f := f1) (g := g1), Ideal.map_map (f := f2) (g := g2)]
  exact congrArg (fun h => (J y.1).map h)
    (d1_asc_reduce_comp_congr reduce (d1_adaptedStalkEquiv P i y hy)).symm

private lemma d1_asc_annihilate_ker_aug {A B : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (residue : A →ₐ[ℂ] ℂ) {b : A}
    (hb : ∀ a : A, residue a = 0 → a * b = 0)
    (u : A ⊗[ℂ] B) (hu : d1_chart_augmentation residue u = 0) :
    (b ⊗ₜ[ℂ] (1 : B)) * u = 0 := by
  let proj : A →ₗ[ℂ] A :=
    LinearMap.id - (Algebra.linearMap ℂ A).comp residue.toLinearMap
  have hSplit : ∀ w : A ⊗[ℂ] B,
      w = ((1 : A) ⊗ₜ[ℂ] d1_chart_augmentation residue w) +
        TensorProduct.map proj LinearMap.id w := by
    intro w
    refine w.inductionOn (fun a y => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · have h1 : (1 : A) ⊗ₜ[ℂ] d1_chart_augmentation residue (a ⊗ₜ[ℂ] y) =
          algebraMap ℂ A (residue a) ⊗ₜ[ℂ] y := by
        change (1 : A) ⊗ₜ[ℂ] (residue a • y) = algebraMap ℂ A (residue a) ⊗ₜ[ℂ] y
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have h2 : TensorProduct.map proj LinearMap.id (a ⊗ₜ[ℂ] y) =
          (a - algebraMap ℂ A (residue a)) ⊗ₜ[ℂ] y := rfl
      rw [h1, h2, ← TensorProduct.add_tmul, add_sub_cancel]
    · rw [map_add, map_add, TensorProduct.tmul_add]
      conv_lhs => rw [h₁, h₂]
      abel
  have hKill : ∀ w : A ⊗[ℂ] B,
      (b ⊗ₜ[ℂ] (1 : B)) * TensorProduct.map proj LinearMap.id w = 0 := by
    intro w
    refine w.inductionOn (fun a y => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · change (b ⊗ₜ[ℂ] (1 : B)) * ((a - algebraMap ℂ A (residue a)) ⊗ₜ[ℂ] y) = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm b]
      have hres : residue (a - algebraMap ℂ A (residue a)) = 0 := by
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      rw [hb _ hres, TensorProduct.zero_tmul]
    · rw [map_add, mul_add, h₁, h₂, add_zero]
  conv_lhs => rw [hSplit u]
  rw [hu, TensorProduct.tmul_zero, zero_add]
  exact hKill u

private def d1_asc_constSection {I X A : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x)) :
    A →+* H.ArtinQuotientSections A J isOpen_univ where
  toFun a := ⟨fun x => Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1)), fun x => by
    let s : H.ArtinSections A isOpen_univ :=
      ⟨fun y => a ⊗ₜ[ℂ] (1 : H.Stalk y.1), fun y =>
        ⟨Set.univ, isOpen_univ, Subset.rfl, trivial, a ⊗ₜ[ℂ] (1 : H.Representatives Set.univ),
          fun _ => rfl⟩⟩
    exact ⟨Set.univ, isOpen_univ, Subset.rfl, trivial, s, fun _ => rfl⟩⟩
  map_zero' := by
    apply Subtype.ext; funext x
    change Ideal.Quotient.mk (J x.1) ((0 : A) ⊗ₜ[ℂ] (1 : H.Stalk x.1)) = 0
    rw [TensorProduct.zero_tmul, map_zero]
  map_one' := by
    apply Subtype.ext; funext x
    change Ideal.Quotient.mk (J x.1) ((1 : A) ⊗ₜ[ℂ] (1 : H.Stalk x.1)) = 1
    rw [← Algebra.TensorProduct.one_def, map_one]
  map_add' a b := by
    apply Subtype.ext; funext x
    change Ideal.Quotient.mk (J x.1) ((a + b) ⊗ₜ[ℂ] (1 : H.Stalk x.1)) =
      Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] 1) + Ideal.Quotient.mk (J x.1) (b ⊗ₜ[ℂ] 1)
    rw [TensorProduct.add_tmul, map_add]
  map_mul' a b := by
    apply Subtype.ext; funext x
    change Ideal.Quotient.mk (J x.1) ((a * b) ⊗ₜ[ℂ] (1 : H.Stalk x.1)) =
      Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] 1) * Ideal.Quotient.mk (J x.1) (b ⊗ₜ[ℂ] 1)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-! ### Stalkwise Chart Identification, Base Change, and Evaluation -/

private lemma d1_asc_stalk_quot_equiv
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    {I X A : Type} [TopologicalSpace X] [CommRing A] [Algebra ℂ A]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J)
    (i : I) (x : P.patch i) (hx : x.1 ∈ Q) :
    let C := d1_adaptedGraphPoint (H := H) i x.1
    ∃ (qEquiv : H.ArtinQuotientStalk A J x.1 ≃ₐ[A] (A ⊗[ℂ] C.Base))
      (F : A ⊗[ℂ] C.Ambient →ₐ[A] A ⊗[ℂ] C.Base),
      (∀ p, qEquiv (Ideal.Quotient.mk (J x.1) p) =
        F (d1_adaptedArtinStalkEquiv A P i x hx p)) ∧
      (∀ b, F (d1_artinGraph_parameters A C.point (C.graph C.point) b) = b) ∧
      (∀ p, d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] p)) = C.restrict p) ∧
      RingHom.ker F.toRingHom =
        (J x.1).comap (d1_adaptedArtinStalkEquiv A P i x hx).symm.toRingHom := by
  let C := d1_adaptedGraphPoint (H := H) i x.1
  let a := d1_adaptedArtinStalkEquiv A P i x hx
  let Ichart : Ideal (D1ArtinAnalyticChart A (C.point, C.graph C.point)) :=
    (J x.1).comap a.symm.toRingHom
  have hMapEq : Ichart = (J x.1).map a.toRingHom :=
    d1_asc_ideal_comap_symm_eq_map a (J x.1)
  let eqA : H.ArtinQuotientStalk A J x.1 ≃ₐ[A]
      (D1ArtinAnalyticChart A (C.point, C.graph C.point) ⧸ Ichart) :=
    Ideal.quotientEquivAlg (J x.1) Ichart a hMapEq
  have hFlatChart : Module.Flat A (D1ArtinAnalyticChart A (C.point, C.graph C.point) ⧸ Ichart) := by
    let _ : Module.Flat A (H.ArtinQuotientStalk A J x.1) := hJ.2.1 x.1 hx
    exact Module.Flat.of_linearEquiv eqA.toLinearEquiv.symm
  obtain ⟨e, he, F, hFe, hFparam, hFcent, hFker, _⟩ :=
    hQuot C.point C.graph C.analytic residue hnil Ichart hFlatChart (hJ.2.2.2 i x hx)
  refine ⟨eqA.trans e.symm, F, fun p => ?_, hFparam, hFcent, hFker⟩
  have h1 : eqA (Ideal.Quotient.mk (J x.1) p) = Ideal.Quotient.mk Ichart (a p) := rfl
  change e.symm (eqA (Ideal.Quotient.mk (J x.1) p)) = F (a p)
  rw [h1, ← hFe (a p), e.symm_apply_apply]

private lemma d1_asc_constSec_injective
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    {ι I X A : Type} [TopologicalSpace X] [CommRing A] [Algebra ℂ A]
    (seed : RawCentralContactSeed ι)
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (K : D1RawSkyAdaptedComparison seed P)
    (residue : A →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J) :
    Function.Injective (d1_asc_constSection H J) := by
  intro a₁ a₂ hEq
  let x₀ : X := (K.central (skySpinChart false false (0, 0))).1
  have hx₀Q : x₀ ∈ Q := (K.central (skySpinChart false false (0, 0))).2
  obtain ⟨i, hi⟩ := P.cover x₀ hx₀Q
  obtain ⟨qEquiv, _, _, _, _, _⟩ := d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x₀, hi⟩ hx₀Q
  let C := d1_adaptedGraphPoint (H := H) i x₀
  have hAt := congrArg (fun s : H.ArtinQuotientSections A J isOpen_univ =>
    d1_asc_evalTensor A C.point (qEquiv (s.val ⟨x₀, trivial⟩))) hEq
  have hConst (a : A) : d1_asc_evalTensor A C.point
      (qEquiv ((d1_asc_constSection H J a).val ⟨x₀, trivial⟩)) = a := by
    change d1_asc_evalTensor A C.point (qEquiv (Ideal.Quotient.mk (J x₀) (a ⊗ₜ[ℂ] (1 : H.Stalk x₀)))) = a
    rw [d1_asc_qEquiv_const H J x₀ C.point qEquiv a, d1_asc_evalTensor_tmul, map_one, one_smul]
  rw [hConst a₁, hConst a₂] at hAt
  exact hAt

private lemma d1_asc_base_change_deform
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    {I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q)
    (residue : A →ₐ[ℂ] ℂ) (residue₀ : A₀ →ₐ[ℂ] ℂ) (reduce : A →ₐ[ℂ] A₀)
    (hsurj : Function.Surjective reduce) (hres : residue₀.comp reduce = residue)
    (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J) :
    D1EmbeddedSkyArtinDeform H P residue₀ (D1ArtinDeformBaseChange H reduce J) := by
  let J₀ := D1ArtinDeformBaseChange H reduce J
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Locally spanned
  · intro x
    obtain ⟨U, hU, hxU, κ, hFin, g, hg⟩ := hJ.1 x
    let g₀ (k : κ) : H.ArtinSections A₀ hU :=
      ⟨fun y => d1_graphCoefficientReduce reduce (H.Stalk y.1) ((g k).val y), fun y => by
        obtain ⟨V, hV, hVU, hyV, v, hv⟩ := (g k).property y
        refine ⟨V, hV, hVU, hyV,
          Algebra.TensorProduct.map reduce (AlgHom.id ℂ (H.Representatives V)) v, fun z => ?_⟩
        change d1_graphCoefficientReduce reduce (H.Stalk z.1) ((g k).val ⟨z.1, hVU z.property⟩) = _
        rw [hv z]
        refine v.inductionOn (fun a b => rfl) (fun u w hu hw => by simp only [map_add, hu, hw])⟩
    refine ⟨U, hU, hxU, κ, hFin, g₀, fun y => ?_⟩
    change (J y.1).map (d1_graphCoefficientReduce reduce (H.Stalk y.1)).toRingHom =
      Ideal.span (Set.range fun k => d1_graphCoefficientReduce reduce (H.Stalk y.1) ((g k).val y))
    rw [hg y, Ideal.map_span, ← Set.range_comp]
    rfl
  -- Flat on Q
  · intro x hx
    obtain ⟨i, hi⟩ := P.cover x hx
    let C := d1_adaptedGraphPoint (H := H) i x
    obtain ⟨_, F, _, hFparam, _, hFker⟩ :=
      d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x, hi⟩ hx
    let eval₀ : C.Ambient →ₐ[ℂ] A₀ ⊗[ℂ] C.Base :=
      (d1_graphCoefficientReduce reduce C.Base).comp
        ((F.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight)
    let F₀ : A₀ ⊗[ℂ] C.Ambient →ₐ[A₀] A₀ ⊗[ℂ] C.Base := d1_chart_parameter_extension eval₀
    have hComm : ∀ u : A ⊗[ℂ] C.Ambient,
        F₀ (d1_graphCoefficientReduce reduce C.Ambient u) =
          d1_graphCoefficientReduce reduce C.Base (F u) := by
      intro u
      refine u.inductionOn (fun a p => ?_) (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
      have hL : F₀ (reduce a ⊗ₜ[ℂ] p) =
          (reduce a ⊗ₜ[ℂ] (1 : C.Base)) * d1_graphCoefficientReduce reduce C.Base (F (1 ⊗ₜ[ℂ] p)) := rfl
      have hR : F (a ⊗ₜ[ℂ] p) = (a ⊗ₜ[ℂ] (1 : C.Base)) * F (1 ⊗ₜ[ℂ] p) := d1_asc_algHom_tmul F a p
      change F₀ (reduce a ⊗ₜ[ℂ] p) = d1_graphCoefficientReduce reduce C.Base (F (a ⊗ₜ[ℂ] p))
      rw [hL, hR, map_mul]
      rfl
    have hParam₀ (b : A₀ ⊗[ℂ] C.Base) :
        F₀ (d1_artinGraph_parameters A₀ C.point (C.graph C.point) b) = b := by
      refine b.inductionOn (fun a₀ y => ?_) (fun b₁ b₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
      obtain ⟨a, rfl⟩ := hsurj a₀
      have h1 : d1_artinGraph_parameters A₀ C.point (C.graph C.point) (reduce a ⊗ₜ[ℂ] y) =
          d1_graphCoefficientReduce reduce C.Ambient
            (d1_artinGraph_parameters A C.point (C.graph C.point) (a ⊗ₜ[ℂ] y)) := rfl
      rw [h1, hComm, hFparam]
      rfl
    have hSurjRedAmb : Function.Surjective (d1_graphCoefficientReduce reduce C.Ambient).toRingHom := by
      intro v
      refine v.inductionOn (fun a₀ p => ?_) (fun v₁ v₂ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ =>
        ⟨u₁ + u₂, by rw [map_add, h₁, h₂]⟩)
      obtain ⟨a, rfl⟩ := hsurj a₀
      exact ⟨a ⊗ₜ[ℂ] p, rfl⟩
    let a := d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx
    let a₀ := d1_adaptedArtinStalkEquiv A₀ P i ⟨x, hi⟩ hx
    let Ichart₀ : Ideal (A₀ ⊗[ℂ] C.Ambient) := (J₀ x).map a₀.toRingHom
    have hIchart₀Eq : Ichart₀ =
        ((J x).map a.toRingHom).map (d1_graphCoefficientReduce reduce C.Ambient).toRingHom :=
      d1_asc_baseChange_chartMap H P reduce J i ⟨x, hi⟩ hx
    have hKerF₀ : RingHom.ker F₀.toRingHom = Ichart₀ := by
      rw [hIchart₀Eq]
      apply Ideal.ext
      intro v
      rw [RingHom.mem_ker,
        Ideal.mem_map_iff_of_surjective (d1_graphCoefficientReduce reduce C.Ambient).toRingHom hSurjRedAmb]
      constructor
      · intro hv
        obtain ⟨u, rfl⟩ := hSurjRedAmb v
        let u' := u - d1_artinGraph_parameters A C.point (C.graph C.point) (F u)
        refine ⟨u', ?_, ?_⟩
        · rw [← d1_asc_ideal_comap_symm_eq_map a (J x), ← hFker, RingHom.mem_ker]
          change F (u - d1_artinGraph_parameters A C.point (C.graph C.point) (F u)) = 0
          rw [map_sub, hFparam, sub_self]
        · have hParRed : d1_graphCoefficientReduce reduce C.Ambient
              (d1_artinGraph_parameters A C.point (C.graph C.point) (F u)) =
              d1_artinGraph_parameters A₀ C.point (C.graph C.point)
                (d1_graphCoefficientReduce reduce C.Base (F u)) := by
            refine (F u).inductionOn (fun c y => rfl)
              (fun w₁ w₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
          change d1_graphCoefficientReduce reduce C.Ambient (u -
            d1_artinGraph_parameters A C.point (C.graph C.point) (F u)) =
            d1_graphCoefficientReduce reduce C.Ambient u
          rw [map_sub, hParRed, ← hComm u, show F₀ (d1_graphCoefficientReduce reduce C.Ambient u) = 0 from hv,
            map_zero, sub_zero]
      · rintro ⟨u, hu, rfl⟩
        rw [← d1_asc_ideal_comap_symm_eq_map a (J x), ← hFker, RingHom.mem_ker] at hu
        change F₀ (d1_graphCoefficientReduce reduce C.Ambient u) = 0
        rw [hComm u, show F u = 0 from hu, map_zero]
    let eqQ₁ : H.ArtinQuotientStalk A₀ J₀ x ≃ₐ[A₀] ((A₀ ⊗[ℂ] C.Ambient) ⧸ Ichart₀) :=
      Ideal.quotientEquivAlg (J₀ x) Ichart₀ a₀ rfl
    let eqQ₂ : ((A₀ ⊗[ℂ] C.Ambient) ⧸ RingHom.ker F₀.toRingHom) ≃ₐ[A₀] (A₀ ⊗[ℂ] C.Base) :=
      Ideal.quotientKerAlgEquivOfSurjective (f := F₀) fun b =>
        ⟨d1_artinGraph_parameters A₀ C.point (C.graph C.point) b, hParam₀ b⟩
    let eqQ : H.ArtinQuotientStalk A₀ J₀ x ≃ₐ[A₀] (A₀ ⊗[ℂ] C.Base) :=
      (eqQ₁.trans (Ideal.quotientEquivAlgOfEq A₀ hKerF₀.symm)).trans eqQ₂
    let _ : Module.Free A₀ (A₀ ⊗[ℂ] C.Base) :=
      Module.Free.of_basis ((Module.Basis.ofVectorSpace ℂ C.Base).baseChange A₀)
    exact Module.Flat.of_linearEquiv eqQ.toLinearEquiv
  -- Top outside Q
  · intro x hx
    change (J x).map (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom = ⊤
    rw [hJ.2.2.1 x hx, Ideal.eq_top_iff_one,
      ← map_one (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom]
    exact Ideal.mem_map_of_mem _ Submodule.mem_top
  -- Special fiber on P
  · intro i y hy
    let C := d1_adaptedGraphPoint (H := H) i y.1
    let a := d1_adaptedArtinStalkEquiv A P i y hy
    let a₀ := d1_adaptedArtinStalkEquiv A₀ P i y hy
    have hAugEq : (d1_chart_augmentation (B := C.Ambient) residue₀).toRingHom.comp
        (d1_graphCoefficientReduce reduce C.Ambient).toRingHom =
        (d1_chart_augmentation (B := C.Ambient) residue).toRingHom := by
      rw [← d1_asc_aug_comp_reduce (B := C.Ambient) residue₀ reduce, hres]
    change ((J₀ y.1).comap a₀.symm.toRingHom).map
        (d1_chart_augmentation (B := C.Ambient) residue₀).toRingHom =
      RingHom.ker C.restrict.toRingHom
    rw [d1_asc_ideal_comap_symm_eq_map a₀ (J₀ y.1),
      d1_asc_baseChange_chartMap H P reduce J i y hy,
      Ideal.map_map (f := (d1_graphCoefficientReduce reduce C.Ambient).toRingHom)
        (g := (d1_chart_augmentation (B := C.Ambient) residue₀).toRingHom),
      hAugEq,
      ← d1_asc_ideal_comap_symm_eq_map a (J y.1)]
    exact hJ.2.2.2 i y hy

/-! ### Kernel Step via Compact Sky Constancy `H^0(𝒪_Q) = ℂ` -/

private lemma d1_asc_sky_chart_cover_radius_two (u : SkySpinPoint) :
    ∃ (σ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1ChartDomain 2 ∧ skySpinChart σ.1 σ.2 p = u := by
  obtain ⟨⟨⟨a, b⟩, z⟩, rfl⟩ := Quotient.exists_rep u
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have h1 : ‖z1'‖ < (2 : ℝ) ∧ P1Same a' z1' a z.1 := by
    by_cases hz : ‖z.1‖ ≤ 1
    · refine ⟨?_, ?_⟩
      · simp only [z1', hz, ↓reduceIte]
        exact lt_of_le_of_lt hz (by norm_num)
      · simp only [a', z1', hz, ↓reduceIte, P1Same]
        left; exact ⟨trivial, trivial⟩
    · have hgt : 1 < ‖z.1‖ := not_le.mp hz
      have hne : z.1 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hgt))
      have hinv : ‖z.1⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      refine ⟨?_, ?_⟩
      · simp only [z1', hz, ↓reduceIte]
        exact lt_trans hinv (by norm_num)
      · simp only [a', z1', hz, ↓reduceIte, P1Same]
        have hneB : (!a) ≠ a := by cases a <;> decide
        exact Or.inr ⟨hneB, inv_ne_zero hne, (inv_inv z.1).symm⟩
  have h2 : ‖z2'‖ < (2 : ℝ) ∧ P1Same b' z2' b z.2 := by
    by_cases hz : ‖z.2‖ ≤ 1
    · refine ⟨?_, ?_⟩
      · simp only [z2', hz, ↓reduceIte]
        exact lt_of_le_of_lt hz (by norm_num)
      · simp only [b', z2', hz, ↓reduceIte, P1Same]
        left; exact ⟨trivial, trivial⟩
    · have hgt : 1 < ‖z.2‖ := not_le.mp hz
      have hne : z.2 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hgt))
      have hinv : ‖z.2⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      refine ⟨?_, ?_⟩
      · simp only [z2', hz, ↓reduceIte]
        exact lt_trans hinv (by norm_num)
      · simp only [b', z2', hz, ↓reduceIte, P1Same]
        have hneB : (!b) ≠ b := by cases b <;> decide
        exact Or.inr ⟨hneB, inv_ne_zero hne, (inv_inv z.2).symm⟩
  refine ⟨(a', b'), (z1', z2'), ⟨⟨h1.1, False.elim⟩, ⟨h2.1, False.elim⟩⟩, ?_⟩
  exact Quotient.sound (s := skySpinSetoid) ⟨h1.2, h2.2⟩

private lemma d1_asc_p1p1_same_coord (σ τ : P1P1Chart) {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap 2 σ τ) :
    skySpinChart τ.1 τ.2 (p1p1Coord σ τ p) = skySpinChart σ.1 σ.2 p := by
  apply Quotient.sound (s := skySpinSetoid)
  constructor
  · by_cases h : σ.1 = τ.1
    · simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, P1Same]
      left; exact ⟨trivial, trivial⟩
    · have hne : p.1 ≠ 0 := by
        have hpos : (2 : ℝ)⁻¹ < ‖p.1‖ := hp.1.2 h
        exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hpos))
      simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, P1Same]
      exact Or.inr ⟨Ne.symm h, inv_ne_zero hne, (inv_inv p.1).symm⟩
  · by_cases h : σ.2 = τ.2
    · simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, P1Same]
      left; exact ⟨trivial, trivial⟩
    · have hne : p.2 ≠ 0 := by
        have hpos : (2 : ℝ)⁻¹ < ‖p.2‖ := hp.2.2 h
        exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hpos))
      simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, P1Same]
      exact Or.inr ⟨Ne.symm h, inv_ne_zero hne, (inv_inv p.2).symm⟩

private def d1_asc_valAt
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    {I X A : Type} [TopologicalSpace X] [CommRing A] [Algebra ℂ A]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J)
    (t : H.ArtinQuotientSections A J isOpen_univ)
    (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q) : A :=
  let data := d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x, hi⟩ hx
  d1_asc_evalTensor A (d1_adaptedGraphPoint (H := H) i x).point
    (data.choose (t.val ⟨x, trivial⟩))

private lemma d1_asc_eval_of_small
    {I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ)
    (reduce : A →ₐ[ℂ] A₀)
    (hSmall : ∀ a b : A, residue a = 0 → reduce b = 0 → a * b = 0)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (t : H.ArtinQuotientSections A J isOpen_univ)
    {r : ℕ} (v : Fin r → A) (hvKer : ∀ k, reduce (v k) = 0)
    (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
    (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base))
    (F : A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient →ₐ[A]
      A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base)
    (hqEq : ∀ p, qEquiv (Ideal.Quotient.mk (J x) p) = F (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx p))
    (hFcent : ∀ p, d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] p)) = (d1_adaptedGraphPoint (H := H) i x).restrict p)
    (g : Fin r → H.Stalk x)
    (htEq : t.val ⟨x, trivial⟩ =
      Ideal.Quotient.mk (J x) (∑ k : Fin r, v k ⊗ₜ[ℂ] g k)) :
    d1_asc_evalTensor A (d1_adaptedGraphPoint (H := H) i x).point (qEquiv (t.val ⟨x, trivial⟩)) =
      ∑ k : Fin r,
        (d1_analyticGerm_center (H.chart i x) (H.chartEquiv i (P.inChart i hi) (g k))) • v k := by
  let C := d1_adaptedGraphPoint (H := H) i x
  rw [htEq, hqEq,
    map_sum (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx),
    map_sum F,
    map_sum (d1_asc_evalTensor A C.point)]
  refine Finset.sum_congr rfl fun k _ => ?_
  let p : C.Ambient := d1_adaptedStalkEquiv P i ⟨x, hi⟩ hx (g k)
  have hFSmall : F (v k ⊗ₜ[ℂ] p) = v k ⊗ₜ[ℂ] C.restrict p := by
    have hMul : F (v k ⊗ₜ[ℂ] p) = (v k ⊗ₜ[ℂ] (1 : C.Base)) * F (1 ⊗ₜ[ℂ] p) :=
      d1_asc_algHom_tmul F (v k) p
    have hDiff : F (v k ⊗ₜ[ℂ] p) - v k ⊗ₜ[ℂ] C.restrict p =
        (v k ⊗ₜ[ℂ] (1 : C.Base)) * (F (1 ⊗ₜ[ℂ] p) - 1 ⊗ₜ[ℂ] C.restrict p) := by
      rw [mul_sub, ← hMul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hAug0 : d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] p) - 1 ⊗ₜ[ℂ] C.restrict p) = 0 := by
      rw [map_sub, hFcent p]
      have hOne : d1_chart_augmentation residue ((1 : A) ⊗ₜ[ℂ] C.restrict p) = C.restrict p := by
        change residue 1 • C.restrict p = C.restrict p
        rw [map_one, one_smul]
      rw [hOne, sub_self]
    have hKill := d1_asc_annihilate_ker_aug residue
      (fun a ha => hSmall a (v k) ha (hvKer k)) _ hAug0
    exact sub_eq_zero.mp (hDiff.trans hKill)
  change d1_asc_evalTensor A C.point (F (v k ⊗ₜ[ℂ] p)) = _
  rw [hFSmall, d1_asc_evalTensor_tmul]
  congr 1
  exact d1_asc_center_restrict_adapted H P i ⟨x, hi⟩ hx (g k)

private lemma d1_asc_valAt_of_small
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    {I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (reduce : A →ₐ[ℂ] A₀)
    (hSmall : ∀ a b : A, residue a = 0 → reduce b = 0 → a * b = 0)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J)
    (t : H.ArtinQuotientSections A J isOpen_univ)
    {r : ℕ} (v : Fin r → A) (hvKer : ∀ k, reduce (v k) = 0)
    (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
    (g : Fin r → H.Stalk x)
    (htEq : t.val ⟨x, trivial⟩ =
      Ideal.Quotient.mk (J x) (∑ k : Fin r, v k ⊗ₜ[ℂ] g k)) :
    d1_asc_valAt hQuot H P residue hnil J hJ t x i hi hx =
      ∑ k : Fin r,
        (d1_analyticGerm_center (H.chart i x) (H.chartEquiv i (P.inChart i hi) (g k))) • v k := by
  let data := d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x, hi⟩ hx
  exact d1_asc_eval_of_small H P residue reduce hSmall J t v hvKer x i hi hx
    data.choose data.choose_spec.choose data.choose_spec.choose_spec.1
    data.choose_spec.choose_spec.2.2.1 g htEq

private lemma d1_asc_local_tang
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    (hAgree : T_d_1_analytic_quotient_neighborhood_agreement)
    {I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (residue : A →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (reduce : A →ₐ[ℂ] A₀)
    (hSmall : ∀ a b : A, residue a = 0 → reduce b = 0 → a * b = 0)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J)
    (t : H.ArtinQuotientSections A J isOpen_univ)
    {r : ℕ} (v : Fin r → A) (hvKer : ∀ k, reduce (v k) = 0)
    (coord : Fin r → (A →ₗ[ℂ] ℂ))
    (hTensorExpand : ∀ {B : Type} [AddCommGroup B] [Module ℂ B] (u : A ⊗[ℂ] B),
      TensorProduct.map reduce.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) u = 0 →
      u = ∑ k : Fin r, v k ⊗ₜ[ℂ]
        ((TensorProduct.lid ℂ B) (TensorProduct.map (coord k) LinearMap.id u)))
    (htKer : ∀ (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
      (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base))
      (F : A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient →ₐ[A]
        A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base),
      (∀ p, qEquiv (Ideal.Quotient.mk (J x) p) = F (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx p)) →
      d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i x).Base
        (qEquiv (t.val ⟨x, trivial⟩)) = 0)
    (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q) :
    ∃ (f : Fin r → (ℂ × ℂ → ℂ)) (Wq : Set (ℂ × ℂ)) (Wx : Set X),
      IsOpen Wq ∧ (H.chart i x).1 ∈ Wq ∧
      (∀ k, AnalyticOnNhd ℂ (f k) Wq) ∧
      IsOpen Wx ∧ x ∈ Wx ∧ Wx ⊆ P.patch i ∧
      (∀ y ∈ Wx, (H.chart i y).1 ∈ Wq) ∧
      (∀ y ∈ Wx, ∀ hyQ : y ∈ Q, ∀ j : I, ∀ hj : y ∈ P.patch j,
        d1_asc_valAt hQuot H P residue hnil J hJ t y j hj hyQ =
          ∑ k : Fin r, (f k (H.chart i y).1) • v k) ∧
      (∀ (c : Fin r → ℂ), (∀ k, ∀ᶠ q in 𝓝 (H.chart i x).1, f k q = c k) →
        t.val ⟨x, trivial⟩ = Ideal.Quotient.mk (J x) ((∑ k : Fin r, c k • v k) ⊗ₜ[ℂ] 1)) := by
  let data := d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x, hi⟩ hx
  let qEquiv := data.choose
  let F := data.choose_spec.choose
  have hqEq := data.choose_spec.choose_spec.1
  have hFparam := data.choose_spec.choose_spec.2.1
  let C := d1_adaptedGraphPoint (H := H) i x
  let u : A ⊗[ℂ] C.Base := qEquiv (t.val ⟨x, trivial⟩)
  have huKer : TensorProduct.map reduce.toLinearMap (LinearMap.id : C.Base →ₗ[ℂ] C.Base) u = 0 := by
    rw [← d1_asc_reduce_eq_lmap]
    exact htKer x i hi hx qEquiv F hqEq
  have huExp := hTensorExpand u huKer
  let gGerm (k : Fin r) : C.Base :=
    (TensorProduct.lid ℂ C.Base) (TensorProduct.map (coord k) LinearMap.id u)
  choose f hfAn hfEq using fun k => d1_analyticGerm_exists_rep (gGerm k)
  have hAllNear : ∀ᶠ q in 𝓝 C.point, ∀ k : Fin r, AnalyticAt ℂ (f k) q := by
    have hFin : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∀ᶠ q in 𝓝 C.point, AnalyticAt ℂ (f k) q :=
      fun k _ => (hfAn k).eventually_analyticAt
    have hAll := (Filter.eventually_all_finset (I := (Finset.univ : Finset (Fin r)))).mpr hFin
    filter_upwards [hAll] with q hq k
    exact hq k (Finset.mem_univ k)
  obtain ⟨Wq, hWqSub, hWqo, hq₀Wq⟩ := mem_nhds_iff.mp hAllNear
  let Ux : Set X := P.patch i ∩ (H.chart i) ⁻¹' (Wq ×ˢ Set.univ)
  have hChartCont : ContinuousOn (H.chart i) (P.patch i) :=
    (H.chart i).continuousOn.mono (P.inChart i)
  have hUxo : IsOpen Ux := hChartCont.isOpen_inter_preimage (P.isOpen i) (hWqo.prod isOpen_univ)
  have hxUx : x ∈ Ux := ⟨hi, hq₀Wq, trivial⟩
  have hRepMem (k : Fin r) : ∀ y ∈ Ux, H.IsAnalyticAt (fun z => f k (H.chart i z).1) y := by
    intro y hy
    refine H.analyticAt_of_chart i (P.inChart i hy.1) ?_
    have hAnk : AnalyticAt ℂ (f k) (H.chart i y).1 := hWqSub hy.2.1 k
    have hComp : AnalyticAt ℂ (fun p : D1SkyAdaptedPoint => f k p.1) (H.chart i y) :=
      hAnk.comp analyticAt_fst
    refine hComp.congr ?_
    filter_upwards [(H.chart i).open_target.mem_nhds ((H.chart i).map_source (P.inChart i hy.1))] with p hp
    change f k p.1 = f k (H.chart i ((H.chart i).symm p)).1
    rw [(H.chart i).right_inv hp]
  let rep (k : Fin r) : H.Representatives Ux := ⟨fun z => f k (H.chart i z).1, hRepMem k⟩
  let sRep : H.ArtinRepresentatives A Ux := ∑ k : Fin r, v k ⊗ₜ[ℂ] rep k
  let sSec : H.ArtinSections A hUxo :=
    ⟨fun y => H.artinRepresentativeGerm A y sRep, fun y =>
      ⟨Ux, hUxo, Subset.rfl, y.property, sRep, fun _ => rfl⟩⟩
  have hsAtX : (H.artinQuotientMap A J hUxo sSec).val ⟨x, hxUx⟩ =
      (H.artinQuotientRestrict A J isOpen_univ hUxo (subset_univ _) t).val ⟨x, hxUx⟩ := by
    apply qEquiv.injective
    change qEquiv (Ideal.Quotient.mk (J x) (H.artinRepresentativeGerm A ⟨x, hxUx⟩ sRep)) = u
    rw [hqEq]
    have hParamEq : d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx (H.artinRepresentativeGerm A ⟨x, hxUx⟩ sRep) =
        d1_artinGraph_parameters A C.point (C.graph C.point) u := by
      rw [huExp,
        map_sum (H.artinRepresentativeGerm A ⟨x, hxUx⟩),
        map_sum (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx),
        map_sum (d1_artinGraph_parameters A C.point (C.graph C.point))]
      refine Finset.sum_congr rfl fun k _ => ?_
      change v k ⊗ₜ[ℂ] d1_adaptedStalkEquiv P i ⟨x, hi⟩ hx (H.representativeGerm ⟨x, hxUx⟩ (rep k)) =
        v k ⊗ₜ[ℂ] d1_analyticGraph_parameters C.point (C.graph C.point) (gGerm k)
      congr 1
      rw [← hfEq k]
      exact d1_asc_adaptedStalkEquiv_tang H P i ⟨x, hi⟩ hx hxUx (f k) (hfAn k) (rep k) rfl
    exact (congrArg F hParamEq).trans (hFparam u)
  obtain ⟨Wx, hWxo, hWxUx, hxWx, hAgreeOn⟩ :=
    hAgree H J hJ.1 Ux hUxo ⟨x, hxUx⟩
      (H.artinQuotientMap A J hUxo sSec)
      (H.artinQuotientRestrict A J isOpen_univ hUxo (subset_univ _) t) hsAtX
  refine ⟨f, Wq, Wx, hWqo, hq₀Wq, fun k q hq => hWqSub hq k,
    hWxo, hxWx, hWxUx.trans inter_subset_left, fun y hy => (hWxUx hy).2.1, ?_, ?_⟩
  · intro y hyWx hyQ j hj
    have htY : t.val ⟨y, trivial⟩ =
        Ideal.Quotient.mk (J y) (∑ k : Fin r, v k ⊗ₜ[ℂ] H.representativeGerm ⟨y, hWxUx hyWx⟩ (rep k)) := by
      have hSecY := congrArg (fun s : H.ArtinQuotientSections A J hWxo => s.val ⟨y, hyWx⟩) hAgreeOn
      exact hSecY.symm.trans (congrArg (Ideal.Quotient.mk (J y))
        (map_sum (H.artinRepresentativeGerm A ⟨y, hWxUx hyWx⟩) _ _))
    rw [d1_asc_valAt_of_small hQuot H P residue hnil reduce hSmall J hJ t v hvKer y j hj hyQ _ htY]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    change (f k (H.chart i ((H.chart j).symm (H.chart j y))).1) = f k (H.chart i y).1
    rw [(H.chart j).left_inv (P.inChart j hj)]
  · intro c hc
    have hConstG (k : Fin r) : gGerm k = algebraMap ℂ C.Base (c k) := by
      rw [← hfEq k]
      exact (d1_analyticGerm_mk_eq (hfAn k) analyticAt_const).mpr (hc k)
    have huConst : u = (∑ k : Fin r, c k • v k) ⊗ₜ[ℂ] (1 : C.Base) := by
      rw [huExp, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change v k ⊗ₜ[ℂ] gGerm k = (c k • v k) ⊗ₜ[ℂ] (1 : C.Base)
      rw [hConstG k, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    apply qEquiv.injective
    change u = qEquiv (Ideal.Quotient.mk (J x) ((∑ k : Fin r, c k • v k) ⊗ₜ[ℂ] (1 : H.Stalk x)))
    rw [d1_asc_qEquiv_const H J x C.point qEquiv (∑ k : Fin r, c k • v k)]
    exact huConst

private lemma d1_asc_small_ker_const
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    (hAgree : T_d_1_analytic_quotient_neighborhood_agreement)
    (hH3Const : ∀ (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
      IsP1P1Cochain0 R f → IsP1P1Cocycle0 0 0 R f →
      ∃! c : ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f σ p = c)
    (hSkyCont : ∀ a b, Continuous (skySpinChart a b))
    {ι I X A A₀ : Type} [TopologicalSpace X]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [CommRing A₀] [Algebra ℂ A₀]
    (seed : RawCentralContactSeed ι)
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (K : D1RawSkyAdaptedComparison seed P)
    (residue : A →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker residue.toRingHom))
    (reduce : A →ₐ[ℂ] A₀) (hsurj : Function.Surjective reduce)
    (hSmall : ∀ a b : A, residue a = 0 → reduce b = 0 → a * b = 0)
    (J : ∀ x : X, Ideal (H.ArtinStalk A x))
    (hJ : D1EmbeddedSkyArtinDeform H P residue J)
    (t : H.ArtinQuotientSections A J isOpen_univ)
    (htKer : ∀ (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
      (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base))
      (F : A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient →ₐ[A]
        A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base),
      (∀ p, qEquiv (Ideal.Quotient.mk (J x) p) = F (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx p)) →
      d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i x).Base
        (qEquiv (t.val ⟨x, trivial⟩)) = 0) :
    ∃ b : A, t = d1_asc_constSection H J b := by
  classical
  -- Build `ℂ`-linear projection `ρ : A →ₗ[ℂ] A` into `Ismall := ker reduce`
  let Ismall : Submodule ℂ A := LinearMap.ker reduce.toLinearMap
  let bA₀ := Module.Basis.ofVectorSpace ℂ A₀
  choose pre hpre using fun idx => hsurj (bA₀ idx)
  let sec : A₀ →ₗ[ℂ] A := bA₀.constr ℂ pre
  have hsec (y : A₀) : reduce (sec y) = y := by
    have hEq : reduce.toLinearMap.comp sec = LinearMap.id := by
      apply bA₀.ext
      intro idx
      change reduce (bA₀.constr ℂ pre (bA₀ idx)) = bA₀ idx
      rw [Module.Basis.constr_basis]
      exact hpre idx
    exact congrArg (fun f : A₀ →ₗ[ℂ] A₀ => f y) hEq
  let ρ : A →ₗ[ℂ] A := LinearMap.id - sec.comp reduce.toLinearMap
  have hρMem (a : A) : ρ a ∈ Ismall := by
    change reduce (a - sec (reduce a)) = 0
    rw [map_sub, hsec, sub_self]
  let ρSub : A →ₗ[ℂ] Ismall := LinearMap.codRestrict Ismall ρ hρMem
  let _ : FiniteDimensional ℂ Ismall := FiniteDimensional.finiteDimensional_submodule Ismall
  let r : ℕ := Module.finrank ℂ Ismall
  let vBasis : Module.Basis (Fin r) ℂ Ismall := Module.finBasis ℂ Ismall
  let v : Fin r → A := fun k => (vBasis k).1
  have hvKer (k : Fin r) : reduce (v k) = 0 := (vBasis k).2
  let coord (k : Fin r) : A →ₗ[ℂ] ℂ := (vBasis.coord k).comp ρSub
  have hDecomp (a : A) : ρ a = ∑ k : Fin r, coord k a • v k := by
    have hsum := vBasis.sum_repr (ρSub a)
    have hval := congrArg Subtype.val hsum
    change ρ a = ∑ k : Fin r, (vBasis.repr (ρSub a) k) • (vBasis k).1
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ρSub,
      LinearMap.codRestrict_apply] using hval.symm
  have hCoordSelf (k l : Fin r) : coord k (v l) = if k = l then 1 else 0 := by
    have hρv : ρSub (v l) = vBasis l := by
      apply Subtype.ext
      change v l - sec (reduce (v l)) = v l
      rw [hvKer l, map_zero, sub_zero]
    change vBasis.repr (ρSub (v l)) k = _
    rw [hρv, vBasis.repr_self, Finsupp.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk]
  have hTensorExpand : ∀ {B : Type} [AddCommGroup B] [Module ℂ B]
      (u : A ⊗[ℂ] B),
      TensorProduct.map reduce.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) u = 0 →
      u = ∑ k : Fin r, v k ⊗ₜ[ℂ]
        ((TensorProduct.lid ℂ B) (TensorProduct.map (coord k) LinearMap.id u)) := by
    intro B _ _ u hu
    have hρu : TensorProduct.map ρ (LinearMap.id : B →ₗ[ℂ] B) u = u := by
      have hmap : TensorProduct.map ρ (LinearMap.id : B →ₗ[ℂ] B) =
          LinearMap.id - (TensorProduct.map sec LinearMap.id).comp
            (TensorProduct.map reduce.toLinearMap LinearMap.id) := by
        apply TensorProduct.ext'
        intro a y
        change (a - sec (reduce a)) ⊗ₜ[ℂ] y = a ⊗ₜ[ℂ] y - sec (reduce a) ⊗ₜ[ℂ] y
        rw [TensorProduct.sub_tmul]
      rw [hmap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hu, map_zero, sub_zero]
    have hρExpand (w : A ⊗[ℂ] B) :
        TensorProduct.map ρ (LinearMap.id : B →ₗ[ℂ] B) w =
          ∑ k : Fin r, v k ⊗ₜ[ℂ]
            ((TensorProduct.lid ℂ B) (TensorProduct.map (coord k) LinearMap.id w)) := by
      refine w.inductionOn (fun a y => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
      · change ρ a ⊗ₜ[ℂ] y = ∑ k : Fin r, v k ⊗ₜ[ℂ] (coord k a • y)
        rw [hDecomp a, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [TensorProduct.smul_tmul]
      · simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rw [h₁, h₂]
    exact hρu.symm.trans (hρExpand u)
  -- Global `Ismall`-valued function on `Q`, shown constant via `H^0(𝒪_Q) = ℂ`
  let valQ (x : Q) : A :=
    let i := (P.cover x.1 x.2).choose
    let hi := (P.cover x.1 x.2).choose_spec
    d1_asc_valAt hQuot H P residue hnil J hJ t x.1 i hi x.2
  have hValQChart (x : Q) (i : I) (hi : x.1 ∈ P.patch i) :
      valQ x = d1_asc_valAt hQuot H P residue hnil J hJ t x.1 i hi x.2 := by
    obtain ⟨f, _, Wx, _, _, _, _, hxWx, _, _, hValEq, _⟩ :=
      d1_asc_local_tang hQuot hAgree H P residue hnil reduce hSmall J hJ t v hvKer coord
        hTensorExpand htKer x.1 i hi x.2
    exact (hValEq x.1 hxWx x.2 _ _).trans (hValEq x.1 hxWx x.2 i hi).symm
  let φ (k : Fin r) (σ : P1P1Chart) (z : ℂ × ℂ) : ℂ :=
    coord k (valQ (K.central (skySpinChart σ.1 σ.2 z)))
  have hφConst (k : Fin r) : ∃ c : ℂ, ∀ u : SkySpinPoint, coord k (valQ (K.central u)) = c := by
    have hCoch : IsP1P1Cochain0 2 (φ k) := by
      intro σ z _
      let xQ : Q := K.central (skySpinChart σ.1 σ.2 z)
      obtain ⟨i, hi⟩ := P.cover xQ.1 xQ.2
      obtain ⟨f, Wq, Wx, _, hq₀Wq, hfAn, hWxo, hxWx, hWxP, _, hValEq, _⟩ :=
        d1_asc_local_tang hQuot hAgree H P residue hnil reduce hSmall J hJ t v hvKer coord
          hTensorExpand htKer xQ.1 i hi xQ.2
      obtain ⟨Araw, hNearVis, hDiffSky⟩ := seed.holomorphic σ.1 σ.2 z trivial
      have hSkyContAt : ContinuousAt (fun w : ℂ × ℂ => K.central (skySpinChart σ.1 σ.2 w)) z :=
        (K.central.continuous.comp (hSkyCont σ.1 σ.2)).continuousAt
      have hNearWx : ∀ᶠ w in 𝓝 z, (K.central (skySpinChart σ.1 σ.2 w)).1 ∈ Wx :=
        (continuous_subtype_val.continuousAt.comp hSkyContAt).preimage_mem_nhds (hWxo.mem_nhds hxWx)
      have hAtVis : AtlasInChart seed.O (seed.sky σ.1 σ.2 z) Araw := hNearVis.self_of_nhds
      have hCentZ := K.center σ.1 σ.2 z i Araw hi hAtVis
      have hDiffCh : DifferentiableAt ℂ (K.chartChange i Araw)
          (atlasCoord seed.phi (seed.sky σ.1 σ.2 z) Araw) :=
        (K.analytic i Araw _ hCentZ.1).differentiableAt
      have hDiffQ : DifferentiableAt ℂ
          (fun w => f k (K.chartChange i Araw (atlasCoord seed.phi (seed.sky σ.1 σ.2 w) Araw)).1) z := by
        have h1 : DifferentiableAt ℂ
            (fun w => (K.chartChange i Araw (atlasCoord seed.phi (seed.sky σ.1 σ.2 w) Araw)).1) z :=
          differentiableAt_fst.comp _ (hDiffCh.comp z hDiffSky)
        have hfk : DifferentiableAt ℂ (f k)
            (K.chartChange i Araw (atlasCoord seed.phi (seed.sky σ.1 σ.2 z) Araw)).1 := by
          rw [hCentZ.2]
          exact (hfAn k (H.chart i xQ.1).1 hq₀Wq).differentiableAt
        exact hfk.comp z h1
      have hAgreeZ : (fun w => f k (K.chartChange i Araw (atlasCoord seed.phi (seed.sky σ.1 σ.2 w) Araw)).1) =ᶠ[𝓝 z]
          φ k σ := by
        filter_upwards [hNearVis, hNearWx] with w hVisW hWxW
        let yQ : Q := K.central (skySpinChart σ.1 σ.2 w)
        have hyP : yQ.1 ∈ P.patch i := hWxP hWxW
        have hCentW := K.center σ.1 σ.2 w i Araw hyP hVisW
        have hValW : valQ yQ = ∑ l : Fin r, (f l (H.chart i yQ.1).1) • v l :=
          (hValQChart yQ i hyP).trans (hValEq yQ.1 hWxW yQ.2 i hyP)
        change f k (K.chartChange i Araw (atlasCoord seed.phi (seed.sky σ.1 σ.2 w) Araw)).1 =
          coord k (valQ yQ)
        rw [hCentW.2, hValW, map_sum]
        simp only [map_smul, hCoordSelf, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rfl
      exact (hDiffQ.congr_of_eventuallyEq hAgreeZ.symm).differentiableWithinAt
    have hCoc : IsP1P1Cocycle0 0 0 2 (φ k) := by
      intro σ τ p hp
      change p1p1Mult 0 0 σ τ p * φ k τ (p1p1Coord σ τ p) - φ k σ p = 0
      have hMult : p1p1Mult 0 0 σ τ p = 1 := by
        unfold p1p1Mult p1FactorMult
        split_ifs <;> simp
      rw [hMult, one_mul]
      change coord k (valQ (K.central (skySpinChart τ.1 τ.2 (p1p1Coord σ τ p)))) -
        coord k (valQ (K.central (skySpinChart σ.1 σ.2 p))) = 0
      rw [d1_asc_p1p1_same_coord σ τ hp, sub_self]
    obtain ⟨c, hc, _⟩ := hH3Const 2 (φ k) (by norm_num) hCoch hCoc
    refine ⟨c, fun u => ?_⟩
    obtain ⟨σ, p, hp, rfl⟩ := d1_asc_sky_chart_cover_radius_two u
    exact hc σ p hp
  choose c hc using hφConst
  -- Show `t = d1_asc_constSection H J (∑ k, c k • v k)` at every point `x : X`
  refine ⟨∑ k : Fin r, c k • v k, ?_⟩
  apply Subtype.ext
  funext ⟨x, _⟩
  by_cases hxQ : x ∈ Q
  · obtain ⟨i, hi⟩ := P.cover x hxQ
    obtain ⟨f, Wq, Wx, _, _, _, hWxo, hxWx, hWxP, _, hValEq, hConstAtX⟩ :=
      d1_asc_local_tang hQuot hAgree H P residue hnil reduce hSmall J hJ t v hvKer coord
        hTensorExpand htKer x i hi hxQ
    apply hConstAtX c
    intro k
    let emb : (ℂ × ℂ) → D1SkyAdaptedPoint := fun q => (q, 0)
    have hZero : (H.chart i x).2 = 0 := (P.central i ⟨x, hi⟩).mp hxQ
    have hTgt : emb (H.chart i x).1 ∈ (H.chart i).target := by
      have hEq : emb (H.chart i x).1 = H.chart i x := Prod.ext rfl hZero.symm
      rw [hEq]
      exact (H.chart i).map_source (P.inChart i hi)
    have hSymmAt : (H.chart i).symm (emb (H.chart i x).1) = x := by
      have hEq : emb (H.chart i x).1 = H.chart i x := Prod.ext rfl hZero.symm
      rw [hEq]
      exact (H.chart i).left_inv (P.inChart i hi)
    have hEmbCont : Continuous emb := continuous_id.prodMk continuous_const
    have hNearTgt : ∀ᶠ q in 𝓝 (H.chart i x).1, emb q ∈ (H.chart i).target :=
      hEmbCont.continuousAt.preimage_mem_nhds ((H.chart i).open_target.mem_nhds hTgt)
    have hSymmCont : ContinuousAt (fun q => (H.chart i).symm (emb q)) (H.chart i x).1 :=
      ((H.chart i).continuousOn_symm.continuousAt ((H.chart i).open_target.mem_nhds hTgt)).comp
        hEmbCont.continuousAt
    have hNearWx : ∀ᶠ q in 𝓝 (H.chart i x).1, (H.chart i).symm (emb q) ∈ Wx :=
      hSymmCont.preimage_mem_nhds (hWxo.mem_nhds (hSymmAt.symm ▸ hxWx))
    filter_upwards [hNearTgt, hNearWx] with q hqTgt hqWx
    let y : X := (H.chart i).symm (emb q)
    have hyP : y ∈ P.patch i := hWxP hqWx
    have hyChart : H.chart i y = (q, 0) := (H.chart i).right_inv hqTgt
    have hyQ : y ∈ Q := (P.central i ⟨y, hyP⟩).mpr (congrArg Prod.snd hyChart)
    have hValY : valQ ⟨y, hyQ⟩ = ∑ l : Fin r, (f l q) • v l := by
      have h1 := (hValQChart ⟨y, hyQ⟩ i hyP).trans (hValEq y hqWx hyQ i hyP)
      simpa only [hyChart] using h1
    have hck : coord k (valQ ⟨y, hyQ⟩) = c k := by
      have hu : K.central (K.central.symm ⟨y, hyQ⟩) = ⟨y, hyQ⟩ := K.central.apply_symm_apply ⟨y, hyQ⟩
      rw [← hu]
      exact hc k (K.central.symm ⟨y, hyQ⟩)
    rw [hValY, map_sum] at hck
    simpa only [map_smul, hCoordSelf, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hck
  · have hTop : J x = ⊤ := hJ.2.2.1 x hxQ
    have hSub : Subsingleton (H.ArtinQuotientStalk A J x) := by
      change Subsingleton (H.ArtinStalk A x ⧸ J x)
      rw [hTop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _

/-! ### Induction on Nilpotency Index of `ker residue` -/

private lemma d1_asc_constSec_surjective_of_pow
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    (hAgree : T_d_1_analytic_quotient_neighborhood_agreement)
    (hH3Const : ∀ (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
      IsP1P1Cochain0 R f → IsP1P1Cocycle0 0 0 R f →
      ∃! c : ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f σ p = c)
    (hSkyCont : ∀ a b, Continuous (skySpinChart a b))
    {ι I X : Type} [TopologicalSpace X]
    (seed : RawCentralContactSeed ι)
    (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
    (P : D1AdaptedGraphCharts H Q) (K : D1RawSkyAdaptedComparison seed P) :
    ∀ (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
      (residue : A →ₐ[ℂ] ℂ),
      (RingHom.ker residue.toRingHom) ^ N = ⊥ →
      ∀ (J : ∀ x : X, Ideal (H.ArtinStalk A x)),
        D1EmbeddedSkyArtinDeform H P residue J →
        Function.Surjective (d1_asc_constSection H J) := by
  intro N
  induction N with
  | zero =>
    intro A _ _ _ residue hPow J _ s
    have hOne : (1 : A) ∈ (⊥ : Ideal A) := by
      rw [← hPow, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have h01 : (1 : A) = 0 := Ideal.mem_bot.mp hOne
    have hSubA : Subsingleton A := subsingleton_of_zero_eq_one h01.symm
    refine ⟨0, ?_⟩
    apply Subtype.ext; funext x
    have hSubSt : Subsingleton (H.ArtinStalk A x.1) := by
      refine ⟨fun u v => ?_⟩
      have h0 (w : H.ArtinStalk A x.1) : w = 0 :=
        w.inductionOn (fun a g => by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
          (fun w₁ w₂ h₁ h₂ => by rw [h₁, h₂, add_zero])
      exact (h0 u).trans (h0 v).symm
    have hSubQ : Subsingleton (H.ArtinQuotientStalk A J x.1) :=
      ⟨fun u v => Quotient.inductionOn₂' u v fun a b => congrArg (Ideal.Quotient.mk (J x.1)) (Subsingleton.elim a b)⟩
    exact Subsingleton.elim _ _
  | succ N ih =>
    intro A _ _ _ residue hPow J hJ s
    have hnil : IsNilpotent (RingHom.ker residue.toRingHom) := ⟨N + 1, hPow⟩
    by_cases hN0 : N = 0
    · subst hN0
      have hKerBot : RingHom.ker residue.toRingHom = ⊥ := by
        simpa only [zero_add, pow_one] using hPow
      let reduce : A →ₐ[ℂ] (Fin 0 → ℂ) :=
        { toFun := fun _ => Fin.elim0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
      have hSmall : ∀ a b : A, residue a = 0 → reduce b = 0 → a * b = 0 := by
        intro a _ ha _
        have ha0 : a = 0 := Ideal.mem_bot.mp (hKerBot ▸ ha)
        rw [ha0, zero_mul]
      have hKerZero : ∀ (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
          (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base))
          (F : A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient →ₐ[A]
            A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base),
          (∀ p, qEquiv (Ideal.Quotient.mk (J x) p) = F (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx p)) →
          d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i x).Base
            (qEquiv (s.val ⟨x, trivial⟩)) = 0 := by
        intro x i hi hx qEquiv _ _
        refine (d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i x).Base
          (qEquiv (s.val ⟨x, trivial⟩))).inductionOn
          (fun c g => by rw [Subsingleton.elim c 0, TensorProduct.zero_tmul])
          (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
      obtain ⟨b, hb⟩ := d1_asc_small_ker_const hQuot hAgree hH3Const hSkyCont seed H P K
        residue hnil reduce (fun _ => ⟨0, Subsingleton.elim _ _⟩) hSmall J hJ s hKerZero
      exact ⟨b, hb.symm⟩
    · have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      let Ismall : Ideal A := (RingHom.ker residue.toRingHom) ^ N
      let A₀ := A ⧸ Ismall
      let reduce : A →ₐ[ℂ] A₀ := Ideal.Quotient.mkₐ ℂ Ismall
      have hsurj : Function.Surjective reduce := Ideal.Quotient.mk_surjective
      have hLeKer : Ismall ≤ RingHom.ker residue.toRingHom :=
        (Ideal.pow_le_pow_right hNpos).trans (by rw [pow_one])
      let residue₀ : A₀ →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ Ismall residue fun a ha => hLeKer ha
      have hResComp : residue₀.comp reduce = residue := by
        ext a; rfl
      have hPow₀ : (RingHom.ker residue₀.toRingHom) ^ N = ⊥ := by
        have hKerEq : RingHom.ker residue₀.toRingHom =
            (RingHom.ker residue.toRingHom).map reduce.toRingHom := by
          apply Ideal.ext
          intro y
          rw [Ideal.mem_map_iff_of_surjective reduce.toRingHom hsurj]
          constructor
          · intro hy
            obtain ⟨a, rfl⟩ := hsurj y
            exact ⟨a, hy, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ha
        rw [hKerEq, ← Ideal.map_pow]
        change Ismall.map (Ideal.Quotient.mk Ismall) = ⊥
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hy
        exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      let J₀ := D1ArtinDeformBaseChange H reduce J
      have hJ₀ : D1EmbeddedSkyArtinDeform H P residue₀ J₀ :=
        d1_asc_base_change_deform hQuot H P residue residue₀ reduce hsurj hResComp hnil J hJ
      -- Push global section `s` down to `A₀`
      let redStalk (x : X) : H.ArtinQuotientStalk A J x →+* H.ArtinQuotientStalk A₀ J₀ x :=
        Ideal.Quotient.lift (J x)
          ((Ideal.Quotient.mk (J₀ x)).comp (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom)
          fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
      let s₀ : H.ArtinQuotientSections A₀ J₀ isOpen_univ :=
        ⟨fun x => redStalk x.1 (s.val x), fun x => by
          obtain ⟨V, hV, hVU, hxV, sec, hsec⟩ := s.property x
          let sec₀ : H.ArtinSections A₀ hV :=
            ⟨fun y => d1_graphCoefficientReduce reduce (H.Stalk y.1) (sec.val y), fun y => by
              obtain ⟨W, hW, hWV, hyW, v, hv⟩ := sec.property y
              refine ⟨W, hW, hWV, hyW,
                Algebra.TensorProduct.map reduce (AlgHom.id ℂ (H.Representatives W)) v, fun z => ?_⟩
              change d1_graphCoefficientReduce reduce (H.Stalk z.1) (sec.val ⟨z.1, hWV z.property⟩) = _
              rw [hv z]
              refine v.inductionOn (fun a b => rfl) (fun u w hu hw => by simp only [map_add, hu, hw])⟩
          refine ⟨V, hV, hVU, hxV, sec₀, fun y => ?_⟩
          change redStalk y.1 (s.val ⟨y.1, hVU y.property⟩) = _
          rw [hsec y]
          rfl⟩
      let _ : Module.Finite ℂ A₀ := Module.Finite.of_surjective reduce.toLinearMap hsurj
      obtain ⟨a₀, ha₀⟩ := ih A₀ residue₀ hPow₀ J₀ hJ₀ s₀
      obtain ⟨a, rfl⟩ := hsurj a₀
      let t : H.ArtinQuotientSections A J isOpen_univ := s - d1_asc_constSection H J a
      have hSmall : ∀ u v : A, residue u = 0 → reduce v = 0 → u * v = 0 := by
        intro u v hu hv
        have hvMem : v ∈ Ismall := Ideal.Quotient.eq_zero_iff_mem.mp hv
        have hMulMem : u * v ∈ (RingHom.ker residue.toRingHom) ^ (N + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul hu hvMem
        rw [hPow] at hMulMem
        exact Ideal.mem_bot.mp hMulMem
      have htKer : ∀ (x : X) (i : I) (hi : x ∈ P.patch i) (hx : x ∈ Q)
          (qEquiv : H.ArtinQuotientStalk A J x ≃ₐ[A] (A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base))
          (F : A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Ambient →ₐ[A]
            A ⊗[ℂ] (d1_adaptedGraphPoint (H := H) i x).Base),
          (∀ p, qEquiv (Ideal.Quotient.mk (J x) p) = F (d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx p)) →
          d1_graphCoefficientReduce reduce (d1_adaptedGraphPoint (H := H) i x).Base
            (qEquiv (t.val ⟨x, trivial⟩)) = 0 := by
        intro x i hi hx qEquiv F hqEq
        let C := d1_adaptedGraphPoint (H := H) i x
        have hRed0 : redStalk x (t.val ⟨x, trivial⟩) = 0 := by
          have hs₀x := congrArg (fun f : H.ArtinQuotientSections A₀ J₀ isOpen_univ => f.val ⟨x, trivial⟩) ha₀
          change redStalk x (s.val ⟨x, trivial⟩ - Ideal.Quotient.mk (J x) (a ⊗ₜ[ℂ] 1)) = 0
          rw [map_sub]
          have hSub : redStalk x (s.val ⟨x, trivial⟩) = Ideal.Quotient.mk (J₀ x) (reduce a ⊗ₜ[ℂ] 1) := hs₀x.symm
          exact sub_eq_zero.mpr hSub
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (t.val ⟨x, trivial⟩)
        rw [← hp] at hRed0 ⊢
        have hpMem : d1_graphCoefficientReduce reduce (H.Stalk x) p ∈ J₀ x :=
          Ideal.Quotient.eq_zero_iff_mem.mp hRed0
        have hSurjSt : Function.Surjective (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom := by
          intro v
          refine v.inductionOn (fun c₀ g => by
            obtain ⟨c, rfl⟩ := hsurj c₀; exact ⟨c ⊗ₜ[ℂ] g, rfl⟩)
            (fun v₁ v₂ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ => ⟨u₁ + u₂, by rw [map_add, h₁, h₂]⟩)
        obtain ⟨q, hqJ, hqp⟩ :=
          (Ideal.mem_map_iff_of_surjective (d1_graphCoefficientReduce reduce (H.Stalk x)).toRingHom hSurjSt).mp hpMem
        have hqp' : d1_graphCoefficientReduce reduce (H.Stalk x) q =
            d1_graphCoefficientReduce reduce (H.Stalk x) p := hqp
        have hDiff : d1_graphCoefficientReduce reduce (H.Stalk x) (p - q) = 0 := by
          rw [map_sub, hqp', sub_self]
        -- Since `q ∈ J x`, `qEquiv (mk (J x) p) = qEquiv (mk (J x) (p - q)) = F (a (p - q))`
        have hEqPq : Ideal.Quotient.mk (J x) p = Ideal.Quotient.mk (J x) (p - q) := by
          rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hqJ, sub_zero]
        rw [hEqPq, hqEq]
        -- Note `(reduce ⊗ id) (a (p - q)) = 0`, so `a (p - q) ∈ ker (reduce ⊗ id)`
        let aMap := d1_adaptedArtinStalkEquiv A P i ⟨x, hi⟩ hx
        have hAmbKer : d1_graphCoefficientReduce reduce C.Ambient (aMap (p - q)) = 0 := by
          have hc := congrArg (fun f : H.ArtinStalk A x →+* A₀ ⊗[ℂ] C.Ambient => f (p - q))
            (d1_asc_reduce_comp_congr reduce (d1_adaptedStalkEquiv P i ⟨x, hi⟩ hx))
          refine hc.trans ?_
          change (Algebra.TensorProduct.congr (AlgEquiv.refl : A₀ ≃ₐ[A₀] A₀)
            (d1_adaptedStalkEquiv P i ⟨x, hi⟩ hx)) (d1_graphCoefficientReduce reduce (H.Stalk x) (p - q)) = 0
          rw [hDiff, map_zero]
        -- Use `F₀` commuting with `reduce ⊗ id`!
        let eval₀ : C.Ambient →ₐ[ℂ] A₀ ⊗[ℂ] C.Base :=
          (d1_graphCoefficientReduce reduce C.Base).comp
            ((F.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight)
        let F₀ : A₀ ⊗[ℂ] C.Ambient →ₐ[A₀] A₀ ⊗[ℂ] C.Base := d1_chart_parameter_extension eval₀
        have hComm (u : A ⊗[ℂ] C.Ambient) :
            F₀ (d1_graphCoefficientReduce reduce C.Ambient u) =
              d1_graphCoefficientReduce reduce C.Base (F u) := by
          refine u.inductionOn (fun c w => ?_) (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
          have hL : F₀ (reduce c ⊗ₜ[ℂ] w) =
              (reduce c ⊗ₜ[ℂ] (1 : C.Base)) * d1_graphCoefficientReduce reduce C.Base (F (1 ⊗ₜ[ℂ] w)) := rfl
          have hR : F (c ⊗ₜ[ℂ] w) = (c ⊗ₜ[ℂ] (1 : C.Base)) * F (1 ⊗ₜ[ℂ] w) := d1_asc_algHom_tmul F c w
          change F₀ (reduce c ⊗ₜ[ℂ] w) = d1_graphCoefficientReduce reduce C.Base (F (c ⊗ₜ[ℂ] w))
          rw [hL, hR, map_mul]
          rfl
        rw [← hComm (aMap (p - q)), hAmbKer, map_zero]
      obtain ⟨b, hb⟩ := d1_asc_small_ker_const hQuot hAgree hH3Const hSkyCont seed H P K
        residue hnil reduce hsurj hSmall J hJ t htKer
      refine ⟨a + b, ?_⟩
      rw [map_add, ← hb]
      apply Subtype.ext; funext x
      change (d1_asc_constSection H J a).val x + (s.val x - (d1_asc_constSection H J a).val x) = s.val x
      abel

/-! ### Main Theorem -/

set_option maxHeartbeats 600000 in
theorem S_d_1_artin_sky_constancy_v1_v1
    (hQuot : T_d_1_flat_analytic_graph_quotient)
    (hAgree : T_d_1_analytic_quotient_neighborhood_agreement)
    (hH3 : T_h_3_complete_point_objects_v1)
    (hSky : T_4_2_sky_open_presentation) :
    T_d_1_artin_sky_constancy_v1 := by
  have hPart1 : ∀ {ι I X A : Type} [TopologicalSpace X]
      [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
      (seed : RawCentralContactSeed ι)
      (H : D1AnalyticAtlas X D1SkyAdaptedPoint I) {Q : Set X}
      (P : D1AdaptedGraphCharts H Q),
      D1RawSkyAdaptedComparison seed P →
      ∀ (residue : A →ₐ[ℂ] ℂ),
        IsNilpotent (RingHom.ker residue.toRingHom) →
        ∀ J : ∀ x : X, Ideal (H.ArtinStalk A x),
          D1EmbeddedSkyArtinDeform H P residue J →
          ∃ e : A ≃+* H.ArtinQuotientSections A J isOpen_univ,
            ∀ (a : A) (x : (Set.univ : Set X)),
              (e a).val x = Ideal.Quotient.mk (J x.1) (a ⊗ₜ[ℂ] (1 : H.Stalk x.1)) := by
    intro ι I X A _ _ _ _ seed H Q P K residue hnil J hJ
    obtain ⟨N, hPow⟩ := hnil
    have hInj := d1_asc_constSec_injective hQuot seed H P K residue ⟨N, hPow⟩ J hJ
    have hSurj := d1_asc_constSec_surjective_of_pow hQuot hAgree hH3.2.2.2.1.1 hSky.2.1
      seed H P K N A residue hPow J hJ
    exact ⟨RingEquiv.ofBijective (d1_asc_constSection H J) ⟨hInj, hSurj⟩, fun _ _ => rfl⟩
  refine ⟨hPart1, ?_⟩
  -- Part 2: Functorial passive-coordinate constancy
  intro ι I X _ seed H Q P K d b
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ residue hnil J hJ
    obtain ⟨e, he⟩ := hPart1 seed H P K residue hnil J hJ
    let bSec (k : Fin d) : H.ArtinQuotientSections A J isOpen_univ :=
      ⟨fun x => Ideal.Quotient.mk (J x.1) ((1 : A) ⊗ₜ[ℂ] H.representativeGerm x (b k)), fun x =>
        ⟨Set.univ, isOpen_univ, Subset.rfl, trivial,
          ⟨fun y => (1 : A) ⊗ₜ[ℂ] H.representativeGerm y (b k), fun y =>
            ⟨Set.univ, isOpen_univ, Subset.rfl, trivial, (1 : A) ⊗ₜ[ℂ] b k, fun _ => rfl⟩⟩,
          fun _ => rfl⟩⟩
    refine ⟨fun k => e.symm (bSec k), fun k x => ?_, fun bA' hbA' => ?_⟩
    · have h1 := congrArg (fun s : H.ArtinQuotientSections A J isOpen_univ => s.val ⟨x, trivial⟩)
        (e.apply_symm_apply (bSec k))
      exact h1.symm.trans (he (e.symm (bSec k)) ⟨x, trivial⟩)
    · funext k
      apply e.injective
      apply Subtype.ext; funext ⟨x, _⟩
      rw [he (bA' k) ⟨x, trivial⟩, ← hbA' k x, e.apply_symm_apply]
  · intro A _ _ _ residue hnil J bA hJ hbA k x hxQ
    obtain ⟨i, hi⟩ := P.cover x hxQ
    obtain ⟨qEquiv, F, hqEq, _, hFcent, _⟩ :=
      d1_asc_stalk_quot_equiv hQuot H P residue hnil J hJ i ⟨x, hi⟩ hxQ
    let C := d1_adaptedGraphPoint (H := H) i x
    have hEq := congrArg (fun u => residue (d1_asc_evalTensor A C.point (qEquiv u))) (hbA k x)
    have hRHS : residue (d1_asc_evalTensor A C.point
        (qEquiv (Ideal.Quotient.mk (J x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))))) = residue (bA k) := by
      rw [d1_asc_qEquiv_const H J x C.point qEquiv (bA k), d1_asc_evalTensor_tmul, map_one, one_smul]
    have hLHS : residue (d1_asc_evalTensor A C.point
        (qEquiv (Ideal.Quotient.mk (J x) ((1 : A) ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k))))) =
        (b k).val x := by
      rw [hqEq]
      have hResEv : ∀ u : A ⊗[ℂ] C.Base,
          residue (d1_asc_evalTensor A C.point u) =
            d1_analyticGerm_center C.point (d1_chart_augmentation residue u) := by
        intro u
        refine u.inductionOn (fun a g => ?_) (fun u₁ u₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
        rw [d1_asc_evalTensor_tmul, map_smul, smul_eq_mul]
        change d1_analyticGerm_center C.point g * residue a =
          d1_analyticGerm_center C.point (residue a • g)
        rw [Algebra.smul_def, map_mul, mul_comm]
        rfl
      rw [hResEv]
      change d1_analyticGerm_center C.point
        (d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] d1_adaptedStalkEquiv P i ⟨x, hi⟩ hxQ
          (H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k))))) = (b k).val x
      rw [hFcent]
      rw [d1_asc_center_restrict_adapted H P i ⟨x, hi⟩ hxQ
        (H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k))]
      change ((b k).val ∘ (H.chart i).symm) (H.chart i x) = (b k).val x
      exact congrArg (b k).val ((H.chart i).left_inv (P.inChart i hi))
    exact hRHS.symm.trans (hEq.symm.trans hLHS)
  · intro A A' _ _ _ _ _ _ residue reduce hnil _ J₀ J₁ bA bA' hJ₀ _ hBase hbA hbA' k
    apply d1_asc_constSec_injective hQuot seed H P K residue hnil J₀ hJ₀
    apply Subtype.ext; funext ⟨x, _⟩
    change Ideal.Quotient.mk (J₀ x) (reduce (bA' k) ⊗ₜ[ℂ] (1 : H.Stalk x)) =
      Ideal.Quotient.mk (J₀ x) (bA k ⊗ₜ[ℂ] (1 : H.Stalk x))
    rw [← hbA k x]
    have hDiff : (1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k) -
        bA' k ⊗ₜ[ℂ] (1 : H.Stalk x) ∈ J₁ x :=
      Ideal.Quotient.eq.mp (hbA' k x)
    have hMapMem : d1_graphCoefficientReduce reduce (H.Stalk x)
        ((1 : A') ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k) - bA' k ⊗ₜ[ℂ] (1 : H.Stalk x)) ∈ J₀ x := by
      rw [← congrFun hBase x]
      exact Ideal.mem_map_of_mem _ hDiff
    rw [map_sub] at hMapMem
    change (reduce 1 ⊗ₜ[ℂ] H.representativeGerm (U := Set.univ) ⟨x, trivial⟩ (b k)) -
      (reduce (bA' k) ⊗ₜ[ℂ] (1 : H.Stalk x)) ∈ J₀ x at hMapMem
    rw [map_one] at hMapMem
    exact (Ideal.Quotient.eq.mpr hMapMem).symm

end ProjectiveTwistorEinsteinGerms.Cards
end
