module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_graph_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_chart_extension

@[expose] public section

open scoped TensorProduct BigOperators

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A pointed chart in which the central smooth subspace is a graph. The base space
also carries any ordinary analytic parameters. -/
structure D1AnalyticGraphPoint where
  BaseSpace : Type
  Indices : Type
  [baseNorm : NormedAddCommGroup BaseSpace]
  [baseComplex : NormedSpace ℂ BaseSpace]
  [indicesFinite : Fintype Indices]
  [indicesDecidable : DecidableEq Indices]
  point : BaseSpace
  graph : BaseSpace → Indices → ℂ
  analytic : AnalyticAt ℂ graph point

attribute [instance] D1AnalyticGraphPoint.baseNorm D1AnalyticGraphPoint.baseComplex
  D1AnalyticGraphPoint.indicesFinite D1AnalyticGraphPoint.indicesDecidable

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticGraphPoint

abbrev Base (C : D1AnalyticGraphPoint) := D1AnalyticGerm C.point

abbrev Ambient (C : D1AnalyticGraphPoint) := D1AnalyticGerm (C.point, C.graph C.point)

abbrev parameters (C : D1AnalyticGraphPoint) : C.Base →ₐ[ℂ] C.Ambient :=
  d1_analyticGraph_parameters C.point (C.graph C.point)

abbrev restrict (C : D1AnalyticGraphPoint) : C.Ambient →ₐ[ℂ] C.Base :=
  d1_analyticGraph_restrict C.graph C.analytic

abbrev normal (C : D1AnalyticGraphPoint) (i : C.Indices) : C.Ambient :=
  d1_analyticGraph_normal C.graph C.analytic i

end ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticGraphPoint

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The local graph pullback restricted to ordinary germs, with its fixed tangential
coordinates and its central graph. -/
structure D1ArtinGraphLocal (A : Type) [CommRing A] [Algebra ℂ A]
    (residue : A →ₐ[ℂ] ℂ) (C : D1AnalyticGraphPoint) where
  eval : C.Ambient →ₐ[ℂ] A ⊗[ℂ] C.Base
  parameters : ∀ b, eval (C.parameters b) = 1 ⊗ₜ[ℂ] b
  central : ∀ p, d1_chart_augmentation residue (eval p) = C.restrict p

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.D1ArtinGraphLocal

variable {A : Type} [CommRing A] [Algebra ℂ A] {residue : A →ₐ[ℂ] ℂ} {C : D1AnalyticGraphPoint}

/-- Extension of the graph pullback to the full ambient ring over the coefficients. -/
def extend (F : D1ArtinGraphLocal A residue C) : A ⊗[ℂ] C.Ambient →ₐ[A] A ⊗[ℂ] C.Base :=
  d1_chart_parameter_extension F.eval

theorem extend_tmul (F : D1ArtinGraphLocal A residue C) (a : A) (p : C.Ambient) :
    F.extend (a ⊗ₜ[ℂ] p) = (a ⊗ₜ[ℂ] (1 : C.Base)) * F.eval p := rfl

@[simp]
theorem extend_germ (F : D1ArtinGraphLocal A residue C) (p : C.Ambient) :
    F.extend (1 ⊗ₜ[ℂ] p) = F.eval p := by
  rw [extend_tmul, ← Algebra.TensorProduct.one_def, one_mul]

@[simp]
theorem extend_parameters (F : D1ArtinGraphLocal A residue C) (x : A ⊗[ℂ] C.Base) :
    F.extend (d1_artinGraph_parameters A C.point (C.graph C.point) x) = x := by
  refine x.inductionOn (fun a b => ?_) (fun x y hx hy => ?_)
  · rw [d1_artinGraph_parameters_tmul, extend_tmul]
    change (a ⊗ₜ[ℂ] (1 : C.Base)) * F.eval (C.parameters b) = _
    rw [F.parameters, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [map_add, hx, hy]

/-- The normal-coordinate values of the graph in its own chart. -/
def normalValues (F : D1ArtinGraphLocal A residue C) (i : C.Indices) : A ⊗[ℂ] C.Base :=
  F.eval (C.normal i)

/-- Restrict a normalized thickened graph pullback to ordinary ambient germs. -/
def ofExtended (F : A ⊗[ℂ] C.Ambient →ₐ[A] A ⊗[ℂ] C.Base)
    (hparameters : ∀ b, F (d1_artinGraph_parameters A C.point (C.graph C.point) b) = b)
    (hcentral : ∀ p, d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] p)) = C.restrict p) :
    D1ArtinGraphLocal A residue C where
  eval := (F.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight
  parameters b := by
    change F (1 ⊗ₜ[ℂ] C.parameters b) = 1 ⊗ₜ[ℂ] b
    rw [← d1_artinGraph_parameters_tmul (A := A), hparameters]
  central := hcentral

theorem extend_ofExtended (F : A ⊗[ℂ] C.Ambient →ₐ[A] A ⊗[ℂ] C.Base)
    (hparameters : ∀ b, F (d1_artinGraph_parameters A C.point (C.graph C.point) b) = b)
    (hcentral : ∀ p, d1_chart_augmentation residue (F (1 ⊗ₜ[ℂ] p)) = C.restrict p) :
    (ofExtended F hparameters hcentral).extend = F := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun a => ((ofExtended F hparameters hcentral).extend.commutes a).trans (F.commutes a).symm
  · ext p
    change (ofExtended F hparameters hcentral).extend (1 ⊗ₜ[ℂ] p) = F (1 ⊗ₜ[ℂ] p)
    exact extend_germ (ofExtended F hparameters hcentral) p

end ProjectiveTwistorEinsteinGerms.Cards.D1ArtinGraphLocal

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Apply the coefficient reduction on an analytic chart ring. -/
abbrev d1_graphCoefficientReduce {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A]
    [Algebra ℂ A'] (reduce : A' →ₐ[ℂ] A) (B : Type) [CommRing B] [Algebra ℂ B] :
    A' ⊗[ℂ] B →ₐ[ℂ] A ⊗[ℂ] B :=
  Algebra.TensorProduct.map reduce (AlgHom.id ℂ B)

/-- A change of pointed analytic charts, written in the direction of pullback on
ambient germs. Its restriction is the pointed change of chart on the central graph. -/
structure D1AnalyticGraphOverlap (C D : D1AnalyticGraphPoint) where
  ambient : C.Ambient ≃ₐ[ℂ] D.Ambient
  base : C.Base ≃ₐ[ℂ] D.Base
  central : ∀ p, D.restrict (ambient p) = base (C.restrict p)

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticGraphOverlap

variable {C D E : D1AnalyticGraphPoint}

/-- Composition of the actual ambient and central changes of charts. -/
def trans (φ : D1AnalyticGraphOverlap C D) (ψ : D1AnalyticGraphOverlap D E) :
    D1AnalyticGraphOverlap C E where
  ambient := φ.ambient.trans ψ.ambient
  base := φ.base.trans ψ.base
  central p := (ψ.central (φ.ambient p)).trans (congrArg ψ.base (φ.central p))

/-- Pull back a thickened ambient germ along the change of charts. -/
abbrev extendAmbient (φ : D1AnalyticGraphOverlap C D) (A : Type) [CommRing A] [Algebra ℂ A] :
    A ⊗[ℂ] C.Ambient →ₐ[A] A ⊗[ℂ] D.Ambient :=
  Algebra.TensorProduct.map (AlgHom.id A A) φ.ambient.toAlgHom

/-- The action of the central normal differential in the coordinate bases. -/
def normalMap (φ : D1AnalyticGraphOverlap C D) (A : Type) [CommRing A] [Algebra ℂ A] :
    (D.Indices → A ⊗[ℂ] D.Base) →+ (C.Indices → A ⊗[ℂ] C.Base) where
  toFun a i := Algebra.TensorProduct.map (AlgHom.id A A) φ.base.symm.toAlgHom
    (∑ j, (1 ⊗ₜ[ℂ] D.restrict
      (d1_analyticGerm_directional (φ.ambient (C.normal i)) (0, Pi.single j 1))) * a j)
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero]
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]

end ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticGraphOverlap

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A tangential reparameterization determined by the local graph on the overlap. -/
structure D1ArtinGraphNormalization {A : Type} [CommRing A] [Algebra ℂ A]
    {residue : A →ₐ[ℂ] ℂ} {C D : D1AnalyticGraphPoint}
    (φ : D1AnalyticGraphOverlap C D) (F : D1ArtinGraphLocal A residue D) where
  equiv : A ⊗[ℂ] C.Base ≃ₐ[A] A ⊗[ℂ] D.Base
  agrees : ∀ x, equiv x =
    d1_chart_parameter_extension ((F.eval.comp φ.ambient.toAlgHom).comp C.parameters) x

end ProjectiveTwistorEinsteinGerms.Cards

namespace ProjectiveTwistorEinsteinGerms.Cards.D1ArtinGraphNormalization

variable {A : Type} [CommRing A] [Algebra ℂ A] {residue : A →ₐ[ℂ] ℂ}
  {C D : D1AnalyticGraphPoint} {φ : D1AnalyticGraphOverlap C D} {F : D1ArtinGraphLocal A residue D}

theorem apply_tmul (u : D1ArtinGraphNormalization φ F) (a : A) (b : C.Base) :
    u.equiv (a ⊗ₜ[ℂ] b) = (a ⊗ₜ[ℂ] (1 : D.Base)) * F.eval (φ.ambient (C.parameters b)) := by
  rw [u.agrees]
  rfl

theorem same (u v : D1ArtinGraphNormalization φ F) : u.equiv = v.equiv :=
  AlgEquiv.ext fun x => (u.agrees x).trans (v.agrees x).symm

theorem augmentation (u : D1ArtinGraphNormalization φ F) (x : A ⊗[ℂ] C.Base) :
    d1_chart_augmentation residue (u.equiv x) = φ.base (d1_chart_augmentation residue x) := by
  refine x.inductionOn (fun a b => ?_) (fun x y hx hy => ?_)
  · rw [apply_tmul, map_mul, F.central, φ.central]
    have hsplit : C.restrict (C.parameters b) = b := d1_analyticGraph_split C.graph C.analytic b
    rw [hsplit]
    change (residue a • (1 : D.Base)) * φ.base b = φ.base (residue a • b)
    rw [map_smul, smul_mul_assoc, one_mul]
  · simp only [map_add, hx, hy]

/-- The graph read in the source chart of the overlap, with its tangential coordinates fixed. -/
def pullback (u : D1ArtinGraphNormalization φ F) : D1ArtinGraphLocal A residue C where
  eval := (u.equiv.symm.toAlgHom.restrictScalars ℂ).comp (F.eval.comp φ.ambient.toAlgHom)
  parameters b := by
    apply u.equiv.injective
    change u.equiv (u.equiv.symm (F.eval (φ.ambient (C.parameters b)))) = u.equiv (1 ⊗ₜ[ℂ] b)
    rw [u.equiv.apply_symm_apply, apply_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  central p := by
    apply φ.base.injective
    change φ.base (d1_chart_augmentation residue (u.equiv.symm (F.eval (φ.ambient p)))) =
      φ.base (C.restrict p)
    rw [← u.augmentation, u.equiv.apply_symm_apply, F.central, φ.central]

@[simp]
theorem pullback_eval (u : D1ArtinGraphNormalization φ F) (p : C.Ambient) :
    u.pullback.eval p = u.equiv.symm (F.eval (φ.ambient p)) := rfl

/-- The defect of two local lifts, measured in the first set of normal coordinates. -/
def defect (u : D1ArtinGraphNormalization φ F) (G : D1ArtinGraphLocal A residue C) :
    C.Indices → A ⊗[ℂ] C.Base :=
  G.normalValues - u.pullback.normalValues

end ProjectiveTwistorEinsteinGerms.Cards.D1ArtinGraphNormalization

end
