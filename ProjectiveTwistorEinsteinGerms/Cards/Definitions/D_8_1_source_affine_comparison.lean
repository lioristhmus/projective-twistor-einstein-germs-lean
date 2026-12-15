module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

abbrev P81RayChart := Fin 5 → ℂ

abbrev P81AffineChart := P81RayChart × ℂ

abbrev P81ContactForm := P81RayChart → (P81RayChart →L[ℂ] ℂ)

/-- The given chart representatives of a source comparison: the null-ray map,
its contact multiplier, and its translation in the canonical affine coordinate. -/
structure P81SourceComparison where
  ray : OpenPartialHomeomorph P81RayChart P81RayChart
  unit : P81RayChart → ℂ
  shift : P81RayChart → ℂ

def P81SourceComparison.affine (A : P81SourceComparison) (p : P81AffineChart) : P81AffineChart :=
  (A.ray p.1, (A.unit p.1)⁻¹ * p.2 + A.shift p.1)

def P81SourceComparison.affineSource (A : P81SourceComparison) : Set P81AffineChart :=
  A.ray.source ×ˢ Set.univ

/-- Holomorphic chart data with the multiplier given by pullback of the actual
contact forms, tested in these coordinates. -/
def P81SourceComparison.IsContactAffine (A : P81SourceComparison)
    (α β : P81ContactForm) : Prop :=
  AnalyticOnNhd ℂ (A.ray : P81RayChart → P81RayChart) A.ray.source ∧
  AnalyticOnNhd ℂ (A.ray.symm : P81RayChart → P81RayChart) A.ray.target ∧
  AnalyticOnNhd ℂ A.unit A.ray.source ∧
  AnalyticOnNhd ℂ A.shift A.ray.source ∧
  (∀ z ∈ A.ray.source, A.unit z ≠ 0) ∧
  ∀ z ∈ A.ray.source, ∀ v, β (A.ray z) (fderiv ℂ (A.ray : P81RayChart → P81RayChart) z v)
    = A.unit z * α z v

/-- Restrict the base composition to points moving into the second chart.
The domain of the inverse is the corresponding open region of the final chart. -/
def p81ChartComp {X : Type} [TopologicalSpace X] (K L : OpenPartialHomeomorph X X) :
    OpenPartialHomeomorph X X where
  toPartialEquiv := K.toPartialEquiv.trans L.toPartialEquiv
  open_source := by
    change IsOpen (K.source ∩ K ⁻¹' L.source)
    exact K.isOpen_inter_preimage L.open_source
  open_target := by
    change IsOpen (L.target ∩ L.symm ⁻¹' K.target)
    exact L.symm.isOpen_inter_preimage K.open_target
  continuousOn_toFun := by
    change ContinuousOn (L ∘ K) (K.source ∩ K ⁻¹' L.source)
    exact L.continuousOn.comp (K.continuousOn.mono fun _ h => h.1) (fun _ h => h.2)
  continuousOn_invFun := by
    change ContinuousOn (K.symm ∘ L.symm) (L.target ∩ L.symm ⁻¹' K.target)
    exact K.symm.continuousOn.comp (L.symm.continuousOn.mono fun _ h => h.1) (fun _ h => h.2)

def P81SourceComparison.comp (A B : P81SourceComparison) : P81SourceComparison where
  ray := p81ChartComp A.ray B.ray
  unit z := B.unit (A.ray z) * A.unit z
  shift z := (B.unit (A.ray z))⁻¹ * A.shift z + B.shift (A.ray z)

def P81SourceComparison.identity (U : Set P81RayChart) (hU : IsOpen U) : P81SourceComparison where
  ray := OpenPartialHomeomorph.ofSet U hU
  unit _ := 1
  shift _ := 0

def P81SourceComparison.inverse (A : P81SourceComparison) : P81SourceComparison where
  ray := A.ray.symm
  unit w := (A.unit (A.ray.symm w))⁻¹
  shift w := -(A.unit (A.ray.symm w) * A.shift (A.ray.symm w))

/-- The two paths across a prescribed overlap are defined there and agree.
The region `S` is measured in the source chart of `before`. -/
def P81OverlapSquare {X : Type} [TopologicalSpace X]
    (before after : OpenPartialHomeomorph X X) (F G : X → X) (D E S : Set X) : Prop :=
  S ⊆ before.source ∧ S ⊆ D ∧ Set.MapsTo F S after.source ∧ Set.MapsTo before S E ∧
    Set.EqOn (G ∘ before) (after ∘ F) S

/-- The actual incidence readouts are `j_a = (z_a, τ_a)` on the specified source
boxes. The given incidence lift `f` and affine comparison have the same chart
readout at every point where the comparison is defined. -/
def P81SourceComparison.OnIncidence {X : Type} [TopologicalSpace X] (A : P81SourceComparison)
    (j₁ j₂ : OpenPartialHomeomorph X P81AffineChart) (f : OpenPartialHomeomorph X X) : Prop :=
  f.source ⊆ j₁.source ∧ Set.MapsTo f f.source j₂.source ∧
    Set.MapsTo j₁ f.source A.affineSource ∧ Set.EqOn (A.affine ∘ j₁) (j₂ ∘ f) f.source

end ProjectiveTwistorEinsteinGerms.Cards
