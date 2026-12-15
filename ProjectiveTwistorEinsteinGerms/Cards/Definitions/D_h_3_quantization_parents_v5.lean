module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Matrix Topology BigOperators

/-- A normalized local contact lift at the indicated point. The
algebra map acts on actual symbols, in the direction contravariant
to the phase. -/
def H3LocalOperatorGermV5 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) : Prop :=
    ∃ (Ω : Set F) (S U : Set F1PhasePt)
      (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
      let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
      IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
      (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
      (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
      ∀ μ ∈ Ω, ∀ z ∈ U,
        let y := f1PhaseToContact z
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)

/-- The two maps are inverse on corresponding germs. It is sufficient
for the images to lie in the opposite chart on the subdomains that
are being compared. In particular the two outer windows need not be
carried to one another. -/
structure H3ConicPairV5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Set E) (X Y : Set F1PhasePt) (f r : E → F1PhasePt → F1PhasePt)
    (k j : E → F1ZSym → F1ZSym) : Prop where
  base : IsOpen W
  first : IsOpen X
  second : IsOpen Y
  cone : f1IsConic X
  cone' : f1IsConic Y
  analytic : AnalyticOnNhd ℂ (fun t : E × F1PhasePt => f t.1 t.2) (W ×ˢ X)
  analytic' : AnalyticOnNhd ℂ (fun t : E × F1PhasePt => r t.1 t.2) (W ×ˢ Y)
  scales : ∀ p ∈ W, ∀ z ∈ X, ∀ c : ℂ, c ≠ 0 →
    f p (z.1,c • z.2) = ((f p z).1,c • (f p z).2)
  scales' : ∀ p ∈ W, ∀ z ∈ Y, ∀ c : ℂ, c ≠ 0 →
    r p (z.1,c • z.2) = ((r p z).1,c • (r p z).2)
  regular : ∀ p ∈ W, ∀ z ∈ X, f p z ∈ Y →
    r p (f p z) = z ∧ H3LocalOperatorGermV5 p z (f p z) k ∧
      ∀ v : F1PhasePt, ∑ a : Fin 3, (f p z).2 a * (fderiv ℂ (f p) z v).1 a =
        ∑ a : Fin 3, z.2 a * v.1 a
  regular' : ∀ p ∈ W, ∀ z ∈ Y, r p z ∈ X →
    f p (r p z) = z ∧ H3LocalOperatorGermV5 p z (r p z) j ∧
      ∀ v : F1PhasePt, ∑ a : Fin 3, (r p z).2 a * (fderiv ℂ (r p) z v).1 a =
        ∑ a : Fin 3, z.2 a * v.1 a
  localize : ∀ p ∈ W, f1IsSheafLocalOpMap Y X (k p) (f p)
  localize' : ∀ p ∈ W, f1IsSheafLocalOpMap X Y (j p) (r p)
  cancel : ∀ p ∈ W, ∀ V U, IsOpen V → f1IsConic V → V ⊆ Y →
    IsOpen U → f1IsConic U → U ⊆ X → MapsTo (f p) U V → MapsTo (r p) V U →
    (∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (j p (k p P)) P) ∧
    (∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn U (k p (j p Q)) Q)

/-- Domain and maps of a single joint vertex with a standard cone. -/
structure H3JointVertexV5 (E : Type) where
  W : Set E
  V : Set H3ModQ
  z : ℝ
  θ : ℝ
  old : Set F1PhasePt
  f : E → F1PhasePt → F1PhasePt
  r : E → F1PhasePt → F1PhasePt
  up : E → F1ZSym → F1ZSym
  down : E → F1ZSym → F1ZSym

/-- Incidence with the actual sky in the original contact chart.
The phase image and the given angle are related at every conic scale.
There is no prescribed action on moving modules in this predicate. -/
structure H3VertexRealizesV5 {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι) (a : H3JointVertexV5 (D × MPt)) : Prop where
  angles : IsOpen a.V
  pos : 0 < a.z
  slope : 0 < a.θ
  pair : H3ConicPairV5 a.W (h3Tube a.V a.z a.θ) a.old a.f a.r a.up a.down
  subset : ∀ p ∈ a.W, a.old ⊆ (O p.1).UOp i
  maps : ∀ p ∈ a.W, MapsTo (a.f p) (h3Tube a.V a.z a.θ) a.old
  axis : ∀ p ∈ a.W, ∀ q ∈ a.V, ∀ t : ℂ, t ≠ 0 →
    let X := O p.1
    let σ := X.modPatch i
    let y := X.Q p.2 σ.1 σ.2 (q 0,q 1)
    AtlasInChart X.OY y i ∧ ∃ u : ℂ, u ≠ 0 ∧
      a.f p (![0,q 0,q 1], ![t,0,0]) = f1ContactToPhase (atlasCoord X.phiY y i) u

/-- A local reading of the supplied algebra isomorphisms and their
inverse comparisons on the original contact overlap. The phase map
is specified by the original multiplier. Here the variable is b alone.
The inverse representatives are tested on smaller local windows. -/
def H3PassiveInvertibleEdgesV5 {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Ω : Set D) (O : D → IndependentOperatorTuple ι)
    (back : D → ι → ι → F1ZSym → F1ZSym) : Prop :=
  ∀ b ∈ Ω, ∀ i j, ∀ y ∈ (O b).OOp i j,
    let g := fun a => f1ContactSymplect ((O a).phiY i j) ((O a).cY i j)
    let s := fun a => f1ContactSymplect ((O a).phiY j i) ((O a).cY j i)
    ∃ (Δ : Set D) (A B : Set F1PhasePt),
      b ∈ Δ ∧ Δ ⊆ Ω ∧ y ∈ A ∧ g b y ∈ B ∧
      (∀ c ∈ Δ, A ⊆ (O c).OOp i j ∧ B ⊆ (O c).OOp j i) ∧
      H3ConicPairV5 Δ A B g s (fun a => (O a).phiOp i j) (fun a => back a i j)

end ProjectiveTwistorEinsteinGerms.Cards
end
