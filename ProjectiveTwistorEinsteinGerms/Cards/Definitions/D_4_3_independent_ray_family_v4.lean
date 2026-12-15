module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix

variable {ι : Type} {k : ℕ}

abbrev R4V := Fin 6 → ℂ
abbrev R4Y := Fin 5 → ℂ
abbrev R4Z := ℂ × ℂ
abbrev R4Base (k : ℕ) := GenerationParam k × MPt
abbrev R4Mat := Matrix (Fin 6) (Fin 6) ℂ

abbrev r4U (S : RayTuple ι) := S.1
abbrev r4O (S : RayTuple ι) := S.2.1
abbrev r4Phi (S : RayTuple ι) := S.2.2.1
abbrev r4Alpha (S : RayTuple ι) := S.2.2.2.1
abbrev r4C (S : RayTuple ι) := S.2.2.2.2.1
abbrev r4Q (S : RayTuple ι) := S.2.2.2.2.2.1
abbrev r4G (S : RayTuple ι) := S.2.2.2.2.2.2.1
abbrev r4H (S : RayTuple ι) := S.2.2.2.2.2.2.2.1
abbrev r4I (S : RayTuple ι) := S.2.2.2.2.2.2.2.2.1
abbrev r4Y (S : RayTuple ι) := S.2.2.2.2.2.2.2.2.2.1
abbrev r4T (S : RayTuple ι) := S.2.2.2.2.2.2.2.2.2.2

abbrev r4Sees (S : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) :=
  AtlasInChart (r4O S) (r4Q S x a b z) i

abbrev r4Coord (S : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) :=
  atlasCoord (r4Phi S) (r4Q S x a b z) i

abbrev r4Chart (S : GenerationParam k → RayTuple ι) (a b : Bool) (i : ι)
    (t : R4Base k × R4Z) := r4Coord (S t.1.1) t.1.2 a b t.2 i

abbrev r4Edge (S : GenerationParam k → RayTuple ι) (a b : Bool) (i j : ι)
    (t : R4Base k × R4Z) := r4G (S t.1.1) i j (r4Chart S a b i t)

/-- Joint holomorphy along the incidence of the actual geometric data,
with open domains in the total space. Only a germ near the central sky
is used. The bundle is given by its transition matrices, with no
choice of its direct image or of a trivialization in the parameters. -/
def IsRayIncidenceFamilyAtV4 (S : GenerationParam k → RayTuple ι)
    (p : GenerationParam k) : Prop :=
  (∀ᶠ y : R4Base k in 𝓝 (p,0),
    IsSkyChartCompatible (r4O (S y.1)) (r4Phi (S y.1)) (r4Q (S y.1) y.2)) ∧
  ∀ a b z i, r4Sees (S p) 0 a b z i →
    (∀ᶠ w : R4Base k × R4Z in 𝓝 ((p,0),z), r4Sees (S w.1.1) w.1.2 a b w.2 i) ∧
    AnalyticAt ℂ (r4Chart S a b i) ((p,0),z) ∧
    (∀ j, r4Sees (S p) 0 a b z j → ∀ m n,
      AnalyticAt ℂ (fun w => r4Edge S a b i j w m n) ((p,0),z)) ∧
    (∀ m n, AnalyticAt ℂ (fun w : R4Base k × R4Z =>
      r4H (S w.1.1) i (r4Chart S a b i w) m n) ((p,0),z)) ∧
    AnalyticAt ℂ (fun w : R4Base k × R4Z =>
      r4I (S w.1.1) i (r4Chart S a b i w)) ((p,0),z) ∧
    AnalyticAt ℂ (fun w : R4Base k × R4Z =>
      r4Y (S w.1.1) i (r4Chart S a b i w)) ((p,0),z) ∧
    AnalyticAt ℂ (fun w : R4Base k × R4Z =>
      r4T (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)

/-- Independent families of regular-normal ray objects. Each member
has the marking and the fibrewise recognition conditions of Definition 2.2.
The displayed numerical parameter is holomorphic. No joint frame, recovered
metric, common source, or equivalence with a generated object is assumed. -/
def IsIndependentRayFamilyV4 (Ω : Set (GenerationParam k)) (L : GenerationParam k → ℂ)
    (S : GenerationParam k → RayTuple ι) : Prop :=
  IsOpen Ω ∧ AnalyticOnNhd ℂ L Ω ∧
    (∀ p ∈ Ω, IsRayObjectT (L p) (S p)) ∧
    ∀ p ∈ Ω, IsRayIncidenceFamilyAtV4 S p

/-- A local trivialization of the direct image. On a whole neighborhood of
the mark the sections of the original bundle are independent over every
sky. Joint regularity is recorded in every chart meeting the central sky. -/
def HasJointRayEvaluationV4 (S : GenerationParam k → RayTuple ι) (p : GenerationParam k)
    (E : R4Base k → Fin 6 → Bool → Bool → R4Z → ι → R4V) : Prop :=
  (∀ᶠ y : R4Base k in 𝓝 (p,0),
    (∀ m, IsSkyVecSection (r4O (S y.1)) (r4Phi (S y.1)) (r4G (S y.1))
      (r4Q (S y.1) y.2) 0 0 (E y m)) ∧
    ∀ a b z i, r4Sees (S y.1) y.2 a b z i →
      LinearIndependent ℂ (fun m => E y m a b z i)) ∧
  ∀ m a b z i, r4Sees (S p) 0 a b z i →
    ∀ᶠ w : R4Base k × R4Z in 𝓝 ((p,0),z),
      DifferentiableAt ℂ (fun u : R4Base k × R4Z => E u.1 m a b u.2 i) w

end ProjectiveTwistorEinsteinGerms.Cards
