module

public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The angular coordinates of the actual cone point in the current sky chart. -/
def h1ProjectiveAngleV1 (p : (ℂ × ℂ) × ℂ) : H3ModQ :=
  ![p.1.1, p.1.2]

/-- The local coordinate of the actual degree-zero line in a fixed standard
presentation. The coordinate is evaluated on the quotient in that presentation. -/
structure H1ProjectiveModelCoordV1 {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    {o : (ℂ × ℂ) × ℂ} (A : H1SymbolStdChart O x i U W o) where
  eval : ∀ p ∈ h1SymbolCone A.V, H1SymbolFiber O x i U (h1SymbolCone A.V) p → ℂ
  on_rep : ∀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone A.V)
    (v : H1SymbolSection (h1SymbolCone A.V)),
    eval p hp (Quot.mk _ v) = opModPrincipal 0 (A.iso v.val) p.1 p.2

/-- Local presentation of a supplied projective line identification over the
angular parent. The relative square and the base canonical factor are read in
their own supplied frames. The line identification is allowed a base unit. -/
structure H1RelativeProjectiveFrameV1 {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (X : Set B) (V : Set H3ModQ) where
  line : B × H3ModQ → ℂ ≃ₗ[ℂ] ℂ
  line_analytic : AnalyticOnNhd ℂ (fun point => line point 1) (X ×ˢ V)
  relativeSquare : B × H3ModQ → ℂ
  relativeSquare_analytic : AnalyticOnNhd ℂ relativeSquare (X ×ˢ V)
  relativeSquare_ne : ∀ point ∈ X ×ˢ V, relativeSquare point ≠ 0
  baseFrame : B → ℂ
  baseFrame_analytic : AnalyticOnNhd ℂ baseFrame X
  baseFrame_ne : ∀ s ∈ X, baseFrame s ≠ 0

/-- The same flat trivialization is evaluated at the current slit point and at
its retained reference. -/
def h1ProjectiveFlatReadV1 (flat : F1ConeCoverIdx → F1QuadricPt → ℂ)
    (I : F1ConeCoverIdx) (z : F1QuadricPt) : ℂ :=
  flat I z / flat ((false, false), false) f1CalibratedConePt

/-- The root coordinate of the actual quotient class in the tensor product of
the pulled-back relative root with the cone local system. -/
def h1ProjectiveFiberReadV1 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {X : Set B} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {W : Set ((ℂ × ℂ) × ℂ)} {o : (ℂ × ℂ) × ℂ} {A : H1SymbolStdChart O x i U W o}
    (M : H1ProjectiveModelCoordV1 A) (C : H1RelativeProjectiveFrameV1 X A.V) (s : B)
    (flat : F1ConeCoverIdx → F1QuadricPt → ℂ) (I : F1ConeCoverIdx) (z : F1QuadricPt)
    (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone A.V)
    (v : H1SymbolFiber O x i U (h1SymbolCone A.V) (h1RootOpMarkV1 I z)) : ℂ :=
  C.line (s, h1ProjectiveAngleV1 (h1RootOpMarkV1 I z))
    (M.eval (h1RootOpMarkV1 I z) hp v) * h1ProjectiveFlatReadV1 flat I z

end ProjectiveTwistorEinsteinGerms.Cards

end
