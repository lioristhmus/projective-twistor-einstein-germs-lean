module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1

/-!
# Flat reference scalar family definitions (Section 5, v1)

Pure definition card for `sourceFlatScalar`, `flatScalarReferencePoint`, and
`scalarBaseShift` on `D_5_moser_scalar_defs_v1` (`D_2_4_generation_interfaces_v2`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

def sourceFlatScalar (i : K5Chart) (x : MPt) (q : K5Dir) : ℂ :=
  x (p1Hat i.2, p1Hat i.1) + q 0 * x (p1Other i.2, p1Hat i.1) +
  q 1 * x (p1Hat i.2, p1Other i.1) + q 0 * q 1 * x (p1Other i.2, p1Other i.1)

def flatScalarReferencePoint (σ : P1P1Chart) (x : MPt) (u : ℂ × ℂ) : P9Pt :=
  k5Jet1 (sourceFlatScalar σ.swap x) ![u.1, u.2]

/-- Read the displacement of the marked base in the original northern
frame, using exactly the manuscript's four-evaluation operator. -/
def scalarBaseShift (e : ℂ × ℂ → ℂ) : MPt :=
  generationEvaluation (fun q => e (q 0, q 1))

end ProjectiveTwistorEinsteinGerms.Cards
