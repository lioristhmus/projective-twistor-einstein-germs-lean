module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The unimodular spin factor of the chart `c`, polynomial in the direction coordinate `z`. -/
def markedScreenSpinBasis (c : Bool) (z : ℂ) : FullSpinGroup.Factor :=
  if c then ⟨!![z, -1; 1, 0],by simp [Matrix.det_fin_two]⟩
       else ⟨!![1, 0; z, 1],by simp [Matrix.det_fin_two]⟩

def markedScreenCoordinate (i p : Index) : ℂ := if p=i then 1 else 0

def markedScreenReferenceBasis : Matrix Index Index ℂ := Matrix.of fun p j =>
  if j = (0,0) then markedScreenCoordinate (0,0) p
  else if j = (0,1) then markedScreenCoordinate (1,1) p
  else if j = (1,0) then markedScreenCoordinate (0,1) p - (1/2:ℂ)*markedScreenCoordinate (1,0) p
  else Complex.I * (markedScreenCoordinate (0,1) p + (1/2:ℂ)*markedScreenCoordinate (1,0) p)

/-- On each spin chart this choice depends polynomially on the two
direction coordinates. It fixes both transverse columns at the same cut. -/
def markedInitialScreenBasis (A : Matrix Index Index ℂ) (c : Bool × Bool) (z : ℂ × ℂ) : Matrix Index Index ℂ :=
  A * (FullSpinGroup.vectorMatrix (markedScreenSpinBasis c.1 z.1,markedScreenSpinBasis c.2 z.2) * markedScreenReferenceBasis)

end ProjectiveTwistorEinsteinGerms.Cards
