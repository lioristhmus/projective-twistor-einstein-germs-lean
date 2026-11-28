module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cech_square

/-!
# Fixed flat presentation definitions (Section 6)

Pure definition card constructing the concrete flat chart presentation
`fixedFlatGenerationPresentation` and its flat hit coordinates, speed, and time on
`D_2_4_generation_interfaces_v2`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- The complementary contravariant labels, in unprimed-first order. -/
def fixedFlatPhysicalChart : K5Chart ≃ Bool × Bool where
  toFun c := (!c.2, !c.1)
  invFun c := (!c.2, !c.1)
  left_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  right_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- The geometric part of the presentation, with the two cochain operations
passed in as fixed data. -/
def fixedFlatGenerationPresentation
    (liftCorrection : (m : ℕ) → D5C m → K5Chart → K5Chart → P9Pt → ℂ)
    (repair : (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → K5Chart → K5Chart → P9Pt → ℂ) :
    GenerationPresentation where
  physicalChart := fixedFlatPhysicalChart
  toPhysical := fun _ => generationFlatToPhysical
  fromPhysical := fun _ => generationFlatFromPhysical
  independent := fun i j => wChartNumber j < wChartNumber i
  liftCorrection := liftCorrection
  repair := repair

def fixedFlatPosition (i : K5Chart) (z : P9Pt) : Point :=
  hitBase (fixedFlatPhysicalChart i) (generationFlatToPhysical z)

def fixedFlatDirection (i : K5Chart) (z : P9Pt) : Point :=
  nullDir (fixedFlatPhysicalChart i) (hitDir (generationFlatToPhysical z))

def flatHitPivot (c : Bool × Bool) : Index := (p1Hat c.1, p1Hat c.2)

def fixedFlatHitSpeed (i j : K5Chart) (z : P9Pt) : ℂ :=
  fixedFlatDirection i z (flatHitPivot (fixedFlatPhysicalChart j))

def fixedFlatHitTime (i j : K5Chart) (z : P9Pt) : ℂ :=
  -(fixedFlatPosition i z (flatHitPivot (fixedFlatPhysicalChart j))) / fixedFlatHitSpeed i j z

end ProjectiveTwistorEinsteinGerms.Cards
