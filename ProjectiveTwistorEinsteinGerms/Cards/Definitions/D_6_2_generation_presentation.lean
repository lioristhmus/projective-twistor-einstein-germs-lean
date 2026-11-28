module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Choices shared by the finite source rule and the analytic normalization.
The identifications with the prescribed cochain lift and repair are construction
obligations. The evaluation directions are fixed before the original input. -/
structure GenerationPresentation where
  physicalChart : K5Chart ≃ Bool × Bool
  toPhysical : K5Chart → P9Pt → P9Pt
  fromPhysical : K5Chart → P9Pt → P9Pt
  independent : K5Chart → K5Chart → Prop
  liftCorrection : (m : ℕ) → D5C m → K5Chart → K5Chart → P9Pt → ℂ
  repair : (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → K5Chart → K5Chart → P9Pt → ℂ

/-- The sign of the chosen Hilbert contact-line frame under the fixed flat
identification, in the chart labels (primed covector, unprimed covector). -/
def generationHilbertFrameSign (i : K5Chart) : ℂ := if i.1 = i.2 then 1 else -1

/-- The fixed flat chart is the actual marked transverse hit. -/
def generationFlatToPhysical (z : P9Pt) : P9Pt :=
  ![-z 3, z 1, z 0 + z 4 * z 3, -z 2, -z 4]

def generationFlatFromPhysical (z : P9Pt) : P9Pt :=
  ![z 2 - z 4 * z 0, z 1, -z 3, -z 0, -z 4]

/-- The fixed presentation has both north-going seed orientations and an analytic flat
identification between the contact coordinates and the chosen hit coordinates. -/
def IsGenerationPresentation (P : GenerationPresentation) : Prop :=
  P.independent (true, false) (false, false) ∧
  P.independent (false, true) (false, false) ∧
  (∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i)) ∧
  (∀ i, P.physicalChart i = (!i.2, !i.1)) ∧
  P.toPhysical = (fun _ => generationFlatToPhysical) ∧
  P.fromPhysical = (fun _ => generationFlatFromPhysical) ∧
  ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ i,
    AnalyticOnNhd ℂ (P.toPhysical i) (k5Tube δ R) ∧
    ∀ z ∈ k5Tube δ R,
      AnalyticAt ℂ (P.fromPhysical i) (P.toPhysical i z) ∧
      P.fromPhysical i (P.toPhysical i z) = z ∧
      (generationHilbertFrameSign i •
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i
          (P.toPhysical i z)).comp (fderiv ℂ (P.toPhysical i) z) = k5AlphaCLM z

def generationFlatNull (P : GenerationPresentation) (i : K5Chart) (z : P9Pt) : MPt :=
  generationHilbertFrameSign i • nullDir (P.physicalChart i) (-z 2, -z 4)

end ProjectiveTwistorEinsteinGerms.Cards
