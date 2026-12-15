module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric

/-- The extra coordinate t scales only the negative representative.
The numerical label and both change-of-frame matrices are pulled back
from the original base. Amplitude is an independent Cartan variable. -/
def scaledNegativeInputV1 {k : ℕ} (a : GenerationInput k)
    (e : GenerationParam (k + 1) ≃L[ℂ] (GenerationParam k × ℂ)) : GenerationInput (k + 1) where
  base := e ⁻¹' (a.base ×ˢ ball (0 : ℂ) 2)
  retained := e ⁻¹' (a.retained ×ˢ closedBall (0 : ℂ) 1)
  label := fun p => a.label (e p).1
  input := fun p =>
    let f := a.input (e p).1
    (f.1, f.2.1, f.2.2.1, fun z => (e p).2 * f.2.2.2 z)
  spin := fun c p => a.spin c (e p).1
  spinInv := fun c p => a.spinInv c (e p).1

end ProjectiveTwistorEinsteinGerms.Cards
