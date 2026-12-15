module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- One original presentation is expressed in a prescribed analytic
contact chart of the same separated relative ambient. Domain and
range are open in the total space; their phase-coordinate fibres may
move with the parameter. No mixed quantization or mixed contact map
is supplied. The original point map and contact form are retained. -/
structure H4S3OriginalReadOnRelativeOpenV1
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (G : Set (P × P9Pt)) (refPoint : P → P9Pt → Z)
    (U : Set (P × P9Pt)) (point : P → P9Pt → Z) where
  toRef : P → P9Pt → P9Pt
  fromRef : P → P9Pt → P9Pt
  toFactor : P → P9Pt → ℂ
  to_mem : ∀ z ∈ U, (z.1,toRef z.1 z.2) ∈ G
  from_mem : ∀ z ∈ G, (z.1,fromRef z.1 z.2) ∈ U
  left_inv : ∀ z ∈ U, fromRef z.1 (toRef z.1 z.2) = z.2
  right_inv : ∀ z ∈ G, toRef z.1 (fromRef z.1 z.2) = z.2
  same_point : ∀ z ∈ U, point z.1 z.2 = refPoint z.1 (toRef z.1 z.2)
  to_an : AnalyticOnNhd ℂ (fun z : P × P9Pt => toRef z.1 z.2) U
  from_an : AnalyticOnNhd ℂ (fun z : P × P9Pt => fromRef z.1 z.2) G
  to_contact : ∀ z ∈ U, toFactor z.1 z.2 ≠ 0 ∧
    ∀ v : P9Pt, p81ContactForm (toRef z.1 z.2) (fderiv ℂ (toRef z.1) z.2 v) =
      toFactor z.1 z.2 * p81ContactForm z.2 v

end ProjectiveTwistorEinsteinGerms.Cards
end
