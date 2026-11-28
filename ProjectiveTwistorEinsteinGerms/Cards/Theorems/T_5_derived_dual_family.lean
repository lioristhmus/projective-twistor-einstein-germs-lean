module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Family version (manuscript 692, "the same inequalities prove the family statement") at the
coefficient level: a parameter family of arrays is a holomorphic family of normal arrays of
weight `-6` (common open base, supported, one exponential bound, holomorphic coefficients) if and
only if its derived dual arrays form such a family of weight `2`. -/
def T_5_derived_dual_family : Prop :=
  ∀ (k : ℕ) (T : Set (Fin k → ℂ)) (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ),
    IsCechHoloArrayFamily (-6) k T c ↔
      IsCechHoloArrayFamily 2 k T (fun t => derivedDualArray (c t))

end ProjectiveTwistorEinsteinGerms.Cards
