module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_kappa_reference_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed O(−2) reference from operator chart j to chart i.
The point map is directed from i to j, with the unprimed switch first. -/
def h5K5RefOp (i j : K5Chart) (P : F1ZSym) : F1ZSym :=
  let Q := if i.1 = j.1 then P else h5PiRefRaw P
  if i.2 = j.2 then Q else h5KappaRefOp Q

end ProjectiveTwistorEinsteinGerms.Cards
end
