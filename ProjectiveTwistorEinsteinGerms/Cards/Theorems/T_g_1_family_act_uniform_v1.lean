module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The actual G.1 action preserves parameter-uniform Gevrey bounds.
The parameter can be any index set. The compact phase and module domains
are fixed across that set. -/
def T_g_1_family_act_uniform_v1 : Prop :=
  ∀ (ι : Type) (S : Set ι) (V : Set G1Q) (rZ rTheta : ℝ) (m d : ℤ)
    (P : ι → F1ZSym) (f : ι → G1ModForm),
    let U := g1Tube V rZ rTheta
    let W := g1ConeDom V
    IsOpen V → 0 < rZ → 0 < rTheta →
    (∀ μ ∈ S, f1ZIsAnalytic m U (P μ)) →
    (∀ μ ∈ S, g1ModIsAnalytic d W (f μ)) →
    (∀ K : Set F1PhasePt, IsCompact K → K ⊆ U →
      ∃ M A : ℝ, f1DropHasUniformGevrey S K (fun μ => f1ToDrop m (P μ)) M A) →
    (∀ K : Set G1ModPt, IsCompact K → K ⊆ W →
      ∃ M A : ℝ, g1ModHasUniformGevrey S K f M A) →
    ∀ K : Set G1ModPt, IsCompact K → K ⊆ W →
      ∃ M A : ℝ, g1ModHasUniformGevrey S K (fun μ => g1Act m (P μ) (f μ)) M A

end ProjectiveTwistorEinsteinGerms.Cards

end
