module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.1c: Coefficientwise Associativity of the Full Analytic Action `g1Act`
(`T_g_1c_action_assoc_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
general coefficientwise associativity `(P ∘ Q) · f = P · (Q · f)` of Lemma G.1
(`T_g_1_local_model_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stage-1c of Lemma G.1: general coefficientwise associativity `(P ∘ Q) · f = P · (Q · f)`
for analytic microdifferential symbols acting on analytic normal forms. -/
def T_g_1c_action_assoc_v1 : Prop :=
  ∀ (V : Set G1Q) (rZ rTheta : ℝ),
    IsOpen V → 0 < rZ → 0 < rTheta →
    let U := g1Tube V rZ rTheta
    let W := g1ConeDom V
    ∀ (m n d : ℤ) (P Q : F1ZSym) (f : G1ModForm),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
      g1ModEqOn W (g1Act (m + n) (f1ZProd m n P Q) f) (g1Act m P (g1Act n Q f))

end ProjectiveTwistorEinsteinGerms.Cards
