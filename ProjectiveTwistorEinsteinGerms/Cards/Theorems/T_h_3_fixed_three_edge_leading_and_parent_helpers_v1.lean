module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

/-- Common operator parent for the triple associator and true reverse operator map. -/
def H3OperatorParentForTripleV1 : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {D : Set ℂ} {μ₀ : X} {Ω : Set X}
    {p₀ : F1PhasePt} {N₁ N₂ E₀ : Set F1PhasePt}
    (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → X → F1ZSym → F1ZSym)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → X → F1PhasePt → F1PhasePt)
    (C : ℂ → X → F1ZSym),
    IsOpen Ω → μ₀ ∈ Ω →
    (IsOpen E₀ ∧ f1IsConic E₀ ∧ p₀ ∈ E₀) →
    (∀ a ∈ D, ∀ μ ∈ Ω, f1IsLocalOpMap N₁ E₀ (φ₀₁ a μ) (fun F p => F (Φ₀₁ a μ p))) →
    (∀ a ∈ D, ∀ μ ∈ Ω, f1IsLocalOpMap N₂ N₁ (φ₁₂ a μ) (fun F p => F (Φ₁₂ a μ p))) →
    (∀ a ∈ D, ∀ μ ∈ Ω,
      f1ZIsAnalytic 0 E₀ (C a μ) ∧ f1FirstUnitClass E₀ (C a μ) ∧
      f1ZEqOn E₀ (f1ZProd 0 0 (f1ZAdjoint 0 (C a μ)) (C a μ)) f1ZOne ∧
      f1ZEqOn E₀ (f1ZProd 0 0 (C a μ) (f1ZAdjoint 0 (C a μ))) f1ZOne) →
    (∀ E, IsOpen E → f1IsConic E → p₀ ∈ E →
      ∃ (Θ : Set X) (A : Set F1PhasePt),
        IsOpen Θ ∧ μ₀ ∈ Θ ∧ IsOpen A ∧ f1IsConic A ∧ p₀ ∈ A ∧ A ⊆ E ∧
        ∀ a ∈ D, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m N₂ P →
          f1ZEqOn A (φ₀₁ a μ (φ₁₂ a μ P))
            (f1ZProd m 0 (f1ZProd 0 m (C a μ) (φ₀₂ a μ P)) (f1ZAdjoint 0 (C a μ)))) →
    (∀ E, IsOpen E → f1IsConic E → p₀ ∈ E →
      ∃ (Θ : Set X) (W N₀ W₀ : Set F1PhasePt),
        IsOpen Θ ∧ μ₀ ∈ Θ ∧
        IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧
        IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N₂ ∧
        IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
        ∀ a ∈ D, ∀ μ ∈ Θ,
          f1IsLocalOpMap N₂ W (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
          f1IsLocalOpMap W N₀ (φInv a μ) (fun F p => F (ΦInv a μ p)) ∧
          f1IsLocalOpMap N₀ W₀ (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
          (∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn N₀ (φInv a μ (φ₀₂ a μ P)) P) ∧
          ∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W₀ (φ₀₂ a μ (φInv a μ Q)) Q) →
    ∃ (Ω' : Set X) (W N₀ W₀ : Set F1PhasePt),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E₀ ∧
      IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N₂ ∧
      IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      ∀ a ∈ D, ∀ μ ∈ Ω',
        f1IsLocalOpMap N₁ W (φ₀₁ a μ) (fun F p => F (Φ₀₁ a μ p)) ∧
        f1IsLocalOpMap N₂ N₁ (φ₁₂ a μ) (fun F p => F (Φ₁₂ a μ p)) ∧
        f1IsLocalOpMap N₂ W (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
        f1IsLocalOpMap W N₀ (φInv a μ) (fun F p => F (ΦInv a μ p)) ∧
        f1IsLocalOpMap N₀ W₀ (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
        (∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn N₀ (φInv a μ (φ₀₂ a μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W₀ (φ₀₂ a μ (φInv a μ Q)) Q) ∧
        f1ZIsAnalytic 0 W (C a μ) ∧ f1FirstUnitClass W (C a μ) ∧
        f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (C a μ)) (C a μ)) f1ZOne ∧
        f1ZEqOn W (f1ZProd 0 0 (C a μ) (f1ZAdjoint 0 (C a μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn W (φ₀₁ a μ (φ₁₂ a μ P))
          (f1ZProd m 0 (f1ZProd 0 m (C a μ) (φ₀₂ a μ P)) (f1ZAdjoint 0 (C a μ)))

/-- Single physical neighborhood supplying label and chart-domain conditions for all three comparisons. -/
def H3RootGeometricDomainV1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {I : Fin 3 → ι}
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
    {Z : Set MPt} {V : Set H3ModQ} {r : ℝ},
    IsOpen Z → x ∈ Z → IsOpen V → u ∈ V → 0 < r →
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ closedBall (0 : ℂ) r, ∀ μ ∈ ball (0 : MPt) δ, ∀ q ∈ ball (0 : H3ModQ) ε,
        let z := x + t • μ
        ∀ a b, z ∈ Z ∧ z ∈ (G a).W ∧ z ∈ (G b).W ∧ q ∈ (G a).VNew ∧
          (G a).U (z, q) ∈ V ∧ (G a).U (z, q) ∈ (G b).VOld ∧
          ((G b).point z ((G a).U (z, q))).2.1 ∈ (G b).VNew

/-- Constant central leading coefficient in G.1 form presentation. -/
def H3CentralFormLeadingV1 : Prop :=
  ∀ (S T Uold : Set F1PhasePt) (A₀ : Set H3ModQ) (Φ Ψ : F1PhasePt → F1PhasePt)
    (φ φInv : F1ZSym → F1ZSym) (M MI : OpModSec → OpModSec),
    let Z := h1SymbolCone A₀
    IsOpen S → f1IsConic S → S ⊆ f1ConicSector → IsOpen T → f1IsConic T →
    IsOpen Uold → f1IsConic Uold → Uold ⊆ f1ConicSector →
    IsOpen A₀ → IsPreconnected A₀ → (0 : H3ModQ) ∈ A₀ →
    h1ChosenStraighteningAxisV1 0 1 ∈ T →
    MapsTo Φ T S → LeftInvOn Ψ Φ T → AnalyticOnNhd ℂ Φ T → AnalyticOnNhd ℂ Ψ S →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → Φ (p.1, c • p.2) = ((Φ p).1, c • (Φ p).2)) →
    (∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Ψ (p.1, c • p.2) = ((Ψ p).1, c • (Ψ p).2)) →
    h1ChosenStraighteningLiouvilleV1 Φ T →
    (∀ q ∈ A₀, h1ChosenStraighteningAxisV1 q 1 ∈ T ∧
      ∃ k ≠ 0, Φ (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k) →
    f1IsSheafLocalOpMap S T φ Φ → f1IsSheafLocalOpMap T S φInv Ψ →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ S → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φInv (φ P)) P) →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ T → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φ (φInv P)) P) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Φ V U →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D U P → h2FamilyIsAnalytic m D V (fun a => φ (P a))) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Ψ U V →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D V P → h2FamilyIsAnalytic m D U (fun a => φInv (P a))) →
    h4IsOpModSemiOn Uold Z Z h4GermStdModAct h4GermStdModAct φ M →
    (∀ A, IsOpen A → A ⊆ A₀ →
      let W := h1SymbolCone A
      (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (M v) ∧ opModEqOn W (MI (M v)) v) ∧
      ∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w → opModEqOn W v w →
        opModEqOn W (MI v) (MI w)) →
    let c := M opModGen0 0 (0, 0) 1
    let MForm := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    c ≠ 0 ∧ ∀ q ∈ A₀, MForm 0 g1ModGen 0 q 1 = c

/-- Present central section maps and their inverses in G.1 forms at every integer degree. -/
def H3PresentCentralInverseV1 : Prop :=
  ∀ {V : Set G1Q} {M MI : OpModSec → OpModSec},
    let Z := h1SymbolCone V
    let W := g1ConeDom V
    let P := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    let PI := fun d f => opModToH3Form d (MI (opModOfH3Form d f))
    (∀ d v, opModIsAnalytic d Z v → opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
      opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) →
    (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
      opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w)) →
    (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (P d f) ∧
      g1ModIsAnalytic d W (PI d f) ∧
      g1ModEqOn W (PI d (P d f)) f ∧ g1ModEqOn W (P d (PI d f)) f) ∧
    ∀ d f g, g1ModIsAnalytic d W f → g1ModIsAnalytic d W g → g1ModEqOn W f g →
      g1ModEqOn W (P d f) (P d g) ∧ g1ModEqOn W (PI d f) (PI d g)

/-- Zeroth-order physical flow leading readout, calibrated marked rescaling, and flow root square. -/
def H3FlowLeadingAndRescaleV1 : Prop :=
  (∀ {V_s V_t : Set G1Q} {χ : G1Q → G1Q} {lam J : G1Q → ℂ}
    {S : G1ModForm → G1ModForm} {M : ℤ → G1ModForm → G1ModForm} {c : ℂ},
    g1ModIsAnalytic 0 (g1ConeDom V_s) (M 0 g1ModGen) →
    (∀ q ∈ V_s, M 0 g1ModGen 0 q 1 = c) →
    MapsTo χ V_t V_s → (∀ q ∈ V_t, lam q ≠ 0) →
    (∀ pt ∈ g1ConeDom V_t, S (M 0 g1ModGen) 0 pt.1 pt.2 =
      g2HalfFormPull χ lam J (g1ModPiece (M 0 g1ModGen) 0) pt) →
    ∀ pt ∈ g1ConeDom V_t, g3LeadingCoeff (fun f => S (M 0 f)) pt = J pt.1 * c) ∧
  (∀ {V : Set G1Q} {mark : G1Q} {J root : G1Q → ℂ} {c : ℂ}
    (T : ℤ → G1ModForm → G1ModForm),
    IsPreconnected V → mark ∈ V →
    AnalyticOnNhd ℂ J V → AnalyticOnNhd ℂ root V → c ≠ 0 →
    (∀ q ∈ V, J q ≠ 0 ∧ root q ^ 2 = (J q) ^ 2) →
    (∀ q ∈ V, g3LeadingCoeff (T 0) (q, 1) = J q * c) →
    let e := g3LeadingCoeff (T 0) (mark, 1)
    let s := root mark
    e ≠ 0 ∧ s ≠ 0 ∧
    ∀ q ∈ V, g3LeadingCoeff (g3NormalizeIntertwiner s e (T 0)) (q, 1) = root q) ∧
  (∀ {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ},
    g2IsTangentConeFlow D V₀ V₁ V₂ V_B B χ η lam J →
    ∀ {t : ℂ}, t ∈ D → ∀ {q : G1Q}, q ∈ V_B →
    ∀ {physical : G1Q → G1Q}, EqOn (χ t) physical V_B →
    ∀ {r : ℂ}, r ^ 2 = (g2JacQ physical q).det →
    J t q ≠ 0 ∧ r ^ 2 = (J t q) ^ 2)

/-- Combined operator-parent, root geometric domain, central leading form,
presented central inverse, and calibrated flow leading/rescaling helpers for H.3. -/
def T_h_3_fixed_three_edge_leading_and_parent_helpers_v1 : Prop :=
  H3OperatorParentForTripleV1 ∧
  H3RootGeometricDomainV1 ∧
  H3CentralFormLeadingV1 ∧
  H3PresentCentralInverseV1 ∧
  H3FlowLeadingAndRescaleV1

end ProjectiveTwistorEinsteinGerms.Cards
