module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_sky_graph_contraction_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- One fixed central contact chart of a labelled physical sky, with its original
angle, the actual local inverse chart, and its contact multiplier. -/
structure H4CentralLabelledSkyGraphV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x₀ : MPt) (b₁ b₂ : Bool) (u₀ : H3ModQ) (i : ι) where
  W : Set MPt
  VOld : Set H3ModQ
  VNew : Set H3ModQ
  CNew : Set H2ContactPt
  COld : Set H2ContactPt
  J : H2ContactPt → H2ContactPt
  JInv : H2ContactPt → H2ContactPt
  d : H2ContactPt → ℂ
  U : MPt × H3ModQ → H3ModQ
  f : MPt × H3ModQ → ℂ
  open_W : IsOpen W
  center_W : x₀ ∈ W
  open_old : IsOpen VOld
  center_old : u₀ ∈ VOld
  open_new : IsOpen VNew
  center_new : 0 ∈ VNew
  contact_open_new : IsOpen CNew
  contact_center_new : 0 ∈ CNew
  contact_open_old : IsOpen COld
  old_chart : MapsTo h2ToP9Pt COld (O.UY i)
  at_center : J 0 = p9ToH2Pt (atlasCoord O.phiY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i)
  J_analytic : AnalyticOnNhd ℂ J CNew
  JInv_analytic : AnalyticOnNhd ℂ JInv COld
  d_analytic : AnalyticOnNhd ℂ d CNew
  J_maps : MapsTo J CNew COld
  JInv_maps : MapsTo JInv COld CNew
  left_inv : LeftInvOn JInv J CNew
  right_inv : LeftInvOn J JInv COld
  contact : ∀ y ∈ CNew, d y ≠ 0 ∧ ∀ v,
    h2Alpha (J y) (fderiv ℂ J y v) = d y * h2Alpha y v
  inverse_contact : ∀ y ∈ COld, ∀ v,
    h2Alpha (JInv y) (fderiv ℂ JInv y v) = (d (JInv y))⁻¹ * h2Alpha y v
  visible : ∀ x ∈ W, ∀ u ∈ VOld, AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i ∧
    p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i) ∈ COld
  angle_analytic : AnalyticOnNhd ℂ
    (fun p : MPt × H3ModQ => (JInv (p9ToH2Pt
      (atlasCoord O.phiY (O.Q p.1 b₁ b₂ (p.2 0,p.2 1)) i))).2.1) (W ×ˢ VOld)
  U_analytic : AnalyticOnNhd ℂ U (W ×ˢ VNew)
  f_analytic : AnalyticOnNhd ℂ f (W ×ˢ VNew)
  graph : ∀ x ∈ W, ∀ q ∈ VNew, U (x,q) ∈ VOld ∧
    (JInv (p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (U (x,q) 0,U (x,q) 1)) i))).2.1 = q ∧
    let y : H2ContactPt := (f (x,q), q, fun k => -(fderiv ℂ (fun w => f (x,w)) q (Pi.single k 1)))
    y ∈ CNew ∧ JInv (p9ToH2Pt
      (atlasCoord O.phiY (O.Q x b₁ b₂ (U (x,q) 0,U (x,q) 1)) i)) = y ∧
      J y = p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (U (x,q) 0,U (x,q) 1)) i)
  graph_inv : ∀ x ∈ W, ∀ u ∈ VOld,
    let y := JInv (p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i))
    y.2.1 ∈ VNew → U (x,y.2.1) = u ∧
      y = (f (x,y.2.1), y.2.1, fun k => -(fderiv ℂ (fun w => f (x,w)) y.2.1 (Pi.single k 1)))
  flat : ∀ q ∈ VNew, f (x₀,q) = 0 ∧ U (x₀,q) = q + u₀

section

variable {ι : Type} {O : IndependentOperatorTuple ι} {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}

/-- The central coordinate of the actual point with original angle `u`. -/
def H4CentralLabelledSkyGraphV1.point (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) (x : MPt) (u : H3ModQ) : H2ContactPt :=
  G.JInv (p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i))

/-- The same graph on the affine contraction path through the fixed central sky. -/
def H4CentralLabelledSkyGraphV1.contracted (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) (p : ℂ × MPt × H3ModQ) : ℂ :=
  G.f (x₀ + p.1 • p.2.1,p.2.2)

end

/-- The zero-section contact point at every scale of its cotangent lift. -/
def h4ReferenceSkyPhaseV1 (q : H3ModQ) (t : ℂ) : F1PhasePt :=
  f1ContactToPhase (h2ToP9Pt (0,q,0)) t

end ProjectiveTwistorEinsteinGerms.Cards
