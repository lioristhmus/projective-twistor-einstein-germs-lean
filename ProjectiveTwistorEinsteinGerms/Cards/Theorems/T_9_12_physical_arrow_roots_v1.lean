module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- H.1, H.4 and J.6. At one pair of marked fibres, the actual
physical comparison admits a rooted slit window with both prescribed
old tags. The comparison pairs on all open restrictions determine
the angular graph, without a regular choice of physical parents.
The input identifies the two endpoint charts with the old charts
before the comparison. The conclusion reads their line frames and
degree-zero symbols on the newly constructed window at its centre. -/
def T_9_12_physical_arrow_roots_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {ϕ ξ : Point → Point}
    {h : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => h.affHom.base 0) rt},
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
    h4HasLocalSkyModuleDataV1 O₂ (h.affHom.base 0) →
    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E ϕ ξ h Cs Ct →
    ∀ {B D : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
      [NormedAddCommGroup D] [NormedSpace ℂ D]
      {Os : B → IndependentOperatorTuple ι} {Ot : D → IndependentOperatorTuple κ}
      {xs : B → MPt} {xt : D → MPt}
      {us : B → ι → H3ModQ → Prop} {ut : D → κ → H3ModQ → Prop}
      (As : H1SlitProjectiveCalibrationAtlasV1 (α := α) Os xs us)
      (At : H1SlitProjectiveCalibrationAtlasV1 (α := β) Ot xt ut)
      (u : B) (v : D) (d : α) (c : β) (χ : H3ModQ → H3ModQ) (V : Set H3ModQ) (q : H3ModQ),
      let x := h.affHom.base 0
      let j := As.index d
      let i := At.index c
      IsOpen V → q ∈ V →
      (∀ Y, IsOpen Y → Y ⊆ V →
        OpCompModBiPair O₁ O₂ h.affHom j i (h1SymbolCone (χ '' Y)) (h1SymbolCone Y)) →
      u ∈ As.X d → χ q ∈ As.V d → v ∈ At.X c → q ∈ At.V c →
      (Cs.index d = j ∧ ((0 : MPt) ∈ Cs.X d ↔ u ∈ As.X d) ∧ Cs.V d = As.V d ∧
        Cs.standard d 0 = As.standard d u ∧
        (Cs.line d).frame.line (0,χ q) = (As.line d).frame.line (u,χ q)) →
      (Ct.index c = i ∧ (x ∈ Ct.X c ↔ v ∈ At.X c) ∧ Ct.V c = At.V c ∧
        Ct.standard c x = At.standard c v ∧
        (Ct.line c).frame.line (x,q) = (At.line c).frame.line (v,q)) →
      ∃ R : H4RootedPhysicalSliceWindowV1 (h := h.affHom) (k := h.kOp) Cs Ct,
        R.s = d ∧ R.t = c ∧ R.window ⊆ V ∧ EqOn R.P.angle χ R.window ∧
        R.P.i = j ∧ R.P.j = i ∧ q ∈ R.window ∧
        (∀ᶠ z in 𝓝 q, R.P.angle z = χ z) ∧
        (Cs.line R.s).frame.line (0,χ q) 1 = (As.line d).frame.line (u,χ q) 1 ∧
        (Ct.line R.t).frame.line (x,q) 1 = (At.line c).frame.line (v,q) 1 ∧
        (∀ Y : Set H3ModQ, IsOpen Y → χ q ∈ Y →
          ∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w →
            opModPrincipal 0 (Cs.standard R.s 0 w) (χ q 0,χ q 1) 1 =
            opModPrincipal 0 (As.standard d u w) (χ q 0,χ q 1) 1) ∧
        (∀ Y : Set H3ModQ, IsOpen Y → q ∈ Y →
          ∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w →
            opModPrincipal 0 (Ct.standard R.t x w) (q 0,q 1) 1 =
            opModPrincipal 0 (At.standard c v w) (q 0,q 1) 1)

end ProjectiveTwistorEinsteinGerms.Cards
end
