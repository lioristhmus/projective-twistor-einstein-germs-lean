module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The source and target of a retained rooted parent restrict to actual
paired physical module domains in their original charts. The same angle
graph is continuous on the retained target, and both module windows lie
in the respective root charts. -/
def T_h_4c2c_rooted_parent_physical_windows_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    let i := P.P.i
    let j := P.P.j
    let g := fun q : ℂ × ℂ => (P.P.angle ![q.1,q.2] 0,P.P.angle ![q.1,q.2] 1)
    Vs ⊆ P.P.source ∩ Cs.V P.s → Vt ⊆ P.window →
    MapsTo P.P.angle Vt Vs → MapsTo P.P.angleInv Vs Vt →
    OpModDomLiftsInto O1 0 i Us Ws →
    OpModDomLiftsInto O2 (h.base 0) j Ut Wt →
    OpCompModBiPair O1 O2 h i j Ws Wt ∧
    Ws ⊆ h1SymbolCone (Cs.V P.s) ∧ Wt ⊆ h1SymbolCone (Ct.V P.t) ∧
    ContinuousOn (fun z : (ℂ × ℂ) × ℂ => (g z.1,z.2)) Wt ∧
    ∀ z ∈ Wt, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (g z.1))
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 z.1)

end ProjectiveTwistorEinsteinGerms.Cards

end
