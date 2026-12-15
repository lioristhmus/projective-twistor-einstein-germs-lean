module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a2b0: `opModSecConj` Analyticity and `h4GermStdModAct`
Conjugation Law (`T_h_4c2d_lorentz_family_mod_conj_act_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Proves that ruling-swapping module conjugation `opModSecConj` maps `opModIsAnalytic d (h1SymbolCone V)`
into `opModIsAnalytic d (h1SymbolCone (conjAng ⁻¹' V))` and intertwines `h4GermStdModAct P` with
`h4GermStdModAct (h4LinearBaseOp swapM (f1ZConj P))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a2b0: `opModSecConj` preserves `opModIsAnalytic` and conjugates
`h4GermStdModAct` by `h4LinearBaseOp swapM ∘ f1ZConj`. -/
def T_h_4c2d_lorentz_family_mod_conj_act_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ (V : Set H3ModQ) (rZ rTh : ℝ) (m d : ℤ) (P : F1ZSym) (v : OpModSec),
    IsOpen V → 0 < rZ → 0 < rTh →
    opModIsAnalytic d (h1SymbolCone V) v →
    opModIsAnalytic d (h1SymbolCone (conjAng ⁻¹' V)) (opModSecConj v) ∧
    (f1ZIsAnalytic m (h3Tube V rZ rTh) P →
      opModEqOn (h1SymbolCone (conjAng ⁻¹' V))
        (opModSecConj (h4GermStdModAct P v))
        (h4GermStdModAct (h4LinearBaseOp swapM (f1ZConj P)) (opModSecConj v)))

end ProjectiveTwistorEinsteinGerms.Cards

end
