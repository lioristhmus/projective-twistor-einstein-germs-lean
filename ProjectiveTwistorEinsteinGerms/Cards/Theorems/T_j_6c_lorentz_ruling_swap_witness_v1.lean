module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

/-!
# Helper Card J.6c: Strongly-Pinned Ruling-Swapping Coupled Lorentz Witness
(`T_j_6c_lorentz_ruling_swap_witness_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) extracting the exact
Part V.3c strongly-pinned ruling-swapping Lorentz antilinear witness clause of **Theorem J.6**:
exhibits a single tethered tuple `(J_U, J_cU, EJ_U, EJ_cU, Z_U, Z_cU, j_U, j_cU)` on
`f1ConicSector` and `W := g1ConeDom Set.univ` satisfying full locality, exact ruling swap
`y₁ ↔ y₂` on all `q ∈ f1ConicSector`, coupled real-square identities (`g5SatisfiesRealSquare`,
`g5SatisfiesRealModSquare`), full `ℂ`-linearity / analyticity / antilinear semilinearity of both
`j_U` and `j_cU` intertwining `J_U ∘ f1ZConj` and `J_cU ∘ f1ZConj`, non-central `Z_U`
(`Z_U (-1) ≠ 0`, `g5Ad Z_U 0 (f1ZCoordY 0) (-2) ≠ 0`), distinction of `J_U ∘ f1ZConj` from
`f1ZAdjoint`, and nontrivial drop-1 module action `j_U g1ModGen 1 ![0, 0] 1 ≠ 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Helper Theorem J.6c (exact Part V.3c witness clause of Theorem J.6): strongly-pinned
ruling-swapping coupled Lorentz antilinear witness `(J_U, J_cU, EJ_U, EJ_cU, Z_U, Z_cU, j_U, j_cU)`
with full locality, `ℂ`-linearity, analyticity, antilinear semilinearity, non-central `Z_U`,
distinction from `f1ZAdjoint`, and nontrivial module drop-1 witness. -/
def T_j_6c_lorentz_ruling_swap_witness_v1 : Prop :=
  ∃ (J_U J_cU : F1ZSym → F1ZSym)
    (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
    let W := g1ConeDom Set.univ
    f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
    f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
    (∀ q ∈ f1ConicSector,
      EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧
      EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
    g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
    g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
    ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
     (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
     (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
     (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
     (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U (g5ModFormConj f))) ∧
     (∀ d c f, g1ModIsAnalytic d W f →
       g1ModEqOn W (j_U (g5ModFormConj (g1ModSmul c f)))
         (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
     (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
       f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
       g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
         (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
    ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
     (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
     (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
     (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
     (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU (g5ModFormConj f))) ∧
     (∀ d c f, g1ModIsAnalytic d W f →
       g1ModEqOn W (j_cU (g5ModFormConj (g1ModSmul c f)))
         (g1ModSmul (star c) (j_cU (g5ModFormConj f)))) ∧
     (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
       f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
       g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
         (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
    ∃ q ∈ f1ConicSector,
      Z_U (-1) q.1 q.2 ≠ 0 ∧
      g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
      J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
        f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
      j_U g1ModGen 1 ![0, 0] 1 ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards

end
