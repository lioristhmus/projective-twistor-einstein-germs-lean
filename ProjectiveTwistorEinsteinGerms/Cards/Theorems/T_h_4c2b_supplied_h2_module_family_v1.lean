module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- Compare the actual supplied quantization with a controlled H.2 quantization
of the same phase in the same two standard module presentations. The
shared angular pair is retained throughout the parameter neighbourhood.
The inverse family transport of the controlled comparison is taken on
that pair; the supplied comparison needs reports only on the three
coordinate operators. -/
def T_h_4c2b_supplied_h2_module_family_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι κ : Type} (O_s : E → IndependentOperatorTuple ι)
    (h : E → CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (Ω : Set E) (Vs Vt : Set H3ModQ) (rZ rTh RZ RTh : ℝ)
    (Ubig Urev : Set F1PhasePt)
    (phase_sInv phase_t phase_tInv phase_s physicalInv : E → F1PhasePt → F1PhasePt)
    (LsInv Lt LtInv Ls K KInv Kold KoldInv : E → F1ZSym → F1ZSym)
    (A AInv B BInv : E → OpModSec → OpModSec)
    (root : E → (ℂ × ℂ) × ℂ) (J : E → ℂ),
    let Us := h3Tube Vs rZ rTh
    let Ut := h3Tube Vt RZ RTh
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    let Φ := fun μ p => phase_sInv μ (opCompPhaseMap (O_s μ) (h μ) i j (phase_t μ p))
    let ΦInv := fun μ p => phase_tInv μ (physicalInv μ (phase_s μ p))
    let k := fun μ P => Lt μ (K μ (LsInv μ P))
    let kInv := fun μ P => Ls μ (KInv μ (LtInv μ P))
    let φ := fun μ P => Lt μ (Kold μ (LsInv μ P))
    let φInv := fun μ P => Ls μ (KoldInv μ (LtInv μ P))
    IsOpen Ω → IsOpen Vs → IsPreconnected Vs → Vs.Nonempty → IsOpen Vt →
    0 < rZ → 0 < rTh → 0 < RZ → 0 < RTh →
    Urev ⊆ Us → Urev ⊆ f1ConicSector → Ut ⊆ Ubig →
    h4H2FamilyLiftOnV1 Ω Urev Ut Φ k →
    h4H2FamilyLiftOnV1 Ω Ubig Urev ΦInv kInv →
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap Ubig Urev (kInv μ) (ΦInv μ)) →
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap Us Ubig (φ μ) (Φ μ)) →
    (∀ μ ∈ Ω, ContinuousOn (Φ μ) Ubig ∧
      (∀ p ∈ Ubig, ∀ c : ℂ, c ≠ 0 →
        Φ μ (p.1, c • p.2) = ((Φ μ p).1, c • (Φ μ p).2)) ∧
      Set.MapsTo (Φ μ) Ubig Us ∧ Set.MapsTo (Φ μ) Ut Urev ∧
      Set.MapsTo (ΦInv μ) Urev Ubig ∧ (∀ p ∈ Urev, Φ μ (ΦInv μ p) = p)) →
    (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ubig Q → f1ZEqOn Ut (k μ (kInv μ Q)) Q) →
    (∀ l : Fin 3, h2FamilyIsAnalytic 0 Ω Ubig (fun μ => φ μ (f1ZCoordY l))) →
    (∀ μ ∈ Ω, ∀ m Q, f1ZIsAnalytic m Ut Q → f1ZIsAnalytic m Us (φInv μ Q) ∧
      f1ZEqOn Ut (φ μ (φInv μ Q)) Q) →
    (∀ μ ∈ Ω, h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (k μ) (A μ) ∧
      h4IsOpModSemiOn Us Ws Wt h4GermStdModAct h4GermStdModAct (φ μ) (B μ) ∧
      (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (AInv μ w) ∧
        opModEqOn Wt (A μ (AInv μ w)) w) ∧
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (BInv μ (B μ v)) v) ∧
      (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (BInv μ w) ∧
        opModEqOn Wt (B μ (BInv μ w)) w) ∧
      (∀ d w w', opModIsAnalytic d Wt w → opModIsAnalytic d Wt w' →
        opModEqOn Wt w w' → opModEqOn Ws (BInv μ w) (BInv μ w')) ∧
      (∀ d (c : ℂ) w, opModIsAnalytic d Wt w →
        opModEqOn Ws (BInv μ (opModSmul c w)) (opModSmul c (BInv μ w))) ∧
      root μ ∈ Wt ∧ J μ ≠ 0 ∧
      opModPrincipal 0 (A μ opModGen0) (root μ).1 (root μ).2 = J μ ∧
      opModPrincipal 0 (B μ opModGen0) (root μ).1 (root μ).2 = J μ) →
    h4JointModuleFamilyV1 Ω Vt 0 (fun μ => A μ opModGen0) →
    (∀ w : E → OpModSec, h4JointModuleFamilyV1 Ω Vt 0 w →
      h4JointModuleFamilyV1 Ω Vs 0 (fun μ => AInv μ (w μ))) →
    ∃ P : E → F1ZSym,
      h2FamilyIsAnalytic 0 Ω Ut P ∧
      h2FamilyIsAnalytic 0 Ω Ut (fun μ => f1ZAdjoint 0 (P μ)) ∧
      h4JointModuleFamilyV1 Ω Vt 0 (fun μ => B μ opModGen0) ∧
      h4JointModuleFamilyV1 Ω Vs 0 (fun μ => BInv μ opModGen0) ∧
      ∀ μ ∈ Ω,
        f1FirstUnitClass Ut (P μ) ∧
        f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
        f1ZEqOn Ut (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
        (∀ d v, opModIsAnalytic d Ws v →
          opModEqOn Wt (B μ v) (h4GermStdModAct (P μ) (A μ v))) ∧
        (∀ d w, opModIsAnalytic d Wt w →
          opModEqOn Ws (BInv μ w) (AInv μ (h4GermStdModAct (f1ZAdjoint 0 (P μ)) w))) ∧
        (∀ m d Q w, f1ZIsAnalytic m Ut Q → opModIsAnalytic d Wt w →
          opModEqOn Ws (BInv μ (h4GermStdModAct Q w))
            (h4GermStdModAct (φInv μ Q) (BInv μ w)))

end ProjectiveTwistorEinsteinGerms.Cards

end
