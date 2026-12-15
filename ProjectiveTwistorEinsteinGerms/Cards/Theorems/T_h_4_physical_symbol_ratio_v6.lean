module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Removing the constant scales of two arbitrary physical readings
identifies their descent ratio with a quotient of the *specified*
projective symbol by the transported symbol. The same correction acts
on every coefficient, on arbitrarily small physical pairs. -/
def T_h_4_physical_symbol_ratio_v6 : Prop :=
  ∀ {D κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Y : D → IndependentOperatorTuple κ) (μ : D × MPt) (i j : κ)
    (a b : H3JointVertexV5 (D × MPt)) (A B : H3FibreWindowV5)
    (d e : ℂ) (q : H3ModQ) (Q : OpModSec → OpModSec) (J : H3ModQ → ℂ),
    let W := Y μ.1
    let w := h3FibreMoveV5 W i j q
    let c := h3FibreRatioV5 W μ.2 i j A B J q
    let R := W.rootTrans i j μ.2 (W.modPatch i).1 (W.modPatch i).2 (q 0,q 1)
    let reads := fun (F : H3FibreWindowV5) r =>
      r ≠ (0 : ℂ) ∧ ∀ S : Set H3ModQ, IsOpen S → S ⊆ F.V →
        ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v → ∀ p ∈ h1SymbolCone S,
          opModPrincipal 0 (F.read v) p.1 p.2 = r * opModPrincipal 0 v p.1 p.2
    OpIsLocallyStandardModuleAtV2 W μ.2 →
    H3FibreWindowFitsV5 Y μ i a A → H3FibreWindowFitsV5 Y μ j b B →
    reads A d → reads B e → q ∈ A.V → w ∈ B.V →
    H3FibreGermRatioV5 W μ.2 i j A B q Q J →
    (∀ S, IsOpen S → w ∈ S → ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v →
      opModPrincipal 0 (Q v) (q 0,q 1) 1 = opModPrincipal 0 v (w 0,w 1) 1 * J q) →
    R ≠ 0 ∧ R / J q = c * e / d ∧
    ∀ m n : ℂ, m * (R / J q) = n →
      ∀ T S : Set H3ModQ, IsOpen T → q ∈ T → IsOpen S → w ∈ S →
        ∃ X V : Set H3ModQ, IsOpen X ∧ q ∈ X ∧ X ⊆ T ∩ A.V ∧
          IsOpen V ∧ w ∈ V ∧ V ⊆ S ∩ B.V ∧
          let Wi := h1SymbolCone X
          let Wj := h1SymbolCone V
          OpModOvPair W μ.2 i j Wj Wi ∧ OpModOvPair W μ.2 j i Wi Wj ∧
          (∀ k v, opModIsAnalytic k Wj v → opModIsAnalytic k Wi (Q v)) ∧
          ∀ k v, opModIsAnalytic k Wj v →
            opModEqOn Wi (opModSmul (m / d) (A.read (W.tauMod μ.2 i j (B.back v))))
              (Q (opModSmul (n / e) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
