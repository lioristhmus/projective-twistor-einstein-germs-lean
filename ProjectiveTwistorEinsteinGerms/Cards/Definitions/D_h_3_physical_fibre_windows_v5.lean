module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology


/-- A coordinate change for the *given* module, with fixed inverse,
can be restricted to as many overlap windows as are needed. -/
structure H3FibreWindowV5 where
  q : H3ModQ
  V : Set H3ModQ
  r : ℝ
  read : OpModSec → OpModSec
  back : OpModSec → OpModSec

def H3FibreWindowFitsV5 {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i : ι)
    (a : H3JointVertexV5 (D × MPt)) (A : H3FibreWindowV5) : Prop :=
  H3VertexRealizesV5 O i a ∧ p ∈ a.W ∧ A.V ⊆ a.V ∧ A.r ≤ a.z ∧ A.r ≤ a.θ ∧
  H1ChosenStraighteningV1 (O p.1) p.2 i (A.q 0,A.q 1) A.V A.r A.r (a.f p) (a.up p)
    A.read A.back

def h3FibreMoveV5 {ι : Type} (Y : IndependentOperatorTuple ι) (i j : ι)
    (q : H3ModQ) : H3ModQ :=
  let u := p1p1Coord (Y.modPatch i) (Y.modPatch j) (q 0,q 1)
  ![u.1,u.2]

/-- Data read from one of the angular transport charts on the moving sky.
No map out of the original physical module is assumed. The source may
be wider than the image. The smaller windows are all those on which
the normalized maps can be tested, with no lower bound on their radii. -/
def H3FibreEdgeV5 {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i j : ι)
    (a b : H3JointVertexV5 (D × MPt)) (q : H3ModQ) (Q : OpModSec → OpModSec)
    (J : H3ModQ → ℂ) : Prop :=
  let Y := O p.1
  let χ := h3FibreMoveV5 Y i j
  let Ξ := f1ContactSymplect (Y.phiY i j) (Y.cY i j)
  let ψ := fun P => a.up p (Y.phiOp i j (b.down p P))
  ∃ (Vt Vs : Set H3ModQ) (rt rs : ℝ) (Φ : F1PhasePt → F1PhasePt) (L : H3ModQ → ℂ),
    IsOpen Vt ∧ q ∈ Vt ∧ IsOpen Vs ∧ 0 < rt ∧ 0 < rs ∧
    MapsTo χ Vt Vs ∧ ContinuousOn χ Vt ∧
    AnalyticOnNhd ℂ Φ (h3Tube Vt rt rt) ∧
    (∀ w ∈ h3Tube Vt rt rt, ∀ c : ℂ, c ≠ 0 →
      Φ (w.1, c • w.2) = ((Φ w).1, c • (Φ w).2)) ∧
    (∀ w ∈ h3Tube Vt rt rt, a.f p w ∈ Y.OOp i j ∧ Ξ (a.f p w) = b.f p (Φ w)) ∧
    (∀ u ∈ Vt, ((u 0,u 1), (1 : ℂ)) ∈ opModDomOv Y p.2 i j ∧ L u ≠ 0 ∧
      Φ (h1ChosenStraighteningAxisV1 u 1) = h1ChosenStraighteningAxisV1 (χ u) (L u)) ∧
    (∀ (T S : Set H3ModQ) (r s : ℝ), IsOpen T → T ⊆ Vt → IsOpen S → S ⊆ Vs →
      0 < r → r ≤ rt → 0 < s → s ≤ rs → MapsTo χ T S →
      MapsTo Φ (h3Tube T r r) (h3Tube S s s) →
      h4IsOpModSemiOn (h3Tube S s s) (h1SymbolCone S) (h1SymbolCone T)
        h4GermStdModAct h4GermStdModAct ψ Q) ∧
    (∀ u ∈ Vt, J u ≠ 0) ∧
    (∀ w ∈ h1SymbolCone Vt, opModPrincipal 0 (Q opModGen0) w.1 w.2 = J ![w.1.1,w.1.2])

/-- This number only uses the original transition and the value of the
selected symbol. It is independent of a representative of the new map. -/
def h3FibreRatioV5 {ι : Type} (Y : IndependentOperatorTuple ι) (x : MPt) (i j : ι)
    (A B : H3FibreWindowV5) (J : H3ModQ → ℂ) (q : H3ModQ) : ℂ :=
  opModPrincipal 0 (A.read (Y.tauMod x i j (B.back opModGen0))) (q 0,q 1) 1 / J q

/-- A comparison is tested after restriction of arbitrary neighbourhoods
of the two angles. All module sections of every order are compared. -/
def H3FibreGermRatioV5 {ι : Type} (Y : IndependentOperatorTuple ι) (x : MPt) (i j : ι)
    (A B : H3FibreWindowV5) (q : H3ModQ) (Q : OpModSec → OpModSec) (J : H3ModQ → ℂ) : Prop :=
  let c := h3FibreRatioV5 Y x i j A B J
  let q' := h3FibreMoveV5 Y i j q
  c q ≠ 0 ∧ (∀ᶠ u in 𝓝 q, c u = c q) ∧
  opModPrincipal 0 (Q opModGen0) (q 0,q 1) 1 = J q ∧ J q ≠ 0 ∧
  ∀ (T S : Set H3ModQ), IsOpen T → q ∈ T → IsOpen S → q' ∈ S →
    ∃ (X Z : Set H3ModQ), IsOpen X ∧ q ∈ X ∧ X ⊆ T ∩ A.V ∧
      IsOpen Z ∧ q' ∈ Z ∧ Z ⊆ S ∩ B.V ∧
      let Wi := h1SymbolCone X
      let Wj := h1SymbolCone Z
      OpModOvPair Y x i j Wj Wi ∧ OpModOvPair Y x j i Wi Wj ∧
      (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q v)) ∧
      (∀ d v, opModIsAnalytic d Wj v →
        opModEqOn Wi (A.read (Y.tauMod x i j (B.back v))) (opModSmul (c q) (Q v))) ∧
      (∀ d a v, opModIsAnalytic d Wj v →
        opModEqOn Wi (Q (opModSmul a v)) (opModSmul a (Q v)))

end ProjectiveTwistorEinsteinGerms.Cards
end
