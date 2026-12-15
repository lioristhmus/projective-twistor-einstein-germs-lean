module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- A chart constructed on an open parent in all the original variables,
including the physical point. Its fibrewise module identifications preserve
the actual prescribed root symbol. The joint statements refer to the
phase maps and operator transport on all smaller open product domains. -/
structure Thm912MovingModuleChartV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt) where
  Ω : Set (H1PassivePointV1 k)
  rV : ℝ
  rZ : ℝ
  rTh : ℝ
  U_rev : Set F1PhasePt
  phi : H1PassivePointV1 k → F1PhasePt → F1PhasePt
  phiInv : H1PassivePointV1 k → F1PhasePt → F1PhasePt
  straight : H1PassivePointV1 k → F1ZSym → F1ZSym
  straightInv : H1PassivePointV1 k → F1ZSym → F1ZSym
  iso : H1PassivePointV1 k → OpModSec → OpModSec
  isoInv : H1PassivePointV1 k → OpModSec → OpModSec
  open_base : IsOpen Ω
  mem_base : p₀ ∈ Ω
  inside : Ω ⊆ Ω_in
  sky : Ω ⊆ F.skyParent
  root : Ω ⊆ F.base.rootAtlas.X c
  pos_V : 0 < rV
  angles : Metric.ball q₀ rV ⊆ F.base.rootAtlas.V c
  pos_Z : 0 < rZ
  pos_Th : 0 < rTh
  open_rev : IsOpen U_rev
  conic_rev : f1IsConic U_rev
  rev_inside : U_rev ⊆ U_parent
  rev_op : ∀ p ∈ Ω, U_rev ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c)
  phase_an : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phi x.1 x.2)
    (Ω ×ˢ h3Tube (Metric.ball q₀ rV) rZ rTh)
  inverse_an : AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phiInv x.1 x.2)
    (Ω ×ˢ U_rev)
  maps : ∀ p ∈ Ω, Set.MapsTo (phi p) (h3Tube (Metric.ball q₀ rV) rZ rTh) U_rev
  right : ∀ p ∈ Ω, ∀ z ∈ U_rev, phi p (phiInv p z) = z
  hom_inv : ∀ p ∈ Ω, ∀ z ∈ U_rev, ∀ t : ℂ, t ≠ 0 →
    phiInv p (z.1, t • z.2) = ((phiInv p z).1, t • (phiInv p z).2)
  chosen : ∀ p ∈ Ω,
    H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q₀ 0,q₀ 1)
      (Metric.ball q₀ rV) rZ rTh (phi p) (straight p) (iso p) (isoInv p)
  subchart : ∀ p ∈ Ω, ∀ (W : Set H3ModQ) (q : H3ModQ) (z h : ℝ),
    IsOpen W → IsPreconnected W → q ∈ W → W ⊆ Metric.ball q₀ rV →
    0 < z → z ≤ rZ → 0 < h → h ≤ rTh →
    H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q 0,q 1)
      W z h (phi p) (straight p) (iso p) (isoInv p)
  inverse : ∀ p ∈ Ω, ∀ (W : Set H3ModQ) (z h : ℝ),
    IsOpen W → W ⊆ Metric.ball q₀ rV → 0 < z → z ≤ rZ → 0 < h → h ≤ rTh →
    ∃ P : H1ChosenStraighteningPhaseInverseV1 W z h (phi p),
      P.U = U_rev ∩ phiInv p ⁻¹' h3Tube W z h ∧ P.inv = phiInv p ∧
      ∃ A : H1ChosenStraighteningOperatorInverseV1 P (straight p), A.inv = straightInv p
  gr_forward : ∀ p ∈ Ω, ∀ W : Set H3ModQ, IsOpen W → W ⊆ Metric.ball q₀ rV →
    ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone W) v →
      ∀ pt ∈ h1SymbolCone W, opModPrincipal 0 (iso p v) pt.1 pt.2 =
        opModPrincipal 0 (F.base.rootAtlas.standard c p v) pt.1 pt.2
  gr_backward : ∀ p ∈ Ω, ∀ W : Set H3ModQ, IsOpen W → W ⊆ Metric.ball q₀ rV →
    ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone W) w →
      ∀ pt ∈ h1SymbolCone W,
        opModPrincipal 0 (F.base.rootAtlas.standard c p (isoInv p w)) pt.1 pt.2 =
          opModPrincipal 0 w pt.1 pt.2
  forward : ∀ (B : Set (H1PassivePointV1 k)) (S T : Set F1PhasePt) (m : ℤ)
      (P : H1PassivePointV1 k → F1ZSym),
    IsOpen B → B ⊆ Ω →
    IsOpen S → f1IsConic S → S ⊆ U_rev →
    IsOpen T → f1IsConic T → T ⊆ h3Tube (Metric.ball q₀ rV) rZ rTh →
    (∀ p ∈ B, Set.MapsTo (phi p) T S) →
    f4FamilyIsAnalytic m B S P → f4FamilyIsAnalytic m B T (fun p => straight p (P p))
  backward : ∀ (B : Set (H1PassivePointV1 k)) (T S : Set F1PhasePt) (m : ℤ)
      (Q : H1PassivePointV1 k → F1ZSym),
    IsOpen B → B ⊆ Ω →
    IsOpen T → f1IsConic T → T ⊆ h3Tube (Metric.ball q₀ rV) rZ rTh →
    IsOpen S → f1IsConic S → S ⊆ U_rev →
    (∀ p ∈ B, Set.MapsTo (phiInv p) S T) →
    f4FamilyIsAnalytic m B T Q → f4FamilyIsAnalytic m B S (fun p => straightInv p (Q p))

end ProjectiveTwistorEinsteinGerms.Cards
end
