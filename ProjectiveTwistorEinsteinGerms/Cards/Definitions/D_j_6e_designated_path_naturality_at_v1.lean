module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Compare two given references on a common finite refinement. The
target root is evaluated at the actual common endpoint. -/
def J6ePathIso {Λ : ℂ} {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
    (d e : J6eRootedOpRef Λ O Q ρ E φ ψ root W old)
    (s : FullSpinGroup.Spin) (x : MPt) (hx : x ∈ W) : Prop :=
  J6eNormalizedRefinementIso Λ O Q d.1.2.2.1 d.1.2.2.2.1 e.1.2.2.1 e.1.2.2.2.1
    d.1.2.2.2.2.1 d.1.2.2.2.2.2.1 e.1.2.2.2.2.1 e.1.2.2.2.2.2.1
    ρ E φ ψ s d.1.2.2.2.2.2.2.2.2 e.1.2.2.2.2.2.2.2.2 x root (old x hx)

/-- Existence on finite refinements, and actual normalized comparison
for every pair of realizations of this base germ and full spin. The set
W only indexes the prescribed endpoint roots. A singleton suffices. -/
def J6eNormalizedPathLift (Λ : ℂ) {ι κ α γ : Type} [Fintype α] [Fintype γ]
    (O : IndependentOperatorTuple ι) (Q : IndependentOperatorTuple κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (W : Set MPt) (old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x)
    (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin) : Prop :=
  let R := J6eRootedOpRef Λ O Q ρ E φ ψ root W old
  IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q)
    ρ E φ ψ h s ∧
  ∃ hx : h.base 0 ∈ W,
    (∃ d : R, J6ePathLiftOf h s d) ∧
    ∀ (g : CalibratedAffineHom ι κ) (d e : R),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q)
        ρ E φ ψ g s →
      h.base =ᶠ[𝓝 (0 : Point)] g.base →
      J6ePathLiftOf h s d → J6ePathLiftOf g s e →
      J6ePathIso d e s (h.base 0) hx

/-- One physical prefix with both routes around its actual affine square
lifted on finite refinements. The two mixed lifts use the same canonical
target roots. The comparison in the upper route thus applies directly
to the lower one, even when the representatives differ away from zero. -/
def J6ePathSquare {Λ : ℂ} {Can : J6eCanonicalModelAssignment}
    {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {target : H4OriginalRootAtEndpointV1 (α := γ) P 0}
    (B : J6eObjectBetaEntry Λ O root Can) (D : J6eObjectBetaEntry Λ P target Can)
    (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin) : Prop :=
  let M := Can Λ B.gE B.hgE
  let N := Can Λ D.gE D.hgE
  let r := D.data.ρ_O
  let t := h4CompAffHom (opToCalibratedAffine P) h D.data.h_beta
  let q := h4CompAffHom (opToCalibratedAffine O) B.data.h_betaInv t
  let b := h4CompAffHom (opToCalibratedAffine M.Q_can) B.data.h_beta q
  q.base = h.base ∧ t.base = h.base ∧ b.base = h.base ∧
  IsGeneralPhysicalSpinIsometry B.gE D.gE r N.E_can N.φ_can N.ψ_can h.base s ∧
  CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O)
    (opToCalibratedAffine N.Q_can) (t, s) (b, s) ∧
  (∀ {η : Type} [Fintype η] (W : Set MPt)
    (old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := η) P x),
    h.base 0 ∈ W →
    J6eNormalizedPathLift Λ O P r N.E_can N.φ_can N.ψ_can root W old h s) ∧
  (∃ h0 : (0 : MPt) ∈ M.W_can,
    J6eNormalizedPathLift Λ M.Q_can N.Q_can r N.E_can N.φ_can N.ψ_can
      (M.oldQ_can 0 h0) N.W_can N.oldQ_can q s) ∧
  J6eNormalizedPathLift Λ O N.Q_can r N.E_can N.φ_can N.ψ_can
    root N.W_can N.oldQ_can t s ∧
  J6eNormalizedPathLift Λ O N.Q_can r N.E_can N.φ_can N.ψ_can
    root N.W_can N.oldQ_can b s

/-- Radii depend on the target vertices alone. Every designated finite
string in the diagram may use these same radii. The physical parent
tests use the original edge representatives at the successive images.
All prefixes are realized. Their moving squares require only the
indicated endpoint to lie in its comparison window. -/
def J6eDesignatedPathNaturalityAt (Can : J6eCanonicalModelAssignment)
    (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ (Λ : ℂ) {V : Type} [Fintype V]
    (ι α : V → Type) [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)]
    (O : ∀ v, IndependentOperatorTuple (ι v))
    (root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) 0)
    (hO : ∀ v, IsIndependentOperatorObjectV2 Λ (O v)),
    let B := fun v => β Λ (O v) (root v) (hO v)
    let M := fun v => Can Λ (B v).gE (B v).hgE
    let C := fun v => opToCalibratedAffine (O v)
    let r := fun v => (B v).data.ρ_O
    ∃ δ : V → ℝ, (∀ v, 0 < δ v ∧ δ v ≤ r v) ∧
      ∀ (k : ℕ) (v : Fin (k+1) → V)
        (h : ∀ i : Fin k, CalibratedAffineHom (ι (v i.castSucc)) (ι (v i.succ)))
        (A : Fin k → FullSpinGroup.Spin),
        (∀ i : Fin k, IsCalibratedAffinePhysicalArrow (C (v i.castSucc)) (C (v i.succ))
          (r (v i.succ)) (M (v i.succ)).E_can (M (v i.succ)).φ_can (M (v i.succ)).ψ_can
          (h i) (A i)) →
        (∀ i : Fin k, j6ePathParent (C (v i.castSucc)) (C (v i.succ))
          (M (v i.castSucc)) (M (v i.succ)) (r (v i.castSucc)) (r (v i.succ))
          (h i) (A i) (j6ePathBase (fun j => (h j).base) i.castSucc 0)) →
        ∃ (H : ∀ i : Fin (k+1), CalibratedAffineHom (ι (v 0)) (ι (v i))) (S : Fin (k+1) → FullSpinGroup.Spin),
          J6ePathComposite (fun i => C (v i)) (fun i => M (v i)) (fun i => r (v i)) h A H S ∧
          ∀ i, (M (v i)).ψ_can ((H i).base 0) ∈ Metric.ball (0 : Point) (δ (v i)) →
            J6ePathSquare (B (v 0)) (B (v i)) (H i) (S i)

end ProjectiveTwistorEinsteinGerms.Cards
end
