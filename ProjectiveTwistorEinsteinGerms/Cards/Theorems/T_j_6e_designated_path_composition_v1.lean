module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_paths_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Given a specified finite string of physical edges and their actual
parents, compose all prefixes in the original affine charts, including the
empty string. The accumulated spin and base satisfy the path equations
of J.6. The radii are not replaced by radii chosen after the edges. -/
def T_j_6e_designated_path_composition_v1 : Prop :=
  ∀ {Λ : ℂ} {k : ℕ} {ι : Fin (k+1) → Type}
    (C : ∀ i, CalibratedAffineTuple (ι i))
    (M : Fin (k+1) → J6eCanonicalModelData Λ) (r : Fin (k+1) → ℝ)
    (g : Fin (k+1) → MetricField),
    (∀ i, IsCalibratedAffineObject Λ (C i) ∧ CalibratedAffineRecovers (C i) (g i) ∧
      j6eCalPullbackAdm Λ (C i) (g i) (M i).hN_can (r i)
        (M i).E_can (M i).φ_can (M i).ψ_can) →
    ∀ (h : ∀ i : Fin k, CalibratedAffineHom (ι i.castSucc) (ι i.succ))
      (A : Fin k → FullSpinGroup.Spin),
      (∀ i : Fin k, IsCalibratedAffinePhysicalArrow (C i.castSucc) (C i.succ)
        (r i.succ) (M i.succ).E_can (M i.succ).φ_can (M i.succ).ψ_can (h i) (A i)) →
      (∀ i : Fin k, j6ePathParent (C i.castSucc) (C i.succ) (M i.castSucc) (M i.succ)
        (r i.castSucc) (r i.succ) (h i) (A i)
        (j6ePathBase (fun j => (h j).base) i.castSucc 0)) →
      ∃ H S, J6ePathComposite C M r h A H S

end ProjectiveTwistorEinsteinGerms.Cards
end
