module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Target-chart Hamiltonian kernel preservation and single-log Darboux contact
pullback proportionality through order `N` (Section 5,
`TargetHamiltonianKernelProof` + `ContactOfSingleGeneratedLog`). -/
def T_5_moser_target_hamiltonian_kernel_v1 : Prop :=
  (∀ (N : ℕ) (h : ℕ → P9Pt → ℂ) (U : Set P9Pt), IsOpen U →
    (∀ m < N, ∀ x ∈ U, AnalyticAt ℂ (h (m + 1)) x) →
    ∀ x ∈ U,
      (∀ d j, j ≤ N → DifferentiableAt ℂ (fun y => jetCoeff N (targetHamiltonianCoordinates N h d y) j) x) ∧
      ∀ v, k5Alpha x v = 0 →
        let a := fun d => targetHamiltonianCoordinates N h d x
        let b := fun d => generatedPointDifferential N (targetHamiltonianCoordinates N h d) x v
        b 0 + a 2 * b 1 + a 3 * b 4 = 0) ∧
  (∀ (N : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
    ∀ (U : Set P9Pt), IsOpen U → k5Transition i j z ∈ U →
    (∀ m < N, ∀ y ∈ U, AnalyticAt ℂ (h (m + 1)) y) →
    let L := singleLogContactForm N h i j z
    let c := L (Pi.single 0 1)
    IsUnit c ∧ residue N c = k5Multiplier i j z ∧ ∀ v, L v = k5Alpha z v • c)

end ProjectiveTwistorEinsteinGerms.Cards
