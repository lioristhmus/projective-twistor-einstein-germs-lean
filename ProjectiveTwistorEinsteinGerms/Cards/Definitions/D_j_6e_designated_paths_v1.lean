module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The values used for the parent tests are computed from the supplied maps,
before choosing any composite or lift. The empty prefix acts by the identity. -/
def j6ePathBase {k : ℕ} (F : Fin k → MPt → MPt) : Fin (k + 1) → MPt → MPt :=
  Fin.induction (motive := fun _ => MPt → MPt) id (fun i f => F i ∘ f)

/-- Data required of the representative of the next edge at the already
specified image x. The two sky neighbourhoods and the calibrated incidence
law are tested on this edge itself. A connected normal-coordinate parent
contains the radial segment and stays inside the two charts. The short
double shift must exist, but neither its endpoint nor its label is fixed.
No pullback identity away from the initial mark is an input. -/
def j6ePathParent {Λ : ℂ} {ι κ : Type}
    (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (M N : J6eCanonicalModelData Λ) (r t : ℝ)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (x : MPt) : Prop :=
  let b := M.ψ_can x
  let G := fun u => N.ψ_can (h.base (M.φ_can u))
  AnalyticAt ℂ h.base x ∧
  N.φ_can (N.ψ_can (h.base x)) = h.base x ∧
  IsAtlasNbhd C.U C.O C.phi h.Vsrc {p | ∃ a b z, p = C.Q x a b z} ∧
  IsAtlasNbhd D.U D.O D.phi h.Vtgt {p | ∃ a b z, p = D.Q (h.base x) a b z} ∧
  (∀ᶠ y in 𝓝 x, h4c2c_affineSkyMapAt C D h y) ∧
  (∃ P : Set Point, IsOpen P ∧ IsPreconnected P ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) • b ∈ P) ∧
    P ⊆ Metric.ball (0 : Point) r ∧ AnalyticOnNhd ℂ G P ∧
    Set.MapsTo G P (Metric.ball (0 : Point) t)) ∧
  ∃ c K, IsDoubleShift N.hN_can t N.E_can (N.ψ_can (h.base 0))
    (FullSpinGroup.vectorAction A b) c K

/-- Literal affine composition of the chosen representatives on their
successive natural domains. The comparison of labels uses the initialized
double shift in the target frame at each step. -/
def J6ePathComposite {Λ : ℂ} {k : ℕ} {ι : Fin (k+1) → Type}
    (C : ∀ i, CalibratedAffineTuple (ι i))
    (M : Fin (k+1) → J6eCanonicalModelData Λ) (r : Fin (k+1) → ℝ)
    (h : ∀ i : Fin k, CalibratedAffineHom (ι i.castSucc) (ι i.succ))
    (A : Fin k → FullSpinGroup.Spin)
    (H : ∀ i : Fin (k+1), CalibratedAffineHom (ι 0) (ι i))
    (S : Fin (k+1) → FullSpinGroup.Spin) : Prop :=
  let F := j6ePathBase (fun i => (h i).base)
  H 0 = idCalibratedAffineHom (C 0) ∧ S 0 = 1 ∧
  (∀ i, (H i).base = F i ∧
    IsCalibratedAffinePhysicalArrow (C 0) (C i) (r i) (M i).E_can
      (M i).φ_can (M i).ψ_can (H i) (S i)) ∧
  ∀ i : Fin k,
    H i.succ = h4CompAffHom (C i.castSucc) (H i.castSucc) (h i) ∧
    F i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h i).base (F i.castSucc u)) ∧
    IsArrowComposite (M i.succ).hN_can (r i.succ) (M i.succ).E_can
      ((M i.succ).ψ_can ((h i).base 0)) (A i)
      ((M i.castSucc).ψ_can (F i.castSucc 0)) (S i.castSucc)
      ((M i.succ).ψ_can (F i.succ 0)) (S i.succ)

/-- The rooted comparison on finite refinements is over this very affine
arrow up to the indicated changes of charts. Only germ equality is imposed
on the lifted base, while the full spin label must agree exactly. -/
def J6ePathLiftOf {Λ : ℂ} {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {W : Set MPt} {old : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := γ) Q x}
    (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin)
    (d : J6eRootedOpRef Λ O Q ρ E φ ψ root W old) : Prop :=
  let c := d.1.2.2.2.2.2.2.2.2
  c.affHom.base =ᶠ[𝓝 (0 : Point)] h.base ∧ c.spin = s ∧
  CalibratedAffinePhysicalArrowGermEq
    (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
    (c.affHom, c.spin)
    (h4CompAffHom (opToCalibratedAffine Q)
      (h4CompAffHom (opToCalibratedAffine O) d.1.2.2.2.2.2.2.1 h)
      d.1.2.2.2.2.2.2.2.1, s)

end ProjectiveTwistorEinsteinGerms.Cards
end
