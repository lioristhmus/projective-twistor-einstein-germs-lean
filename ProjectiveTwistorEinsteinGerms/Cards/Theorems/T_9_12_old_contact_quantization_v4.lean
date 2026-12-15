module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_relative_actual_double_buffer_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set

/-- Joint H.2 quantization and its reverse at an actual old relative
contact double. The first contact coordinate is fixed and the opposite
read is its literal old transition. Both prescribed open contact parents
are intersected with the genuine old overlaps. The resulting phase
windows lie in the original double domains; no sky incidence, triple,
buffered operator tag, or identity with a stored old operator is asserted. -/
def T_9_12_old_contact_quantization_v4 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let P := H1PassiveParameterV1 k
    ∀ (i j : ι) (Ω : Set P) (p₀ : P) (y₀ : P9Pt),
      IsOpen Ω → p₀ ∈ Ω →
      let Q (p : P) := O p.1 p.2
      let Y := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (Q p))
      (p₀, y₀) ∈ Y i j →
      let f (p : P) := (Q p).phiY i j
      let g (p : P) := (Q p).phiY j i
      let c (p : P) := (Q p).cY i j
      let Φ (p : P) := f1ContactSymplect (f p) (c p)
      let Ψ (p : P) := f1ContactSymplect (g p) (fun y => (c p (g p y))⁻¹)
      let yi : P → P9Pt := fun _ => y₀
      let yj : P → P9Pt := fun p => f p y₀
      ∀ (Wi Wj : Set (P × P9Pt)),
        IsOpen Wi → IsOpen Wj → (p₀, yi p₀) ∈ Wi → (p₀, yj p₀) ∈ Wj →
        let Gi : Set (P × F1PhasePt) := {u | u ∈ h4RelOldDoublePhaseV1 O F.param i j ∧
          (u.1, f1PhaseToContact u.2) ∈ Wi}
        let Gj : Set (P × F1PhasePt) := {u | u ∈ h4RelOldDoublePhaseV1 O F.param j i ∧
          (u.1, f1PhaseToContact u.2) ∈ Wj}
        ∃ (Ωq Ω' : Set P) (Us Ut Ur Ui : Set F1PhasePt) (kQ kInv : P → F1ZSym → F1ZSym),
          IsOpen Ωq ∧ Ωq ⊆ Ω ∧ IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ωq ∧
          IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧
          IsOpen Ur ∧ f1IsConic Ur ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ur ⊆ Us ∧ Ui ⊆ Ut ∧
          Ω' ×ˢ Ut ⊆ Gi ∧ Ω' ×ˢ Us ⊆ Gj ∧
          (∀ p ∈ Ω', f p (yi p) = yj p ∧
            ∀ v : ℂ, v ≠ 0 → f1ContactToPhase (yi p) v ∈ Ui ∧ f1ContactToPhase (yj p) v ∈ Ur) ∧
          (∀ p ∈ Ω', MapsTo (Φ p) Ut Us ∧ MapsTo (Ψ p) Ur Ut ∧ MapsTo (Φ p) Ui Ur ∧
            f1IsSheafLocalOpMap Us Ut (kQ p) (Φ p) ∧
            f1IsSheafLocalOpMap Ut Ur (kInv p) (Ψ p)) ∧
          (∀ p ∈ Ω', ∀ Vt Vr Vi : Set F1PhasePt,
            IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
            IsOpen Vr → f1IsConic Vr → Vr ⊆ Ur →
            IsOpen Vi → f1IsConic Vi → Vi ⊆ Ui → Vi ⊆ Vt →
            MapsTo (Ψ p) Vr Vt → MapsTo (Φ p) Vi Vr →
            ∀ m A, f1ZIsAnalytic m Vt A → f1ZEqOn Vi (kQ p (kInv p A)) A) ∧
          (∀ p ∈ Ω', ∀ z₀ ∈ Ur, Φ p (Ψ p z₀) = z₀) ∧
          (∀ (Ω₁ : Set P) (Vs Vt : Set F1PhasePt) (m : ℤ) (A : P → F1ZSym),
            IsOpen Ω₁ → Ω₁ ⊆ Ωq →
            IsOpen Vs → f1IsConic Vs → Vs ⊆ Us →
            IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
            (∀ p ∈ Ω₁, MapsTo (Φ p) Vt Vs) →
            f4FamilyIsAnalytic m Ω₁ Vs A →
            f4FamilyIsAnalytic m Ω₁ Vt (fun p => kQ p (A p))) ∧
          ∀ (Ω₁ : Set P) (Vt Vr : Set F1PhasePt) (m : ℤ) (A : P → F1ZSym),
            IsOpen Ω₁ → Ω₁ ⊆ Ωq →
            IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
            IsOpen Vr → f1IsConic Vr → Vr ⊆ Ur →
            (∀ p ∈ Ω₁, MapsTo (Ψ p) Vr Vt) →
            f4FamilyIsAnalytic m Ω₁ Vt A →
            f4FamilyIsAnalytic m Ω₁ Vr (fun p => kInv p (A p))

end ProjectiveTwistorEinsteinGerms.Cards
end
