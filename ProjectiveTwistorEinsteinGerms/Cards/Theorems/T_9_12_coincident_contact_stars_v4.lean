module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_relative_actual_double_buffer_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- H.4 and J.6. One finite closed-star refinement on the actual separated
contact quotient, including coincident readings over distinct points. For
each star all ordered pairs of charts at its retained centre have H.2
quantizers and inverse tests on open parents containing the entire star
at all nonzero heights. Assigned compact labels and further neighbourhoods
are retained simultaneously. This does not identify distinct point modules. -/
def T_9_12_coincident_contact_stars_v4 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F →
    let P := H1PassiveParameterV1 k
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
      (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
        (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
      (w : ↥S → Z),
      F.base.pointCore ⊆ H.P_sky ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
      (∀ u v : ↥S, w u = w v ↔ u.val.1.1 = v.val.1.1 ∧
          let B := O u.val.1.1.1 u.val.1.1.2
          AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val)
            (h4c2dRetainedSkyReadV1 O v.val)) ∧
      let packet := fun (i j : ι) (M : Set Z) =>
        let Q := fun p : P => O p.1 p.2
        let f := fun p => (Q p).phiY i j
        let g := fun p => (Q p).phiY j i
        let c := fun p => (Q p).cY i j
        let Φ := fun p => f1ContactSymplect (f p) (c p)
        let Ψ := fun p => f1ContactSymplect (g p) (fun y => (c p (g p y))⁻¹)
        ∃ (Ωq Ω' : Set P) (Us Ut Ur Ui : Set F1PhasePt) (kQ kInv : P → F1ZSym → F1ZSym),
          IsOpen Ωq ∧ Ωq ⊆ F.param ∧ IsOpen Ω' ∧ Ω' ⊆ Ωq ∧
          IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧
          IsOpen Ur ∧ f1IsConic Ur ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ur ⊆ Us ∧ Ui ⊆ Ut ∧
          Ω' ×ˢ Ut ⊆ h4RelOldDoublePhaseV1 O F.param i j ∧
          Ω' ×ˢ Us ⊆ h4RelOldDoublePhaseV1 O F.param j i ∧
          (∀ z ∈ M, ∃ (hi : z ∈ H.chart i) (hj : z ∈ H.chart j),
            let x := (H.coord i ⟨z,hi⟩).val.val
            let y := (H.coord j ⟨z,hj⟩).val.val
            x.1 = y.1 ∧ x.1 ∈ Ω' ∧ x.2 ∈ (Q x.1).OY i j ∧ f x.1 x.2 = y.2 ∧
            ∀ v : ℂ, v ≠ 0 → f1ContactToPhase x.2 v ∈ Ui ∧ f1ContactToPhase y.2 v ∈ Ur) ∧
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
      ∀ {J : Type} [Finite J] (core : J → Set Z) (A : ↥S → Set Z)
        (B : ↥S → J → Set Z), (∀ j, IsClosed (core j)) →
        (∀ u, A u ∈ 𝓝 (w u)) → (∀ u j, w u ∈ core j → B u j ∈ 𝓝 (w u)) →
        ∃ (n : ℕ) (T : Fin n → Set Z) (tag : Fin n → ι) (u : Fin n → ↥S) (N : Fin n → Set Z),
          Set.range w ⊆ ⋃ a, T a ∧
          ∀ a, let star := h4ClosedStar T a
            IsOpen (T a) ∧ IsCompact star ∧ star ⊆ H.chart (tag a) ∧
            IsOpen (N a) ∧ w (u a) ∈ N a ∧ star ⊆ N a ∧ N a ⊆ A (u a) ∧
            (∀ j, (star ∩ core j).Nonempty → w (u a) ∈ core j ∧ N a ⊆ B (u a) j) ∧
            (∀ b, (closure (T a) ∩ closure (T b)).Nonempty →
              w (u a) ∈ H.chart (tag b) ∧ N a ⊆ H.chart (tag b) ∧ closure (T b) ⊆ star) ∧
            ∀ i j, w (u a) ∈ H.chart i → w (u a) ∈ H.chart j → packet i j (N a)

end ProjectiveTwistorEinsteinGerms.Cards
end
