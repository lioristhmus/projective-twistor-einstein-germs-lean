module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Keep both local maps and parameter/spatial family restrictions of
the exact chosen action. The pair below has no selection in its proof. -/
structure H4R4CanceledNativeBoxFieldsV1
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω₀ : Set E) (Us Ut : Set F1PhasePt) (K : E → F1ZSym → F1ZSym)
    (P : E → F1PhasePt → F1PhasePt) : Prop where
  sheaf : ∀ p ∈ Ω₀, f1IsSheafLocalOpMap Us Ut (K p) (P p)
  family : ∀ (Ω : Set E) (N W : Set F1PhasePt) (m : ℤ) (X : E → F1ZSym),
    IsOpen Ω → Ω ⊆ Ω₀ →
    IsOpen N → f1IsConic N → N ⊆ Us →
    IsOpen W → f1IsConic W → W ⊆ Ut →
    (∀ p ∈ Ω, MapsTo (P p) W N) →
    h2FamilyIsAnalytic m Ω N X → h2FamilyIsAnalytic m Ω W (fun p => K p (X p))

def s3R4PickedForwardPhaseV1
    {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U V : Set (P × P9Pt)} {ref src tgt : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U src)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tgt)
    (y₀ : P9Pt) (μ : P) (q : F1PhasePt) : F1PhasePt :=
  let f := fun x => T.fromRef μ (S.toRef μ x)
  let c := fun x => S.toFactor μ x / T.toFactor μ (f x)
  let a₀ : H2ContactPt := p9ToH2Pt y₀
  let aInv : H2ContactPt :=
    (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
  let Phi := fun x => p9ToH2Pt (f (h2ToP9Pt (h2ContactTrans a₀ x)))
  let cH := fun x => c (h2ToP9Pt (h2ContactTrans a₀ x))
  f1ContactSymplect (fun y => h2ToP9Pt (Phi (p9ToH2Pt y))) (fun y => cH (p9ToH2Pt y))
    (h2ContactTransPhase aInv q)

def s3R4PickedCenterInverseV1 (x : P9Pt) : H2ContactPt :=
  let a := p9ToH2Pt x
  (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)

def s3R4PickedInversePhaseV1
    {k : ℕ} {Z : Type} {G UR US : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref xr xs : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref UR xr)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref US xs)
    (x : P9Pt) (μ : H1PassiveParameterV1 k) (q : F1PhasePt) : F1PhasePt :=
  let a := p9ToH2Pt x
  let aInv := s3R4PickedCenterInverseV1 x
  let f := fun z => S.fromRef μ (R.toRef μ z)
  let g := fun z => R.fromRef μ (S.toRef μ z)
  let c := fun z => R.toFactor μ z / S.toFactor μ (f z)
  let ΦInv := fun z => h2ContactTrans aInv (p9ToH2Pt (g (h2ToP9Pt z)))
  let cH := fun z => c (h2ToP9Pt (h2ContactTrans a z))
  h2ContactTransPhase a (f1ContactSymplect (fun z => h2ToP9Pt (ΦInv (p9ToH2Pt z)))
     (fun z => (cH (ΦInv (p9ToH2Pt z)))⁻¹) q)

/-- Actual centred maps, two sheaf fields, and both cancellation
laws of one and the same packet. The named index y₁ is justified by
that packet's centred mark equality, not by a fresh choice. -/
def S3R4PickedCenteredEvidenceV1
    {k : ℕ} {Z : Type}
    {G Us Ut : Set (H1PassiveParameterV1 k × P9Pt)}
    {refPoint sPoint tPoint : H1PassiveParameterV1 k → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint Us sPoint)
    (T : H4S3OriginalReadOnRelativeOpenV1 G refPoint Ut tPoint)
    (Ω : Set (H1PassiveParameterV1 k)) (y₀ y₁ : P9Pt)
    (rs rt rr ri : ℝ) (kF kI : H1PassiveParameterV1 k → F1ZSym → F1ZSym) : Prop :=
    let E := H1PassiveParameterV1 k
    let F := fun p x => T.fromRef p (S.toRef p x)
    let B := fun p y => S.fromRef p (T.toRef p y)
    let c := fun p x => S.toFactor p x / T.toFactor p (F p x)
    let a₀ : H2ContactPt := p9ToH2Pt y₀
    let a₀Inv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Phi := fun μ x => p9ToH2Pt (F μ (h2ToP9Pt (h2ContactTrans a₀ x)))
    let PhiInv := fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (B μ (h2ToP9Pt z)))
    let cH := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
    let U_src := h2ConicTube (p9ToH2Pt y₁) rs
    let U_tgt := h2ConicTube 0 rt
    let U_rev := h2ConicTube (p9ToH2Pt y₁) rr
    let U_inv := h2ConicTube 0 ri
    let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
      f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => cH μ (p9ToH2Pt y))
    let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
      f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (cH μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
    (∀ μ ∈ Ω, Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
    (∀ μ ∈ Ω, Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
    (∀ μ ∈ Ω, Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap U_src U_tgt (kF μ) (Φ_sym μ)) ∧
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap U_tgt U_rev (kI μ) (ΦInv_sym μ)) ∧
    (∀ μ ∈ Ω, ∀ V_src V_tgt V_rev : Set F1PhasePt,
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
      Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
      ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kI μ (kF μ P)) P) ∧
    (∀ μ ∈ Ω, ∀ V_tgt V_rev V_inv : Set F1PhasePt,
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
      IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
      Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
      ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kF μ (kI μ P)) P)

/-- The very same selected edge is retained in both coordinate systems. -/
structure S3R4PickedEdgeWithCenteredCancellationV1
    {k : ℕ} {Z : Type} {G UR US : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref xr xs : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref UR xr)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref US xs)
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k)
    (x y : P9Pt) where
  par : Set (H1PassiveParameterV1 k)
  par_open : IsOpen par
  mark : p ∈ par
  par_sub : par ⊆ Ω
  rs : ℝ
  rt : ℝ
  rr : ℝ
  rs_pos : 0 < rs
  rt_pos : 0 < rt
  rr_pos : 0 < rr
  kF : H1PassiveParameterV1 k → F1ZSym → F1ZSym
  kI : H1PassiveParameterV1 k → F1ZSym → F1ZSym
  forward : H4R4CanceledNativeBoxFieldsV1 par (h2ConicTube (p9ToH2Pt y) rs)
    (h2ContactTransPhase (s3R4PickedCenterInverseV1 x) ⁻¹' h2ConicTube 0 rt)
    (fun μ X => h2ContactTransOpLift (s3R4PickedCenterInverseV1 x) (kF μ X))
    (s3R4PickedForwardPhaseV1 R S x)
  inverse : H4R4CanceledNativeBoxFieldsV1 par
    (h2ContactTransPhase (s3R4PickedCenterInverseV1 x) ⁻¹' h2ConicTube 0 rt)
    (h2ConicTube (p9ToH2Pt y) rr)
    (fun μ X => kI μ (h2ContactTransOpLift (p9ToH2Pt x) X))
    (s3R4PickedInversePhaseV1 R S x)
  ri : ℝ
  ri_pos : 0 < ri
  ri_le_rt : ri ≤ rt
  centered : S3R4PickedCenteredEvidenceV1 R S par x y rs rt rr ri kF kI

end ProjectiveTwistorEinsteinGerms.Cards
end
