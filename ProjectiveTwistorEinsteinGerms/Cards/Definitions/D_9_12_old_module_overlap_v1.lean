module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- The two original ruling-coordinate changes. The denominators are
required to be nonzero on the charts by the original module overlap. -/
def h912OldAngleV1 (σ τ : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  let r := p1p1Coord σ τ (q 0, q 1)
  ![r.1, r.2]

/-- An open pair on the two original root charts. The parameter includes
the physical point. The original operator buffer and both actual cone
domains are retained. No regularity of module transitions is assumed. -/
structure H912OldModuleOverlapV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)
    (c d : α) (b : β) (σ τ : P1P1Chart)
    (Ω : Set (H1PassivePointV1 k)) (W Z : Set H3ModQ) : Prop where
  label_i : (F.base.opParent b).i = F.base.rootAtlas.index c
  label_j : (F.base.opParent b).j = F.base.rootAtlas.index d
  open_base : IsOpen Ω
  open_target : IsOpen W
  open_source : IsOpen Z
  sky : Ω ⊆ F.skyParent
  root_i : Ω ⊆ F.base.rootAtlas.X c
  root_j : Ω ⊆ F.base.rootAtlas.X d
  angles_i : W ⊆ F.base.rootAtlas.V c
  angles_j : Z ⊆ F.base.rootAtlas.V d
  old_param : ∀ s ∈ Ω, s.1 ∈ (F.base.opParent b).param
  patch_i : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch (F.base.rootAtlas.index c) = σ
  patch_j : ∀ s ∈ Ω, (O s.1.1 s.1.2).modPatch (F.base.rootAtlas.index d) = τ
  forward : ∀ s ∈ Ω, OpModOvPair (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index c) (F.base.rootAtlas.index d) (h1SymbolCone Z) (h1SymbolCone W)
  backward : ∀ s ∈ Ω, OpModOvPair (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index d) (F.base.rootAtlas.index c) (h1SymbolCone W) (h1SymbolCone Z)
  lift_i : ∀ s ∈ Ω, OpModDomLiftsInto (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index c) (F.base.opParent b).U_i (h1SymbolCone W)
  lift_j : ∀ s ∈ Ω, OpModDomLiftsInto (O s.1.1 s.1.2) s.2
    (F.base.rootAtlas.index d) (F.base.opParent b).U_j (h1SymbolCone Z)

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin R D L O sites)

/-- The old projective factor in the selected standard coordinates. -/
def h912OldLineV1 (c : α) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  (F.base.rootAtlas.line c).frame.line p 1

/-- The stored transition of the actual relative root on the target chart. -/
def h912OldRootV1 (c d : α) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  let Q := O p.1.1.1 p.1.1.2
  let i := F.base.rootAtlas.index c
  let σ := Q.modPatch i
  Q.rootTrans i (F.base.rootAtlas.index d) p.1.2 σ.1 σ.2 (p.2 0,p.2 1)

/-- The coefficient converting the original source model symbol to the
target model symbol, before multiplying by reference-normalized slit gauges. -/
def h912OldMarkV1 (c d : α) (σ τ : P1P1Chart) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  h912OldRootV1 F c d p * h912OldLineV1 F d (p.1,h912OldAngleV1 σ τ p.2) /
    h912OldLineV1 F c p

end ProjectiveTwistorEinsteinGerms.Cards
end

