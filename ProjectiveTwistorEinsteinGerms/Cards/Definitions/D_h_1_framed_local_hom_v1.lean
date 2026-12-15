module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual standard-model coordinates of a point of the calibrated cone. -/
def h1FrameConePointV1 (I : F1ConeCoverIdx) (z : F1QuadricPt) : G1ModPt :=
  let (u, v, t) := f1SkyConeChartCoord I.1 z
  ((fun k => if k = 0 then u else v), t)

/-- The marked vector is recorded before constructing a comparison. The nonzero
coordinate of the standard generator is its coordinate in the chosen root/local-system
trivialization. That coordinate and the specified frame generally change independently
when the standard model is changed. -/
structure H1MarkedConeLineV1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) where
  index : E → F1ConeCoverIdx
  sectionPt : E → F1QuadricPt
  frame : E → ℂ
  generatorCoord : E → ℂ
  whole_frame : g4IsWholeParamFrame S index sectionPt frame
  section_analytic : AnalyticOnNhd ℂ sectionPt S
  chart_locally_constant : ∀ s ∈ S, ∃ V : Set E, IsOpen V ∧ s ∈ V ∧ ∀ t ∈ V, index t = index s
  generator_analytic : AnalyticOnNhd ℂ generatorCoord S
  generator_nonzero : ∀ s ∈ S, generatorCoord s ≠ 0

/-- The marked vector represented in the standard model, as a multiple of its generator. -/
def h1FrameInModelV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    (X : H1MarkedConeLineV1 E S) (s : E) : ℂ :=
  X.frame s / X.generatorCoord s

/-- Analytic-section semilinearity, with the same guards as the buffered G.3 Hom lemma. -/
def h1BufferedSemiV1 (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : G1ModForm → G1ModForm) : Prop :=
  (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
  (∀ d c f, g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))

/-- G.3's buffered chart domains. The source inner tube and cone may be needed
even when the chosen cone mark is evaluated on the target. -/
structure H1HomWindowsV1 where
  V_src0 : Set G1Q
  V_src : Set G1Q
  V_tgt0 : Set G1Q
  V_tgt : Set G1Q
  rZ_src0 : ℝ
  rΘ_src0 : ℝ
  rZ_src : ℝ
  rΘ_src : ℝ
  rZ_tgt : ℝ
  rΘ_tgt : ℝ
  src0_open : IsOpen V_src0
  src0_connected : IsPreconnected V_src0
  src0_nonempty : V_src0.Nonempty
  src_open : IsOpen V_src
  src_sub : V_src0 ⊆ V_src
  tgt0_open : IsOpen V_tgt0
  tgt_open : IsOpen V_tgt
  tgt_sub : V_tgt0 ⊆ V_tgt
  rZ_src0_pos : 0 < rZ_src0
  rΘ_src0_pos : 0 < rΘ_src0
  rZ_src_le : rZ_src0 ≤ rZ_src
  rΘ_src_le : rΘ_src0 ≤ rΘ_src
  rZ_tgt_pos : 0 < rZ_tgt
  rΘ_tgt_pos : 0 < rΘ_tgt

def h1HomSrcTube0V1 (W : H1HomWindowsV1) : Set F1PhasePt := g1Tube W.V_src0 W.rZ_src0 W.rΘ_src0
def h1HomSrcTubeV1 (W : H1HomWindowsV1) : Set F1PhasePt := g1Tube W.V_src W.rZ_src W.rΘ_src
def h1HomTgtTubeV1 (W : H1HomWindowsV1) : Set F1PhasePt := g1Tube W.V_tgt W.rZ_tgt W.rΘ_tgt
def h1HomSrcCone0V1 (W : H1HomWindowsV1) : Set G1ModPt := g1ConeDom W.V_src0
def h1HomSrcConeV1 (W : H1HomWindowsV1) : Set G1ModPt := g1ConeDom W.V_src
def h1HomTgtCone0V1 (W : H1HomWindowsV1) : Set G1ModPt := g1ConeDom W.V_tgt0
def h1HomTgtConeV1 (W : H1HomWindowsV1) : Set G1ModPt := g1ConeDom W.V_tgt

/-- The local comparison generator supplied by transport, with its inverse on the
buffered domains. This data has no marked-vector preservation condition. -/
structure H1UnframedHomV1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (W : H1HomWindowsV1) where
  φ : E → F1ZSym → F1ZSym
  φInv : E → F1ZSym → F1ZSym
  F : E → G1ModForm → G1ModForm
  FInv : E → G1ModForm → G1ModForm
  open_base : IsOpen S
  transport : ∀ s ∈ S,
    h1BufferedSemiV1 (h1HomSrcTubeV1 W) (h1HomSrcConeV1 W) (h1HomTgtConeV1 W) (φ s) (F s) ∧
    (∀ f g, g1ModEqOn (h1HomSrcCone0V1 W) f g → g1ModEqOn (h1HomTgtCone0V1 W) (F s f) (F s g)) ∧
    h1BufferedSemiV1 (h1HomTgtTubeV1 W) (h1HomTgtConeV1 W) (h1HomSrcCone0V1 W) (φInv s) (FInv s) ∧
    (∀ m P, f1ZIsAnalytic m (h1HomSrcTubeV1 W) P →
      f1ZIsAnalytic m (h1HomTgtTubeV1 W) (φ s P) ∧ f1ZEqOn (h1HomSrcTube0V1 W) (φInv s (φ s P)) P) ∧
    (∀ d f, g1ModIsAnalytic d (h1HomTgtConeV1 W) f → g1ModEqOn (h1HomTgtCone0V1 W) (F s (FInv s f)) f) ∧
    (∀ d f, g1ModIsAnalytic d (h1HomSrcConeV1 W) f → g1ModEqOn (h1HomSrcCone0V1 W) (FInv s (F s f)) f)

/-- Leading coefficient required of the map between the independently specified vectors. -/
def h1FrameMultiplierV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    (A B : H1MarkedConeLineV1 E S) (s : E) : ℂ :=
  h1FrameInModelV1 B s / h1FrameInModelV1 A s

/-- Chosen target point in the actual standard cone. -/
def h1FrameMarkV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    (B : H1MarkedConeLineV1 E S) (s : E) : G1ModPt :=
  h1FrameConePointV1 (B.index s) (B.sectionPt s)

/-- Normalize a transported Hom family by the specified vectors on all of the base. -/
def h1FramedMapV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {W : H1HomWindowsV1} (A B : H1MarkedConeLineV1 E S) (H : H1UnframedHomV1 E S W)
    (s : E) : G1ModForm → G1ModForm :=
  g3NormalizeIntertwiner (h1FrameMultiplierV1 A B s)
    (g3LeadingCoeff (H.F s) (h1FrameMarkV1 B s)) (H.F s)

/-- Inverse normalization using the reciprocal parameter unit. -/
def h1FramedMapInvV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {W : H1HomWindowsV1} (A B : H1MarkedConeLineV1 E S) (H : H1UnframedHomV1 E S W)
    (s : E) : G1ModForm → G1ModForm :=
  g3NormalizeIntertwiner (g3LeadingCoeff (H.F s) (h1FrameMarkV1 B s))
    (h1FrameMultiplierV1 A B s) (H.FInv s)

end ProjectiveTwistorEinsteinGerms.Cards
