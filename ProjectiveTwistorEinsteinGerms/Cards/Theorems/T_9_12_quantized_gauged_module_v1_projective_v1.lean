module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_sky_module_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.4 and J.6 at an actual double angle with the two given moving
frames. Compare an independent quantization of the same phase with
the recharted transition. Its normalized gauge determines a semilinear
transition on the original sections, with inverse using the given
inverse of the original transition. This gives the third equation
with identity comparison on sections. The two maps are jointly
regular in the specified frames, and the equation holds in all jets.
The independent target here is an operator edge, without any prior
choice of a module transition for it. -/
def T_9_12_quantized_gauged_module_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {n : α → ℕ} {W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F n W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (n c)) (q : H3ModQ)
      (d : α) (v : Fin (n d)) (r : H3ModQ),
    let P := H1PassiveParameterV1 (k+4)
    let pack := @thm912PackPointV1 k
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let B := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let w := W c u
    let wj := W d v
    let σ := (B s).modPatch i
    let τ := (B s).modPatch j
    let χ := h912OldAngleV1 σ τ
    let Φ := h912OldPhaseV1 Q i j
    let φ := h912OldOpV1 Q i j
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let η := h912RechartPhaseV1 (Ψ w) Φ (G wj)
    let K := h912RechartOpV1 w.kInv φ wj.kQ
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    (s,r) ∈ F.base.rootCore d → (s,r) ∈ thm912WindowDomainV1 wj →
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    ∀ {si sj : H1PassivePointV1 k} {qi rj : H3ModQ} {Bi Bj : Set (H1PassivePointV1 k)}
      (I : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
      (J : Thm912MovingModuleChartV1Projective F d sj rj Bj wj.tgt)
      {Λ : Set (H1PassivePointV1 k)} {Wi Wj : Set H3ModQ}
      {Rv : H1PassivePointV1 k → OpModSec → OpModSec},
    Thm912SkyModuleTransportV1Projective F w wj I J s q r Λ Wi Wj Rv →
    ∀ {Bt St Ut Vt Wt} {f g : P → F1PhasePt → F1PhasePt} {A R' : P → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bt St Ut Vt Wt f g A R' →
    ∀ t : ℂ, t ≠ 0 →
    let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
    let z₀ := G w (pack s) x
    pack s ∈ Bt → z₀ ∈ Wt →
    ∀ H : Set (P × F1PhasePt), IsOpen H → (pack s,z₀) ∈ H →
    (∀ y ∈ H, η y.1 y.2 = f y.1 y.2) →
    ∃ (Ω : Set P) (X J₀ N D₀ : Set F1PhasePt) (T : P → F1ZSym)
      (Δ : Set (H1PassivePointV1 k)) (V₀ : Set H3ModQ) (M Z : Set F1PhasePt),
    let S := N ∩ St
    let act := fun p => h912RechartActV1 (B p) p.2 i (w.kQ (pack p))
    let actJ := fun p => h912RechartActV1 (B p) p.2 j (wj.kQ (pack p))
    let tr := fun p => (B p).tauMod p.2 i j
    let tr' := fun p b => act p (f1ZAdjoint 0 (T (pack p))) (tr p b)
    let back := fun p b => Rv p (act p (T (pack p)) b)
    let F₀ : OpModSec → OpModSec := id
    χ q = r ∧ IsOpen Ω ∧ pack s ∈ Ω ∧ Ω ⊆ Bt ∧
    IsOpen D₀ ∧ f1IsConic D₀ ∧ z₀ ∈ D₀ ∧ D₀ ⊆ Wt ∧
    IsOpen S ∧ f1IsConic S ∧
    h912GaugedEdgeV1 Ω X J₀ S D₀ N (Ψ w) Φ (G wj) (Ψ wj) f
      w.kInv φ wj.kQ wj.kInv A T ∧
    (∀ μ ∈ Ω, EqOn (η μ) (f μ) D₀ ∧ MapsTo (f μ) D₀ S) ∧
    IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ Λ ∧ Δ ⊆ pack ⁻¹' Ω ∧
    IsOpen V₀ ∧ q ∈ V₀ ∧ V₀ ⊆ Wi ∧ IsOpen (χ '' V₀) ∧ r ∈ χ '' V₀ ∧ χ '' V₀ ⊆ Wj ∧
    Δ ×ˢ V₀ ⊆ thm912WindowDomainV1 w ∧ Δ ×ˢ (χ '' V₀) ⊆ thm912WindowDomainV1 wj ∧
    IsOpen M ∧ f1IsConic M ∧ x ∈ M ∧ IsOpen Z ∧ f1IsConic Z ∧ z₀ ∈ Z ∧ Z ⊆ D₀ ∧
    (∀ p ∈ Δ, ∀ y ∈ V₀, ∀ l : ℂ, l ≠ 0 →
      let ξ := f1ContactToPhase (thm912WindowRayV1 w p y) l
      ξ ∈ M ∧ G w (pack p) ξ ∈ Z ∧ f (pack p) (G w (pack p) ξ) ∈ S ∧
      h912OldMarkV1Projective F c d σ τ (p,y) ≠ 0 ∧
      opModPrincipal 0 (tr p opModGen0) (y 0,y 1) l = h912OldRootV1Projective F c d (p,y) ∧
      (B p).cY i j (thm912WindowRayV1 w p y) * (B p).skyFrame p.2 i (y 0,y 1) =
        h912OldRootV1Projective F c d (p,y) * (B p).skyFrame p.2 j (χ y 0,χ y 1)) ∧
    ∀ (Δ' : Set (H1PassivePointV1 k)) (Y : Set H3ModQ), IsOpen Δ' → Δ' ⊆ Δ → IsOpen Y → Y ⊆ V₀ →
    let Zi := h1SymbolCone Y
    let Zj := h1SymbolCone (χ '' Y)
    (∀ p ∈ Δ',
      let μ := pack p
      let U₀ := T μ
      OpModOvPair (B p) p.2 i j Zj Zi ∧ OpModOvPair (B p) p.2 j i Zi Zj ∧
      h912RechartedModuleV1 (B p) p.2 i (w.kQ μ) M Z Zi ∧
      (∃ J', h912RechartedModuleV1 (B p) p.2 j (wj.kQ μ) J' S Zj) ∧
      g5IsNormalizedUnitary Z U₀ ∧
      f1IsConeLocalSystemIso ((B p).coneLocSys p.2) ((B p).coneLocSys p.2) (fun _ _ => 1) ∧
      1 * (B p).coneFrame p.2 = (B p).coneFrame p.2 ∧ F₀ opModGen0 = opModGen0 ∧
      (∀ m P, f1ZIsAnalytic m S P →
        f1ZIsAnalytic m Z (A μ P) ∧ f1ZEqOn Z (K μ P) (g5Ad U₀ m (A μ P))) ∧
      h4IsOpModSemiOn S Zj Zi (actJ p) (act p) (A μ) (tr' p) ∧
      (∀ l b, opModIsAnalytic l Zj b →
        opModEqOn Zi (F₀ (tr p b)) (act p U₀ (tr' p (F₀ b))) ∧
        opModEqOn Zj (back p (tr' p b)) b ∧
        ∀ a, opModIsAnalytic l Zi a → opModEqOn Zi (tr p b) (act p U₀ a) →
          opModEqOn Zi a (tr' p b)) ∧
      (∀ l a, opModIsAnalytic l Zi a →
        opModIsAnalytic l Zj (back p a) ∧ opModEqOn Zi (tr' p (back p a)) a ∧
        ∀ m P, f1ZIsAnalytic m S P →
          opModEqOn Zj (back p (act p (A μ P) a)) (actJ p P (back p a))) ∧
      (∀ b : H1SymbolSection Zj,
        (∀ y ∈ Zi, opModPrincipal 0 (tr' p b.val) y.1 y.2 = opModPrincipal 0 (tr p b.val) y.1 y.2) ∧
        ∃ (h₁ : opModIsAnalytic 0 Zi (tr' p b.val)) (h₂ : opModIsAnalytic 0 Zi (tr p b.val)),
          ∀ y (hy : y ∈ Zi) (L : OpModDomLiftsInto (B p) p.2 i M Zi),
            (Quot.mk _ ⟨M,Zi,L,hy,⟨tr' p b.val,h₁⟩⟩ : H1RootGermV1 (B p) p.2 i y) =
            Quot.mk _ ⟨M,Zi,L,hy,⟨tr p b.val,h₂⟩⟩) ∧
      ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 →
        opModPrincipal 0 (tr' p opModGen0) (y 0,y 1) l = h912OldRootV1Projective F c d (p,y)) ∧
    (∀ l (b : H1PassivePointV1 k → OpModSec),
      (∀ p ∈ Δ', opModIsAnalytic l Zj (b p)) →
      h4JointModuleFamilyV1 Δ' (χ '' Y) l (fun p => J.iso p (b p)) →
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (tr' p (b p))) ∧
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (tr p (b p))) ∧
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (act p (T (pack p)) (tr' p (b p)))) ∧
      ∀ (a : ℤ) (n : ℕ) (z : H1PassivePointV1 k × H3ModPt), z ∈ Δ' ×ˢ h3ConeDom Y →
        h5JetEq n z
          (fun y => I.iso y.1 (tr y.1 (b y.1)) a (y.2.1 0,y.2.1 1) y.2.2)
          (fun y => I.iso y.1 (act y.1 (T (pack y.1)) (tr' y.1 (b y.1)))
            a (y.2.1 0,y.2.1 1) y.2.2)) ∧
    ∀ l (a : H1PassivePointV1 k → OpModSec),
      (∀ p ∈ Δ', opModIsAnalytic l Zi (a p)) →
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (a p)) →
      h4JointModuleFamilyV1 Δ' (χ '' Y) l (fun p => J.iso p (back p (a p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
