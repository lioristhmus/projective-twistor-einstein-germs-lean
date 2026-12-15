module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- Read a chosen leg in the coordinates of a standard mixed Hom pair.
Both the actual maps and the two normalized diagonals are those of the
given reading. All orders and all sections on smaller matched domains
are allowed in the inverse laws. The action identities apply to sections
on the selected windows and restrict to every smaller angular set.
The principal coefficient in the transported coordinates is the supplied
mark. No dependence of the choices of physical legs on parameters is used. -/
def T_9_12_mixed_leg_module_v1 : Prop :=
  ∀ {ι κ δ α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι) (J : IndependentOperatorTuple κ)
    (I : IndependentOperatorTuple δ) (r : κ → ι)
    (c : OpPhysicalComparison κ δ) (d : OpPhysicalComparison δ κ)
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt)
    (W : κ → Set P9Pt) (Z : δ → Set P9Pt)
    (i : ι) (a : κ) (b : δ) (u v w : ℂ × ℂ)
    {n : ℕ} (R₁ R₂ : IndependentOperatorTuple (Fin n))
    (cR cS : OpPhysicalComparison (Fin n) (Fin n))
    (UR US : Fin n → Fin n → F1ZSym) (a₀ b₀ : Fin n) (P Q : F1ZSym)
    (V D : Set F1PhasePt) (G H : F1PhasePt → F1PhasePt)
    (A k : F1ZSym → F1ZSym)
    (p₀ : ℂ × ℂ) (Vo : Set H3ModQ) (rz rt' : ℝ)
    (phase : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym)
    (e eInv : OpModSec → OpModSec)
    (χ : H3ModQ → H3ModQ) (q₀ : H3ModQ) (St Rs : Set H3ModQ)
    (zs hs z t : ℝ) (ψ ψInv : F1ZSym → F1ZSym)
    (B C : OpModSec → OpModSec) (m : ℂ),
    h912LegReadingV1 O J I r c d Cs Ct W Z i a b u v w R₁ R₂ cR cS UR US a₀ b₀ P Q V D G H A k →
    OpIsLocallyStandardModuleAtV2 O 0 →
    H1ChosenStraighteningV1 O 0 i p₀ Vo rz rt' phase straight e eInv →
    (![u.1,u.2] : H3ModQ) ∈ Vo →
    IsOpen St → q₀ ∈ St → ContinuousOn χ St → χ q₀ = ![u.1,u.2] →
    IsOpen (χ '' St) → χ '' St ⊆ Rs →
    0 < zs → 0 < hs → 0 < z → 0 < t →
    opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 = m →
    (∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
      (MapsTo χ Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
        h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
          h4GermStdModAct h4GermStdModAct ψ B) ∧
      (X ⊆ χ '' Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
        h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
          h4GermStdModAct h4GermStdModAct ψInv C) ∧
      (χ '' Y = X →
        (∀ j v, opModIsAnalytic j (h1SymbolCone X) v →
          opModEqOn (h1SymbolCone X) (C (B v)) v) ∧
        ∀ j w, opModIsAnalytic j (h1SymbolCone Y) w →
          opModEqOn (h1SymbolCone Y) (B (C w)) w)) →
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let Source := h4RoundtripPhaseSideV1 J I c.affHom d.affHom W a b
    let Target := h4RoundtripPhaseSideV1 I J d.affHom c.affHom Z b a
    ∀ X₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ L₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
    ∀ K₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ),
    let φ := O.phiOp l i
    let τ := O.tauMod 0 l i
    let f := c.kOp a b
    let g := d.kOp b a
    let F := c.FMod a b ∘ τ
    let KOp := (f ∘ φ) ∘ A
    let act := h912RechartActV1 O 0 i A
    ∃ (Y N M T : Set F1PhasePt) (X L K : Set H3ModQ)
      (R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs Ct)
      (Fv Tv : OpModSec → OpModSec),
      let Xi := h1SymbolCone X
      let Xl := h1SymbolCone L
      let Xt := h1SymbolCone K
      let Rv := Tv ∘ Fv
      let Yt := St ∩ χ ⁻¹' X
      let Yc := h1SymbolCone Yt
      let toStd := B ∘ e ∘ Rv
      let fromStd := F ∘ eInv ∘ C
      let coordinates := fun (S₁ S₂ S₃ : Set ((ℂ × ℂ) × ℂ)) =>
        (∀ j p q, opModIsAnalytic j S₂ p → opModIsAnalytic j S₂ q → opModEqOn S₂ p q →
          opModEqOn S₃ (toStd p) (toStd q)) ∧
        (∀ j p q, opModIsAnalytic j S₃ p → opModIsAnalytic j S₃ q → opModEqOn S₃ p q →
          opModEqOn S₂ (fromStd p) (fromStd q)) ∧
        (∀ j p, opModIsAnalytic j S₁ p →
          opModIsAnalytic j S₃ (B (e p)) ∧
          opModEqOn S₃ (toStd (F p)) (B (e p)) ∧
          opModEqOn S₃ (toStd (F (eInv p))) (B p)) ∧
        (∀ j p, opModIsAnalytic j S₂ p →
          opModIsAnalytic j S₃ (toStd p) ∧ opModEqOn S₂ (fromStd (toStd p)) p ∧
          opModEqOn S₁ (C (toStd p)) (e (Rv p))) ∧
        ∀ j p, opModIsAnalytic j S₃ p →
          opModIsAnalytic j S₂ (fromStd p) ∧ opModEqOn S₃ (toStd (fromStd p)) p ∧
          opModEqOn S₁ (Rv (fromStd p)) (eInv (C p)) ∧
          opModEqOn S₁ (e (Rv (fromStd p))) (C p)
      -- Preserve the phase domains, chosen chart, units and frames.
      (∀ t : ℂ, t ≠ 0 →
        let q := f1ContactToPhase (h912LegCoordV1 O i u) t
        q ∈ Y ∧ G q ∈ N ∧ f1ContactToPhase (h912LegCoordV1 J a v) t ∈ M ∧
        f1ContactToPhase (h912LegCoordV1 I b w) t ∈ T) ∧
      Y ⊆ D ∧ Y ⊆ O.OOp i l ∧ IsOpen N ∧ f1IsConic N ∧ N ⊆ V ∧
      MapsTo G Y N ∧ MapsTo H N Y ∧
      M ⊆ O.OOp l i ∧
      M ⊆ opCompDtgt I J d.affHom b a ∧ T ⊆ opCompDtgt J I c.affHom a b ∧
      M ⊆ Source ∩ Ψ ⁻¹' Target ∧ T ⊆ Target ∩ Φ ⁻¹' Source ∧
      MapsTo θ M Y ∧ MapsTo Φ T M ∧ MapsTo Ψ M T ∧
      LeftInvOn Φ Ψ M ∧ LeftInvOn Ψ Φ T ∧
      (![u.1,u.2] : H3ModQ) ∈ X ∧ (![v.1,v.2] : H3ModQ) ∈ L ∧
      (![w.1,w.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen L ∧ IsOpen K ∧
      X ⊆ X₀ ∩ Vo ∩ χ '' St ∧ L ⊆ L₀ ∧ K ⊆ K₀ ∧
      OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l M Xl ∧
      OpModDomLiftsInto J 0 a M Xl ∧ OpModDomLiftsInto I 0 b T Xt ∧
      OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
      OpCompModBiPair J I c.affHom a b Xl Xt ∧
      R.P.i = a ∧ R.P.j = b ∧ R.center = ![w.1,w.2] ∧ R.P.angle R.center = ![v.1,v.2] ∧
      L ⊆ R.P.source ∩ Cs.V R.s ∧ K ⊆ R.window ∧
      MapsTo R.P.angle K L ∧ MapsTo R.P.angleInv L K ∧
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod ∧
      f1IsSheafLocalOpMap Y T (f ∘ φ) (θ ∘ Φ) ∧
      f1IsSheafLocalOpMap N T KOp (G ∘ (θ ∘ Φ)) ∧
      f1IsSheafLocalOpMap T M g Ψ ∧
      (∀ m B', f1ZIsAnalytic m Y B' →
        f1ZIsAnalytic m N (k B') ∧ f1ZIsAnalytic m M (φ B') ∧
        f1ZIsAnalytic m T (KOp (k B')) ∧ f1ZEqOn T (KOp (k B')) (f (φ B'))) ∧
      g5IsNormalizedUnitary M P ∧ g5IsNormalizedUnitary T Q ∧
      g5IsNormalizedUnitary M (UR a₀ a₀) ∧ g5IsNormalizedUnitary T (US b₀ b₀) ∧
      (∀ m B', f1ZIsAnalytic m N B' →
        let C := φ (A B')
        f1ZIsAnalytic m M C ∧ f1ZIsAnalytic m T (KOp B') ∧
        f1ZEqOn M (g (KOp B')) (g5Ad P m C) ∧
        f1ZEqOn T (f (g (KOp B'))) (g5Ad Q m (KOp B')) ∧
        f1ZEqOn M (cR.kOp a₀ a₀ C) (g5Ad (UR a₀ a₀) m (R₁.phiOp a₀ a₀ C)) ∧
        f1ZEqOn T (cS.kOp b₀ b₀ (KOp B')) (g5Ad (US b₀ b₀) m (R₂.phiOp b₀ b₀ (KOp B')))) ∧
      h912RechartedModuleV1 O 0 i A Y N Xi ∧
      J.coneFrame = O.coneFrame ∧ J.coneLocSys = O.coneLocSys ∧
      (∃ hF : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso (I.coneLocSys 0) (O.coneLocSys 0) hF ∧
        hF ((false,false),false) f1CalibratedConePt * O.coneFrame 0 = I.coneFrame 0) ∧
      (∀ z ∈ Xl, let σ := O.modPatch l
        opModPrincipal 0 (τ opModGen0) z.1 z.2 = O.rootTrans l i 0 σ.1 σ.2 z.1 ∧
        O.cY l i (h912LegCoordV1 O l z.1) * J.skyFrame 0 a z.1 =
          O.rootTrans l i 0 σ.1 σ.2 z.1 * O.skyFrame 0 i (p1p1Coord σ (O.modPatch i) z.1)) ∧
      (opModIsAnalytic 0 Xi opModGen0 ∧ opModIsAnalytic 0 Xt (F opModGen0) ∧
        opModEqOn Xi (Rv (F opModGen0)) opModGen0 ∧
        (∀ j z, opModIsAnalytic j Xi z →
          opModIsAnalytic j Xl (τ z) ∧ opModIsAnalytic j Xt (F z) ∧
          opModEqOn Xl (Fv (F z)) (τ z) ∧ opModEqOn Xi (Rv (F z)) z ∧
          opModEqOn Xl (cR.FMod a₀ a₀ (τ z))
            (R₁.modAct 0 a₀ (UR a₀ a₀) (R₁.tauMod 0 a₀ a₀ (τ z))) ∧
          opModEqOn Xt (cS.FMod b₀ b₀ (F z))
            (R₂.modAct 0 b₀ (US b₀ b₀) (R₂.tauMod 0 b₀ b₀ (F z))) ∧
          (∀ m B', f1ZIsAnalytic m Y B' →
            opModEqOn Xi (O.modAct 0 i B' z) (act (k B') z) ∧
            opModEqOn Xt (F (O.modAct 0 i B' z)) (I.modAct 0 b (f (φ B')) (F z))) ∧
          ∀ m B', f1ZIsAnalytic m N B' →
            opModEqOn Xl (τ (act B' z)) (J.modAct 0 a (φ (A B')) (τ z)) ∧
            opModEqOn Xt (F (act B' z)) (I.modAct 0 b (KOp B') (F z))) ∧
        (∀ j z, opModIsAnalytic j Xt z →
          opModIsAnalytic j Xi (Rv z) ∧ opModEqOn Xt (F (Rv z)) z ∧
          ∀ m B', f1ZIsAnalytic m N B' →
            opModEqOn Xi (Rv (I.modAct 0 b (KOp B') z)) (act B' (Rv z))) ∧
        ∀ X' L' K', OpModOvPair O 0 l i X' L' → OpModOvPair O 0 i l L' X' →
          OpCompModBiPair J I c.affHom a b L' K' →
          (∀ j z z', opModIsAnalytic j X' z → opModIsAnalytic j X' z' → opModEqOn X' z z' →
            opModEqOn K' (F z) (F z')) ∧
          (∀ j z z', opModIsAnalytic j K' z → opModIsAnalytic j K' z' → opModEqOn K' z z' →
            opModEqOn X' (Rv z) (Rv z')) ∧
          (∀ j z, opModIsAnalytic j X' z →
            opModIsAnalytic j K' (F z) ∧ opModEqOn X' (Rv (F z)) z) ∧
          (∀ j z, opModIsAnalytic j K' z →
            opModIsAnalytic j X' (Rv z) ∧ opModEqOn K' (F (Rv z)) z)) ∧
      IsOpen Yt ∧ q₀ ∈ Yt ∧ χ '' Yt = X ∧
      coordinates Xi Xt Yc ∧
      (∀ (X' U' : Set H3ModQ) (L' K' : Set ((ℂ × ℂ) × ℂ)),
        IsOpen X' → X' ⊆ X → IsOpen U' → U' ⊆ St → χ '' U' = X' →
        OpModOvPair O 0 l i (h1SymbolCone X') L' → OpModOvPair O 0 i l L' (h1SymbolCone X') →
        OpCompModBiPair J I c.affHom a b L' K' → coordinates (h1SymbolCone X') K' (h1SymbolCone U')) ∧
      opModEqOn Yc (toStd (F (eInv opModGen0))) (B opModGen0) ∧
      opModPrincipal 0 (toStd (F (eInv opModGen0))) (q₀ 0,q₀ 1) 1 = m ∧
      ∀ j n P', f1ZIsAnalytic n N P' →
        (∀ p, opModIsAnalytic j Xi p →
          opModIsAnalytic (n + j) Xt (I.modAct 0 b (KOp P') (F p)) ∧
          ∀ U' ⊆ Yt, opModEqOn (h1SymbolCone U')
            (toStd (I.modAct 0 b (KOp P') (F p))) (B (e (act P' p)))) ∧
        ∀ p, opModIsAnalytic j Xt p →
          opModIsAnalytic (n + j) Xi (Rv (I.modAct 0 b (KOp P') p)) ∧
          ∀ U' ⊆ Yt, opModEqOn (h1SymbolCone U')
            (toStd (I.modAct 0 b (KOp P') p)) (B (e (act P' (Rv p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
