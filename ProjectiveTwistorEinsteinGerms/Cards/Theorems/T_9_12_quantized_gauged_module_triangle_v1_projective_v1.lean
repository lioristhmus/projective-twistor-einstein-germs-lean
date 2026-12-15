module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_sky_module_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 on three windows of the very same quantized cover.
Use the supplied triangle gauges U and the double gauges T at the three
prescribed rays. The input regularity is only the consecutive double
transport in the specified charts. Construct matching angular domains,
keeping every nonzero scale, on which the double transitions satisfy
the target triple law and its mixed jet identities. -/
def T_9_12_quantized_gauged_module_triangle_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
    let P := H1PassiveParameterV1 (k+4)
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let p₀ := thm912PackPointV1 s
    let A := O s.1.1 s.1.2
    let idx := F.base.rootAtlas.index
    let i := idx c
    let w := W c u
    let σ := A.modPatch i
    let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
      let τ := A.modPatch (idx d)
      (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
    let j := idx d
    let wj := W d v
    ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ i j p₀ x
      ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
      ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
      let l := idx e
      let wl := W e v'
      let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
      let z₀ := G w p₀ x
      let zj := G wj p₀ xj
      let pack := @thm912PackPointV1 k
      let Q₀ := fun z : H1PassivePointV1 k => O z.1.1 z.1.2
      let χij := h912OldAngleV1 σ (A.modPatch j)
      let χjl := h912OldAngleV1 (A.modPatch j) (A.modPatch l)
      ∀ {si sj sl : H1PassivePointV1 k} {qi qj ql : H3ModQ} {Bi Bj Bl : Set (H1PassivePointV1 k)}
        (I : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
        (J : Thm912MovingModuleChartV1Projective F d sj qj Bj wj.tgt)
        (K : Thm912MovingModuleChartV1Projective F e sl ql Bl wl.tgt),
      s ∈ I.Ω → q ∈ Metric.ball qi I.rV → s ∈ J.Ω → r ∈ Metric.ball qj J.rV →
      s ∈ K.Ω → r' ∈ Metric.ball ql K.rV →
      ∀ {Bt St Dt} (f h m : P → F1PhasePt → F1PhasePt) (a b g : P → F1ZSym → F1ZSym)
        (T₁ T₂ T₃ U₁ U₂ U₃ Ct : P → F1ZSym)
        (B : Set P) (D₀ N₀ : Set F1PhasePt),
      let Cs := fun p => w.kInv p ((Q p).COp i j l)
      let R' := fun p => f1ZProd 0 0 (U₁ p) (a p (U₂ p))
      let X' := fun p => f1ZProd 0 0 (R' p) (Ct p)
      let Y' := fun p => f1ZProd 0 0 (Cs p) (U₃ p)
      let pairs := fun (i j : ι) (u v : Thm912QuantizedWindowV1 k ι)
          (f : P → F1PhasePt → F1PhasePt) (a : P → F1ZSym → F1ZSym)
          (Z : Set F1PhasePt) (z : F1PhasePt) (T U : P → F1ZSym) =>
        let law := fun Ω X J S H N =>
          h912GaugedEdgeV1 Ω X J S H N (Ψ u) (Φ i j) (G v) (Ψ v)
            f u.kInv (φ i j) v.kQ v.kInv a
        (∃ Ω X J S H N, law Ω X J S H N U ∧ B ⊆ Ω ∧ Z ⊆ H) ∧
        (∃ Ω X J S H N, law Ω X J S H N T ∧ p₀ ∈ Ω ∧ z ∈ H ∧ IsOpen S ∧
          f1IsConic S ∧ ∀ p ∈ Ω, MapsTo (f p) H S)
      let act := fun z => h912RechartActV1 (Q₀ z) z.2 i (w.kQ (pack z))
      let actJ := fun z => h912RechartActV1 (Q₀ z) z.2 j (wj.kQ (pack z))
      let tr := fun z => (Q₀ z).tauMod z.2
      let tij := fun z v => act z (f1ZAdjoint 0 (T₁ (pack z))) (tr z i j v)
      let tjl := fun z v => actJ z (f1ZAdjoint 0 (T₂ (pack z))) (tr z j l v)
      let til := fun z v => act z (f1ZAdjoint 0 (T₃ (pack z))) (tr z i l v)
      let regular := fun (q : H3ModQ) (ρ : H3ModQ → H3ModQ)
          (J I τ : H1PassivePointV1 k → OpModSec → OpModSec) =>
        ∃ (Λ : Set (H1PassivePointV1 k)) (V : Set H3ModQ),
          IsOpen Λ ∧ s ∈ Λ ∧ IsOpen V ∧ q ∈ V ∧
          ∀ Δ Y, IsOpen Δ → Δ ⊆ Λ → IsOpen Y → Y ⊆ V →
            (∀ z ∈ Δ, IsOpen (h1SymbolCone (ρ '' Y))) ∧
            ∀ d (v : H1PassivePointV1 k → OpModSec),
              (∀ z ∈ Δ, opModIsAnalytic d (h1SymbolCone (ρ '' Y)) (v z)) →
              h4JointModuleFamilyV1 Δ (ρ '' Y) d (fun z => J z (v z)) →
              h4JointModuleFamilyV1 Δ Y d (fun z => I z (τ z (v z)))
      h912ForwardEdgeV1 Bt St Dt f a →
      IsOpen B → p₀ ∈ B → B ⊆ Bt →
      IsOpen D₀ → f1IsConic D₀ → z₀ ∈ D₀ → D₀ ⊆ Dt →
      IsOpen N₀ → f1IsConic N₀ → zj ∈ N₀ → N₀ ⊆ St →
      (∀ p ∈ B, EqOn (χ p) (f p) D₀ ∧ g5IsNormalizedUnitary D₀ (Ct p) ∧ f1ZEqOn D₀ (X' p) (Y' p)) →
      pairs i j w wj f a D₀ z₀ T₁ U₁ →
      pairs j l wj wl h b N₀ zj T₂ U₂ →
      pairs i l w wl m g D₀ z₀ T₃ U₃ →
      regular q χij J.iso I.iso tij → regular r χjl K.iso J.iso tjl →
      ∀ Vi ∈ 𝓝 q, ∀ Vj ∈ 𝓝 r, ∀ Vl ∈ 𝓝 r',
      ∃ (Δ : Set (H1PassivePointV1 k)) (Yi Yj Yl : Set H3ModQ) (D' N' : Set F1PhasePt),
        let Zi := h1SymbolCone Yi
        let Zj := h1SymbolCone Yj
        let Zl := h1SymbolCone Yl
        IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ F.skyParent ∧ MapsTo pack Δ B ∧ Δ ⊆ I.Ω ∧ Δ ⊆ J.Ω ∧ Δ ⊆ K.Ω ∧
        IsOpen Yi ∧ q ∈ Yi ∧ Yi ⊆ Vi ∧ Yi ⊆ Metric.ball qi I.rV ∧ Δ ×ˢ Yi ⊆ thm912WindowDomainV1 w ∧
        IsOpen Yj ∧ r ∈ Yj ∧ Yj ⊆ Vj ∧ Yj ⊆ Metric.ball qj J.rV ∧ Δ ×ˢ Yj ⊆ thm912WindowDomainV1 wj ∧
        IsOpen Yl ∧ r' ∈ Yl ∧ Yl ⊆ Vl ∧ Yl ⊆ Metric.ball ql K.rV ∧ Δ ×ˢ Yl ⊆ thm912WindowDomainV1 wl ∧
        χij '' Yi = Yj ∧ MapsTo χjl Yj Yl ∧
        IsOpen D' ∧ f1IsConic D' ∧ z₀ ∈ D' ∧ D' ⊆ D₀ ∧
        IsOpen N' ∧ f1IsConic N' ∧ zj ∈ N' ∧ N' ⊆ N₀ ∧
        (∀ z ∈ Δ,
          let p := pack z
          Q p = Q₀ z ∧ MapsTo (f p) D' N' ∧
          (∀ y ∈ Zi, G w p (h1SymbolSkyLift (Q₀ z) z.2 i y) ∈ D') ∧
          (∀ y ∈ Zj, G wj p (h1SymbolSkyLift (Q₀ z) z.2 j y) ∈ N') ∧
          OpModOvPair (Q₀ z) z.2 i j Zj Zi ∧ OpModOvPair (Q₀ z) z.2 j l Zl Zj ∧
          OpModOvPair (Q₀ z) z.2 i l Zl Zi ∧ Zi ⊆ opModDom3 (Q₀ z) z.2 i j l ∧
          f1ZEqOn D' (T₁ p) (U₁ p) ∧ f1ZEqOn N' (T₂ p) (U₂ p) ∧ f1ZEqOn D' (T₃ p) (U₃ p) ∧
          g5IsNormalizedUnitary D' (R' p) ∧
          h4IsOpModSemiOn N' Zj Zi (actJ z) (act z) (a p) (tij z) ∧
          ∀ d v, opModIsAnalytic d Zl v →
            let n := tr z i j (tr z j l v)
            let u := tij z (tjl z v)
            let w' := act z (Ct p) (til z v)
            opModIsAnalytic d Zj (tjl z v) ∧ opModIsAnalytic d Zi (til z v) ∧
            opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi w' ∧
            opModEqOn Zi n ((Q₀ z).modAct z.2 i ((Q₀ z).COp i j l) (tr z i l v)) ∧
            opModEqOn Zi n (act z (Cs p) (tr z i l v)) ∧
            opModEqOn Zi n (act z (R' p) u) ∧ opModEqOn Zi n (act z (Y' p) (til z v)) ∧
            opModEqOn Zi n (act z (X' p) (til z v)) ∧ opModEqOn Zi u w') ∧
        ∀ Λ, IsOpen Λ → Λ ⊆ Δ →
          ∀ d (v : H1PassivePointV1 k → OpModSec), (∀ z ∈ Λ, opModIsAnalytic d Zl (v z)) →
            h4JointModuleFamilyV1 Λ Yl d (fun z => K.iso z (v z)) →
            let lhs := fun z => I.iso z (tij z (tjl z (v z)))
            let rhs := fun z => I.iso z (act z (Ct (pack z)) (til z (v z)))
            (∀ z ∈ Λ, opModEqOn Zi (lhs z) (rhs z)) ∧
            h4JointModuleFamilyV1 Λ Yi d lhs ∧ h4JointModuleFamilyV1 Λ Yi d rhs ∧
            ∀ (δ : ℤ) (n : ℕ) (y : H1PassivePointV1 k × H3ModPt), y ∈ Λ ×ˢ h3ConeDom Yi →
              h5JetEq n y (fun u => lhs u.1 δ (u.2.1 0,u.2.1 1) u.2.2)
                (fun u => rhs u.1 δ (u.2.1 0,u.2.1 1) u.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
