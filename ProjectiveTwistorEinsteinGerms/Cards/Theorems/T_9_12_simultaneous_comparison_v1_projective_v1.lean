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

/-- H.4 and J.6 at any triple of the retained cover, in the three given
moving frames. Fix the normalized units of the three independent operator
edges before the choice of target associator. On common pointed products
the very same units give all three comparison equations in every mixed
jet. The target module is constructed on the old sections by the adjoint
gauges. The comparison on these sections is the identity. -/
def T_9_12_simultaneous_comparison_v1_projective_v1 : Prop :=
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
      let xl := Φ i l p₀ x
      let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
      let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
      let η := h912RechartPhaseV1 (Ψ wj) (Φ j l) (G wl)
      let z₀ := G w p₀ x
      let zj := G wj p₀ xj
      let zl := G wl p₀ xl
      let Cs := fun p => (Q p).COp i j l
      let pack := @thm912PackPointV1 k
      let Q₀ := fun z : H1PassivePointV1 k => O z.1.1 z.1.2
      let χij := h912OldAngleV1 σ (A.modPatch j)
      let χjl := h912OldAngleV1 (A.modPatch j) (A.modPatch l)
      let χil := h912OldAngleV1 σ (A.modPatch l)
      ∀ {si sj sl : H1PassivePointV1 k} {qi qj ql : H3ModQ} {Bi Bj Bl : Set (H1PassivePointV1 k)}
        (I : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
        (J : Thm912MovingModuleChartV1Projective F d sj qj Bj wj.tgt)
        (K : Thm912MovingModuleChartV1Projective F e sl ql Bl wl.tgt),
      s ∈ I.Ω → q ∈ Metric.ball qi I.rV → s ∈ J.Ω → r ∈ Metric.ball qj J.rV →
      s ∈ K.Ω → r' ∈ Metric.ball ql K.rV →
      ∀ {A₁ A₂ A₃ : Set P} {S₁ D₁ V₁ W₁ S₂ D₂ V₂ W₂ S₃ D₃ V₃ W₃ : Set F1PhasePt}
        {f h m f' h' m' : P → F1PhasePt → F1PhasePt} {a' b' g' R₁ R₂ R₃ : P → F1ZSym → F1ZSym},
      h912InverseEdgeV1 A₁ S₁ D₁ V₁ W₁ f f' a' R₁ →
      h912InverseEdgeV1 A₂ S₂ D₂ V₂ W₂ h h' b' R₂ →
      h912InverseEdgeV1 A₃ S₃ D₃ V₃ W₃ m m' g' R₃ →
      p₀ ∈ A₁ → p₀ ∈ A₂ → p₀ ∈ A₃ → z₀ ∈ W₁ → zj ∈ W₂ → z₀ ∈ W₃ →
      (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), χ y.1 y.2 = f y.1 y.2) →
      (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,zj), η y.1 y.2 = h y.1 y.2) →
      (∀ᶠ y : P × F1PhasePt in 𝓝 (p₀,z₀), ξ y.1 y.2 = m y.1 y.2) →
      let third := fun (Δ : Set (H1PassivePointV1 k)) (V : Set H3ModQ)
          (ρ : H3ModQ → H3ModQ) (i j : ι)
          (w wj : Thm912QuantizedWindowV1 k ι)
          (I J : H1PassivePointV1 k → OpModSec → OpModSec)
          (a : P → F1ZSym → F1ZSym) (U : P → F1ZSym) (S : Set F1PhasePt) =>
        let act := fun z => h912RechartActV1 (Q₀ z) z.2 i (w.kQ (pack z))
        let actJ := fun z => h912RechartActV1 (Q₀ z) z.2 j (wj.kQ (pack z))
        let tr := fun z => (Q₀ z).tauMod z.2 i j
        let tr' := fun z b => act z (f1ZAdjoint 0 (U (pack z))) (tr z b)
        let F₀ : OpModSec → OpModSec := id
        ∀ Λ Y, IsOpen Λ → Λ ⊆ Δ → IsOpen Y → Y ⊆ V →
          let Zi := h1SymbolCone Y
          let Zj := h1SymbolCone (ρ '' Y)
          (∀ z ∈ Λ, OpModOvPair (Q₀ z) z.2 i j Zj Zi ∧
            h4IsOpModSemiOn S Zj Zi (actJ z) (act z) (a (pack z)) (tr' z) ∧
            ∀ d b, opModIsAnalytic d Zj b →
              opModEqOn Zi (F₀ (tr z b)) (act z (U (pack z)) (tr' z (F₀ b)))) ∧
          ∀ d (b : H1PassivePointV1 k → OpModSec),
            (∀ z ∈ Λ, opModIsAnalytic d Zj (b z)) →
            h4JointModuleFamilyV1 Λ (ρ '' Y) d (fun z => J z (b z)) →
            h4JointModuleFamilyV1 Λ Y d (fun z => I z (tr' z (b z))) ∧
            h4JointModuleFamilyV1 Λ Y d (fun z => I z (tr z (b z))) ∧
            h4JointModuleFamilyV1 Λ Y d (fun z => I z (act z (U (pack z)) (tr' z (b z)))) ∧
            ∀ (δ : ℤ) (n : ℕ) (y : H1PassivePointV1 k × H3ModPt), y ∈ Λ ×ˢ h3ConeDom Y →
              h5JetEq n y
                (fun x => I x.1 (tr x.1 (b x.1)) δ (x.2.1 0,x.2.1 1) x.2.2)
                (fun x => I x.1 (act x.1 (U (pack x.1)) (tr' x.1 (b x.1)))
                  δ (x.2.1 0,x.2.1 1) x.2.2)
      let gauge := fun (i j : ι) (w wj : Thm912QuantizedWindowV1 k ι)
          (f : P → F1PhasePt → F1PhasePt) (a : P → F1ZSym → F1ZSym)
          (U : P → F1ZSym) (S : Set F1PhasePt) (z : F1PhasePt) =>
        ∃ Ω X J H N, h912GaugedEdgeV1 Ω X J S H N (Ψ w) (Φ i j) (G wj) (Ψ wj)
          f w.kInv (φ i j) wj.kQ wj.kInv a U ∧ p₀ ∈ Ω ∧ z ∈ H
      ∃ (U₁ U₂ U₃ : P → F1ZSym) (S₁' S₂' S₃' : Set F1PhasePt),
        gauge i j w wj f a' U₁ S₁' z₀ ∧ gauge j l wj wl h b' U₂ S₂' zj ∧
        gauge i l w wl m g' U₃ S₃' z₀ ∧
        ∀ (B₀ : Set P) (D₀ L₀ : Set F1PhasePt) (Ct : P → F1ZSym),
        IsOpen B₀ → p₀ ∈ B₀ → IsOpen D₀ → f1IsConic D₀ → z₀ ∈ D₀ →
        IsOpen L₀ → f1IsConic L₀ → zl ∈ L₀ →
        (∀ p ∈ B₀, g5IsNormalizedUnitary D₀ (Ct p)) →
        (∀ p ∈ B₀, ∀ V Y, IsOpen V → f1IsConic V → V ⊆ L₀ →
          IsOpen Y → f1IsConic Y → Y ⊆ D₀ → MapsTo (m p) Y V →
          ∀ H, f1ZIsAnalytic 0 V H →
            f1ZEqOn Y (a' p (b' p H)) (g5Ad (Ct p) 0 (g' p H))) →
        ∃ (B : Set P) (D' N' L' Y : Set F1PhasePt),
          let first := fun (i j : ι) (w wj : Thm912QuantizedWindowV1 k ι)
              (f : P → F1PhasePt → F1PhasePt) (a : P → F1ZSym → F1ZSym)
              (U : P → F1ZSym) (D N : Set F1PhasePt) =>
            ∃ X : Set F1PhasePt, IsOpen X ∧ f1IsConic X ∧
              (∀ p ∈ B, MapsTo (fun z => Φ i j p (Ψ w p z)) D X ∧ MapsTo (Ψ wj p) N X) ∧
              (∀ p ∈ B, g5IsNormalizedUnitary D (U p)) ∧
              ∀ Δ H V Y, IsOpen Δ → Δ ⊆ B → IsOpen H → f1IsConic H → H ⊆ D →
                IsOpen V → f1IsConic V → V ⊆ N → IsOpen Y → f1IsConic Y → Y ⊆ X →
                (∀ p ∈ Δ, MapsTo (f p) H V) → (∀ p ∈ Δ, MapsTo (Ψ wj p) V Y) →
                ∀ d R, f4FamilyIsAnalytic d Δ Y R →
                  h912SymbolEquationV1 d Δ H (fun p => w.kInv p (φ i j p (R p)))
                    (fun p => g5Ad (U p) d (a p (wj.kInv p (R p))))
          let R' := fun p => f1ZProd 0 0 (U₁ p) (a' p (U₂ p))
          let X' := fun p => f1ZProd 0 0 (R' p) (Ct p)
          let Y' := fun p => f1ZProd 0 0 (w.kInv p (Cs p)) (U₃ p)
          IsOpen B ∧ p₀ ∈ B ∧ B ⊆ B₀ ∧ B ⊆ A₁ ∧ B ⊆ A₂ ∧ B ⊆ A₃ ∧
          IsOpen D' ∧ f1IsConic D' ∧ z₀ ∈ D' ∧ D' ⊆ D₀ ∧ D' ⊆ D₁ ∧ D' ⊆ D₃ ∧
          IsOpen N' ∧ f1IsConic N' ∧ zj ∈ N' ∧ N' ⊆ S₁' ∧ N' ⊆ S₁ ∧ N' ⊆ D₂ ∧
          IsOpen L' ∧ f1IsConic L' ∧ zl ∈ L' ∧ L' ⊆ L₀ ∧ L' ⊆ S₂' ∧ L' ⊆ S₃' ∧
          L' ⊆ S₂ ∧ L' ⊆ S₃ ∧
          (∀ p ∈ B, MapsTo (f p) D' N' ∧ MapsTo (h p) N' L' ∧ MapsTo (m p) D' L' ∧
            EqOn (χ p) (f p) D' ∧ EqOn (η p) (h p) N' ∧ EqOn (ξ p) (m p) D' ∧
            ∀ z ∈ D', h p (f p z) = m p z) ∧
          IsOpen Y ∧ f1IsConic Y ∧ x ∈ Y ∧
          (∀ p ∈ B, Y ⊆ (Q p).O3Op i j l ∧ ∀ z ∈ Y, G w p z ∈ D' ∧
            G wj p (Φ i j p z) ∈ N' ∧ G wl p (Φ i l p z) ∈ L' ∧
            f p (G w p z) = G wj p (Φ i j p z) ∧ m p (G w p z) = G wl p (Φ i l p z) ∧
            Φ j l p (Φ i j p z) = Φ i l p z) ∧
          first i j w wj f a' U₁ D' N' ∧ first j l wj wl h b' U₂ N' L' ∧
          first i l w wl m g' U₃ D' L' ∧
          (∀ Δ H, IsOpen Δ → Δ ⊆ B → IsOpen H → f1IsConic H → H ⊆ D' →
            h912SymbolEquationV1 0 Δ H X' Y' ∧
            h912SymbolEquationV1 0 Δ H (fun p => f1ZAdjoint 0 (X' p)) (fun p => f1ZAdjoint 0 (Y' p)) ∧
            h912SymbolEquationV1 0 Δ H Ct (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (R' p)) (Y' p)) ∧
            f4FamilyIsAnalytic 0 Δ H (fun p => f1ZAdjoint 0 (Ct p))) ∧
          let act := fun z => h912RechartActV1 (Q₀ z) z.2 i (w.kQ (pack z))
          let actJ := fun z => h912RechartActV1 (Q₀ z) z.2 j (wj.kQ (pack z))
          let tr := fun z => (Q₀ z).tauMod z.2
          let tij := fun z v => act z (f1ZAdjoint 0 (U₁ (pack z))) (tr z i j v)
          let tjl := fun z v => actJ z (f1ZAdjoint 0 (U₂ (pack z))) (tr z j l v)
          let til := fun z v => act z (f1ZAdjoint 0 (U₃ (pack z))) (tr z i l v)
          ∀ Vi ∈ 𝓝 q, ∀ Vj ∈ 𝓝 r, ∀ Vl ∈ 𝓝 r',
          ∃ (Δ : Set (H1PassivePointV1 k)) (Yi Yj Yl : Set H3ModQ) (D'' N'' : Set F1PhasePt),
            let Zi := h1SymbolCone Yi
            let Zj := h1SymbolCone Yj
            let Zl := h1SymbolCone Yl
            IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ F.skyParent ∧ MapsTo pack Δ B ∧ Δ ⊆ I.Ω ∧ Δ ⊆ J.Ω ∧ Δ ⊆ K.Ω ∧
            IsOpen Yi ∧ q ∈ Yi ∧ Yi ⊆ Vi ∧ Yi ⊆ Metric.ball qi I.rV ∧ Δ ×ˢ Yi ⊆ thm912WindowDomainV1 w ∧
            IsOpen Yj ∧ r ∈ Yj ∧ Yj ⊆ Vj ∧ Yj ⊆ Metric.ball qj J.rV ∧ Δ ×ˢ Yj ⊆ thm912WindowDomainV1 wj ∧
            IsOpen Yl ∧ r' ∈ Yl ∧ Yl ⊆ Vl ∧ Yl ⊆ Metric.ball ql K.rV ∧ Δ ×ˢ Yl ⊆ thm912WindowDomainV1 wl ∧
            χij '' Yi = Yj ∧ MapsTo χjl Yj Yl ∧
            MapsTo χil Yi Yl ∧
            third Δ Yi χij i j w wj I.iso J.iso a' U₁ S₁' ∧
            third Δ Yj χjl j l wj wl J.iso K.iso b' U₂ S₂' ∧
            third Δ Yi χil i l w wl I.iso K.iso g' U₃ S₃' ∧
            IsOpen D'' ∧ f1IsConic D'' ∧ z₀ ∈ D'' ∧ D'' ⊆ D' ∧
            IsOpen N'' ∧ f1IsConic N'' ∧ zj ∈ N'' ∧ N'' ⊆ N' ∧
            (∀ z ∈ Δ,
              let p := pack z
              Q p = Q₀ z ∧ MapsTo (f p) D'' N'' ∧
              (∀ y ∈ Zi, G w p (h1SymbolSkyLift (Q₀ z) z.2 i y) ∈ D'') ∧
              (∀ y ∈ Zj, G wj p (h1SymbolSkyLift (Q₀ z) z.2 j y) ∈ N'') ∧
              OpModOvPair (Q₀ z) z.2 i j Zj Zi ∧ OpModOvPair (Q₀ z) z.2 j l Zl Zj ∧
              OpModOvPair (Q₀ z) z.2 i l Zl Zi ∧ Zi ⊆ opModDom3 (Q₀ z) z.2 i j l ∧
              g5IsNormalizedUnitary D'' (R' p) ∧
              h4IsOpModSemiOn N'' Zj Zi (actJ z) (act z) (a' p) (tij z) ∧
              ∀ d v, opModIsAnalytic d Zl v →
                let n := tr z i j (tr z j l v)
                let u := tij z (tjl z v)
                let w' := act z (Ct p) (til z v)
                opModIsAnalytic d Zj (tjl z v) ∧ opModIsAnalytic d Zi (til z v) ∧
                opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi w' ∧
                opModEqOn Zi n ((Q₀ z).modAct z.2 i ((Q₀ z).COp i j l) (tr z i l v)) ∧
                opModEqOn Zi n (act z (w.kInv p (Cs p)) (tr z i l v)) ∧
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
