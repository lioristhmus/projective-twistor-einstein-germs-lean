module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4 and J.6 on a transported module chart. For every parameter and
physical point with the original module laws, keep the sections, the
framed cone system and all root readings. The two symbol changes are
inverse only on their indicated subdomains. Compare both actions of
the given associator, and transport the old semilinearity to the very
transition used in the first two equations of J.6. The comparison unit
for this change of presentation is one. No independent target object
is identified with this presentation here. -/
def T_9_12_recharted_module_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E → IndependentOperatorTuple ι) (p : E) (x : MPt) (i : ι),
    let O := Q p
    let F : OpModSec → OpModSec := id
    OpIsLocallyStandardModuleAtV2 O x →
    (Function.Involutive F ∧ (∀ v, F v = v) ∧ F opModGen0 = opModGen0 ∧
      f1IsConeLocalSystemIso (O.coneLocSys x) (O.coneLocSys x) (fun _ _ => 1) ∧
      1 * O.coneFrame x = O.coneFrame x ∧
      (∀ z ∈ O.modDom x i, AnalyticAt ℂ (O.skyFrame x i) z.1 ∧ O.skyFrame x i z.1 ≠ 0) ∧
      ∀ j z, z ∈ opModDomOv O x i j →
        let σ := O.modPatch i
        let τ := O.modPatch j
        opModPrincipal 0 (F (O.tauMod x i j opModGen0)) z.1 z.2 =
          O.rootTrans i j x σ.1 σ.2 z.1 ∧
        O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 z.1) i) * O.skyFrame x i z.1 =
          O.rootTrans i j x σ.1 σ.2 z.1 * O.skyFrame x j (p1p1Coord σ τ z.1)) ∧
    ∀ {Bi : Set E} {Si Ui Vi Wi : Set F1PhasePt}
      {Gi Ψi : E → F1PhasePt → F1PhasePt} {Ai ki : E → F1ZSym → F1ZSym},
    let act := h912RechartActV1 O x i (Ai p)
    h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki → p ∈ Bi →
    -- The action and reverse comparison need only the forward symbol map.
    (∀ I N Z, OpModDomLiftsInto O x i I Z → I ⊆ Ui →
      IsOpen N → f1IsConic N → N ⊆ Si → MapsTo (Gi p) I N →
      h912RechartedModuleV1 O x i (Ai p) I N Z ∧
      (∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
        opModEqOn Z (F (act P v)) (O.modAct x i (Ai p P) (F v))) ∧
      ∀ (v : H1SymbolSection Z) z (hz : z ∈ Z)
        (L : OpModDomLiftsInto O x i I Z) (read : H1RootGermV1 O x i z → ℂ)
        (vec : ℂ) (P : F1ZSym), f1ZIsAnalytic 0 N P → f1FirstUnitClass N P →
        ∃ hv : opModIsAnalytic 0 Z (act P (F v.val)),
          read (Quot.mk _ ⟨I,Z,L,hz,⟨act P (F v.val),hv⟩⟩) * (1 * vec) =
            read (Quot.mk _ ⟨I,Z,L,hz,v⟩) * vec) ∧
    -- The larger old source Y need not itself lift a module chart.
    (∀ Y N I Z, IsOpen Y → f1IsConic Y → Y ⊆ Ui →
      IsOpen N → f1IsConic N → N ⊆ Vi →
      OpModDomLiftsInto O x i I Z → I ⊆ Wi → I ⊆ Y →
      MapsTo (Ψi p) N Y → MapsTo (Gi p) I N →
      (∀ m d P v, f1ZIsAnalytic m Y P → opModIsAnalytic d Z v →
        f1ZIsAnalytic m N (ki p P) ∧
        opModEqOn Z (F (O.modAct x i P v)) (act (ki p P) (F v))) ∧
      ∀ {Λ : ℂ}, IsIndependentOperatorObjectV2 Λ O →
      ∀ j l Zl, Y ⊆ O.O3Op i j l →
        OpModOvPair O x i l Zl Z → Zl ⊆ opModDomOv O x l j → Z ⊆ opModDom3 O x i j l →
        let C := O.COp i j l
        f1ZIsAnalytic 0 N (ki p C) ∧ f1FirstUnitClass N (ki p C) ∧
        ∀ d v, opModIsAnalytic d Zl v →
          let w := O.tauMod x i l v
          let u := O.tauMod x i j (O.tauMod x j l v)
          opModEqOn Z u (O.modAct x i C w) ∧
          opModEqOn Z (O.modAct x i C w) (act (ki p C) w) ∧
          opModEqOn Z u (act (ki p C) w)) ∧
    -- Subwindows of the same recharted edge. I is the final old i cone.
    ∀ (j : ι) {Ω : Set E} {X J M T N : Set F1PhasePt}
      {Gj Ψj : E → F1PhasePt → F1PhasePt} {Aj kj : E → F1ZSym → F1ZSym},
      let Φ := h912OldPhaseV1 Q i j
      let φ := h912OldOpV1 Q i j
      let tr := O.tauMod x i j
      let a := h912RechartOpV1 ki φ Aj
      h912RechartedEdgeV1 Ω X J M T N Ψi Φ Gj Ψj ki φ Aj kj → p ∈ Ω →
      ∀ (Y J' T' N' I : Set F1PhasePt) Zi Zj,
      IsOpen Y → f1IsConic Y → Y ⊆ M → Y ⊆ Ui →
      IsOpen T' → f1IsConic T' → T' ⊆ T → T' ⊆ Vi →
      IsOpen N' → f1IsConic N' → N' ⊆ N →
      OpModOvPair O x i j Zj Zi →
      OpModDomLiftsInto O x i I Zi → I ⊆ Wi → I ⊆ Y → I ⊆ O.OOp i j →
      OpModDomLiftsInto O x j J' Zj → J' ⊆ J →
      MapsTo (Gi p) I T' → MapsTo (Ψi p) T' Y →
      MapsTo (Φ p) Y J' → MapsTo (Gj p) J' N' →
      let actJ := h912RechartActV1 O x j (Aj p)
      h912RechartedModuleV1 O x i (Ai p) I T' Zi ∧
      h912RechartedModuleV1 O x j (Aj p) J' N' Zj ∧
      ∀ d v, opModIsAnalytic d Zj v →
        opModIsAnalytic d Zi (tr v) ∧
        opModEqOn Zi (F (tr v)) (act f1ZOne (tr (F v))) ∧
        ∀ m P, f1ZIsAnalytic m N' P →
          f1ZIsAnalytic m T' (a p P) ∧
          opModEqOn Zi (tr (actJ P v)) (O.modAct x i (φ p (Aj p P)) (tr v)) ∧
          opModEqOn Zi (tr (actJ P v)) (act (a p P) (tr v))

end ProjectiveTwistorEinsteinGerms.Cards
end
