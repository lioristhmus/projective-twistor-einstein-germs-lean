module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-! The quotient transport copies representatives and sends each generating relation
to the same generating relation. It leaves every local module section unchanged. -/

private def h4eReindex_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p ≃ H1SymbolFiber O (f 0) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h4eReindex_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

private def h4eReindexGermAt {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} {x : MPt} (hx : F 0 = x) {i : ι} {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O F) 0 i p ≃ H1RootGermV1 O x i p := by
  subst x
  exact h4eReindex_germ_equiv

private def h4eReindexRepAt {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} {x : MPt} (hx : F 0 = x) {i : ι} {p : (ℂ × ℂ) × ℂ}
    (r : H1RootGermRepV1 O x i p) : H1RootGermRepV1 (h4ReindexPointV1 O F) 0 i p :=
  ⟨r.U, r.W, by change OpModDomLiftsInto O (F 0) i r.U r.W; rw [hx]; exact r.lift,
    r.at_point, r.rep⟩

private lemma h4eReindexGermInvMk {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} {x : MPt} (hx : F 0 = x) {i : ι} {p : (ℂ × ℂ) × ℂ}
    (r : H1RootGermRepV1 O x i p) :
    (h4eReindexGermAt hx).symm (Quot.mk _ r) = Quot.mk _ (h4eReindexRepAt hx r) := by
  subst x
  rfl

/-- Inverse transport of an arbitrary reindexed source line on its exact retained slice.
The singleton restriction leaves the base values, angular data and model coordinate intact. -/
private def h4eUnreindexLine0 {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} (hF0 : F 0 = 0) {i : ι} {X : Set MPt} {V : Set H3ModQ}
    {iso : MPt → OpModSec → OpModSec}
    (A : H1SlitProjectiveGermLineV1 (fun _ => h4ReindexPointV1 O F) id i X V iso)
    (h0 : (0 : MPt) ∈ X) :
    H1SlitProjectiveGermLineV1 (fun _ => O) id i ({0} : Set MPt) V iso := by
  have hSub : ({0} : Set MPt) ⊆ X := Set.singleton_subset_iff.mpr h0
  have hProd : ({0} : Set MPt) ×ˢ V ⊆ X ×ˢ V := fun _ h => ⟨hSub h.1, h.2⟩
  refine ⟨⟨A.frame.line, A.frame.line_analytic.mono hProd, A.frame.relativeSquare,
    A.frame.relativeSquare_analytic.mono hProd, fun q hq => A.frame.relativeSquare_ne q (hProd hq),
    A.frame.baseFrame, A.frame.baseFrame_analytic.mono hSub,
    fun p hp => A.frame.baseFrame_ne p (hSub hp)⟩, ?_, ?_⟩
  · intro x hx p hp
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (h4eReindexGermAt hF0).symm.trans (A.model 0 h0 p hp)
  · intro x hx p hp r hr
    obtain rfl := Set.mem_singleton_iff.mp hx
    change A.model 0 h0 p hp ((h4eReindexGermAt hF0).symm (Quot.mk _ r)) = _
    rw [h4eReindexGermInvMk]
    exact A.model_reads 0 h0 p hp (h4eReindexRepAt hF0 r) hr

private lemma h4eUnreindexRead0 {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} (hF0 : F 0 = 0) {i : ι} {X : Set MPt} {V : Set H3ModQ}
    {iso : MPt → OpModSec → OpModSec}
    (A : H1SlitProjectiveGermLineV1 (fun _ => h4ReindexPointV1 O F) id i X V iso)
    (h0 : (0 : MPt) ∈ X) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (r : H1RootGermRepV1 O 0 i p) :
    h1GermAngularReadV1 (h4eUnreindexLine0 hF0 A h0) 0 (mem_singleton _) p hp (Quot.mk _ r) =
      h1GermAngularReadV1 A 0 h0 p hp (Quot.mk _ (h4eReindexRepAt hF0 r)) := by
  change A.frame.line (0, h1ProjectiveAngleV1 p)
      (A.model 0 h0 p hp ((h4eReindexGermAt hF0).symm (Quot.mk _ r))) = _
  exact congrArg (fun g => A.frame.line (0, h1ProjectiveAngleV1 p) (A.model 0 h0 p hp g))
    (h4eReindexGermInvMk hF0 r)

private def h4eReindexRetainedStraightening0 {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} (hF0 : F 0 = 0) {i : ι} {V : Set H3ModQ}
    {phi phiInv : F1PhasePt → F1PhasePt} {iso isoInv : OpModSec → OpModSec}
    (R : H1RetainedPhysicalStraighteningV1 (h4RecenterPointV1 O 0) 0 i V phi phiInv iso isoInv) :
    H1RetainedPhysicalStraighteningV1 (h4RecenterPointV1 (h4ReindexPointV1 O F) 0) 0 i V
      phi phiInv iso isoInv where
  center := R.center
  angular := R.angular
  contains := R.contains
  rZ := R.rZ
  rTheta := R.rTheta
  straight := R.straight
  chosen := by
    simpa only [H1ChosenStraighteningV1, h4RecenterPointV1, h4ReindexPointV1,
      Function.comp_apply, add_zero, hF0] using R.chosen
  phasePair := R.phasePair
  inverse_phase := R.inverse_phase
  operatorPair := R.operatorPair
  lift := by
    simpa only [OpModDomLiftsInto, h4RecenterPointV1, h4ReindexPointV1,
      Function.comp_apply, add_zero, hF0] using R.lift

theorem S_j_6e_h4e_source_reindex_parent_v1_v1 : T_j_6e_h4e_source_reindex_parent_v1 := by
  intro ι κ O P F hF0 c
  dsimp only
  intro A
  let Op := h4ReindexPointV1 O F
  let hp : CalibratedAffineHom ι κ := { c.affHom with base := fun x => c.affHom.base (F x) }
  have hEnd : hp.base 0 = c.affHom.base 0 := congrArg c.affHom.base hF0
  rcases A with ⟨i, j, q0, hq0, r0, source, forward, reverse, angle, angleInv, lam, J,
    phi1, phi1Inv, phi2, phi2Inv, phase, iso1, iso1Inv, iso2, iso2Inv, transport, transportInv, hSpec⟩
  have hq0p : (q0, (1 : ℂ)) ∈ h4ModTgtAtV1 Op P hp 0 i j := by
    simpa only [h4ModTgtAtV1, h4ModSrcPhaseAtV1, h4ModTgtPhaseAtV1, opCompDtgt, opCompPhaseMap,
      Op, hp, h4ReindexPointV1, Function.comp_apply, hF0] using hq0
  -- Split the regular fixed-window clauses from the single dependent root-line clause.
  -- The latter is proved below by eliminating only the target-point equality.
  rcases hSpec with ⟨hR, hOpen, hConn, hSrc, hTgt, hAng, hAngInv, hMaps, hMapsInv, hImage,
    hPhase, hForward, hReverse, hJ, hJSq, hPhaseLaw, hIso1, hIso2, hSym, hLocal, hLocalInv,
    hInvLaws, hStraight, hStraightTgt, hRead⟩
  refine ⟨⟨i, j, q0, hq0p, r0, source, forward, reverse, angle, angleInv, lam, J,
    phi1, phi1Inv, phi2, phi2Inv, phase, iso1, iso1Inv, iso2, iso2Inv, transport, transportInv, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hR, hOpen, hConn, ?_, ?_, hAng, hAngInv, ?_, hMapsInv, hImage,
    hPhase, hForward, hReverse, hJ, hJSq, ?_, hIso1, hIso2, hSym, ?_, hLocalInv,
    hInvLaws, ?_, ?_, ?_⟩
  · simpa only [h4ModSrcAtV1, h4ModSrcPhaseAtV1, h4ModTgtPhaseAtV1, opCompDtgt, opCompPhaseMap,
      Op, hp, h4ReindexPointV1, Function.comp_apply, hF0] using hSrc
  · simpa only [h4ModTgtAtV1, h4ModSrcPhaseAtV1, h4ModTgtPhaseAtV1, opCompDtgt, opCompPhaseMap,
      Op, hp, h4ReindexPointV1, Function.comp_apply, hF0] using hTgt
  · simpa only [Op, hp, h4ReindexPointV1, Function.comp_apply, hF0] using hMaps
  · simpa only [opCompPhaseMap, Op, hp, h4ReindexPointV1, Function.comp_apply, hF0] using hPhaseLaw
  · delta opCompPhaseMap at hLocal ⊢
    simpa only [OpModDomLiftsInto, opCompDtgt, opCompPhaseMap, Op, hp,
      h4ReindexPointV1, Function.comp_apply, hF0] using hLocal
  · exact hStraight.map (h4eReindexRetainedStraightening0 hF0)
  · change Nonempty (H1RetainedPhysicalStraighteningV1 P (hp.base 0) j
        (Metric.ball ![q0.1, q0.2] r0) phi2 phi2Inv iso2 iso2Inv)
    rw [hEnd]
    exact hStraightTgt
  · intro Xs Xt Qs Qt As At Cs Ct hs ht hQs hQt hAs hAt
    let Cs0 := h4eUnreindexLine0 hF0 Cs hs
    have hReadAt : ∀ (u : MPt), u = c.affHom.base 0 →
        ∀ (hu : u ∈ Xt),
        (∀ W, IsOpen W → W ⊆ Qt →
          (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
            opModIsAnalytic 0 (h1SymbolCone W) (At u v)) ∧
          (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v →
            opModEqOn (h1SymbolCone W) (At u (opModSmul a v)) (opModSmul a (At u v)))) →
        let a_s := fun q : H3ModQ => Cs.frame.line (0,q) 1 *
          opModPrincipal 0 (As 0 (iso1Inv opModGen0)) (q 0,q 1) 1
        let a_t := fun q : H3ModQ => Ct.frame.line (u,q) 1 *
          opModPrincipal 0 (At u (iso2Inv opModGen0)) (q 0,q 1) 1
        let γ := fun q => a_t q * J q / a_s (angle q)
        let C_s := fun q => Cs.frame.relativeSquare (0,q) * Cs.frame.baseFrame 0
        let C_t := fun q => Ct.frame.relativeSquare (u,q) * Ct.frame.baseFrame u
        let D_s := fun q => a_s q ^ 2 * C_s q
        let D_t := fun q => a_t q ^ 2 * C_t q
        let B := ((Metric.ball ![q0.1, q0.2] r0) ∩ Qt) ∩ angle ⁻¹' Qs
        AnalyticOnNhd ℂ γ B ∧
        ∀ q ∈ B,
          γ q ≠ 0 ∧
          γ q ^ 2 = (D_t q / D_s (angle q)) * (J q ^ 2 * C_s (angle q) / C_t q) ∧
          ∀ (v0 : ℂ) (_hv0 : v0 ≠ 0) (p_s p_t : (ℂ × ℂ) × ℂ),
            p_s.1 = (angle q 0,angle q 1) → p_t = ((q 0,q 1),v0) →
            ∀ (ha : p_s ∈ h1SymbolCone Qs) (hb : p_t ∈ h1SymbolCone Qt),
            ∀ Va Vb, IsOpen Va → Va ⊆ source ∩ Qs → IsOpen Vb → Vb ⊆ (Metric.ball ![q0.1, q0.2] r0) ∩ Qt →
              Set.MapsTo angle Vb Va →
              let Wa := h1SymbolCone Va
              let Wb := h1SymbolCone Vb
              ∀ (U_s U_t : Set F1PhasePt)
                (Ls : OpModDomLiftsInto Op 0 i U_s Wa) (Lt : OpModDomLiftsInto P u j U_t Wb)
                (hps : p_s ∈ Wa) (hpt : p_t ∈ Wb) (v : H1SymbolSection Wa)
                (hv : opModIsAnalytic 0 Wb (forward v.val)),
                h1GermAngularReadV1 Ct u hu p_t hb (Quot.mk _ ⟨U_t,Wb,Lt,hpt,⟨forward v.val,hv⟩⟩) =
                  γ q * h1GermAngularReadV1 Cs 0 hs p_s ha (Quot.mk _ ⟨U_s,Wa,Ls,hps,v⟩)
    := by
      intro u hu htu hAtU
      subst u
      rcases hRead Cs0 Ct (mem_singleton _) htu hQs hQt hAs hAtU with ⟨hA, hPoint⟩
      refine ⟨hA, fun q hq => ?_⟩
      rcases hPoint q hq with ⟨hne, hsq, hMark⟩
      refine ⟨hne, hsq, ?_⟩
      intro t ht' ps pt hps hpt ha hb Va Vb hVaO hVa hVbO hVb hMap
      dsimp only
      intro Us Ut Ls Lt hps' hpt' v hv
      have Ls0 : OpModDomLiftsInto O 0 i Us (h1SymbolCone Va) := by
        change OpModDomLiftsInto O (F 0) i Us (h1SymbolCone Va) at Ls
        simpa only [hF0] using Ls
      have hMark0 := hMark t ht' ps pt hps hpt ha hb Va Vb hVaO hVa hVbO hVb hMap Us Ut
        Ls0 Lt hps' hpt' v hv
      rw [h4eUnreindexRead0 hF0 Cs hs ps ha ⟨Us, h1SymbolCone Va, Ls0, hps', v⟩] at hMark0
      exact hMark0
    exact hReadAt (hp.base 0) hEnd ht hAt

end ProjectiveTwistorEinsteinGerms.Cards

end
