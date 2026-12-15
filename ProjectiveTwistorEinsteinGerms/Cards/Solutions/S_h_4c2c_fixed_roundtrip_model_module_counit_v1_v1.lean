module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_model_module_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_projective_chosen_standard_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

/-- A first unit acts as identity on the intrinsic symbol fibre, hence on
the same slit root germ. This needs the retained lift only. -/
private theorem first_unit_same_root_germ
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hFirst : f1FirstUnitClass U P)
    (v : H1SymbolSection W) (w : H1SymbolSection W)
    (hw : opModEqOn W w.val (O.modAct x i P v.val)) :
    (Quot.mk _ ⟨U,W,L,hp,w⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U,W,L,hp,v⟩ := by
  have hVal : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1 := hFirst.2 _ (L.2.2.2.2.2.2 p hp).2
  let zero : H1SymbolSection W := ⟨opModSmul 0 v.val,h4c2_opModIsAnalytic_smul 0 v.property⟩
  have hBalance : H1SymbolFiberRel O x i U W p w v :=
    .balance P hP v zero
      (fun d q hq => by simpa only [zero,opModAdd,opModSmul,zero_mul,zero_add] using hw d q hq)
      (fun d q _ => by simp [zero,opModAdd,opModSmul,hVal])
  exact Quot.sound ⟨U,W,L,hp,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,w,v,
    fun _ _ _ => rfl,fun _ _ _ => rfl,Quot.sound hBalance⟩

private lemma h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩


/-- The inverse of the same unit removes the composite operator's inner
conjugation from the actual module composite. -/
private theorem untwist_actual_module_map
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1) (hLoc : T_f_1_local_model_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (L : OpModDomLiftsInto O x i U W)
    {ψ : F1ZSym → F1ZSym} {K : OpModSec → OpModSec} {P : F1ZSym}
    (hAn : ∀ m A, f1ZIsAnalytic m U A → f1ZIsAnalytic m U (ψ A))
    (hP : f1ZIsAnalytic 0 U P) (hJ : f1ZIsAnalytic 0 U (f1ZAdjoint 0 P))
    (hJP : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne)
    (hAd : ∀ m Q, f1ZIsAnalytic m U Q →
      f1ZEqOn U (ψ Q) (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 P)))
    (hK : h4IsOpModSemiOn U W W (O.modAct x i) (O.modAct x i) ψ K) :
    h4IsOpModSemiOn U W W (O.modAct x i) (O.modAct x i) id
      (fun v => O.modAct x i (f1ZAdjoint 0 P) (K v)) := by
  let A := O.modAct x i
  let J := f1ZAdjoint 0 P
  have hAlg := hB2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hProduct,_,hProdEq,_⟩ := hAlg
  obtain ⟨_,_,_,_,hCongr,hActAn,_,hActProd,_,_,hActSum,hActScale,_⟩ := hStd
  obtain ⟨hKcon,hKadd,hKscale,hKan,hKsemi⟩ := hK
  have hAJ {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (A J v) := by
    simpa only [zero_add] using hActAn i U W 0 d J v L hJ hv
  have hCongrJ {d : ℤ} {v w : OpModSec}
      (hv : opModIsAnalytic d W v) (hw : opModIsAnalytic d W w) (he : opModEqOn W v w) :
      opModEqOn W (A J v) (A J w) :=
    hCongr i U W 0 d J J v w L hJ hJ hv hw (fun _ _ _ => rfl) he
  refine ⟨fun d v w hv hw he => hCongrJ (hKan d v hv) (hKan d w hw) (hKcon d v w hv hw he),
    ?_,?_,fun d v hv => hAJ (hKan d v hv),?_⟩
  · intro d v w hv hw
    have hv' := hKan d v hv
    have hw' := hKan d w hw
    have he := hCongrJ (hKan d _ (h4c2_opModIsAnalytic_add hv hw))
      (h4c2_opModIsAnalytic_add hv' hw') (hKadd d v w hv hw)
    have hE := hActSum i U W 0 d J (K v) (K w) L hJ hv' hw'
    exact fun n p hp => (he n p hp).trans (hE n p hp)
  · intro d c v hv
    have hv' := hKan d v hv
    have he := hCongrJ (hKan d _ (h4c2_opModIsAnalytic_smul c hv))
      (h4c2_opModIsAnalytic_smul c hv') (hKscale d c v hv)
    have hE := hActScale i U W 0 d c J (K v) L hJ hv'
    exact fun n p hp => (he n p hp).trans (hE n p hp)
  · intro m d Q v hQ hv
    have hAssoc := hLoc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hOne := hLoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPQ : f1ZIsAnalytic m U (f1ZProd 0 m P Q) := by simpa only [zero_add] using hProduct 0 m U P Q hP hQ
    have hAdQ := hAd m Q hQ
    have hStep1 := hProdEq U 0 m J J (ψ Q) (f1ZProd m 0 (f1ZProd 0 m P Q) J)
      L.1 (fun _ _ _ => rfl) hAdQ
    have hStep2 := hAssoc U 0 m 0 J (f1ZProd 0 m P Q) J hJ hPQ hJ
    have hStep3 := hAssoc U 0 0 m J P Q hJ hP hQ
    simp only [zero_add,add_zero] at hStep2 hStep3
    have hStep4 := hProdEq U 0 m (f1ZProd 0 0 J P) f1ZOne Q Q L.1 hJP (fun _ _ _ => rfl)
    have hEq : f1ZEqOn U (f1ZProd 0 m J (f1ZProd 0 m P Q)) Q := fun n q hq =>
      (hStep3 n q hq).symm.trans ((hStep4 n q hq).trans (hOne U m Q hQ n q hq))
    have hStep5 := hProdEq U m 0 (f1ZProd 0 m J (f1ZProd 0 m P Q)) Q J J L.1 hEq (fun _ _ _ => rfl)
    have hMult : f1ZEqOn U (f1ZProd 0 m J (ψ Q)) (f1ZProd m 0 Q J) := fun n q hq =>
      (hStep1 n q hq).trans ((hStep2 n q hq).symm.trans (hStep5 n q hq))
    have hψ := hAn m Q hQ
    have hKAv := hKan (m+d) _ (hActAn i U W m d Q v L hQ hv)
    have hKv := hKan d v hv
    have hLeft := hCongrJ hKAv (hActAn i U W m d (ψ Q) (K v) L hψ hKv) (hKsemi m d Q v hQ hv)
    have hActLeft := hActProd i U W 0 m d J (ψ Q) (K v) L hJ hψ hKv
    have hActRight := hActProd i U W m 0 d Q J (K v) L hQ hJ hKv
    have hMid := hCongr i U W m d _ _ _ _ L
      (by simpa only [zero_add] using hProduct 0 m U J (ψ Q) hJ hψ)
      (by simpa only [add_zero] using hProduct m 0 U Q J hQ hJ)
      hKv hKv hMult (fun _ _ _ => rfl)
    intro n p hp
    exact (hLeft n p hp).trans ((hActLeft n p hp).symm.trans ((hMid n p hp).trans (hActRight n p hp)))

private theorem roundtrip_adjoint_is_first
    {U : Set F1PhasePt} {P : F1ZSym}
    (h : f1FirstUnitClass U P) (ha : f1ZIsAnalytic 0 U (f1ZAdjoint 0 P))
    (hJP : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  refine ⟨ha.1,?_⟩
  intro q hq
  have he := hJP 0 q hq
  have hmul (m n : ℤ) (A B : F1ZSym) :
      f1Principal (m+n) (f1ZProd m n A B) q = f1Principal m A q * f1Principal n B q := by
    simp [f1Principal,f1ZProd,f1OfDrop,f1DropProd,f1MultiSum,f1MultiFact,f1IterP,f1IterY,f1Piece,f1ToDrop]
  change f1Principal 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) q = 1 at he
  have hpr : f1Principal 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) q =
      f1Principal 0 (f1ZAdjoint 0 P) q * f1Principal 0 P q := hmul 0 0 (f1ZAdjoint 0 P) P
  rw [hpr] at he
  have hp : f1Principal 0 P q = 1 := h.2 q hq
  rwa [hp,mul_one] at he

/-- Restore the same ambient unit after identifying the corrected
endomorphism with identity in the same angular window. -/
private theorem restore_actual_module_unit
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {P : F1ZSym} {K : OpModSec → OpModSec}
    (hL : OpModDomLiftsInto O x i U W) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hA : f1ZIsAnalytic 0 U P) (hJ : f1ZIsAnalytic 0 U (f1ZAdjoint 0 P))
    (hPJ : f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne)
    (hK : ∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (K v))
    (hFixed : ∀ d v, opModIsAnalytic d W v →
      opModEqOn W (O.modAct x i (f1ZAdjoint 0 P) (K v)) v) :
    ∀ d v, opModIsAnalytic d W v → opModEqOn W (K v) (O.modAct x i P v) := by
  intro d v hv
  let A := O.modAct x i
  let J := f1ZAdjoint 0 P
  have hAlg := hB2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,hCoords,hProd,_⟩ := hAlg
  obtain ⟨_,_,_,_,hCongr,hAn,hOne,hAssoc,_⟩ := hStd
  have hKv := hK d v hv
  have hA1 : opModIsAnalytic d W (A J (K v)) := by
    simpa only [zero_add] using hAn i U W 0 d J (K v) hL hJ hKv
  have hUnitAn := (hCoords U hL.1 hL.2.1).1
  have hProdAn := hProd 0 0 U P J hA hJ
  have hAssoc' := hAssoc i U W 0 0 d P J (K v) hL hA hJ hKv
  have hLeft := hCongr i U W 0 d _ _ _ _ hL hProdAn hUnitAn hKv hKv hPJ (fun _ _ _ => rfl)
  have hCancel := hOne i U W d (K v) hL hKv
  have hRight := hCongr i U W 0 d _ _ _ _ hL hA hA hA1 hv (fun _ _ _ => rfl) (hFixed d v hv)
  exact fun n p hp => (hCancel n p hp).symm.trans
    ((hLeft n p hp).symm.trans ((hAssoc' n p hp).trans (hRight n p hp)))


/-- The composite of two actual local module maps uses the same acting
operators on the common module windows. -/
private theorem compose_module_semi
    {Us Ut : Set F1PhasePt} {Ws Wt Wv : Set ((ℂ × ℂ) × ℂ)}
    {A B C : F1ZSym → OpModSec → OpModSec}
    {k l : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (hk : ∀ m Q, f1ZIsAnalytic m Us Q → f1ZIsAnalytic m Ut (k Q))
    (hA : ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModIsAnalytic (m+d) Ws (A P v))
    (hB : ∀ m d P v, f1ZIsAnalytic m Ut P → opModIsAnalytic d Wt v →
      opModIsAnalytic (m+d) Wt (B P v))
    (hPlusS : ∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w →
      opModIsAnalytic d Ws (opModAdd v w))
    (hPlusT : ∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
      opModIsAnalytic d Wt (opModAdd v w))
    (hF : h4IsOpModSemiOn Us Ws Wt A B k F)
    (hG : h4IsOpModSemiOn Ut Wt Wv B C l G) :
    h4IsOpModSemiOn Us Ws Wv A C (l ∘ k) (G ∘ F) := by
  obtain ⟨hFcon,hFadd,hFsmul,hFan,hFact⟩ := hF
  obtain ⟨hGcon,hGadd,hGsmul,hGan,hGact⟩ := hG
  refine ⟨fun d v w hv hw he =>
    hGcon d (F v) (F w) (hFan d v hv) (hFan d w hw) (hFcon d v w hv hw he),
    ?_,?_,fun d v hv => hGan d (F v) (hFan d v hv),?_⟩
  · intro d v w hv hw
    have hv' := hFan d v hv
    have hw' := hFan d w hw
    have he := hGcon d _ _ (hFan d _ (hPlusS d v w hv hw)) (hPlusT d _ _ hv' hw') (hFadd d v w hv hw)
    have hR := hGadd d (F v) (F w) hv' hw'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro d a v hv
    have hv' := hFan d v hv
    have he := hGcon d _ _ (hFan d _ (h4c2_opModIsAnalytic_smul a hv))
      (h4c2_opModIsAnalytic_smul a hv') (hFsmul d a v hv)
    have hR := hGsmul d a (F v) hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro m d P v hP hv
    have hP' := hk m P hP
    have hv' := hFan d v hv
    have he := hGcon (m+d) _ _ (hFan (m+d) _ (hA m d P v hP hv))
      (hB m d (k P) (F v) hP' hv') (hFact m d P v hP hv)
    have hR := hGact m d (k P) (F v) hP' hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)



/-- On the smaller actual standard tube, the same operator and module
standardizations intertwine both ways. In particular their transport of
an ambient-linear endomorphism has identity acting map on the model. -/
private theorem standardize_actual_endomorphism
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {V V' : Set H3ModQ} {rZ rTh sZ sTh : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    {q0 : ℂ × ℂ}
    (hChoose : H1ChosenStraighteningV1 O x i q0 V rZ rTh phase st iso inv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rTh phase)
    (R : H1ChosenStraighteningOperatorInverseV1 S st)
    {U : Set F1PhasePt} (hL : OpModDomLiftsInto O x i U (h1SymbolCone V'))
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hVo : IsOpen V') (hVV : V' ⊆ V)
    (hZ : 0 < sZ) (hZ' : sZ ≤ rZ) (hTh : 0 < sTh) (hTh' : sTh ≤ rTh)
    (hDo : IsOpen (h3Tube V' sZ sTh)) (hDc : f1IsConic (h3Tube V' sZ sTh))
    (hU : U ⊆ S.U) (hMap : Set.MapsTo phase (h3Tube V' sZ sTh) U)
    (hInvMap : Set.MapsTo S.inv U (h3Tube V' sZ sTh))
    {B : OpModSec → OpModSec}
    (hB : h4IsOpModSemiOn U (h1SymbolCone V') (h1SymbolCone V') (O.modAct x i) (O.modAct x i) id B) :
    h4IsOpModSemiOn (h3Tube V' sZ sTh) (h1SymbolCone V') (h1SymbolCone V')
      h4GermStdModAct h4GermStdModAct id (fun v => iso (B (inv v))) := by
  let D := h3Tube V' sZ sTh
  let W := h1SymbolCone V'
  let A := O.modAct x i
  have hDT : D ⊆ h3Tube V rZ rTh := fun _ hq =>
    ⟨hq.1,hVV hq.2.1,lt_of_lt_of_le hq.2.2.1 hZ',
      lt_of_lt_of_le hq.2.2.2.1 hTh',lt_of_lt_of_le hq.2.2.2.2 hTh'⟩
  have hSt := R.forward U D hL.1 hL.2.1 hU hDo hDc hDT hMap
  have hIt := R.backward D U hDo hDc hDT hL.1 hL.2.1 hU hInvMap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hMod⟩ := hChoose
  have hWeq : {pt ∈ O.modDom x i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ V'} = W := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.2,((hStd.1 i).2 p hp.1).1⟩
    · intro hp
      exact ⟨hL.2.2.2.2.2.1 hp,hp.1⟩
  have hM := hMod V' hVo hVV
  rw [hWeq] at hM
  obtain ⟨hCongr,hSum,hScale,hAn,hInv,hAction⟩ := hM
  have hAct := hAction U sZ sTh hZ hZ' hTh hTh' hL.1 hL.2.1 hL.2.2.1 hMap
  have hWo : IsOpen W := hL.2.2.2.1
  have hWc := hL.2.2.2.2.1
  have hAxis (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) :
      ((![0,p.1.1,p.1.2],![p.2,0,0]) : F1PhasePt) ∈ D := by
    refine ⟨hp.2,?_,?_,?_,?_⟩
    · change (![p.1.1,p.1.2] : H3ModQ) ∈ V'
      exact hp.1
    all_goals simp [hZ,hTh]
  obtain ⟨hStdCongr,hStdAn,_⟩ := hB2.2.2.1 D W hDo hDc hWo hWc hAxis
  have hActAn := hStd.2.2.2.2.2.1 i U W
  have hBridge {m d : ℤ} {P : F1ZSym} {v : OpModSec}
      (hP : f1ZIsAnalytic m D P) (hv : opModIsAnalytic d W v) :
      opModEqOn W (h4GermStdModAct P v) (opStdModAct m d P v) :=
    hB2.1.2.2 V' sZ sTh W m d P v hVo hZ hTh hWo (fun _ hp => ⟨hp.2,hp.1⟩) hP hv
  have hIsoAn d v hv := (hAn d v hv).1
  have hInvAn d v hv := (hAn d v hv).2
  have hIsoAct m d P v (hp : f1ZIsAnalytic m U P) (hv : opModIsAnalytic d W v) :
      opModEqOn W (iso (A P v)) (h4GermStdModAct (st P) (iso v)) := by
    have hMapAn := (hSt.2.2.2.2.1 m P hp).1
    exact fun n p hq => (hAct m d P v hp hv n p hq).trans
      (hBridge hMapAn (hIsoAn d v hv) n p hq).symm
  have hIso : h4IsOpModSemiOn U W W A h4GermStdModAct st iso :=
    ⟨fun d v w hv hw he => (hCongr d v w hv hw he).1,
      fun d v w hv hw => (hSum d v w hv hw).1,fun d c v hv => (hScale d c v hv).1,hIsoAn,hIsoAct⟩
  have hInvM : h4IsOpModSemiOn D W W h4GermStdModAct A R.inv inv := by
    refine ⟨fun d v w hv hw he => (hCongr d v w hv hw he).2,
      fun d v w hv hw => (hSum d v w hv hw).2,fun d c v hv => (hScale d c v hv).2,hInvAn,?_⟩
    intro m d P v hP hv
    have hR := (hIt.2.2.2.2.1 m P hP).1
    have hSR := (hSt.2.2.2.2.1 m (R.inv P) hR).1
    have hV := hInvAn d v hv
    have hLe := hIsoAct m d (R.inv P) (inv v) hR hV
    have hRi := hStdCongr m d _ _ _ _ hSR hP (hIsoAn d _ hV) hv
      (R.right_inv D hDo hDc hDT m P hP) (hInv d v hv).2
    have hAV := hActAn m d (R.inv P) (inv v) hL hR hV
    have he : opModEqOn W (h4GermStdModAct P v) (iso (A (R.inv P) (inv v))) :=
      fun n p hp => ((hLe n p hp).trans (hRi n p hp)).symm
    have he' := (hCongr (m+d) _ _ (hStdAn m d P v hP hv) (hIsoAn _ _ hAV) he).2
    exact fun n p hp => (he' n p hp).trans ((hInv _ _ hAV).1 n p hp)
  have hInvB := compose_module_semi
    (fun m P hP => (hIt.2.2.2.2.1 m P hP).1) hStdAn
    (fun m d P v hP hv => hActAn m d P v hL hP hv)
    (fun _ _ _ => h4c2_opModIsAnalytic_add) (fun _ _ _ => h4c2_opModIsAnalytic_add) hInvM hB
  obtain ⟨hCon,hAdd,hSmul,hFinalAn,hSemi⟩ := compose_module_semi
    (fun m P hP => (hIt.2.2.2.2.1 m P hP).1) hStdAn
    (fun m d P v hP hv => hActAn m d P v hL hP hv)
    (fun _ _ _ => h4c2_opModIsAnalytic_add) (fun _ _ _ => h4c2_opModIsAnalytic_add) hInvB hIso
  refine ⟨hCon,hAdd,hSmul,hFinalAn,?_⟩
  intro m d P v hP hv
  have hRP := (hIt.2.2.2.2.1 m P hP).1
  have hSR := (hSt.2.2.2.2.1 m _ hRP).1
  have hAv := hFinalAn d v hv
  have hOeq := hStdCongr m d _ _ _ _ hSR hP hAv hAv (R.right_inv D hDo hDc hDT m P hP)
    (fun _ _ _ => rfl)
  exact fun n p hp => (hSemi m d P v hP hv n p hp).trans (hOeq n p hp)


/-- On an actual connected standard tube, comparing to the identity
uses linearity only on its analytic module sections. -/
private theorem corrected_standard_is_scalar (hB : T_h_4c2b1_faithfulness_and_biholo_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {D : OpModSec → OpModSec}
    (hVo : IsOpen V) (hConn : IsPreconnected V) (hNe : V.Nonempty) (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hD : h4IsOpModSemiOn (h3Tube V rZ rTh) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct id D)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone V)
    (hGen : opModIsAnalytic 0 (h1SymbolCone V) opModGen0)
    (hAt : opModPrincipal 0 (D opModGen0) p.1 p.2 = 1) :
    ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModEqOn (h1SymbolCone V) (D v) v := by
  have hId : h4IsOpModSemiOn (h3Tube V rZ rTh) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct id id := by
    exact ⟨fun _ _ _ _ _ he => he,fun _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl,fun _ _ h => h,fun _ _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨c,hc⟩ := hB.1.2.1 V V rZ rTh id id D id hVo hConn hNe hVo hZ hTh hId hD
    (fun _ _ _ _ _ _ => rfl) (fun _ _ ha => ⟨ha,fun _ _ _ => rfl⟩)
    (fun _ _ _ _ _ he => he) (fun _ _ _ _ _ _ _ => rfl) ⟨p,hp,by simp [opModPrincipal,opModGen0]⟩
  have he := hc 0 opModGen0 hGen 0 p hp
  have hc1 : c = 1 := by
    symm
    simpa [opModPrincipal,opModSmul,opModGen0] using hAt.symm.trans he
  intro d v hv n q hq
  simpa [opModSmul,hc1] using hc d v hv n q hq

private theorem restore_module_coordinates
    {W : Set ((ℂ × ℂ) × ℂ)} {B iso inv : OpModSec → OpModSec}
    (hBA : ∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (B v))
    (hBC : ∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w →
      opModEqOn W v w → opModEqOn W (B v) (B w))
    (hA : ∀ d v, opModIsAnalytic d W v →
      opModIsAnalytic d W (iso v) ∧ opModIsAnalytic d W (inv v))
    (hInv : ∀ d v, opModIsAnalytic d W v → opModEqOn W (inv (iso v)) v)
    (hInvC : ∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w →
      opModEqOn W v w → opModEqOn W (inv v) (inv w))
    (hFixed : ∀ d v, opModIsAnalytic d W v → opModEqOn W (iso (B (inv v))) v) :
    ∀ d v, opModIsAnalytic d W v → opModEqOn W (B v) v := by
  intro d v hv
  have hV := (hA d v hv).1
  have hU := (hA d _ hV).2
  have hBU := hBA d _ hU
  have hIsoBU := (hA d _ hBU).1
  have he := hInvC d _ _ hIsoBU hV (hFixed d _ hV)
  have hLeft := hInv d _ hBU
  have hRight := hInv d v hv
  have hCom := hBC d _ _ hU hv hRight
  intro n p hp
  exact (hCom n p hp).symm.trans ((hLeft n p hp).symm.trans ((he n p hp).trans (hRight n p hp)))

/-- Root data fixes the model coefficient of the normalized composite at
the central generator. The equality is evaluated in the original slit. -/
private theorem read_fix_implies_standard_principal
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V₀ V : Set H3ModQ} {n₀ : MPt → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V₀ n₀)
    (hx : x ∈ X) {iso : OpModSec → OpModSec}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W)
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    {I : F1ConeCoverIdx} {z : F1QuadricPt}
    (hp : h1RootOpMarkV1 I z ∈ W)
    (ha : h1RootOpMarkV1 I z ∈ h1SymbolCone V₀)
    (hV : h1RootOpMarkV1 I z ∈ h1SymbolCone (V ∩ V₀))
    (hFlat : h1ProjectiveFlatReadV1 flat I z ≠ 0)
    {a : H3ModQ → ℂ} (hne : ∀ q ∈ V ∩ V₀, a q ≠ 0)
    (hRead :
      ∀ (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (V ∩ V₀))
        (v : H1RootGermRepV1 O x i p),
        h1GermAngularReadV1 C x hx p ⟨hp.1.2,hp.2⟩ (Quot.mk _ v) =
          a (h1ProjectiveAngleV1 p) * opModPrincipal 0 (iso v.rep.val) p.1 p.2)
    (v w : H1SymbolSection W)
    (hEq :
      h1GermSlitReadV1 C x hx flat I z ha (Quot.mk _ ⟨U,W,L,hp,w⟩) =
      h1GermSlitReadV1 C x hx flat I z ha (Quot.mk _ ⟨U,W,L,hp,v⟩)) :
    let p := h1RootOpMarkV1 I z
    opModPrincipal 0 (iso w.val) p.1 p.2 = opModPrincipal 0 (iso v.val) p.1 p.2 := by
  intro p
  have hW := hRead p hV ⟨U,W,L,hp,w⟩
  have hA := hRead p hV ⟨U,W,L,hp,v⟩
  change h1GermAngularReadV1 C x hx p ha (Quot.mk _ ⟨U,W,L,hp,w⟩) *
      h1ProjectiveFlatReadV1 flat I z =
    h1GermAngularReadV1 C x hx p ha (Quot.mk _ ⟨U,W,L,hp,v⟩) *
      h1ProjectiveFlatReadV1 flat I z at hEq
  rw [hW,hA] at hEq
  exact mul_left_cancel₀ (hne _ hV.1) (mul_right_cancel₀ hFlat hEq)

theorem S_h_4c2c_fixed_roundtrip_model_module_counit_v1_v1
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    (hLoc : T_f_1_local_model_v1)
    (hH1 : T_h_1_slit_projective_chosen_standard_v1) :
    T_h_4c2c_fixed_roundtrip_model_module_counit_v1 := by
  intro ι O x i X V₀ old C hx V V' rZ rTh sZ sTh phase st iso inv q0 hV₀ hOld hChoose S R hBig
    hStd hVo hConn hVne hVV hZ hZ' hTh hTh' D W hDo hDc U L hU hMap hInvMap
    K ψ P hK hPsi hP hFirst hJ hJP hPJ hAd flat I z p hp ha hFlat hSlit
  let J := f1ZAdjoint 0 P
  let K₀ := fun v => O.modAct x i J (K v)
  let K_std := fun v => iso (K₀ (inv v))
  have hK₀ := untwist_actual_module_map hB2 hLoc hStd L hPsi hP hJ hJP hAd hK
  have hKStd := standardize_actual_endomorphism hB2 hChoose S R L hStd hVo hVV hZ hZ' hTh hTh'
    hDo hDc hU hMap hInvMap hK₀
  have hMod := hChoose.2.2.2.2.2.2.2.2.2.2.2.2
  have hWeq : {pt ∈ O.modDom x i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ V'} = W := by
    ext pt
    constructor
    · intro hpt
      exact ⟨hpt.2,((hStd.1 i).2 pt hpt.1).1⟩
    · intro hpt
      exact ⟨L.2.2.2.2.2.1 hpt,hpt.1⟩
  have hM := hMod V' hVo hVV
  rw [hWeq] at hM
  obtain ⟨hCongr,_,_,hIso,hIsoInv,_⟩ := hM
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGen⟩ := hB2.2.2.2.2
  have hGenA := hGen W L.2.2.2.1 L.2.2.2.2.1
  let e : H1SymbolSection W := ⟨inv opModGen0,(hIso 0 _ hGenA).2⟩
  obtain ⟨hKe,hKRead⟩ := hSlit e
  have hK₀e : opModIsAnalytic 0 W (K₀ e.val) := hK₀.2.2.2.1 0 _ e.property
  let f : H1SymbolSection W := ⟨K₀ e.val,hK₀e⟩
  have hJfirst := roundtrip_adjoint_is_first hFirst hJ hJP
  have hSame := first_unit_same_root_germ L hp hJ hJfirst ⟨K e.val,hKe⟩ f
    (fun _ _ _ => rfl)
  have hRa := congrArg (h1GermSlitReadV1 C x hx flat I z ha) hSame
  have hEq := hRa.trans hKRead
  have hpV : p ∈ h1SymbolCone (V ∩ V₀) := ⟨⟨hVV hp.1,ha.1⟩,hp.2⟩
  obtain ⟨_,hLineNe,hLineRead⟩ :=
    hH1 C hx q0 V rZ rTh phase st iso inv hV₀ hStd hOld hChoose S R hBig
  have hPrincipal := read_fix_implies_standard_principal C hx L hp ha hpV hFlat hLineNe hLineRead e f hEq
  have hInit := (hIsoInv 0 opModGen0 hGenA).2 0 p hp
  have hOne : opModPrincipal 0 (K_std opModGen0) p.1 p.2 = 1 := by
    change opModPrincipal 0 (iso f.val) p.1 p.2 = 1
    rw [hPrincipal]
    change iso (inv opModGen0) 0 p.1 p.2 = 1
    rw [hInit]
    simp [opModGen0]
  have hFixed := corrected_standard_is_scalar hB1 hVo hConn hVne hZ hTh
    hKStd hp hGenA hOne
  have hRestore := restore_module_coordinates hK₀.2.2.2.1 hK₀.1 hIso
    (fun d v hv => (hIsoInv d v hv).1) (fun d v w hv hw he => (hCongr d v w hv hw he).2) hFixed
  exact restore_actual_module_unit hB2 L hStd hP hJ hPJ hK.2.2.2.1 hRestore

end ProjectiveTwistorEinsteinGerms.Cards

end
