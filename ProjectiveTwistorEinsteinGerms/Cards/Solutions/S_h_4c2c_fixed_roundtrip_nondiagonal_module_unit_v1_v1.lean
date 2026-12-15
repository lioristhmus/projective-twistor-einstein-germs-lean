module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private lemma module_eq_symm {U : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec} (h : opModEqOn U v w) :
    opModEqOn U w v := fun d q hq => (h d q hq).symm

private lemma module_eq_trans {U : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h : opModEqOn U u v) (k : opModEqOn U v w) : opModEqOn U u w :=
  fun d q hq => (h d q hq).trans (k d q hq)

private lemma restrict_module_unit {U V : Set F1PhasePt}
    (hV : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) {P : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V P := by
  have hAn := hP.1
  refine ⟨⟨fun d hd q hq => hAn.1 d hd q (hSub hq), hV, hVc, ?_, ?_⟩,
    ⟨fun d hd q hq => hP.2.1.1 d hd q (hSub hq), fun q hq => hP.2.1.2 q (hSub hq)⟩,
    fun d q hq => hP.2.2.1 d q (hSub hq), fun d q hq => hP.2.2.2 d q (hSub hq)⟩
  · intro r
    exact ⟨(hAn.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hAn.2.2.2.1 r).2 q (hSub hq) c hc⟩
  · intro K hK hKV
    exact hAn.2.2.2.2 K hK (hKV.trans hSub)

private lemma diagonal_module_parents {κ : Type} {Lam : ℂ} (I : IndependentOperatorTuple κ)
    (hI : IsIndependentOperatorObjectV2 Lam I) (x : MPt) (j : κ) {V : Set F1PhasePt}
    {M : Set ((ℂ × ℂ) × ℂ)} (hM : OpModDomLiftsInto I x j V M) (hV : V ⊆ I.O3Op j j j) :
    OpModOvPair I x j j M M ∧ M ⊆ opModDom3 I x j j j := by
  obtain ⟨_, _, _, ho, hc, hDom, hLift⟩ := hM
  let σ := I.modPatch j
  have hSelf (q : (ℂ × ℂ) × ℂ) : (p1p1Coord σ σ q.1, q.2) = q := by
    rcases q with ⟨q, t⟩
    simp [p1p1Coord, p1FactorCoord]
  have hOv : M ⊆ opModDomOv I x j j := by
    intro q hq
    obtain ⟨hIn, hp⟩ := hLift q hq
    have hp2 := (hI.1.2.2.1 j j j).2.2.1 (hV hp)
    refine ⟨hDom hq, fun h => False.elim (h rfl), fun h => False.elim (h rfl), hIn, hIn, hp2, ?_⟩
    change (p1p1Coord σ σ q.1, q.2) ∈ I.modDom x j
    rw [hSelf]
    exact hDom hq
  refine ⟨⟨ho, hc, hOv, ho, hc, hOv, ?_⟩, ?_⟩
  · intro q hq
    change (p1p1Coord σ σ q.1, q.2) ∈ M
    rwa [hSelf]
  · intro q hq
    obtain ⟨hIn, hp⟩ := hLift q hq
    refine ⟨⟨hOv hq, hOv hq⟩, fun h => False.elim (h rfl), fun h => False.elim (h rfl),
      fun h => False.elim (h rfl), fun h => False.elim (h rfl), hIn, hV hp, ?_⟩
    change (p1p1Coord σ σ q.1, q.2) ∈ opModDomOv I x j j
    rw [hSelf]
    exact hOv hq

private lemma module_inverse_action
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {κ : Type} {I : IndependentOperatorTuple κ} {x : MPt} (hI : OpIsLocallyStandardModuleAtV2 I x)
    (j : κ) {V : Set F1PhasePt} {M : Set ((ℂ × ℂ) × ℂ)}
    (hM : OpModDomLiftsInto I x j V M) {K : F1ZSym} (hK : g5IsNormalizedUnitary V K)
    {d : ℤ} {v w : OpModSec} (hv : opModIsAnalytic d M v) (hw : opModIsAnalytic d M w)
    (hEq : opModEqOn M (I.modAct x j K v) w) :
    opModEqOn M (I.modAct x j (f1ZAdjoint 0 K) w) v := by
  obtain ⟨_, _, _, _, hCong, hAn, hOne, hProd, _⟩ := hI
  obtain ⟨_, _, _, _, _, _, _, _, hCoords, hP, hA, _⟩ := hB2.2.2.2.2
  have hStar := hA 0 V K hK.1
  have hOneAn := (hCoords V hM.1 hM.2.1).1
  have hNorm : f1ZIsAnalytic 0 V (f1ZProd 0 0 (f1ZAdjoint 0 K) K) := hP 0 0 V _ _ hStar hK.1
  have hv' : opModIsAnalytic d M (I.modAct x j K v) := by
    simpa only [zero_add] using hAn j V M 0 d K v hM hK.1 hv
  have hMove := hCong j V M 0 d (f1ZAdjoint 0 K) (f1ZAdjoint 0 K) w (I.modAct x j K v)
    hM hStar hStar hw hv' (fun _ _ _ => rfl) (module_eq_symm hEq)
  have hp := hProd j V M 0 0 d (f1ZAdjoint 0 K) K v hM hStar hK.1 hv
  have hDirect := hCong j V M 0 d _ _ v v hM hNorm hOneAn hv hv hK.2.2.1 (fun _ _ _ => rfl)
  exact module_eq_trans hMove (module_eq_trans (module_eq_symm hp)
    (module_eq_trans hDirect (hOne j V M d v hM hv)))

/-- Apply the original module overlap with repeated middle label. The
diagonal associator and its adjoint act trivially by the repeated triple
law on that same module window. -/
theorem S_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1_v1
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1) : T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1 := by
  intro ι κ Lam O I h g k l T F G hO hI hDes i b j V W U_s U_m U_b P
    hPairO hM hB hV3 hDov hDtgt hMaps hl hP hFi hFb hGa hGl hFov hGsemi hRet S U d v hv
  obtain ⟨W₀, hW₀, _, hMO, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨V₀, hV₀, _, hMI, _⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO₀ := hMO 0 (mem_of_mem_nhds hW₀)
  have hI₀ := hMI 0 (mem_of_mem_nhds hV₀)
  have hIAct := hI₀
  obtain ⟨_, _, _, _, hCongI, hAnI, _, hProdI, _, _, _, _, _, _, hTauI, _, _, hDiagI, hTriI, _, _, _⟩ := hI₀
  obtain ⟨_, _, _, _, hCongO, hAnO, _, hProdO, _, _, _, _, _, _, hTauO, _⟩ := hO₀
  obtain ⟨_, _, _, _, _, _, _, _, _, hSymProd, hSymAdj, _⟩ := hB2.2.2.2.2
  obtain ⟨hPairI, hTripleI⟩ := diagonal_module_parents I hI 0 j hM hV3
  let C := I.COp j j j
  let TT := T b i j j
  let τ := I.tauMod 0 j j
  let act := I.modAct 0 j
  have hC : g5IsNormalizedUnitary V C :=
    restrict_module_unit hM.1 hM.2.1 hV3 (hI.1.2.2.2.2.2.2.2.1 j j j)
  have hT : g5IsNormalizedUnitary V TT := by
    have ht := hDes.1 b i j j
    exact restrict_module_unit hM.1 hM.2.1 hDov ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
  have hτAn := (hTauI j j U_m U_m hPairI).2.2.2
  have hActI : ∀ {A : F1ZSym} {w : OpModSec}, f1ZIsAnalytic 0 V A → opModIsAnalytic d U_m w →
      opModIsAnalytic d U_m (act A w) := by
    intro A w hA hw
    simpa only [zero_add] using hAnI j V U_m 0 d A w hM hA hw
  have hCid : ∀ w, opModIsAnalytic d U_m w → opModEqOn U_m (act C w) w := by
    intro w hw
    have hTw := hτAn d w hw
    have e₀ := hDiagI j U_m d w hPairI hw
    have e₁ := hDiagI j U_m d (τ w) hPairI hTw
    have e₂ := hTriI j j j U_m U_m ⟨hPairI.1, hPairI.2.1⟩
      (fun q hq => ⟨hPairI.2.2.1 hq, hPairI.2.2.1 hq⟩) ⟨hPairI.1, hPairI.2.1⟩
      hTripleI hPairI.2.2.2.2.2.2 d w hw
    have e₃ := hCongI j V U_m 0 d C C (τ w) w hM hC.1 hC.1 hTw hw (fun _ _ _ => rfl) e₀
    exact module_eq_trans (module_eq_symm e₃) (module_eq_trans (module_eq_symm e₂) (module_eq_trans e₁ e₀))
  let v_b := O.tauMod 0 b i v
  let w := F b j v_b
  let w' := F i j v
  have h_vb : opModIsAnalytic d U_b v_b := (hTauO b i U_s U_b hPairO).2.2.2 d v hv
  have hw : opModIsAnalytic d U_m w := hFb d v_b h_vb
  have hw' : opModIsAnalytic d U_m w' := hFi d v hv
  have hUn := hCongI j V U_m 0 d TT TT (τ w') w'
    hM hT.1 hT.1 (hτAn d w' hw') hw' (fun _ _ _ => rfl) (hDiagI j U_m d w' hPairI hw')
  have hTfw : opModEqOn U_m (act TT w') w := module_eq_symm (module_eq_trans (hFov d v hv) hUn)
  have hTsw := module_inverse_action hB2 hIAct j hM hT hw' hw hTfw
  have hTStar := hSymAdj 0 V TT hT.1
  have hCStar := hSymAdj 0 V C hC.1
  have hS : f1ZIsAnalytic 0 V S := hSymProd 0 0 V _ _ hCStar hTStar
  have hSact : opModEqOn U_m (act S w) w' := by
    have hTw := hActI hTStar hw
    exact module_eq_trans (hProdI j V U_m 0 0 d _ _ w hM hCStar hTStar hw)
      (module_eq_trans (module_inverse_action hB2 hIAct j hM hC hTw hTw (hCid _ hTw)) hTsw)
  have hL := hl V W hM.1 hM.2.1 hM.2.2.1 hB.1 hB.2.1 hDtgt hMaps
  have hLS := (hL.2.2.2.2.1 0 S hS).1
  have hG₁ := hGl d (act S w) w' (hActI hS hw) hw' hSact
  have hG₂ := hGsemi 0 d S w hS hw
  have hG₃ := hCongO b W U_b 0 d (l j b S) (l j b S) (G j b w) (O.modAct 0 b P v_b)
    hB hLS hLS (hGa d w hw) (by simpa only [zero_add] using hAnO b W U_b 0 d P v_b hB hP h_vb)
    (fun _ _ _ => rfl) (hRet d v_b h_vb)
  exact module_eq_trans (module_eq_symm hG₁) (module_eq_trans hG₂
    (module_eq_trans hG₃ (module_eq_symm (hProdO b W U_b 0 0 d _ _ v_b hB hLS hP h_vb))))

end ProjectiveTwistorEinsteinGerms.Cards

end
