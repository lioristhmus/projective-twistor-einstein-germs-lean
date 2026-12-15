module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_geometric_root_to_angular_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private lemma h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]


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

private lemma h4c2_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem rp_analytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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
private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem cone_mem_dom {ι : Type} {Q : IndependentOperatorTuple ι}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 Q 0)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ Q.modDom 0 i) :
    h1SymbolCone V = {p ∈ Q.modDom 0 i | (![p.1.1,p.1.2] : H3ModQ) ∈ V} := by
  ext p
  exact ⟨fun hp => ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩,
    fun hp => ⟨hp.2, ((hStd.1 i).2 p hp.1).1⟩⟩


private def angleOf (W : Set ((ℂ × ℂ) × ℂ)) : Set H3ModQ :=
  {w | ((w 0,w 1),(1 : ℂ)) ∈ W}

private theorem isOpen_angleOf {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) :
    IsOpen (angleOf W) :=
  hW.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)

private theorem cone_angleOf {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ W) :
    h1SymbolCone (angleOf W) = W := by
  ext p
  rcases p with ⟨q,t⟩
  constructor
  · rintro ⟨hp,ht⟩
    have h : (q,(1 : ℂ)) ∈ W := hp
    simpa only [mul_one] using (hW _ h).2 t ht
  · intro hp
    obtain ⟨ht,hscale⟩ := hW _ hp
    refine ⟨?_,ht⟩
    change (q,(1 : ℂ)) ∈ W
    simpa only [inv_mul_cancel₀ ht] using hscale t⁻¹ (inv_ne_zero ht)

private theorem cone_conic (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧
      ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem lift_restrict {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι}
    {U : Set F1PhasePt} {W Z : Set ((ℂ × ℂ) × ℂ)} (L : OpModDomLiftsInto Q 0 i U W)
    (hO : IsOpen Z)
    (hC : ∀ p ∈ Z, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Z)
    (hZW : Z ⊆ W) : OpModDomLiftsInto Q 0 i U Z :=
  ⟨L.1,L.2.1,L.2.2.1,hO,hC,hZW.trans L.2.2.2.2.2.1,
    fun _ hp => L.2.2.2.2.2.2 _ (hZW hp)⟩

private theorem germ_same_restriction {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι}
    {p : (ℂ × ℂ) × ℂ} (v : H1RootGermRepV1 Q 0 i p) {Z : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto Q 0 i v.U Z) (hp : p ∈ Z) (hZW : Z ⊆ v.W)
    (w : H1SymbolSection Z) (he : opModEqOn Z v.rep.val w.val) :
    (Quot.mk _ v : H1RootGermV1 Q 0 i p) = Quot.mk _ ⟨v.U,Z,L,hp,w⟩ := by
  apply Quot.sound
  exact ⟨v.U,Z,L,hp,Subset.rfl,Subset.rfl,hZW,Subset.rfl,w,w,he,fun _ _ _ => rfl,rfl⟩

private theorem germ_restrict {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι}
    {p : (ℂ × ℂ) × ℂ} (v : H1RootGermRepV1 Q 0 i p) {Z : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto Q 0 i v.U Z) (hp : p ∈ Z) (hZW : Z ⊆ v.W)
    (h : opModIsAnalytic 0 Z v.rep.val) :
    (Quot.mk _ v : H1RootGermV1 Q 0 i p) = Quot.mk _ ⟨v.U,Z,L,hp,⟨v.rep.val,h⟩⟩ :=
  germ_same_restriction v L hp hZW ⟨v.rep.val,h⟩ (fun _ _ _ => rfl)

private theorem patch_laws {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι} {q : ℂ × ℂ}
    (C : H1FixedRootFramePatchV1 Q i q) (std : OpIsLocallyStandardModuleAtV2 Q 0)
    (V : Set H3ModQ) (hV : IsOpen V) (hSub : V ⊆ C.V) :
    let W := h1SymbolCone V
    (∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w →
      opModEqOn W (C.standard (opModAdd v w)) (opModAdd (C.standard v) (C.standard w))) ∧
    (∀ d m v, opModIsAnalytic d W v →
      opModEqOn W (C.standard (opModSmul m v)) (opModSmul m (C.standard v))) ∧
    (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (C.standard v)) := by
  have hDom := cone_mem_dom std (fun w hw => C.chosen.2.2.2.2.2.1 w (hSub hw))
  rw [hDom]
  obtain ⟨_,hAdd,hSmul,hAnalytic,_⟩ := C.chosen.2.2.2.2.2.2.2.2.2.2.2.2 V hV hSub
  exact ⟨fun d v w hv hw => (hAdd d v w hv hw).1,
    fun d m v hv => (hSmul d m v hv).1,fun d v hv => (hAnalytic d v hv).1⟩

private def patch_eval {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι} {q : ℂ × ℂ}
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (C : H1FixedRootFramePatchV1 Q i q)
    (w : ℂ × ℂ) (hw : (![w.1,w.2] : H3ModQ) ∈ C.V) :
    H1RootGermV1 Q 0 i (w,1) ≃ ℂ :=
  (hModel q C.V C.rZ C.rTheta C.phase C.straight C.standard C.inverse std C.chosen
    C.phasePair C.operatorPair C.lift (w,1) ⟨hw,one_ne_zero⟩).choose

private theorem patch_eval_rep {ι : Type} {Q : IndependentOperatorTuple ι} {i : ι} {q : ℂ × ℂ}
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (C : H1FixedRootFramePatchV1 Q i q)
    (w : ℂ × ℂ) (hw : (![w.1,w.2] : H3ModQ) ∈ C.V)
    (v : H1RootGermRepV1 Q 0 i (w,1)) :
    patch_eval hModel std C w hw (Quot.mk _ v) = opModPrincipal 0 (C.standard v.rep.val) w 1 :=
  (hModel q C.V C.rZ C.rTheta C.phase C.straight C.standard C.inverse std C.chosen
    C.phasePair C.operatorPair C.lift (w,1) ⟨hw,one_ne_zero⟩).choose_spec v

private theorem patch_eval_smul {ι : Type} {Q : IndependentOperatorTuple ι}
    {i : ι} {q w : ℂ × ℂ} (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (C : H1FixedRootFramePatchV1 Q i q)
    (hw : (![w.1,w.2] : H3ModQ) ∈ C.V) (v : H1RootGermRepV1 Q 0 i (w,1))
    (m : ℂ) (hm : opModIsAnalytic 0 v.W (opModSmul m v.rep.val)) :
    patch_eval hModel std C w hw (Quot.mk _ ⟨v.U,v.W,v.lift,v.at_point,⟨_,hm⟩⟩) =
      m * patch_eval hModel std C w hw (Quot.mk _ v) := by
  let V := C.V ∩ angleOf v.W
  have hVo : IsOpen V := C.chosen.1.inter (isOpen_angleOf v.lift.2.2.2.1)
  have hwp : (w,(1 : ℂ)) ∈ h1SymbolCone V := ⟨⟨hw,v.at_point⟩,one_ne_zero⟩
  have hsub : h1SymbolCone V ⊆ v.W := fun _ hp =>
    cone_angleOf v.lift.2.2.2.2.1 ▸ (show _ ∈ h1SymbolCone (angleOf v.W) from ⟨hp.1.2,hp.2⟩)
  have hv := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVo) (cone_conic V) hsub v.rep.property
  simp only [patch_eval_rep]
  exact (patch_laws C std V hVo inter_subset_left).2.1 0 m v.rep.val hv 0 _ hwp

private theorem patch_eval_add {ι : Type} {Q : IndependentOperatorTuple ι}
    {i : ι} {q w : ℂ × ℂ} (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (C : H1FixedRootFramePatchV1 Q i q)
    (hw : (![w.1,w.2] : H3ModQ) ∈ C.V) (a b : H1RootGermRepV1 Q 0 i (w,1))
    (hab : opModIsAnalytic 0 a.W (opModAdd a.rep.val b.rep.val)) (hEq : b.W = a.W) :
    patch_eval hModel std C w hw (Quot.mk _ ⟨a.U,a.W,a.lift,a.at_point,⟨_,hab⟩⟩) =
      patch_eval hModel std C w hw (Quot.mk _ a) + patch_eval hModel std C w hw (Quot.mk _ b) := by
  let V := C.V ∩ angleOf a.W
  have hVo : IsOpen V := C.chosen.1.inter (isOpen_angleOf a.lift.2.2.2.1)
  have hwp : (w,(1 : ℂ)) ∈ h1SymbolCone V := ⟨⟨hw,a.at_point⟩,one_ne_zero⟩
  have hsub : h1SymbolCone V ⊆ a.W := fun _ hp =>
    cone_angleOf a.lift.2.2.2.2.1 ▸ (show _ ∈ h1SymbolCone (angleOf a.W) from ⟨hp.1.2,hp.2⟩)
  have ha := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVo) (cone_conic V) hsub a.rep.property
  have hb := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVo) (cone_conic V) (hEq ▸ hsub) b.rep.property
  simp only [patch_eval_rep]
  exact (patch_laws C std V hVo inter_subset_left).1 0 a.rep.val b.rep.val ha hb 0 _ hwp

private theorem patch_basis_nonzero {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    {i : ι} {q w : ℂ × ℂ} (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (G : H1FixedGeometricRootV1 Λ Q)
    (C : H1FixedRootFramePatchV1 Q i q)
    (hC : ∀ (v : ℂ × ℂ) (hv : (![v.1,v.2] : H3ModQ) ∈ C.V),
      h1FixedAnchorGermV1 C.lift v hv C.liftSection = G.basis i v
        (C.lift.2.2.2.2.2.1 ⟨hv,one_ne_zero⟩))
    (hw : (![w.1,w.2] : H3ModQ) ∈ C.V) (hd : (w,(1 : ℂ)) ∈ Q.modDom 0 i) :
    patch_eval hModel std C w hw (G.basis i w hd) ≠ 0 := by
  rw [← hC w hw]
  unfold h1FixedAnchorGermV1
  rw [patch_eval_rep]
  exact C.section_unit ![w.1,w.2] hw

private theorem patch_normalized_eq {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    {i : ι} {q₁ q₂ w : ℂ × ℂ} (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (std : OpIsLocallyStandardModuleAtV2 Q 0) (G : H1FixedGeometricRootV1 Λ Q)
    (C₁ : H1FixedRootFramePatchV1 Q i q₁) (C₂ : H1FixedRootFramePatchV1 Q i q₂)
    (hC₁ : ∀ (v : ℂ × ℂ) (hv : (![v.1,v.2] : H3ModQ) ∈ C₁.V),
      h1FixedAnchorGermV1 C₁.lift v hv C₁.liftSection = G.basis i v
        (C₁.lift.2.2.2.2.2.1 ⟨hv,one_ne_zero⟩))
    (h₁ : (![w.1,w.2] : H3ModQ) ∈ C₁.V) (h₂ : (![w.1,w.2] : H3ModQ) ∈ C₂.V)
    (hd : (w,(1 : ℂ)) ∈ Q.modDom 0 i)
    (hn₁ : patch_eval hModel std C₁ w h₁ (G.basis i w hd) ≠ 0)
    (hn₂ : patch_eval hModel std C₂ w h₂ (G.basis i w hd) ≠ 0)
    (g : H1RootGermV1 Q 0 i (w,1)) :
    patch_eval hModel std C₁ w h₁ g / patch_eval hModel std C₁ w h₁ (G.basis i w hd) =
      patch_eval hModel std C₂ w h₂ g / patch_eval hModel std C₂ w h₂ (G.basis i w hd) := by
  let v : H1RootGermRepV1 Q 0 i (w,1) := ⟨C₁.phasePair.U,h1SymbolCone C₁.V,C₁.lift,
    ⟨h₁,one_ne_zero⟩,C₁.liftSection⟩
  have hv : (Quot.mk _ v : H1RootGermV1 Q 0 i (w,1)) = G.basis i w hd := hC₁ w h₁
  let m := patch_eval hModel std C₁ w h₁ g / patch_eval hModel std C₁ w h₁ (G.basis i w hd)
  have hm := h4c2_opModIsAnalytic_smul m v.rep.property
  let u : H1RootGermRepV1 Q 0 i (w,1) := ⟨v.U,v.W,v.lift,v.at_point,⟨_,hm⟩⟩
  have hE₁ := patch_eval_smul hModel std C₁ h₁ v m hm
  have hE₂ := patch_eval_smul hModel std C₂ h₂ v m hm
  rw [hv] at hE₁ hE₂
  have hSame : (Quot.mk _ u : H1RootGermV1 Q 0 i (w,1)) = g :=
    (patch_eval hModel std C₁ w h₁).injective (hE₁.trans (div_mul_cancel₀ _ hn₁))
  rw [hSame] at hE₂
  exact ((div_eq_iff hn₂).mpr hE₂).symm

private theorem p1p1_edge_continuous {σ τ : P1P1Chart} {p : (ℂ × ℂ) × ℂ}
    (h₁ : σ.1 ≠ τ.1 → p.1.1 ≠ 0) (h₂ : σ.2 ≠ τ.2 → p.1.2 ≠ 0) :
    ContinuousAt (fun z : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ z.1,z.2)) p := by
  refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ ?_) continuous_snd.continuousAt
  · have hc : ContinuousAt (fun z : (ℂ × ℂ) × ℂ => z.1.1) p :=
      (continuous_fst.comp continuous_fst).continuousAt
    by_cases h : σ.1 = τ.1
    · simpa only [p1FactorCoord,h,ite_true] using hc
    · simp only [p1FactorCoord,h,ite_false,ContinuousAt]
      exact Filter.Tendsto.inv₀ (f := fun z : (ℂ × ℂ) × ℂ => z.1.1) hc (h₁ h)
  · have hc : ContinuousAt (fun z : (ℂ × ℂ) × ℂ => z.1.2) p :=
      (continuous_snd.comp continuous_fst).continuousAt
    by_cases h : σ.2 = τ.2
    · simpa only [p1FactorCoord,h,ite_true] using hc
    · simp only [p1FactorCoord,h,ite_false,ContinuousAt]
      exact Filter.Tendsto.inv₀ (f := fun z : (ℂ × ℂ) × ℂ => z.1.2) hc (h₂ h)

private theorem shrink_module_edge {ι : Type} {Q : IndependentOperatorTuple ι} {i j : ι}
    {Wᵢ Wⱼ Zⱼ : Set ((ℂ × ℂ) × ℂ)} (H : OpModOvPair Q 0 i j Wⱼ Wᵢ)
    (hsub : Zⱼ ⊆ Wⱼ) (hOpen : IsOpen Zⱼ)
    (hConic : ∀ p ∈ Zⱼ, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Zⱼ)
    (q : ℂ × ℂ) (hᵢ : (q,(1 : ℂ)) ∈ Wᵢ)
    (hⱼ : (p1p1Coord (Q.modPatch i) (Q.modPatch j) q,(1 : ℂ)) ∈ Zⱼ) :
    ∃ Zᵢ ⊆ Wᵢ, (q,(1 : ℂ)) ∈ Zᵢ ∧ OpModOvPair Q 0 i j Zⱼ Zᵢ := by
  let Φ (z : (ℂ × ℂ) × ℂ) := (p1p1Coord (Q.modPatch i) (Q.modPatch j) z.1,z.2)
  let Zᵢ := Wᵢ ∩ Φ ⁻¹' Zⱼ
  have hCont : ContinuousOn Φ Wᵢ := fun p hp =>
    (p1p1_edge_continuous (H.2.2.2.2.2.1 hp).2.1 (H.2.2.2.2.2.1 hp).2.2.1).continuousWithinAt
  refine ⟨Zᵢ,inter_subset_left,⟨hᵢ,hⱼ⟩,hOpen,hConic,hsub.trans H.2.2.1,
    hCont.isOpen_inter_preimage H.2.2.2.1 hOpen,?_,
    inter_subset_left.trans H.2.2.2.2.2.1,fun p hp => hp.2⟩
  intro p hp
  obtain ⟨ht,hs⟩ := H.2.2.2.2.1 p hp.1
  exact ⟨ht,fun c hc => ⟨hs c hc,(hConic (Φ p) hp.2).2 c hc⟩⟩

private theorem read_square_map (e : ℂ ≃ₗ[ℂ] ℂ) (z : ℂ) :
    e z = z * e 1 := by
  simpa only [smul_eq_mul,mul_one] using e.map_smul z (1 : ℂ)

theorem S_h_1_fixed_geometric_root_to_angular_v1_v1
    (hModel : T_h_1_chosen_straightening_germ_model_v1) :
    T_h_1_fixed_geometric_root_to_angular_v1 := by
  classical
  intro ι Λ Q G
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hFamily,_⟩ := G.original
  obtain ⟨W,hWn,_,hStd,_,hRoot,_,_,_,hBase,_,hBaseTriple,_,_,_,_,_⟩ := hFamily
  have hW : (0 : MPt) ∈ W := mem_of_mem_nhds hWn
  let std := hStd 0 hW
  choose C hC using G.locally_lifted
  let eval (i : ι) (q : ℂ × ℂ) (hd : (q,(1 : ℂ)) ∈ Q.modDom 0 i) :=
    patch_eval hModel std (C i q hd) q (C i q hd).chosen.2.2.1
  have hd_eval i q hd : eval i q hd (G.basis i q hd) ≠ 0 :=
    patch_basis_nonzero hModel std G (C i q hd) (hC i q hd) _ hd
  let read (i : ι) (q : ℂ × ℂ) (v : H1RootGermV1 Q 0 i (q,1)) : ℂ :=
    if hd : (q,(1 : ℂ)) ∈ Q.modDom 0 i then eval i q hd v / eval i q hd (G.basis i q hd) else 0
  have hRead i q hd (v : H1RootGermV1 Q 0 i (q,1)) :
      read i q v = eval i q hd v / eval i q hd (G.basis i q hd) := dite_eq_left hd
  have hBasis i q hd : read i q (G.basis i q hd) = 1 := by
    rw [hRead i q hd, div_self (hd_eval i q hd)]
  have hBij i q (hd : (q,(1 : ℂ)) ∈ Q.modDom 0 i) : Function.Bijective (read i q) := by
    have hFun : read i q = fun v => eval i q hd v / eval i q hd (G.basis i q hd) := funext (hRead i q hd)
    rw [hFun]
    refine ⟨fun a b he => (eval i q hd).injective ((div_left_inj' (hd_eval i q hd)).mp he),?_⟩
    intro z
    refine ⟨(eval i q hd).symm (z * eval i q hd (G.basis i q hd)),?_⟩
    simp only [(eval i q hd).apply_symm_apply, mul_div_cancel_right₀ _ (hd_eval i q hd)]
  have hAdd i q (a b : H1RootGermRepV1 Q 0 i (q,1))
      (hab : opModIsAnalytic 0 a.W (opModAdd a.rep.val b.rep.val)) (hEq : b.W = a.W) :
      read i q (Quot.mk _ ⟨a.U,a.W,a.lift,a.at_point,⟨_,hab⟩⟩) =
        read i q (Quot.mk _ a) + read i q (Quot.mk _ b) := by
    have hd := a.lift.2.2.2.2.2.1 a.at_point
    simp only [hRead i q hd]
    rw [patch_eval_add hModel std _ _ a b hab hEq, add_div]
  have hSmul i q (v : H1RootGermRepV1 Q 0 i (q,1)) (m : ℂ)
      (hm : opModIsAnalytic 0 v.W (opModSmul m v.rep.val)) :
      read i q (Quot.mk _ ⟨v.U,v.W,v.lift,v.at_point,⟨_,hm⟩⟩) =
        m * read i q (Quot.mk _ v) := by
    have hd := v.lift.2.2.2.2.2.1 v.at_point
    simp only [hRead i q hd]
    rw [patch_eval_smul hModel std _ _ v m hm, mul_div_assoc]
  have hEqOn i (q : ℂ × ℂ) {c : ℂ × ℂ} (C' : H1FixedRootFramePatchV1 Q i c)
      (hC' : ∀ (v : ℂ × ℂ) (hv : (![v.1,v.2] : H3ModQ) ∈ C'.V),
        h1FixedAnchorGermV1 C'.lift v hv C'.liftSection =
          G.basis i v (C'.lift.2.2.2.2.2.1 ⟨hv,one_ne_zero⟩))
      (hq : (![q.1,q.2] : H3ModQ) ∈ C'.V) (v : H1RootGermRepV1 Q 0 i (q,1)) :
      read i q (Quot.mk _ v) =
        opModPrincipal 0 (C'.standard v.rep.val) q 1 /
          opModPrincipal 0 (C'.standard C'.liftSection.val) q 1 := by
    have hd := v.lift.2.2.2.2.2.1 v.at_point
    rw [hRead i q hd]
    have he := patch_normalized_eq hModel std G (C i q hd) C' (hC i q hd)
      (C i q hd).chosen.2.2.1 hq hd (hd_eval i q hd)
      (patch_basis_nonzero hModel std G C' hC' hq hd) (Quot.mk _ v)
    rw [he,← hC' q hq]
    unfold h1FixedAnchorGermV1
    rw [patch_eval_rep,patch_eval_rep]
  let square (i : ι) (w : H3ModQ) := G.relativeSquare i w 1
  let base (i : ι) := Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)
  refine ⟨{ original := G.original
            read := read
            read_bijective := hBij
            read_add := fun i q a b ha hw _ => hAdd i q a b ha hw
            read_smul := hSmul
            read_holomorphic := ?_
            angular_transition := ?_
            squareCoord := square
            square_local := fun i p hp => ⟨(G.relativeSquare i (h1ProjectiveAngleV1 p)).map_ne_zero_iff.mpr one_ne_zero,
              G.relativeSquare_analytic i p hp⟩
            square_transition := ?_
            baseFrame := base
            baseFrame_ne := fun i => mul_ne_zero ((hBase G.baseChart i).2 0 hW) (Units.ne_zero _)
            baseFrame_transition := ?_ }, hBasis, fun _ _ => rfl, fun _ => rfl⟩
  · intro i U V L v
    let f (w : H3ModQ) : ℂ := if hw : (![w 0,w 1] : H3ModQ) ∈ V then
      read i (w 0,w 1) (h1FixedAnchorGermV1 L (w 0,w 1) hw v) else 0
    refine ⟨f,?_,fun w hw => dite_eq_left hw⟩
    intro w hw
    let q : ℂ × ℂ := (w 0,w 1)
    have hw' : (![q.1,q.2] : H3ModQ) ∈ V := angle_eta w ▸ hw
    have hd := L.2.2.2.2.2.1 (show (q,(1 : ℂ)) ∈ h1SymbolCone V from ⟨hw',one_ne_zero⟩)
    let C' := C i q hd
    let B := C'.V ∩ V
    have hBw : w ∈ B := ⟨by simpa only [q,angle_eta] using C'.chosen.2.2.1,hw⟩
    have hVeq : angleOf (h1SymbolCone V) = V := by
      ext y
      change ((![y 0,y 1] : H3ModQ) ∈ V ∧ (1 : ℂ) ≠ 0) ↔ y ∈ V
      rw [angle_eta y]
      exact and_iff_left one_ne_zero
    have hVo := isOpen_angleOf L.2.2.2.1
    rw [hVeq] at hVo
    have hBo : IsOpen B := C'.chosen.1.inter hVo
    have hv := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBo) (cone_conic B)
      (show h1SymbolCone B ⊆ h1SymbolCone V from fun _ hp => ⟨hp.1.2,hp.2⟩) v.property
    have hv' := (patch_laws C' std B hBo inter_subset_left).2.2 0 v.val hv
    have hg' := (patch_laws C' std C'.V C'.chosen.1 Subset.rfl).2.2 _
      C'.liftSection.val C'.liftSection.property
    have hMap : AnalyticAt ℂ (fun u : H3ModQ => (u,(1 : ℂ))) w :=
      analyticAt_id.prod analyticAt_const
    have hNum := ((hv'.2.2.2.2.1 0).1 (w,1) (show (w,(1 : ℂ)) ∈ opModToH3Set (h1SymbolCone B) from
      ⟨angle_eta w ▸ hBw,one_ne_zero⟩)).comp (f := fun u : H3ModQ => (u,(1 : ℂ))) (x := w) hMap
    have hDen := ((hg'.2.2.2.2.1 0).1 (w,1) (show (w,(1 : ℂ)) ∈ opModToH3Set (h1SymbolCone C'.V) from
      ⟨angle_eta w ▸ hBw.1,one_ne_zero⟩)).comp (f := fun u : H3ModQ => (u,(1 : ℂ))) (x := w) hMap
    have hAn := hNum.div hDen (C'.section_unit w hBw.1)
    refine hAn.congr ?_
    filter_upwards [hBo.mem_nhds hBw] with y hy
    have hy' : (![y 0,y 1] : H3ModQ) ∈ V := angle_eta y ▸ hy.2
    unfold f
    rw [dite_eq_left hy']
    exact (hEqOn i (y 0,y 1) C' (hC i q hd) (angle_eta y ▸ hy.1)
      ⟨U,h1SymbolCone V,L,⟨hy',one_ne_zero⟩,v⟩).symm
  · intro i j Uᵢ Uⱼ Wᵢ Wⱼ Lᵢ Lⱼ H q
    dsimp only
    intro hᵢ hⱼ v hv
    let q' := p1p1Coord (Q.modPatch i) (Q.modPatch j) q
    let r := Q.rootTrans i j 0 (Q.modPatch i).1 (Q.modPatch i).2 q
    have hdⱼ : (q',(1 : ℂ)) ∈ Q.modDom 0 j := Lⱼ.2.2.2.2.2.1 hⱼ
    have hdᵢ : (q,(1 : ℂ)) ∈ Q.modDom 0 i := Lᵢ.2.2.2.2.2.1 hᵢ
    let Cs := C j q' hdⱼ
    let Ct := C i q hdᵢ
    let Zⱼ := h1SymbolCone Cs.V ∩ Wⱼ
    have hZo : IsOpen Zⱼ := (h4c2_isOpen_opCone Cs.chosen.1).inter H.1
    have hZc : ∀ p ∈ Zⱼ, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ Zⱼ :=
      fun p hp => ⟨hp.1.2, fun c hc => ⟨(cone_conic Cs.V p hp.1).2 c hc,(H.2.1 p hp.2).2 c hc⟩⟩
    have hq' : (q',(1 : ℂ)) ∈ Zⱼ := ⟨⟨Cs.chosen.2.2.1,one_ne_zero⟩,hⱼ⟩
    obtain ⟨Zᵢ,hIZ,hi,HZ⟩ := shrink_module_edge H inter_subset_right hZo hZc q hᵢ hq'
    let mL := lift_restrict Lⱼ hZo hZc (show Zⱼ ⊆ Wⱼ from inter_subset_right)
    let sL := lift_restrict Cs.lift hZo hZc (show Zⱼ ⊆ h1SymbolCone Cs.V from inter_subset_left)
    let tL := lift_restrict Lᵢ HZ.2.2.2.1 HZ.2.2.2.2.1 hIZ
    let s : H1RootGermRepV1 Q 0 j (q',1) :=
      ⟨Cs.phasePair.U,Zⱼ,sL,hq',⟨Cs.liftSection.val,
        h4c2_opModIsAnalytic_mono hZo hZc inter_subset_left Cs.liftSection.property⟩⟩
    let t : H1RootGermRepV1 Q 0 i (q,1) :=
      ⟨Ct.phasePair.U,h1SymbolCone Ct.V,Ct.lift,⟨Ct.chosen.2.2.1,one_ne_zero⟩,Ct.liftSection⟩
    let v₀ : H1RootGermRepV1 Q 0 j (q',1) := ⟨Uⱼ,Wⱼ,Lⱼ,hⱼ,v⟩
    let v₁ : H1RootGermRepV1 Q 0 j (q',1) :=
      ⟨Uⱼ,Zⱼ,mL,hq',⟨v.val,h4c2_opModIsAnalytic_mono hZo hZc inter_subset_right v.property⟩⟩
    have hrV : (Quot.mk _ v₀ : H1RootGermV1 Q 0 j (q',1)) = Quot.mk _ v₁ :=
      germ_restrict v₀ mL hq' inter_subset_right v₁.rep.property
    have hs : (Quot.mk _ s : H1RootGermV1 Q 0 j (q',1)) = G.basis j q' hdⱼ := by
      rw [← germ_restrict (v := ⟨Cs.phasePair.U,h1SymbolCone Cs.V,Cs.lift,
        ⟨Cs.chosen.2.2.1,one_ne_zero⟩,Cs.liftSection⟩) sL hq' inter_subset_left s.rep.property]
      exact hC j q' hdⱼ q' Cs.chosen.2.2.1
    have ht : (Quot.mk _ t : H1RootGermV1 Q 0 i (q,1)) = G.basis i q hdᵢ :=
      hC i q hdᵢ q Ct.chosen.2.2.1
    let M (a : H1SymbolSection Zⱼ) : H1RootGermRepV1 Q 0 i (q,1) :=
      ⟨Uᵢ,Zᵢ,tL,hi,⟨Q.tauMod 0 i j a.val,
        (std.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Zⱼ Zᵢ HZ).2.2.2 0 a.val a.property⟩⟩
    have hLaws := std.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Zⱼ Zᵢ HZ
    have hDesc (a : H1RootGermRepV1 Q 0 j (q',1)) (ha : a.W = Zⱼ)
        (he : (Quot.mk _ a : H1RootGermV1 Q 0 j (q',1)) = G.basis j q' hdⱼ) :
        read i q (Quot.mk _ (M ⟨a.rep.val,ha ▸ a.rep.property⟩)) = r := by
      have hz := G.edge_on_frame i j q a t Uᵢ Zᵢ tL hi (ha.symm ▸ HZ) he ht
        (M ⟨a.rep.val,ha ▸ a.rep.property⟩).rep.property
        (h4c2_opModIsAnalytic_smul r t.rep.property)
      change (Quot.mk _ (M ⟨a.rep.val,ha ▸ a.rep.property⟩) : H1RootGermV1 Q 0 i (q,1)) = _ at hz
      rw [hz,hSmul i q t,ht,hBasis i q hdᵢ,mul_one]
    let m := read j q' (Quot.mk _ v₁)
    let c := 1 - m
    let e : H1RootGermRepV1 Q 0 j (q',1) :=
      ⟨s.U,Zⱼ,sL,hq',⟨_,h4c2_opModIsAnalytic_smul c s.rep.property⟩⟩
    let u : H1RootGermRepV1 Q 0 j (q',1) :=
      ⟨v₁.U,Zⱼ,mL,hq',⟨_,rp_analytic_add v₁.rep.property e.rep.property⟩⟩
    have he : read j q' (Quot.mk _ e) = c := by
      change read j q' (Quot.mk _ ⟨s.U,s.W,s.lift,s.at_point,⟨opModSmul c s.rep.val,_⟩⟩) = c
      rw [hSmul j q' s,hs,hBasis j q' hdⱼ,mul_one]
    have hu : (Quot.mk _ u : H1RootGermV1 Q 0 j (q',1)) = G.basis j q' hdⱼ := by
      apply (hBij j q' hdⱼ).1
      change read j q' (Quot.mk _ ⟨v₁.U,v₁.W,v₁.lift,v₁.at_point,⟨opModAdd v₁.rep.val e.rep.val,_⟩⟩) =
        read j q' (G.basis j q' hdⱼ)
      rw [hAdd j q' v₁ e _ rfl,he,hBasis j q' hdⱼ]
      change m + (1 - m) = 1
      ring
    have hS := hDesc s rfl hs
    have hU := hDesc u rfl hu
    let w : H1RootGermRepV1 Q 0 i (q,1) :=
      ⟨Uᵢ,Zᵢ,tL,hi,⟨opModSmul c (M s.rep).rep.val,
        h4c2_opModIsAnalytic_smul c (M s.rep).rep.property⟩⟩
    have hEqE : (Quot.mk _ (M e.rep) : H1RootGermV1 Q 0 i (q,1)) = Quot.mk _ w :=
      germ_same_restriction (M e.rep) tL hi Subset.rfl w.rep
        (hLaws.2.2.1 0 c s.rep.val s.rep.property)
    let z : H1RootGermRepV1 Q 0 i (q,1) :=
      ⟨Uᵢ,Zᵢ,tL,hi,⟨opModAdd (M v₁.rep).rep.val (M e.rep).rep.val,
        rp_analytic_add (M v₁.rep).rep.property (M e.rep).rep.property⟩⟩
    have hEqU : (Quot.mk _ (M u.rep) : H1RootGermV1 Q 0 i (q,1)) = Quot.mk _ z :=
      germ_same_restriction (M u.rep) tL hi Subset.rfl z.rep
        (hLaws.2.1 0 v₁.rep.val e.rep.val v₁.rep.property e.rep.property)
    change read i q (Quot.mk _ (M u.rep)) = r at hU
    change read i q (Quot.mk _ (M s.rep)) = r at hS
    rw [hEqU] at hU
    change read i q (Quot.mk _ ⟨Uᵢ,Zᵢ,tL,hi,⟨opModAdd (M v₁.rep).rep.val (M e.rep).rep.val,_⟩⟩) = r at hU
    rw [hAdd i q (M v₁.rep) (M e.rep) _ rfl,hEqE] at hU
    change read i q (Quot.mk _ (M v₁.rep)) +
      read i q (Quot.mk _ ⟨Uᵢ,Zᵢ,tL,hi,⟨opModSmul c (M s.rep).rep.val,_⟩⟩) = r at hU
    rw [hSmul i q (M s.rep),hS] at hU
    have hk : read i q (Quot.mk _ (M v₁.rep)) = r * m := by
      calc
        read i q (Quot.mk _ (M v₁.rep)) = r - c * r := eq_sub_of_add_eq hU
        _ = r * m := by dsimp [c]; ring
    let vᵢ : H1RootGermRepV1 Q 0 i (q,1) := ⟨Uᵢ,Wᵢ,Lᵢ,hᵢ,⟨_,hv⟩⟩
    have hRᵢ : (Quot.mk _ vᵢ : H1RootGermV1 Q 0 i (q,1)) = Quot.mk _ (M v₁.rep) :=
      germ_restrict vᵢ tL hi hIZ (M v₁.rep).rep.property
    change read i q (Quot.mk _ vᵢ) = r * read j q' (Quot.mk _ v₀)
    rw [hRᵢ,hrV]
    exact hk
  · intro i j p hp
    have hsq := (hRoot i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW p.1 hp.2.2.2.1
      hp.2.2.2.2.1).2.2.1
    have h := G.relativeSquare_map i j p hp (1 : ℂ)
    simp only [mul_one,one_pow] at h
    rw [read_square_map,hsq] at h
    exact h
  · intro i j
    change Q.baseCanonFactor i j 0 * (Q.baseCanonFactor G.baseChart i 0 * _) = _
    rw [mul_left_comm,← mul_assoc,hBaseTriple G.baseChart i j 0 hW]

end ProjectiveTwistorEinsteinGerms.Cards

end
