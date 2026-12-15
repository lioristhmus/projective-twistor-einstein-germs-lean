module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_standard_module_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_module_symbol_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Basic cone, tube and filtered section operations, as in the local H.4
-- intertwiner for the conjugate family. Here both charts are complex.
private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)


private abbrev MSet := Set ((ℂ × ℂ) × ℂ)
private abbrev MMap := OpModSec → OpModSec
private abbrev OMap := F1ZSym → F1ZSym
private abbrev Act := F1ZSym → OpModSec → OpModSec

private def linOn (X Y : MSet) (f : MMap) : Prop :=
  (∀ d v w, opModIsAnalytic d X v → opModIsAnalytic d X w →
    opModEqOn X v w → opModEqOn Y (f v) (f w)) ∧
  (∀ d v w, opModIsAnalytic d X v → opModIsAnalytic d X w →
    opModEqOn Y (f (opModAdd v w)) (opModAdd (f v) (f w))) ∧
  (∀ d a v, opModIsAnalytic d X v →
    opModEqOn Y (f (opModSmul a v)) (opModSmul a (f v))) ∧
  (∀ d v, opModIsAnalytic d X v → opModIsAnalytic d Y (f v))

private def acts (U : Set F1PhasePt) (X : MSet) (a : Act) : Prop :=
  ∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d X v →
    opModIsAnalytic (m+d) X (a P v)

private def sends (U V : Set F1PhasePt) (A : OMap) : Prop :=
  ∀ m P, f1ZIsAnalytic m U P → f1ZIsAnalytic m V (A P)

private theorem linComp {X Y Z : MSet} {f g : MMap}
    (hf : linOn X Y f) (hg : linOn Y Z g) : linOn X Z (fun v => g (f v)) := by
  have af := hf.2.2.2
  refine ⟨fun d v w hv hw h => hg.1 d _ _ (af d _ hv) (af d _ hw) (hf.1 d v w hv hw h),
    ?_, ?_, fun d v hv => hg.2.2.2 d _ (af d v hv)⟩
  · intro d v w hv hw
    have e := hg.1 d _ _ (af d _ (opModAdd_analytic hv hw))
      (opModAdd_analytic (af d _ hv) (af d _ hw)) (hf.2.1 d v w hv hw)
    exact fun k pt hpt => (e k pt hpt).trans (hg.2.1 d _ _ (af d _ hv) (af d _ hw) k pt hpt)
  · intro d a v hv
    have e := hg.1 d _ _ (af d _ (opModSmul_analytic a hv))
      (opModSmul_analytic a (af d _ hv)) (hf.2.2.1 d a v hv)
    exact fun k pt hpt => (e k pt hpt).trans (hg.2.2.1 d a _ (af d _ hv) k pt hpt)

private theorem semiComp {X Y Z : MSet} {U V : Set F1PhasePt}
    {a b c : Act} {f g : MMap} {A B : OMap}
    (ha : acts U X a) (hb : acts V Y b) (hA : sends U V A)
    (hf : h4IsOpModSemiOn U X Y a b A f) (hg : h4IsOpModSemiOn V Y Z b c B g) :
    h4IsOpModSemiOn U X Z a c (fun P => B (A P)) (fun v => g (f v)) := by
  have h := linComp (f:=f) (g:=g) (X:=X) (Y:=Y) (Z:=Z)
    ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1⟩ ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1⟩
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro m d P v hP hv
  have hQ := hA m P hP
  have hw := hf.2.2.2.1 d _ hv
  have h1 := hg.1 (m+d) _ _ (hf.2.2.2.1 _ _ (ha m d P v hP hv))
    (hb m d _ _ hQ hw) (hf.2.2.2.2 m d P v hP hv)
  exact fun k pt ht => (h1 k pt ht).trans (hg.2.2.2.2 m d _ _ hQ hw k pt ht)

-- U is the symbol source of f. V is the source of the reverse map.
-- The operator cancellation and action comparison may use a smaller
-- cone W inside V, as long as it still lifts the whole module domain Y.
private theorem semiBack {X Y : MSet} {U V W : Set F1PhasePt}
    {a b : Act} {f g : MMap} {A B : OMap}
    (ha : acts U X a) (hb : acts V Y b) (hA : sends U W A) (hB : sends V U B)
    (hAB : ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (A (B P)) P)
    (hcon : ∀ m d P Q v w, f1ZIsAnalytic m W P → f1ZIsAnalytic m V Q →
      opModIsAnalytic d Y v → opModIsAnalytic d Y w → f1ZEqOn W P Q →
      opModEqOn Y v w → opModEqOn Y (b P v) (b Q w))
    (hf : h4IsOpModSemiOn U X Y a b A f) (hg : linOn Y X g)
    (hL : ∀ d v, opModIsAnalytic d X v → opModEqOn X (g (f v)) v)
    (hR : ∀ d w, opModIsAnalytic d Y w → opModEqOn Y (f (g w)) w) :
    h4IsOpModSemiOn V Y X b a B g := by
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  intro m d P w hP hw
  have hQ := hB m P hP
  have hv := hg.2.2.2 d _ hw
  have h1 := hf.2.2.2.2 m d _ _ hQ hv
  have h2 := hcon m d _ _ _ _ (hA m _ hQ) hP (hf.2.2.2.1 _ _ hv) hw (hAB _ _ hP) (hR d w hw)
  have h3 := ha m d _ _ hQ hv
  have h4 := hg.1 (m+d) _ _ (hb _ _ _ _ hP hw) (hf.2.2.2.1 _ _ h3)
    (fun k pt ht => ((h1 k pt ht).trans (h2 k pt ht)).symm)
  exact fun k pt ht => (h4 k pt ht).trans (hL _ _ h3 k pt ht)

private theorem coneMono {X Y : Set H3ModQ} (h : X ⊆ Y) : h1SymbolCone X ⊆ h1SymbolCone Y :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private theorem modRestrict (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
    opModIsAnalytic d (h1SymbolCone X) v := by
  have hg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open ho) h1SymbolCone_conic
  have hm : opModToH3Set (h1SymbolCone X) ⊆ opModToH3Set (h1SymbolCone Y) :=
    fun _ hx => coneMono hs hx
  exact ⟨fun k hk p hp => hv.1 k hk p (coneMono hs hp), hg.2.1,hg.2.2.1,hg.2.2.2.1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hm, fun p hp => (hv.2.2.2.2.1 r).2 p (hm hp)⟩,
    fun K hk hK => hv.2.2.2.2.2 K hk (hK.trans hm)⟩

private theorem semiRestrict (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X Y : Set H3ModQ} {Z : MSet} {U : Set F1PhasePt} {a b : Act} {f : MMap} {A : OMap}
    (ho : IsOpen X) (hs : X ⊆ Y) (hf : h4IsOpModSemiOn U (h1SymbolCone X) Z a b A f) :
    h4IsOpModSemiOn U (h1SymbolCone Y) Z a b A f := by
  refine ⟨fun d v w hv hw e => hf.1 d v w (modRestrict h ho hs hv) (modRestrict h ho hs hw)
    (fun k p hp => e k p (coneMono hs hp)), ?_,?_,?_,?_⟩
  · exact fun d v w hv hw => hf.2.1 d v w (modRestrict h ho hs hv) (modRestrict h ho hs hw)
  · exact fun d c v hv => hf.2.2.1 d c v (modRestrict h ho hs hv)
  · exact fun d v hv => hf.2.2.2.1 d v (modRestrict h ho hs hv)
  · exact fun m d P v hP hv => hf.2.2.2.2 m d P v hP (modRestrict h ho hs hv)

private theorem invLin {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    (h : OpIsLocallyStandardModuleAtV2 O x) {X Y : MSet}
    (hxy : OpModOvPair O x i j X Y) (hyx : OpModOvPair O x j i Y X)
    {g : MMap} (hg : ∀ l w, opModIsAnalytic l Y w →
      opModIsAnalytic l X (g w) ∧ opModEqOn Y (O.tauMod x i j (g w)) w) :
    let f := O.tauMod x i j
    linOn Y X g ∧
    (∀ l v, opModIsAnalytic l X v → opModEqOn X (g (f v)) v) ∧
    ∀ l w v, opModIsAnalytic l Y w → opModIsAnalytic l X v → opModEqOn Y (f v) w →
      opModEqOn X (g w) v := by
  intro f
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,hInv,_⟩ := h
  obtain ⟨b,hb⟩ := hInv i j
  obtain ⟨hc,ha,hs,_,hl,_⟩ := hb X Y hxy hyx
  have unique (l) (w v) (hw : opModIsAnalytic l Y w) (hv : opModIsAnalytic l X v)
      (e : opModEqOn Y (f v) w) : opModEqOn X (b w) v := by
    have e' := hc l _ _ ((hF i j X Y hxy).2.2.2 l v hv) hw e
    exact fun k p hp => (e' k p hp).symm.trans (hl l _ hv k p hp)
  have eq (l) (w) (hw : opModIsAnalytic l Y w) : opModEqOn X (b w) (g w) :=
    unique l w _ hw (hg l w hw).1 (hg l w hw).2
  have readOff (l) (w v) (hw : opModIsAnalytic l Y w) (hv : opModIsAnalytic l X v)
      (e : opModEqOn Y (f v) w) : opModEqOn X (g w) v :=
    fun k p hp => (eq _ _ hw k p hp).symm.trans (unique l _ _ hw hv e k p hp)
  refine ⟨⟨?_,?_,?_,fun l w hw => (hg l w hw).1⟩,?_,readOff⟩
  · intro l w v hw hv e k p hp
    exact (eq _ _ hw k p hp).symm.trans ((hc _ _ _ hw hv e k p hp).trans (eq _ _ hv k p hp))
  · intro l w v hw hv k p hp
    exact (eq _ _ (opModAdd_analytic hw hv) k p hp).symm.trans
      ((ha _ _ _ hw hv k p hp).trans (congrArg₂ (· + ·) (eq _ _ hw k p hp) (eq _ _ hv k p hp)))
  · intro l a w hw k p hp
    exact (eq _ _ (opModSmul_analytic a hw) k p hp).symm.trans
      ((hs _ _ _ hw k p hp).trans (congrArg (a * ·) (eq _ _ hw k p hp)))
  · exact fun l v hv => readOff _ _ _ ((hF _ _ _ _ hxy).2.2.2 _ _ hv) hv (fun _ _ _ => rfl)

private theorem pairSub {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {σ τ : P1P1Chart} {W Z V1 V2 : Set H3ModQ}
    (h : OpModOvPair O x i j (h1SymbolCone Z) (h1SymbolCone W))
    (hi : O.modPatch i = σ) (hj : O.modPatch j = τ)
    (ho1 : IsOpen V1) (hs1 : V1 ⊆ Z) (ho2 : IsOpen V2) (hs2 : V2 ⊆ W)
    (hm : MapsTo (h912OldAngleV1 σ τ) V2 V1) :
    OpModOvPair O x i j (h1SymbolCone V1) (h1SymbolCone V2) := by
  refine ⟨h1SymbolCone_open ho1,h1SymbolCone_conic,(coneMono hs1).trans h.2.2.1,
    h1SymbolCone_open ho2,h1SymbolCone_conic,(coneMono hs2).trans h.2.2.2.2.2.1,?_⟩
  intro p hp
  rw [hi,hj]
  exact ⟨hm hp.1,hp.2⟩

private theorem oldSemi {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {U V : Set F1PhasePt} {X Y : MSet}
    (h : OpIsLocallyStandardModuleAtV2 O x) (hxy : OpModOvPair O x i j X Y)
    (hu : OpModDomLiftsInto O x j U X) (hv : OpModDomLiftsInto O x i V Y)
    (hsub : V ⊆ O.OOp i j)
    (hm : MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) V U) :
    h4IsOpModSemiOn U X Y (O.modAct x j) (O.modAct x i) (O.phiOp i j) (O.tauMod x i j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_,hsemi,_⟩ := h
  obtain ⟨h1,h2,h3,h4⟩ := hF _ _ _ _ hxy
  exact ⟨h1,h2,h3,h4,hsemi i j U V X Y hxy hu hv hsub hm⟩

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}

private theorem chartLin (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    let W := h1SymbolCone V1
    linOn W W (I.iso p) ∧ linOn W W (I.isoInv p) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (I.isoInv p (I.iso p v)) v) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (I.iso p (I.isoInv p v)) v) ∧
    ∀ (A : Set F1PhasePt) (z h : ℝ), 0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen A → f1IsConic A → A ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c) →
      MapsTo (I.phi p) (h3Tube V1 z h) A →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m A P → opModIsAnalytic d W v →
        opModEqOn W (I.iso p ((O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c) P v))
          (opStdModAct m d (I.straight p P) (I.iso p v)) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  obtain ⟨he,ha,hm,hv,hi,hact⟩ := hl
  exact ⟨⟨fun d v w h1 h2 e => (he d v w h1 h2 e).1,
           fun d v w h1 h2 => (ha d v w h1 h2).1,
           fun d t v h => (hm d t v h).1,fun d v h => (hv d v h).1⟩,
         ⟨fun d v w h1 h2 e => (he d v w h1 h2 e).2,
           fun d v w h1 h2 => (ha d v w h1 h2).2,
           fun d t v h => (hm d t v h).2,fun d v h => (hv d v h).2⟩,
         fun d v h => (hi d v h).1,fun d v h => (hi d v h).2,hact⟩

-- At an axis point, one nonzero scale suffices by conicity.
private theorem chartLift (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {A : Set F1PhasePt} (ha : IsOpen A) (hc : f1IsConic A) (hu : A ⊆ I.U_rev)
    (hm : ∀ z ∈ V1, I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ A) :
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A (h1SymbolCone V1) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have h := I.chosen p hp
  have hd : h1SymbolCone V1 ⊆ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) :=
    fun pt hpt => by simpa using h.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hpt.1) pt.2 hpt.2
  refine ⟨ha,hc,hu.trans (I.rev_op p hp),h1SymbolCone_open ho,h1SymbolCone_conic,hd,?_⟩
  intro pt hpt
  have hmem : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈
      h3Tube (Metric.ball q I.rV) I.rZ I.rTh ∩ h3Lambda0Set :=
    ⟨h3Tube_lam0_mem (hs hpt.1) I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨t,ht,he⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hmem' := hm _ hpt.1
  rw [he] at hmem'
  have hs' := hc _ hmem' (pt.2 / t) (div_ne_zero hpt.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hs'
  exact ⟨((hstd.2.1 _ _ _).mp (hd hpt)).2,hs'⟩

private theorem chartSemi (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {z t : ℝ} (hz : 0 < z) (hz' : z ≤ I.rZ) (ht : 0 < t) (ht' : t ≤ I.rTh) :
    let S := h3Tube V1 z t
    let A := I.U_rev ∩ I.phiInv p ⁻¹' S
    let W := h1SymbolCone V1
    let b := (O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c)
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A W ∧
    MapsTo (I.phi p) S A ∧
    acts S W h4GermStdModAct ∧ acts A W b ∧ sends S A (I.straightInv p) ∧
    h4IsOpModSemiOn A W W b h4GermStdModAct (I.straight p) (I.iso p) ∧
    h4IsOpModSemiOn S W W h4GermStdModAct b (I.straightInv p) (I.isoInv p) := by
  intro S A W b
  obtain ⟨P,hU,_,R,hR⟩ := I.inverse p hp _ z t ho hs hz hz' ht ht'
  have he : P.U = A := hU
  have ha : IsOpen A := he ▸ P.open_U
  have hc : f1IsConic A := he ▸ P.conic_U
  have hm : MapsTo (I.phi p) S A := he ▸ P.into_U
  have lift := chartLift I hp ho hs ha hc (fun _ hx => hx.1)
    (fun _ hx => hm (h3Tube_lam0_mem hx hz ht one_ne_zero))
  have std := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have act : acts A W b := fun m d a v => std.2.2.2.2.2.1 _ _ _ m d a v lift
  have so := h3Tube_open ho z t
  have sc := h3Tube_conic V1 z t
  have germ := h.2.2.1 S W so sc (h1SymbolCone_open ho) h1SymbolCone_conic
    (fun _ hx => h3Tube_lam0_mem hx.1 hz ht hx.2)
  have fwd : sends A S (I.straight p) := by
    rw [← he]
    exact fun m a h' => ((R.forward _ _ P.open_U P.conic_U Subset.rfl so sc Subset.rfl
      P.into_U).2.2.2.2.1 m a h').1
  have rev : sends S A (I.straightInv p) := by
    rw [← he,← hR]
    exact fun m a h' => ((R.backward _ _ so sc Subset.rfl P.open_U P.conic_U Subset.rfl
      P.into_tube).2.2.2.2.1 m a h').1
  have cancel : ∀ m a, f1ZIsAnalytic m S a → f1ZEqOn S (I.straight p (I.straightInv p a)) a := by
    rw [← hR]
    exact R.right_inv S so sc Subset.rfl
  obtain ⟨l,r,hl,hr,hh⟩ := chartLin I hp ho hs
  have front : h4IsOpModSemiOn A W W b h4GermStdModAct (I.straight p) (I.iso p) := by
    refine ⟨l.1,l.2.1,l.2.2.1,l.2.2.2,?_⟩
    intro m d a v hv hw
    have e := hh A z t hz hz' ht ht' ha hc lift.2.2.1 hm m d a v hv hw
    have e' := h.1.2.2 V1 z t W m d _ _ ho hz ht (h1SymbolCone_open ho)
      (fun _ hx => ⟨hx.2,hx.1⟩) (fwd _ _ hv) (l.2.2.2 _ _ hw)
    exact fun n u hu => (e n u hu).trans (e' n u hu).symm
  exact ⟨lift,hm,germ.2.1,act,rev,front,semiBack act germ.2.1 fwd rev cancel germ.1 front r hl hr⟩

end

-- Restrict the old target phase to the preimage of the source tube.
-- Only this intersection needs the forward-after-reverse identity.
private theorem oldBack (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E → IndependentOperatorTuple ι} {p : E} {x : MPt} {i j : ι}
    {B : Set E} {P U V W Z Y : Set F1PhasePt} {A' : E → OMap}
    {D C : MSet} {g : MMap}
    (hobj : OpIsLocallyStandardModuleAtV2 (Q p) x)
    (e : h912InverseEdgeV1 B P U V W (h912OldPhaseV1 Q i j)
      (h912OldPhaseV1 Q j i) (h912OldOpV1 Q i j) A')
    (hp : p ∈ B) (hu : U ⊆ (Q p).OOp i j)
    (hz : Z ⊆ V) (hy : Y ⊆ W)
    (hZ : OpModDomLiftsInto (Q p) x j Z D)
    (hY : OpModDomLiftsInto (Q p) x i Y C)
    (hX : OpModDomLiftsInto (Q p) x i (Y ∩ h912OldPhaseV1 Q i j p ⁻¹' Z) C)
    (hm : MapsTo (h912OldPhaseV1 Q j i p) Z Y)
    (hxy : OpModOvPair (Q p) x i j D C) (hyx : OpModOvPair (Q p) x j i C D)
    (hg : ∀ l w, opModIsAnalytic l C w →
      opModIsAnalytic l D (g w) ∧ opModEqOn C ((Q p).tauMod x i j (g w)) w) :
    h4IsOpModSemiOn Y C D ((Q p).modAct x i) ((Q p).modAct x j) (A' p) g := by
  let X := Y ∩ h912OldPhaseV1 Q i j p ⁻¹' Z
  have yU := hy.trans e.innerSub
  have xW : X ⊆ W := fun _ hx => hy hx.1
  have xZ : MapsTo (h912OldPhaseV1 Q i j p) X Z := fun _ hx => hx.2
  have zP := hz.trans e.revSub
  have sub : X ⊆ Y := fun _ hx => hx.1
  have f := oldSemi hobj hxy hZ hX (xW.trans (e.innerSub.trans hu)) xZ
  have fwd : sends Z X ((Q p).phiOp i j) := fun m a ha =>
    ((e.fwd.sheaf p hp Z X hZ.1 hZ.2.1 zP hX.1 hX.2.1 (sub.trans yU) xZ).2.2.2.2.1 m a ha).1
  have rev : sends Y Z (A' p) := fun m a ha =>
    ((e.rev.sheaf p hp Y Z hY.1 hY.2.1 yU hZ.1 hZ.2.1 hz hm).2.2.2.2.1 m a ha).1
  have cancel := e.cancelTgt p hp Y Z X hY.1 hY.2.1 yU hZ.1 hZ.2.1 hz
    hX.1 hX.2.1 xW sub hm xZ
  obtain ⟨lg,hl,_⟩ := invLin hobj hxy hyx hg
  have actZ : acts Z D ((Q p).modAct x j) := fun m d a w => hobj.2.2.2.2.2.1 j _ _ m d a w hZ
  have actY : acts Y C ((Q p).modAct x i) := fun m d a w => hobj.2.2.2.2.2.1 i _ _ m d a w hY
  refine semiBack actZ actY fwd rev cancel ?_ f lg hl (fun d w hw => (hg d w hw).2)
  intro m d a b v w ha hb
  have hb' := h.2.2.2.2.2.2.2.2.2.2.1 m Y X b hX.1 hX.2.1 sub hb
  exact hobj.2.2.2.2.1 i X C m d a b v w hX ha hb'

private theorem opposite {X Y : MSet} {i i' j j' f g : MMap}
    (hi : linOn Y Y i) (hi' : linOn Y Y i') (hj : linOn X X j) (hj' : linOn X X j')
    (li : ∀ d w, opModIsAnalytic d Y w → opModEqOn Y (i' (i w)) w)
    (lj : ∀ d v, opModIsAnalytic d X v → opModEqOn X (j' (j v)) v)
    (rj : ∀ d v, opModIsAnalytic d X v → opModEqOn X (j (j' v)) v)
    (hf : linOn X Y f) (hg : linOn Y X g)
    (hl : ∀ d v, opModIsAnalytic d X v → opModEqOn X (g (f v)) v) :
    (∀ d v, opModIsAnalytic d X v → opModEqOn Y (i (f (j' (j v)))) (i (f v))) ∧
    ∀ d v, opModIsAnalytic d X v → opModEqOn X (j (g (i' (i (f (j' v)))))) v := by
  have hfi := linComp hf hi
  have hgj := linComp hg hj
  refine ⟨fun d v hv => hfi.1 d _ _ (hj'.2.2.2 d _ (hj.2.2.2 d _ hv)) hv (lj d v hv),?_⟩
  intro d v hv
  have h1 := hj'.2.2.2 d _ hv
  have h2 := hf.2.2.2 d _ h1
  have e := hgj.1 d _ _ (hi'.2.2.2 d _ (hi.2.2.2 d _ h2)) h2 (li d _ h2)
  have e' := hj.1 d _ _ (hg.2.2.2 d _ h2) h1 (hl d _ h1)
  exact fun k p hp => (e k p hp).trans ((e' k p hp).trans (rj d _ hv k p hp))

/-- Use the actual homogeneous preimages of every pair of subtubes. On
the reverse side intersect the target with the preimage of the source,
then cancel on that intersection. The root symbol is read before any
parameter-dependent choice of a shear or of a module representative. -/
theorem S_9_12_old_standard_module_v1_projective_v1_v1
    (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    (symbol : T_9_12_original_module_symbol_v1_projective_v1)
    (angles : T_9_12_old_module_angles_v1_projective_v1) : T_9_12_old_standard_module_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d s q r Bi Bj Ui Uj I J
    b σ τ B Ω₀ W₀ Z₀ P Uo V' W A' Ω p₀ Vt Vs q₀ zt ht zs hs X Y M N
    Q i j χ χ' Φ Ψ A T₀ S₀ G H K K' tr Lf m Inverse
    old hu e ho hp₀ hΩ hb hI hJ htO hq₀ htW htI hsO hsZ hsJ hχ
    hzt hzt' hht hht' hzs hzs' hhs hhs' tubes axis
  have obj (p) (hp : p ∈ Ω) : OpIsLocallyStandardModuleAtV2 (Q p) p.2 :=
    F.base.locally_standard p (F.base.rootParent_inside c (I.root (hI hp)))
  have ex : ∃ Rv, Inverse Rv := by
    have hi (p) (hp : p ∈ Ω) := (obj p hp)
    have get (p) (hp : p ∈ Ω) :
        ∃ g : MMap, ∀ D C, OpModOvPair (Q p) p.2 i j D C → OpModOvPair (Q p) p.2 j i C D →
          ∀ l w, opModIsAnalytic l C w → opModIsAnalytic l D (g w) ∧ opModEqOn C (tr p (g w)) w := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hinv,_⟩ := hi p hp
      obtain ⟨g,hg⟩ := hinv i j
      refine ⟨g,?_⟩
      intro D C h1 h2 l w hw
      obtain ⟨_,_,_,han,_,hr⟩ := hg D C h1 h2
      exact ⟨han l w hw,hr l w hw⟩
    refine ⟨fun p => if hp : p ∈ Ω then (get p hp).choose else id,?_⟩
    intro p hp
    simpa only [dite_eq_left hp] using (get p hp).choose_spec
  obtain ⟨ha,hb',_,_,_,hr,_,_,hy,_,_,_,hm,hn,_,_,_,_,_,restrict,_⟩ :=
    angles F c d b σ τ Ω₀ W₀ Z₀ old p₀ (hΩ hp₀) q₀ (htW hq₀)
  refine ⟨hm.mono hΩ,fun p hp => hn p (hΩ hp),ex,?_⟩
  intro Rv hRv Lb
  have mark (p) (hp : p ∈ Ω) (z) (hz : z ∈ Vt) (t : ℂ) (ht0 : t ≠ 0) :
      opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = h912OldMarkV1Projective F c d σ τ (p,z) := by
    let Z := χ '' Vt
    obtain ⟨hZ,_,hback,hopen,_,_,hsub⟩ := restrict Vt htW
    have hZs : Z ⊆ Vs := image_subset_iff.mpr hχ
    have hZj := hZs.trans hsJ
    have hoZ : IsOpen Z := hopen.mp htO
    have hpair := hsub Ω hΩ ho htO
    obtain ⟨_,_,_,_,_,_,_,hf,hv,_⟩ := symbol F c d b σ τ Ω Vt Z hpair
      (ha.mono htW) (hb'.mono hZ) (fun _ hx => mem_image_of_mem _ hx) hback
      (fun _ hx => hr (hZ hx)) (hy.mono (prod_mono hΩ htW))
    let v := fun p => J.isoInv p opModGen0
    have hg : opModIsAnalytic 0 (h1SymbolCone Z) opModGen0 :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open hoZ) h1SymbolCone_conic
    have hv' (p) (hp : p ∈ Ω) : opModIsAnalytic 0 (h1SymbolCone Z) (v p) :=
      (chartLin J (hJ hp) hoZ hZj).2.1.2.2.2 0 _ hg
    have hvT := ((hf p hp).2.2.1 0 _ (hv' p hp)).1
    have he := (hv v hv' t 1 ht0 one_ne_zero).1 (show (p,z) ∈ Ω ×ˢ Vt from ⟨hp,hz⟩)
    have hz' : χ z ∈ Z := mem_image_of_mem _ hz
    have hpt : ((z 0,z 1),t) ∈ h1SymbolCone Vt :=
      ⟨by rwa [show (![z 0,z 1] : H3ModQ) = z from funext fun l => by fin_cases l <;> rfl],ht0⟩
    have hpt' : ((χ z 0,χ z 1),(1 : ℂ)) ∈ h1SymbolCone Z :=
      ⟨by rwa [show (![χ z 0,χ z 1] : H3ModQ) = χ z from funext fun l => by fin_cases l <;> rfl],one_ne_zero⟩
    have hleft := I.gr_forward p (hI hp) Vt htO htI _ hvT _ hpt
    have hright := J.gr_backward p (hJ hp) Z hoZ hZj _ hg _ hpt'
    exact (hleft.trans he).trans ((congrArg (h912OldMarkV1Projective F c d σ τ (p,z) * ·) hright).trans
      (mul_one _))
  have paired (p) (hp : p ∈ Ω) (V1 V2) (ho1 : IsOpen V1) (h1 : V1 ⊆ Vs)
      (ho2 : IsOpen V2) (h2 : V2 ⊆ Vt) (hf : MapsTo χ V2 V1) (hg : MapsTo χ' V1 V2) :
      ((∀ l v, opModIsAnalytic l (h1SymbolCone V1) v →
         opModEqOn (h1SymbolCone V2) (Lf p (J.iso p v)) (I.iso p (tr p v))) ∧
       ∀ l v, opModIsAnalytic l (h1SymbolCone V1) v →
         opModEqOn (h1SymbolCone V1) (Lb p (Lf p v)) v) ∧
      ((∀ l w, opModIsAnalytic l (h1SymbolCone V2) w →
         opModEqOn (h1SymbolCone V1) (Lb p (I.iso p w)) (J.iso p (Rv p w))) ∧
       ∀ l w, opModIsAnalytic l (h1SymbolCone V2) w →
         opModEqOn (h1SymbolCone V2) (Lf p (Lb p w)) w) := by
    have xy := pairSub (old.forward _ (hΩ hp)) (old.patch_i _ (hΩ hp)) (old.patch_j _ (hΩ hp))
      ho1 (h1.trans hsZ) ho2 (h2.trans htW) hf
    have yx := pairSub (old.backward _ (hΩ hp)) (old.patch_j _ (hΩ hp)) (old.patch_i _ (hΩ hp))
      ho2 (h2.trans htW) ho1 (h1.trans hsZ) hg
    obtain ⟨li,li',hi,hi',_⟩ := chartLin I (hI hp) ho2 (h2.trans htI)
    obtain ⟨lj,lj',hj,hj',_⟩ := chartLin J (hJ hp) ho1 (h1.trans hsJ)
    have rv := hRv p hp _ _ xy yx
    obtain ⟨lg,hl,_⟩ := invLin (obj p hp) xy yx rv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := obj p hp
    have lf : linOn (h1SymbolCone V1) (h1SymbolCone V2) (tr p) := hF i j _ _ xy
    exact ⟨opposite li li' lj lj' hi hj hj' lf lg hl,
           opposite lj lj' li li' hj hi hi' lg lf (fun l w hw => (rv l w hw).2)⟩
  refine ⟨?_,mark,?_,?_⟩
  · intro p hp R₀ l w hw hv he
    have xy := old.forward _ (hΩ hp)
    have yx := old.backward _ (hΩ hp)
    exact (invLin (obj p hp) xy yx (hRv p hp _ _ xy yx)).2.2 l w (R₀ w) hw hv he
  · intro p hp V1 V2 ho1 h1 ho2 h2 hf hg
    have u := paired p hp V1 V2 ho1 h1 ho2 h2 hf hg
    exact ⟨u.1.1,u.2.1⟩
  intro p hp
  refine ⟨mark p hp q₀ hq₀ 1 one_ne_zero,?_,?_,?_⟩
  · intro V1 V2 z1 t1 z2 t2 ho1 h1 ho2 h2 hz1 hz1' ht1 ht1' hz2 hz2' ht2 ht2' hf hm
    let U1 := J.U_rev ∩ J.phiInv p ⁻¹' h3Tube V1 z1 t1
    let U2 := I.U_rev ∩ I.phiInv p ⁻¹' h3Tube V2 z2 t2
    obtain ⟨l1,_,a1,b1,s1,_,g1⟩ := chartSemi J h (hJ hp) ho1 (h1.trans hsJ)
      hz1 (hz1'.trans hzs') ht1 (ht1'.trans hhs')
    obtain ⟨l2,_,_,b2,_,f2,_⟩ := chartSemi I h (hI hp) ho2 (h2.trans htI)
      hz2 (hz2'.trans hzt') ht2 (ht2'.trans hht')
    have hy : U1 ⊆ V' := by
      intro x hx
      have hx' := tubes.toY p hp (tubeMono h1 hz1' ht1' hx.2)
      rw [J.right p (hJ hp) x hx.1] at hx'
      exact (tubes.subY hx').2
    have hx : U2 ⊆ M := by
      intro x hu'
      have h' := tubes.toM p hp (tubeMono h2 hz2' ht2' hu'.2)
      rwa [I.right p (hI hp) x hu'.1] at h'
    have hu' : U2 ⊆ Uo := fun _ hu' => e.innerSub (tubes.subX (tubes.subM (hx hu'))).2
    have hmap : MapsTo (Φ p) U2 U1 := by
      intro x hx'
      refine ⟨(tubes.subY (tubes.subN (tubes.toN p hp (hx hx')))).1,?_⟩
      have h' : J.phiInv p (Φ p (I.phi p (I.phiInv p x))) ∈ h3Tube V1 z1 t1 := hm hx'.2
      rwa [I.right p (hI hp) x hx'.1] at h'
    have xy := pairSub (old.forward _ (hΩ hp)) (old.patch_i _ (hΩ hp)) (old.patch_j _ (hΩ hp))
      ho1 (h1.trans hsZ) ho2 (h2.trans htW) hf
    have mid := oldSemi (obj p hp) xy l1 l2 (hu'.trans (hu p (hb hp))) hmap
    have send : sends U1 U2 (A p) := fun n a' ha' =>
      ((e.fwd.sheaf p (hb hp) U1 U2 l1.1 l1.2.1 (hy.trans e.revSub)
        l2.1 l2.2.1 hu' hmap).2.2.2.2.1 n a' ha').1
    have outer := semiComp b1 b2 send mid f2
    have total := semiComp a1 b1 s1 g1 outer
    exact total
  · intro V1 V2 z1 t1 z2 t2 ho1 h1 ho2 h2 hz1 hz1' ht1 ht1' hz2 hz2' ht2 ht2' hg hm
    let U1 := J.U_rev ∩ J.phiInv p ⁻¹' h3Tube V1 z1 t1
    let U2 := I.U_rev ∩ I.phiInv p ⁻¹' h3Tube V2 z2 t2
    obtain ⟨l1,_,_,b1,_,f1,_⟩ := chartSemi J h (hJ hp) ho1 (h1.trans hsJ)
      hz1 (hz1'.trans hzs') ht1 (ht1'.trans hhs')
    obtain ⟨l2,m2,a2,b2,s2,_,g2⟩ := chartSemi I h (hI hp) ho2 (h2.trans htI)
      hz2 (hz2'.trans hzt') ht2 (ht2'.trans hht')
    have hy : U1 ⊆ Y := by
      intro x hx
      have hx' := tubes.toY p hp (tubeMono h1 hz1' ht1' hx.2)
      rwa [J.right p (hJ hp) x hx.1] at hx'
    have hv : U1 ⊆ V' := fun _ hx => (tubes.subY (hy hx)).2
    have hx : U2 ⊆ W := by
      intro x hu'
      have h' := tubes.toM p hp (tubeMono h2 hz2' ht2' hu'.2)
      rw [I.right p (hI hp) x hu'.1] at h'
      exact (tubes.subX (tubes.subM h')).2
    have hmap : MapsTo (Ψ p) U1 U2 := by
      intro x hx'
      refine ⟨(tubes.subX (tubes.toX p hp (hy hx'))).1,?_⟩
      have h' : I.phiInv p (Ψ p (J.phi p (J.phiInv p x))) ∈ h3Tube V2 z2 t2 := hm hx'.2
      rwa [J.right p (hJ hp) x hx'.1] at h'
    let V3 := V2 ∩ χ ⁻¹' V1
    have ho3 : IsOpen V3 := (ha.continuousOn.mono (h2.trans htW)).isOpen_inter_preimage ho2 ho1
    have h3 : V3 ⊆ V2 := fun _ h' => h'.1
    have h3W := h3.trans (h2.trans htW)
    have xy := pairSub (old.forward _ (hΩ hp)) (old.patch_i _ (hΩ hp)) (old.patch_j _ (hΩ hp))
      ho1 (h1.trans hsZ) ho3 h3W (fun _ h' => h'.2)
    have yx := pairSub (old.backward _ (hΩ hp)) (old.patch_j _ (hΩ hp)) (old.patch_i _ (hΩ hp))
      ho3 h3W ho1 (h1.trans hsZ) (fun w h' => ⟨hg h',by
        have eq : χ (χ' w) = w := hr (hsZ (h1 h'))
        change χ (χ' w) ∈ V1
        exact eq.symm ▸ h'⟩)
    have h3I := h3.trans (h2.trans htI)
    have lift := chartLift I (hI hp) ho3 h3I l2.1 l2.2.1 (fun _ hu' => hu'.1)
      (fun _ h' => m2 (h3Tube_lam0_mem h'.1 hz2 ht2 one_ne_zero))
    have xU := hx.trans e.innerSub
    have ct : ContinuousOn (Φ p) Uo :=
      e.fwd.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h' => ⟨hb hp,h'⟩)
    have openX : IsOpen (U2 ∩ Φ p ⁻¹' U1) := (ct.mono xU).isOpen_inter_preimage l2.1 l1.1
    have conicX : f1IsConic (U2 ∩ Φ p ⁻¹' U1) := by
      intro y hy' u hu'
      refine ⟨l2.2.1 _ hy'.1 u hu',?_⟩
      change Φ p (y.1,u • y.2) ∈ U1
      rw [e.fwd.homog p (hb hp) y (xU hy'.1) u hu']
      exact l1.2.1 _ hy'.2 u hu'
    have lift' := chartLift I (hI hp) ho3 h3I openX conicX (fun _ hu' => hu'.1.1) (by
      intro z hz
      have hmem : h1ChosenStraighteningAxisV1 z 1 ∈ h3Tube V2 z2 t2 :=
        h3Tube_lam0_mem hz.1 hz2 ht2 one_ne_zero
      have h' := tubes.toM p hp (tubeMono h2 hz2' ht2' hmem)
      obtain ⟨a',ha',he⟩ := axis p hp z (h2 hz.1)
      refine ⟨m2 hmem,(tubes.subY (tubes.subN (tubes.toN p hp h'))).1,?_⟩
      change G p (h1ChosenStraighteningAxisV1 z 1) ∈ h3Tube V1 z1 t1
      rw [he]
      exact h3Tube_lam0_mem hz.2 hz1 ht1 ha')
    have back := oldBack h (obj p hp) e (hb hp) (hu p (hb hp)) hv hx l1 lift lift'
      hmap xy yx (hRv p hp _ _ xy yx)
    have mid := semiRestrict h ho3 h3 back
    have send : sends U2 U1 (A' p) := fun n a' ha' =>
      ((e.rev.sheaf p (hb hp) U2 U1 l2.1 l2.2.1 xU
        l1.1 l1.2.1 hv hmap).2.2.2.2.1 n a' ha').1
    have outer := semiComp b2 b1 send mid f1
    have total := semiComp a2 b2 s2 g2 outer
    exact total
  · intro V1 V2 ho1 h1 ho2 h2 hf hg
    have u := paired p hp V1 V2 ho1 h1 ho2 h2 hf hg
    exact ⟨u.1.2,u.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
