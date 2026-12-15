module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c2c_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),
    hVo, hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hVU)⟩

private lemma h4c2c_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVU : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), fun q hq => hP.2 q (hVU hq)⟩

private lemma h4c2c_opModEqOn_refl {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma h4c2c_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h4c2c_isOpen_h1SymbolCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2c_isOpen_opModToH3Set {W : Set ((ℂ × ℂ) × ℂ)} (hWo : IsOpen W) :
    IsOpen (opModToH3Set W) :=
  hWo.preimage (Continuous.prodMk
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst))
    continuous_snd)

private lemma h4c2c_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    h4c2c_isOpen_opModToH3Set h1o,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private lemma h4c2c_opModIsAnalytic_zero {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic d W (fun _ _ _ => 0) :=
  ⟨fun _ _ _ _ => rfl,
    h4c2c_isOpen_opModToH3Set hWo,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩

private lemma h4c2c_contact_phase_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2c_phase_contact_recovers {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2c_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4c2c_f1ContactToPhase_p0 (y : P9Pt) (t : ℂ) :
    (f1ContactToPhase y t).2 0 = t := rfl

private lemma h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) : P1P1Same a2 b2 q2 a1 b1 q1 := by
  constructor
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩

private lemma h4c2c_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private lemma h4c2c_p1p1Coord_cont {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · show ContinuousAt (fun x : ℂ × ℂ => p1FactorCoord σ.1 τ.1 x.1) q
    by_cases heq : σ.1 = τ.1
    · simpa [p1FactorCoord, heq] using continuousAt_fst
    · simp only [p1FactorCoord, heq, ↓reduceIte]
      exact (continuousAt_inv₀ (h1 heq)).comp (f := Prod.fst) continuousAt_fst
  · show ContinuousAt (fun x : ℂ × ℂ => p1FactorCoord σ.2 τ.2 x.2) q
    by_cases heq : σ.2 = τ.2
    · simpa [p1FactorCoord, heq] using continuousAt_snd
    · simp only [p1FactorCoord, heq, ↓reduceIte]
      exact (continuousAt_inv₀ (h2 heq)).comp (f := Prod.snd) continuousAt_snd

private lemma h4c2c_p1p1_preimage_open {α β : P1P1Chart} {V W : Set H3ModQ}
    (hVo : IsOpen V) (hWo : IsOpen W) :
    IsOpen {u ∈ V | (α.1 ≠ β.1 → u 0 ≠ 0) ∧ (α.2 ≠ β.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord α β (u 0, u 1)).1, (p1p1Coord α β (u 0, u 1)).2] : H3ModQ) ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hu2 : Continuous (fun w : H3ModQ => (w 0, w 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h2u : Continuous (fun w : ℂ × ℂ => (![w.1, w.2] : H3ModQ)) :=
    continuous_pi fun a => by fin_cases a; exact continuous_fst; exact continuous_snd
  have hc : ContinuousAt (fun w : H3ModQ =>
      (![(p1p1Coord α β (w 0, w 1)).1, (p1p1Coord α β (w 0, w 1)).2] : H3ModQ)) u :=
    h2u.continuousAt.comp ((h4c2c_p1p1Coord_cont hu.2.1 hu.2.2.1).comp hu2.continuousAt)
  have e1 : ∀ᶠ w in 𝓝 u, w ∈ V := hVo.mem_nhds hu.1
  have e2 : ∀ᶠ w in 𝓝 u, α.1 ≠ β.1 → w 0 ≠ 0 := by
    by_cases hne : α.1 = β.1
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 0).continuousAt.eventually_ne (hu.2.1 hne)).mono fun _ h _ => h
  have e3 : ∀ᶠ w in 𝓝 u, α.2 ≠ β.2 → w 1 ≠ 0 := by
    by_cases hne : α.2 = β.2
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 1).continuousAt.eventually_ne (hu.2.2.1 hne)).mono fun _ h _ => h
  have e4 := hc.eventually (hWo.mem_nhds hu.2.2.2)
  filter_upwards [e1, e2, e3, e4] with w h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma h4c2c_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4c2c_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2c_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4c2c_atlasInChart_same {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4c2c_holoLineBundle_ne_zero {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 : c j i (phi i j y) * c i j y = c i i y :=
    hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  have h2 : c i i y = 1 := hLB.2.1 i y ((hAt.2.1 i j).2 hy)
  rw [h2] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h4c2c_slit_pt_mem_gen (σ : P1P1Chart) (s : Bool) (u : ℂ × ℂ) {t : ℂ}
    (ht0 : t ≠ 0) (hs : t ∈ f1SlitPlane s) :
    f1SkyConeChartInv σ (u.1, u.2, t) ∈ f1SkyConeSlitDom (σ, s) := by
  rcases σ with ⟨a, b⟩
  cases a <;> cases b
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg Prod.fst h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.1) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.2.1) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩
  · refine ⟨⟨fun h => ht0 (by simpa [f1SkyConeChartInv] using congrArg (fun x : F1QuadricPt => x.2.2.2) h),
      by simp [f1SkyConeChartInv]; ring⟩, by simpa [f1SkyConeSlot, f1SkyConeChartInv] using hs⟩

private lemma h4c2c_root_mark_slit_pt_gen (σ : P1P1Chart) (s : Bool) (u : ℂ × ℂ) {t : ℂ} (ht0 : t ≠ 0) :
    h1RootOpMarkV1 (σ, s) (f1SkyConeChartInv σ (u.1, u.2, t)) = (u, t) := by
  rcases σ with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, f1SkyConeChartInv,
      mul_div_cancel_right₀ _ ht0]

private lemma h4c2c_slit_cover (σ : P1P1Chart) (u : ℂ × ℂ) {t : ℂ} (ht0 : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt),
      z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (u, t) := by
  by_cases h1 : t.im = 0 ∧ t.re ≤ 0
  · have htr : t ∈ f1SlitPlane true := by
      intro h2
      have hre : t.re = 0 := le_antisymm h1.2 h2.2
      exact ht0 (Complex.ext hre h1.1)
    exact ⟨(σ, true), f1SkyConeChartInv σ (u.1, u.2, t),
      h4c2c_slit_pt_mem_gen σ true u ht0 htr, h4c2c_root_mark_slit_pt_gen σ true u ht0⟩
  · exact ⟨(σ, false), f1SkyConeChartInv σ (u.1, u.2, t),
      h4c2c_slit_pt_mem_gen σ false u ht0 h1, h4c2c_root_mark_slit_pt_gen σ false u ht0⟩

private lemma h4c2c_calibrated_cone_mem :
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
  refine ⟨⟨fun h => by simpa [f1CalibratedConePt] using congrArg Prod.fst h,
    by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩

private lemma h4c2c_flat_read_ne_zero {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 :=
  div_ne_zero (hIso.2.1 I z hz)
    (hIso.2.1 ((false, false), false) f1CalibratedConePt h4c2c_calibrated_cone_mem)

/-- Intrinsic invariance of `H1RootGermV1` under any normalized order-0 operator `P ∈ 1 + F_{-1}`,
proved directly from `H1SymbolFiberRel.balance` with zero `h4HasOrder0SymbolLaw` assumption. -/
private lemma h4c2c_germ_unit_invariant {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ)
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (P : F1ZSym) (hPa : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P)
    (v : H1SymbolSection W) (hPv : opModIsAnalytic 0 W (O.modAct x i P v.val)) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U, W, L, hp, ⟨O.modAct x i P v.val, hPv⟩⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U, W, L, hp, v⟩ := by
  apply Quot.sound
  refine ⟨U, W, L, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    ⟨O.modAct x i P v.val, hPv⟩, v, h4c2c_opModEqOn_refl, h4c2c_opModEqOn_refl, ?_⟩
  apply Quot.sound
  have hLift : h1SymbolSkyLift O x i p ∈ U := (L.2.2.2.2.2.2 p hp).2
  have hZero : opModIsAnalytic 0 W (fun _ _ _ => 0) :=
    h4c2c_opModIsAnalytic_zero L.2.2.2.1 L.2.2.2.2.1
  refine H1SymbolFiberRel.balance P hPa v ⟨fun _ _ _ => 0, hZero⟩ ?_ ?_
  · intro d pt _; simp [opModAdd]
  · intro d pt _; simp [opModAdd, opModSmul, f1Principal, hP1.2 _ hLift]

private lemma h4c2c_germ_restrict_eq {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L1 : OpModDomLiftsInto O x i U1 W1) (L2 : OpModDomLiftsInto O x i U2 W2)
    (hp1 : p ∈ W1) (hp2 : p ∈ W2) (hU : U2 ⊆ U1) (hW : W2 ⊆ W1)
    (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2) (heq : opModEqOn W2 v1.val v2.val) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U1, W1, L1, hp1, v1⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U2, W2, L2, hp2, v2⟩ :=
  Quot.sound ⟨U2, W2, L2, hp2, hU, Subset.rfl, hW, Subset.rfl, v2, v2,
    heq, h4c2c_opModEqOn_refl, rfl⟩

private lemma h4c2c_lifts_mono {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W1) (h2o : IsOpen W2)
    (h2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hsub : W2 ⊆ W1) :
    OpModDomLiftsInto O x i U W2 :=
  ⟨L.1, L.2.1, L.2.2.1, h2o, h2c, hsub.trans L.2.2.2.2.2.1, fun pt hpt => L.2.2.2.2.2.2 pt (hsub hpt)⟩

private lemma h4c2c_singleLine_angular_eq {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {rt : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) rt)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (C.V a))
    (g : H1RootGermV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp g =
      h1GermAngularReadV1 (C.line a) x hx p hp (hi ▸ g) := by
  subst hi
  rfl

private lemma h4c2c_window_exists_subpairs {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
      IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
      Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
      OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧
      OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt) := by
  intro q hq
  obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base
  obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
  have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by
    simpa [R.source_index] using hLs
  have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by
    simpa [R.target_index] using hLt
  rcases R.P.spec with ⟨_, hSrcOpen, _, _, _, _, hAngInvAn, hAng_spec, hAngInv_spec, _⟩
  let Vt : Set H3ModQ := R.window
  let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
  have hVto : IsOpen Vt := Metric.isOpen_ball
  have hVso : IsOpen Vs := hAngInvAn.continuousOn.isOpen_inter_preimage hSrcOpen hVto
  have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu => by
    have hInv := hAngInv_spec u hu.1
    refine ⟨hu.1, ?_⟩
    have h1 := R.in_source hu.2
    rwa [hInv.2] at h1
  have hqP : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius := R.in_parent hq
  have hAngq := hAng_spec q hqP
  refine ⟨Vs, Vt, Us, Ut, hVso, hVto, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
    hVsSub, Subset.rfl,
    fun u hu => ⟨(hAng_spec u (R.in_parent hu)).1,
      by simpa [(hAng_spec u (R.in_parent hu)).2.1] using hu⟩,
    fun u hu => hu.2,
    h4c2c_lifts_mono hLs' (h4c2c_isOpen_h1SymbolCone hVso)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨(hVsSub hpt.1).2, hpt.2⟩),
    h4c2c_lifts_mono hLt' (h4c2c_isOpen_h1SymbolCone hVto)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨R.in_target hpt.1, hpt.2⟩)⟩

/-! ### 1. Chart Holomorphy and Conic Open Neighborhoods in `opCompDov` -/

private lemma h4c2c_atlasMap_chartHol {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hMap : IsAtlasMapOn O1 phi1 O2 phi2 V f)
    {i : ι} {j : κ} {y0 : P9Pt} (hy0 : y0 ∈ V i) (hIn : AtlasInChart O2 (f (i, y0)) j) :
    IsAtlasHolAt O2 phi2 (fun w => f (i, w)) y0 j := by
  obtain ⟨j0, hj0⟩ := hMap.2 (i, y0) hy0
  have hmem_j0j : atlasCoord phi2 (f (i, y0)) j0 ∈ O2 j0 j :=
    (h4c2c_atlasSame_trans hAt2
      (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasInChart_same hj0.1.self_of_nhds))
      (h4c2c_atlasInChart_same hIn)).1
  have hnear_j0j : ∀ᶠ w in 𝓝 y0, atlasCoord phi2 (f (i, w)) j0 ∈ O2 j0 j :=
    hj0.2.continuousAt.eventually ((hAt2.2.1 j0 j).1.mem_nhds hmem_j0j)
  refine ⟨(hj0.1.and hnear_j0j).mono fun w ⟨h1, h2⟩ => (hAt2.2.2.2.2.2.2.1 _ j0 j _ h1 h2).1, ?_⟩
  have hdiff : DifferentiableAt ℂ (fun w => phi2 j0 j (atlasCoord phi2 (f (i, w)) j0)) y0 :=
    ((hAt2.2.2.2.1 j0 j).differentiableAt ((hAt2.2.1 j0 j).1.mem_nhds hmem_j0j)).comp y0 hj0.2
  refine hdiff.congr_of_eventuallyEq ((hj0.1.and hnear_j0j).mono fun w ⟨h1, h2⟩ => ?_)
  exact (hAt2.2.2.2.2.2.2.1 _ j0 j _ h1 h2).2.symm

private lemma h4c2c_Q_chartHol {κ : Type} {O2 : IndependentOperatorTuple κ} {x2 : MPt}
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 x2)
    {τ : P1P1Chart} {w0 : ℂ × ℂ} {j : κ}
    (hIn : AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 w0) j) :
    IsAtlasHolAt O2.OY O2.phiY (fun w : ℂ × ℂ => O2.Q x2 τ.1 τ.2 w) w0 j := by
  obtain ⟨W2_loc, hW2_loc_mem, _, hW2_hol, _⟩ := hLoc2
  obtain ⟨j0, hj0⟩ := hW2_hol τ.1 τ.2 (x2, w0) ⟨mem_of_mem_nhds hW2_loc_mem, trivial⟩
  have hfix : ContinuousAt (fun w : ℂ × ℂ => (x2, w)) w0 := continuousAt_const.prodMk continuousAt_id
  have h0_in : ∀ᶠ w in 𝓝 w0, AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 w) j0 := hfix.eventually hj0.1
  have h0_diff : DifferentiableAt ℂ (fun w : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 w) j0) w0 :=
    hj0.2.comp w0 (differentiableAt_const x2 |>.prodMk differentiableAt_id)
  have hmem_j0 : atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 w0) j0 ∈ O2.OY j0 j :=
    (h4c2c_atlasSame_trans hAt2
      (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasInChart_same h0_in.self_of_nhds))
      (h4c2c_atlasInChart_same hIn)).1
  have hnear_j0 : ∀ᶠ w in 𝓝 w0, atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 w) j0 ∈ O2.OY j0 j :=
    h0_diff.continuousAt.eventually ((hAt2.2.1 j0 j).1.mem_nhds hmem_j0)
  refine ⟨(h0_in.and hnear_j0).mono fun w ⟨h1, h2⟩ => (hAt2.2.2.2.2.2.2.1 _ j0 j _ h1 h2).1, ?_⟩
  have hd := ((hAt2.2.2.2.1 j0 j).differentiableAt ((hAt2.2.1 j0 j).1.mem_nhds hmem_j0)).comp w0 h0_diff
  exact hd.congr_of_eventuallyEq ((h0_in.and hnear_j0).mono fun w ⟨h1, h2⟩ =>
    (hAt2.2.2.2.2.2.2.1 _ j0 j _ h1 h2).2.symm)

private lemma h4c2c_opCompDov_open_nhds {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    {i1 i2 : ι} {j1 j2 : κ} {y1' : P9Pt}
    (hy : f1ContactToPhase y1' 1 ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hy1_src : atlasCoord O1.phiY (h.fInv (j1, y1')) i1 ∈ h.Vsrc i1)
    (hy2_src : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 y1')) i2 ∈ h.Vsrc i2) :
    ∃ B_y : Set P9Pt, IsOpen B_y ∧ y1' ∈ B_y ∧
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ B_y} ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := by
  rcases hO1 with ⟨hStruct1, _, _, _, _, _, _, _, _, _, _, _, hAff1, _⟩
  rcases hO2 with ⟨hStruct2, _, _, _, _, hOOpSub2, _, _, _, _, _, _, hAff2, _⟩
  rcases hArr with ⟨_, _, _, _, hVsrc_nbhd, hVtgt_nbhd, hf_map, hfInv_map, _, hMaps_bwd,
    hUnitShift_diff, _, _, _⟩
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hAff1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hAff2.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hAff2.1.2.1
  have hy1' : f1PhaseToContact (f1ContactToPhase y1' 1) = y1' :=
    h4c2c_contact_phase_recovers y1' one_ne_zero
  have hO2_open : IsOpen (O2.OOp j1 j2) := (hStruct2.2.1 j1 j2).1
  have hO2_conic : f1IsConic (O2.OOp j1 j2) := (hStruct2.2.1 j1 j2).2.1
  have hO1_open : IsOpen (O1.OOp i1 i2) := (hStruct1.2.1 i1 i2).1
  have hO1_conic : f1IsConic (O1.OOp i1 i2) := (hStruct1.2.1 i1 i2).2.1
  have hU1_open : IsOpen (O1.UOp i2) := (hStruct1.1 i2).1
  have hU1_conic : f1IsConic (O1.UOp i2) := (hStruct1.1 i2).2
  have hct_cont : Continuous (fun yt : P9Pt × ℂ => f1ContactToPhase yt.1 yt.2) := by
    refine Continuous.prodMk
      (continuous_pi fun a => by
        fin_cases a
        · exact (continuous_apply (0 : Fin 5)).comp continuous_fst
        · exact (continuous_apply (1 : Fin 5)).comp continuous_fst
        · exact (continuous_apply (4 : Fin 5)).comp continuous_fst)
      (continuous_pi fun a => by
        fin_cases a
        · exact continuous_snd
        · exact continuous_snd.mul ((continuous_apply (2 : Fin 5)).comp continuous_fst)
        · exact continuous_snd.mul ((continuous_apply (3 : Fin 5)).comp continuous_fst))
  have hct1 : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    hct_cont.comp (continuous_id.prodMk continuous_const)
  have hmem_O2 : y1' ∈ O2.OY j1 j2 := by
    have := (hOOpSub2 j1 j2).1 hy.1
    rwa [hy1'] at this
  have hmem_Vt1 : y1' ∈ h.Vtgt j1 := by simpa [hy1'] using hy.2.1
  have hmem_Vt2 : O2.phiY j1 j2 y1' ∈ h.Vtgt j2 := by simpa [hy1'] using hy.2.2.1
  have hmem_In1 : AtlasInChart O1.OY (h.fInv (j1, y1')) i1 := by simpa [hy1'] using hy.2.2.2.1
  have hmem_In2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 y1')) i2 := by
    simpa [hy1'] using hy.2.2.2.2.1
  have hphi2_cont : ContinuousAt (O2.phiY j1 j2) y1' :=
    (hAt2.2.2.2.1 j1 j2).continuousOn.continuousAt ((hAt2.2.1 j1 j2).1.mem_nhds hmem_O2)
  have hc2_cont : ContinuousAt (O2.cY j1 j2) y1' :=
    (hCon2.1.1 j1 j2).continuousOn.continuousAt ((hAt2.2.1 j1 j2).1.mem_nhds hmem_O2)
  have hc2_ne : O2.cY j1 j2 y1' ≠ 0 := h4c2c_holoLineBundle_ne_zero hAt2 hCon2.1 hmem_O2
  have hfInv1_hol : IsAtlasHolAt O1.OY O1.phiY (fun w => h.fInv (j1, w)) y1' i1 :=
    h4c2c_atlasMap_chartHol hAt1 hfInv_map hmem_Vt1 hmem_In1
  have hfInv2_hol : IsAtlasHolAt O1.OY O1.phiY (fun w => h.fInv (j2, w)) (O2.phiY j1 j2 y1') i2 :=
    h4c2c_atlasMap_chartHol hAt1 hfInv_map hmem_Vt2 hmem_In2
  have hunit_cont : ∀ (i : ι) (j : κ) (w0 : P9Pt),
      w0 ∈ h.Vtgt j → AtlasInChart O1.OY (h.fInv (j, w0)) i →
      atlasCoord O1.phiY (h.fInv (j, w0)) i ∈ h.Vsrc i →
      ContinuousAt (fun y => h.unit i j y) (atlasCoord O1.phiY (h.fInv (j, w0)) i) := by
    intro i j w0 hw0 hIn0 hVsrc0
    set y0 := atlasCoord O1.phiY (h.fInv (j, w0)) i
    have hMtInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, w0) (i, y0) :=
      ⟨(j, w0), h4c2c_atlasSame_refl hAt2 ((hVtgt_nbhd.1 j).2 hw0), hw0,
        h4c2c_atlasInChart_same hIn0⟩
    obtain ⟨p0, hp0_same, hp0_in, hp0_map⟩ := hMaps_bwd _ _ hMtInv
    have hf_same : AtlasSame O2.OY O2.phiY (h.f (i, y0)) (j, w0) :=
      h4c2c_atlasSame_trans hAt2
        (hf_map.1 (i, y0) p0 hVsrc0 hp0_in hp0_same)
        hp0_map
    have hf_hol := h4c2c_atlasMap_chartHol hAt2 hf_map hVsrc0 hf_same.1
    have hmem_nhds : {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} ∈ 𝓝 y0 :=
      Filter.inter_mem ((hVsrc_nbhd.1 i).1.mem_nhds hVsrc0) hf_hol.1
    exact ((hUnitShift_diff i j).1.differentiableAt hmem_nhds).continuousAt
  have hu1_cont : ContinuousAt (fun w => h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, w)) i1)) y1' :=
    (hunit_cont i1 j1 y1' hmem_Vt1 hmem_In1 hy1_src).comp
      (f := fun w => atlasCoord O1.phiY (h.fInv (j1, w)) i1) (x := y1') hfInv1_hol.2.continuousAt
  have hu2_cont : ContinuousAt
      (fun w => h.unit i2 j2 (atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 w)) i2)) y1' :=
    (hunit_cont i2 j2 (O2.phiY j1 j2 y1') hmem_Vt2 hmem_In2 hy2_src).comp
      (f := fun w => atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 w)) i2) (x := y1')
      (hfInv2_hol.2.continuousAt.comp hphi2_cont)
  have hphase1_cont : ContinuousAt (fun w => opCompPhaseMap O1 h i1 j1 (f1ContactToPhase w 1)) y1' := by
    have heq : (fun w => opCompPhaseMap O1 h i1 j1 (f1ContactToPhase w 1)) =
        (fun w => f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j1, w)) i1)
          (h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, w)) i1) * 1)) := by
      funext w
      simp only [opCompPhaseMap, h4c2c_contact_phase_recovers w one_ne_zero, h4c2c_f1ContactToPhase_p0]
    rw [heq]
    exact hct_cont.continuousAt.comp
      (hfInv1_hol.2.continuousAt.prodMk (hu1_cont.mul continuousAt_const))
  have hphase2_cont : ContinuousAt (fun w =>
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase w 1))) y1' := by
    have hev : (fun w => opCompPhaseMap O1 h i2 j2
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (f1ContactToPhase w 1))) =ᶠ[𝓝 y1']
        (fun w => f1ContactToPhase (atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 w)) i2)
          (h.unit i2 j2 (atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 w)) i2) *
            ((O2.cY j1 j2 w)⁻¹ * 1))) := by
      filter_upwards [hc2_cont.eventually_ne hc2_ne] with w hw
      have hinv_ne : (O2.cY j1 j2 w)⁻¹ * 1 ≠ 0 := mul_ne_zero (inv_ne_zero hw) one_ne_zero
      simp only [opCompPhaseMap, f1ContactSymplect, h4c2c_contact_phase_recovers w one_ne_zero,
        h4c2c_f1ContactToPhase_p0, h4c2c_contact_phase_recovers (O2.phiY j1 j2 w) hinv_ne]
    refine ContinuousAt.congr ?_ hev.symm
    exact hct_cont.continuousAt.comp
      ((hfInv2_hol.2.continuousAt.comp hphi2_cont).prodMk
        (hu2_cont.mul (((continuousAt_inv₀ hc2_ne).comp hc2_cont).mul continuousAt_const)))
  have hEv : ∀ᶠ w in 𝓝 y1', f1ContactToPhase w 1 ∈ opCompDov O1 O2 h i1 i2 j1 j2 := by
    have e1 : ∀ᶠ w in 𝓝 y1', f1ContactToPhase w 1 ∈ O2.OOp j1 j2 :=
      hct1.continuousAt.eventually (hO2_open.mem_nhds hy.1)
    have e2 : ∀ᶠ w in 𝓝 y1', w ∈ h.Vtgt j1 := (hVtgt_nbhd.1 j1).1.mem_nhds hmem_Vt1
    have e3 : ∀ᶠ w in 𝓝 y1', O2.phiY j1 j2 w ∈ h.Vtgt j2 :=
      hphi2_cont.eventually ((hVtgt_nbhd.1 j2).1.mem_nhds hmem_Vt2)
    have e4 : ∀ᶠ w in 𝓝 y1', AtlasInChart O1.OY (h.fInv (j1, w)) i1 := hfInv1_hol.1
    have e5 : ∀ᶠ w in 𝓝 y1', AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 w)) i2 :=
      hphi2_cont.eventually hfInv2_hol.1
    have e6 : ∀ᶠ w in 𝓝 y1', opCompPhaseMap O1 h i1 j1 (f1ContactToPhase w 1) ∈ O1.OOp i1 i2 :=
      hphase1_cont.eventually (hO1_open.mem_nhds hy.2.2.2.2.2.1)
    have e7 : ∀ᶠ w in 𝓝 y1',
        opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
          (f1ContactToPhase w 1)) ∈ O1.UOp i2 :=
      hphase2_cont.eventually (hU1_open.mem_nhds hy.2.2.2.2.2.2)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with w h1 h2 h3 h4 h5 h6 h7
    have hrec : f1PhaseToContact (f1ContactToPhase w 1) = w :=
      h4c2c_contact_phase_recovers w one_ne_zero
    exact ⟨h1, by simpa [hrec] using h2, by simpa [hrec] using h3,
      by simpa [hrec] using h4, by simpa [hrec] using h5, h6, h7⟩
  obtain ⟨B_y, hBsub, hBo, hy1B⟩ := mem_nhds_iff.mp hEv
  refine ⟨B_y, hBo, hy1B, fun q ⟨hqs, hqB⟩ => ?_⟩
  have h1 := hBsub hqB
  set y := f1PhaseToContact q
  set t := q.2 0
  have ht : t ≠ 0 := hqs
  have hq_eq : q = f1ContactToPhase y t := (h4c2c_phase_contact_recovers hqs).symm
  have hq_smul : q = ((f1ContactToPhase y 1).1, t • (f1ContactToPhase y 1).2) := by
    rw [h4c2c_f1ContactToPhase_smul, mul_one, ← hq_eq]
  have hy_rec : f1PhaseToContact (f1ContactToPhase y 1) = y :=
    h4c2c_contact_phase_recovers y one_ne_zero
  have hOp1 : opCompPhaseMap O1 h i1 j1 q =
      ((opCompPhaseMap O1 h i1 j1 (f1ContactToPhase y 1)).1,
        t • (opCompPhaseMap O1 h i1 j1 (f1ContactToPhase y 1)).2) := by
    rw [hq_eq]
    simp only [opCompPhaseMap, h4c2c_contact_phase_recovers y ht, hy_rec, h4c2c_f1ContactToPhase_p0]
    rw [h4c2c_f1ContactToPhase_smul]
    congr 1; ring
  have hOp2 : opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      ((opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
          (f1ContactToPhase y 1))).1,
        t • (opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
          (f1ContactToPhase y 1))).2) := by
    have hyO2 : y ∈ O2.OY j1 j2 := by
      have := (hOOpSub2 j1 j2).1 h1.1
      rwa [hy_rec] at this
    have hc_ne : O2.cY j1 j2 y ≠ 0 := h4c2c_holoLineBundle_ne_zero hAt2 hCon2.1 hyO2
    have hct_ne : (O2.cY j1 j2 y)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) ht
    have hc1_ne : (O2.cY j1 j2 y)⁻¹ * 1 ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) one_ne_zero
    rw [hq_eq]
    simp only [opCompPhaseMap, f1ContactSymplect, h4c2c_contact_phase_recovers y ht, hy_rec,
      h4c2c_f1ContactToPhase_p0, h4c2c_contact_phase_recovers (O2.phiY j1 j2 y) hct_ne,
      h4c2c_contact_phase_recovers (O2.phiY j1 j2 y) hc1_ne]
    rw [h4c2c_f1ContactToPhase_smul]
    congr 1; ring
  refine ⟨by rw [hq_smul]; exact hO2_conic _ h1.1 t ht,
    by simpa [hy_rec] using h1.2.1,
    by simpa [hy_rec] using h1.2.2.1,
    by simpa [hy_rec] using h1.2.2.2.1,
    by simpa [hy_rec] using h1.2.2.2.2.1,
    by rw [hOp1]; exact hO1_conic _ h1.2.2.2.2.2.1 t ht,
    by rw [hOp2]; exact hU1_conic _ h1.2.2.2.2.2.2 t ht⟩

/-! ### 2. Modular Overlap Propagation Helpers -/

private lemma h4c2c_prop_cocycle_cancel {u1 u2 s1 s2 t1 t2 r1 r2 c1 c2 : ℂ}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hc2 : c2 ≠ 0)
    (hSky1 : c1 * s1 = r1 * s2)
    (hSky2 : c2 * t1 = r2 * t2)
    (hUnit : u2 * c1 = c2 * u1) :
    ((u1⁻¹ * t1 / s1) * r1) = r2 * (u2⁻¹ * t2 / s2) := by
  field_simp [hu1, hu2, hs1, hs2]
  have h1 : t1 * r1 * s2 * u2 * c2 = r2 * t2 * s1 * u1 * c2 := by
    calc t1 * r1 * s2 * u2 * c2
        = (c2 * t1) * (r1 * s2) * u2 := by ring
      _ = (r2 * t2) * (c1 * s1) * u2 := by rw [hSky2, ← hSky1]
      _ = r2 * t2 * s1 * (u2 * c1) := by ring
      _ = r2 * t2 * s1 * (c2 * u1) := by rw [hUnit]
      _ = r2 * t2 * s1 * u1 * c2 := by ring
  have h2 := mul_right_cancel₀ hc2 h1
  linear_combination h2

private lemma h4c2c_prop_point_and_dov {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0))
    (hComp : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct)
    (R R1 : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct)
    {q q1 : H3ModQ} (hq : q ∈ R.window) (hq1 : q1 ∈ R1.window)
    (hSame_t : P1P1Same (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)
      (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) :
    let h := comp.affHom
    let x2 := h.base 0
    let i1 := R1.P.i; let i2 := R.P.i; let j1 := R1.P.j; let j2 := R.P.j
    let σ1 := O1.modPatch i1; let σ2 := O1.modPatch i2
    let τ1 := O2.modPatch j1; let τ2 := O2.modPatch j2
    let p1_2 := (R1.P.angle q1 0, R1.P.angle q1 1)
    let p2_2 := (R.P.angle q 0, R.P.angle q 1)
    let y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
    let y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
    let y2 := atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p2_2) i2
    P1P1Same σ1.1 σ1.2 p1_2 σ2.1 σ2.2 p2_2 ∧
    AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1 ∧
    AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) j2 ∧
    AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p1_2) i1 ∧
    AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p2_2) i2 ∧
    h.unit i1 j1 y1 ≠ 0 ∧ h.unit i2 j2 y2 ≠ 0 ∧ O2.cY j1 j2 y1' ≠ 0 ∧
    h.unit i2 j2 y2 * O1.cY i1 i2 y1 = O2.cY j1 j2 y1' * h.unit i1 j1 y1 ∧
    ∃ B_y : Set P9Pt, IsOpen B_y ∧ y1' ∈ B_y ∧
      {z ∈ f1ConicSector | f1PhaseToContact z ∈ B_y} ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := by
  dsimp only
  let h := comp.affHom
  let x2 := h.base 0
  set i1 := R1.P.i; set i2 := R.P.i; set j1 := R1.P.j; set j2 := R.P.j
  set σ1 := O1.modPatch i1; set σ2 := O1.modPatch i2
  set τ1 := O2.modPatch j1; set τ2 := O2.modPatch j2
  set p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  set p2_2 : ℂ × ℂ := (R.P.angle q 0, R.P.angle q 1)
  have hArr_orig := hComp.1
  rcases hComp with ⟨hArr, hMod2, hQ1_Vsrc, hQ2_Vtgt, _⟩
  rcases hArr with ⟨_, _, _, _, _, _, hf_map, hfInv_map, hMaps_fwd, _, _,
    hUnit_pullback, hUnitShift_cocycle, _⟩
  have hAff1 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAff2 := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hAff1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hAff2.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hAff2.1.2.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hAff1.1.2.2.2.self_of_nhds
  obtain ⟨W1_op, hW1_op_mem, _, hW1_op⟩ := hO1.2.2.2.2.2.2.2.2.1
  have hSkyPhase1 := hW1_op 0 (mem_of_mem_nhds hW1_op_mem)
  obtain ⟨W1_mod, hW1_mod_mem, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_mem)
  have hMod1_dom := hMod1.2.1
  have hMod2_dom := hMod2.2.1
  obtain ⟨W2_loc, hW2_loc_mem, _, _, hW2_loc⟩ := hLoc2
  have hW2_at := hW2_loc x2 (mem_of_mem_nhds hW2_loc_mem)
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 := hW2_at.1
  have hSkyPhase2 := hW2_at.2.1
  rcases R.P.spec with ⟨_, _, _, hR_Ws, hR_Wt, _, _, hR_ang, _, _⟩
  rcases R1.P.spec with ⟨_, _, _, hR1_Ws, hR1_Wt, _, _, hR1_ang, _, _⟩
  have hSame_t12 : P1P1Same τ1.1 τ1.2 (q1 0, q1 1) τ2.1 τ2.2 (q 0, q 1) :=
    h4c2c_p1p1Same_symm hSame_t
  have hMap1_at : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 σ1.1 σ1.2 p1_2) (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) :=
    (hR1_ang q1 (R1.in_parent hq1)).2.2
  have hMap2_at : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 σ2.1 σ2.2 p2_2) (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) :=
    (hR_ang q (R.in_parent hq)).2.2
  have hSkySame2 : AtlasSame O2.OY O2.phiY
      (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) :=
    hSky2.1 τ1.1 τ1.2 (q1 0, q1 1) τ2.1 τ2.2 (q 0, q 1) hSame_t12
  have hSkySame1 : AtlasSame O1.OY O1.phiY
      (O1.Q 0 σ1.1 σ1.2 p1_2) (O1.Q 0 σ2.1 σ2.2 p2_2) := by
    obtain ⟨r1, hr1_s, hr1_in, hr1_m⟩ := hMaps_fwd _ _ hMap1_at
    obtain ⟨r2, hr2_s, hr2_in, hr2_m⟩ := hMaps_fwd _ _ hMap2_at
    have hr12 : AtlasSame O2.OY O2.phiY r1 r2 :=
      h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hr1_s)
        (h4c2c_atlasSame_trans hAt2 hSkySame2 hr2_s)
    have hf12 : AtlasSame O1.OY O1.phiY (h.fInv r1) (h.fInv r2) :=
      hfInv_map.1 r1 r2 hr1_in hr2_in hr12
    exact h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 hr1_m)
      (h4c2c_atlasSame_trans hAt1 hf12 hr2_m)
  have hSame_s12 : P1P1Same σ1.1 σ1.2 p1_2 σ2.1 σ2.2 p2_2 :=
    hSky1.2.1.1 σ1.1 σ1.2 p1_2 σ2.1 σ2.2 p2_2 hSkySame1
  have hq1_cone : ((q1 0, q1 1), (1 : ℂ)) ∈ h1SymbolCone R1.P.target :=
    ⟨by simpa [h4c2c_fin2_eta] using R1.in_parent hq1, one_ne_zero⟩
  have hq_cone : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone R.P.target :=
    ⟨by simpa [h4c2c_fin2_eta] using R.in_parent hq, one_ne_zero⟩
  have hp1_cone : (p1_2, (1 : ℂ)) ∈ h1SymbolCone R1.P.source :=
    ⟨by simpa [p1_2, h4c2c_fin2_eta] using (hR1_ang q1 (R1.in_parent hq1)).1, one_ne_zero⟩
  have hp2_cone : (p2_2, (1 : ℂ)) ∈ h1SymbolCone R.P.source :=
    ⟨by simpa [p2_2, h4c2c_fin2_eta] using (hR_ang q (R.in_parent hq)).1, one_ne_zero⟩
  have hQ2_j1 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1 :=
    ((hMod2_dom j1 (q1 0, q1 1) 1).mp (hR1_Wt hq1_cone).1.1).2
  have hQ2_j2' : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) j2 :=
    ((hMod2_dom j2 (q 0, q 1) 1).mp (hR_Wt hq_cone).1.1).2
  have hQ2_j2 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j2 :=
    (h4c2c_atlasSame_trans hAt2 hSkySame2 (h4c2c_atlasInChart_same hQ2_j2')).1
  have hQ1_i1 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p1_2) i1 :=
    ((hMod1_dom i1 p1_2 1).mp (hR1_Ws hp1_cone).1.1).2
  have hQ1_i2' : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p2_2) i2 :=
    ((hMod1_dom i2 p2_2 1).mp (hR_Ws hp2_cone).1.1).2
  have hQ1_i2 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p1_2) i2 :=
    (h4c2c_atlasSame_trans hAt1 hSkySame1 (h4c2c_atlasInChart_same hQ1_i2')).1
  set y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
  set y2' := atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (q 0, q 1)) j2
  set y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
  set y2 := atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p2_2) i2
  have hy1'_tr : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') :=
    h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasInChart_same hQ2_j1))
      (h4c2c_atlasSame_trans hAt2 hSkySame2 (h4c2c_atlasInChart_same hQ2_j2'))
  have hy1_tr : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) :=
    h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasInChart_same hQ1_i1))
      (h4c2c_atlasSame_trans hAt1 hSkySame1 (h4c2c_atlasInChart_same hQ1_i2'))
  have hy1_Vsrc : y1 ∈ h.Vsrc i1 := hQ1_Vsrc σ1.1 σ1.2 p1_2 i1 hQ1_i1
  have hy2_Vsrc : y2 ∈ h.Vsrc i2 := hQ1_Vsrc σ2.1 σ2.2 p2_2 i2 hQ1_i2'
  have hy1'_Vtgt : y1' ∈ h.Vtgt j1 := (hQ2_Vtgt τ1.1 τ1.2 (q1 0, q1 1) j1 hQ2_j1).1
  have hy2'_Vtgt : y2' ∈ h.Vtgt j2 := (hQ2_Vtgt τ2.1 τ2.2 (q 0, q 1) j2 hQ2_j2').1
  have hfInv_y1' : AtlasSame O1.OY O1.phiY (h.fInv (j1, y1')) (i1, y1) := by
    obtain ⟨r, hr_s, hr_in, hr_m⟩ := hMaps_fwd _ _ hMap1_at
    have hr_eq := h4c2c_atlasSame_trans hAt2
      (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasInChart_same hQ2_j1)) hr_s
    exact h4c2c_atlasSame_trans hAt1 (hfInv_map.1 (j1, y1') r hy1'_Vtgt hr_in hr_eq)
      (h4c2c_atlasSame_trans hAt1 hr_m (h4c2c_atlasInChart_same hQ1_i1))
  have hfInv_y2' : AtlasSame O1.OY O1.phiY (h.fInv (j2, y2')) (i2, y2) := by
    obtain ⟨r, hr_s, hr_in, hr_m⟩ := hMaps_fwd _ _ hMap2_at
    have hr_eq := h4c2c_atlasSame_trans hAt2
      (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasInChart_same hQ2_j2')) hr_s
    exact h4c2c_atlasSame_trans hAt1 (hfInv_map.1 (j2, y2') r hy2'_Vtgt hr_in hr_eq)
      (h4c2c_atlasSame_trans hAt1 hr_m (h4c2c_atlasInChart_same hQ1_i2'))
  have hf_y1 : AtlasSame O2.OY O2.phiY (h.f (i1, y1)) (j1, y1') := by
    obtain ⟨r, hr_s, hr_in, hr_m⟩ := hMap1_at
    have hr_eq := h4c2c_atlasSame_trans hAt1
      (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasInChart_same hQ1_i1)) hr_s
    exact h4c2c_atlasSame_trans hAt2 (hf_map.1 (i1, y1) r hy1_Vsrc hr_in hr_eq)
      (h4c2c_atlasSame_trans hAt2 hr_m (h4c2c_atlasInChart_same hQ2_j1))
  have hf_y2 : AtlasSame O2.OY O2.phiY (h.f (i2, y2)) (j2, y2') := by
    obtain ⟨r, hr_s, hr_in, hr_m⟩ := hMap2_at
    have hr_eq := h4c2c_atlasSame_trans hAt1
      (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasInChart_same hQ1_i2')) hr_s
    exact h4c2c_atlasSame_trans hAt2 (hf_map.1 (i2, y2) r hy2_Vsrc hr_in hr_eq)
      (h4c2c_atlasSame_trans hAt2 hr_m (h4c2c_atlasInChart_same hQ2_j2'))
  have hu1_ne : h.unit i1 j1 y1 ≠ 0 := (hUnit_pullback i1 y1 j1 hy1_Vsrc hf_y1.1).1
  have hu2_ne : h.unit i2 j2 y2 ≠ 0 := (hUnit_pullback i2 y2 j2 hy2_Vsrc hf_y2.1).1
  have hc2_ne : O2.cY j1 j2 y1' ≠ 0 := h4c2c_holoLineBundle_ne_zero hAt2 hCon2.1 hy1'_tr.1
  have hUnitCoc : h.unit i2 j2 y2 * O1.cY i1 i2 y1 = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := by
    have h1 := (hUnitShift_cocycle i1 i2 j1 j2 y1 y2 hy1_Vsrc hy2_Vsrc hy1_tr hf_y1.1 hf_y2.1).1
    change h.unit i2 j2 y2 * O1.cY i1 i2 y1 =
      O2.cY j1 j2 (O2.phiY (h.f (i1, y1)).1 j1 (h.f (i1, y1)).2) * h.unit i1 j1 y1 at h1
    rwa [hf_y1.2] at h1
  have hDov_at : f1ContactToPhase y1' 1 ∈ opCompDov O1 O2 h i1 i2 j1 j2 := by
    have hrec1 : f1PhaseToContact (f1ContactToPhase y1' 1) = y1' :=
      h4c2c_contact_phase_recovers y1' one_ne_zero
    have hrec2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase y1' 1)) = y2' := by
      simp only [f1ContactSymplect, hrec1, hy1'_tr.2, h4c2c_f1ContactToPhase_p0]
      exact h4c2c_contact_phase_recovers y2' (mul_ne_zero (inv_ne_zero hc2_ne) one_ne_zero)
    refine ⟨(hSkyPhase2 τ1.1 τ1.2 (q1 0, q1 1) 1 one_ne_zero).2.1 j1 j2 hQ2_j1 hQ2_j2,
      by rw [hrec1]; exact hy1'_Vtgt,
      by rw [hrec1, hy1'_tr.2]; exact hy2'_Vtgt,
      by rw [hrec1]; exact hfInv_y1'.1,
      by rw [hrec1, hy1'_tr.2]; exact hfInv_y2'.1, ?_, ?_⟩
    · have h1 : opCompPhaseMap O1 h i1 j1 (f1ContactToPhase y1' 1) =
          f1ContactToPhase y1 (h.unit i1 j1 y1 * 1) := by
        simp only [opCompPhaseMap, hrec1, atlasCoord, hfInv_y1'.2, h4c2c_f1ContactToPhase_p0]
      rw [h1]
      exact (hSkyPhase1 σ1.1 σ1.2 p1_2 (h.unit i1 j1 y1 * 1) (mul_ne_zero hu1_ne one_ne_zero)).2.1
        i1 i2 hQ1_i1 hQ1_i2
    · have h2 : opCompPhaseMap O1 h i2 j2
          (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (f1ContactToPhase y1' 1)) =
          f1ContactToPhase y2 (h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * 1)) := by
        simp only [opCompPhaseMap]
        rw [hrec2]
        simp only [atlasCoord, hfInv_y2'.2, f1ContactSymplect, hrec1, h4c2c_f1ContactToPhase_p0]
      rw [h2]
      exact (hSkyPhase1 σ2.1 σ2.2 p2_2 _ (mul_ne_zero hu2_ne
        (mul_ne_zero (inv_ne_zero hc2_ne) one_ne_zero))).1 i2 hQ1_i2'
  have hBy := h4c2c_opCompDov_open_nhds hO1 hO2 hArr_orig hDov_at
    (by change O1.phiY (h.fInv (j1, y1')).1 i1 (h.fInv (j1, y1')).2 ∈ h.Vsrc i1
        rw [hfInv_y1'.2]; exact hy1_Vsrc)
    (by change O1.phiY (h.fInv (j2, O2.phiY j1 j2 y1')).1 i2 (h.fInv (j2, O2.phiY j1 j2 y1')).2 ∈ h.Vsrc i2
        rw [hy1'_tr.2, hfInv_y2'.2]; exact hy2_Vsrc)
  exact ⟨hSame_s12, hQ2_j1, hQ2_j2', hQ1_i1, hQ1_i2', hu1_ne, hu2_ne, hc2_ne, hUnitCoc, hBy⟩

private lemma h4c2c_prop_overlap_boxes {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0))
    (hComp : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct)
    (R R1 : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct)
    (hR1_ex : ∀ q1' ∈ R1.window, ∃ (Vs1 Vt1 : Set H3ModQ) (Us1 Ut1 : Set F1PhasePt),
      IsOpen Vs1 ∧ IsOpen Vt1 ∧ R1.P.angle q1' ∈ Vs1 ∧ q1' ∈ Vt1 ∧
      Vs1 ⊆ R1.P.source ∩ Cs.V R1.s ∧ Vt1 ⊆ R1.window ∧
      Set.MapsTo R1.P.angle Vt1 Vs1 ∧ Set.MapsTo R1.P.angleInv Vs1 Vt1 ∧
      OpModDomLiftsInto O1 0 R1.P.i Us1 (h1SymbolCone Vs1) ∧
      OpModDomLiftsInto O2 (comp.affHom.base 0) R1.P.j Ut1 (h1SymbolCone Vt1))
    {q q1 : H3ModQ} (_hq : q ∈ R.window) (hq1 : q1 ∈ R1.window)
    (hSame_t : P1P1Same (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)
      (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1))
    (hSame_s12 : P1P1Same (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2
      (R1.P.angle q1 0, R1.P.angle q1 1)
      (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
    (hQ2_j1 : AtlasInChart O2.OY
      (O2.Q (comp.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j)
    {B_y : Set P9Pt} (hBy_open : IsOpen B_y)
    (hy1'_By : atlasCoord O2.phiY
      (O2.Q (comp.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 (q1 0, q1 1)) R1.P.j ∈ B_y)
    (hBy_sub : {z ∈ f1ConicSector | f1PhaseToContact z ∈ B_y} ⊆
      opCompDov O1 O2 comp.affHom R1.P.i R.P.i R1.P.j R.P.j)
    {Vs Vt : Set H3ModQ} (hVso : IsOpen Vs) (hVs : Vs ⊆ R.P.source ∩ Cs.V R.s)
    (hVto : IsOpen Vt) (hVt : Vt ⊆ R.window)
    (_hMap : Set.MapsTo R.P.angle Vt Vs)
    {Us Ut : Set F1PhasePt}
    (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto O2 (comp.affHom.base 0) R.P.j Ut (h1SymbolCone Vt))
    (hps_Vs : R.P.angle q ∈ Vs) (hqt_Vt : q ∈ Vt)
    (v : H1SymbolSection (h1SymbolCone Vs)) :
    let h := comp.affHom; let x2 := h.base 0
    let i1 := R1.P.i; let i2 := R.P.i; let j1 := R1.P.j; let j2 := R.P.j
    ∃ (Us1 U_ov : Set F1PhasePt) (B_s1 B_s2 B_t1 B_t2 : Set H3ModQ),
      IsOpen B_s1 ∧ IsOpen B_s2 ∧ IsOpen B_t1 ∧ IsOpen B_t2 ∧
      B_s1 ⊆ R1.P.source ∩ Cs.V R1.s ∧ B_t1 ⊆ R1.window ∧
      B_s2 ⊆ Vs ∧ B_t2 ⊆ Vt ∧
      Set.MapsTo R1.P.angle B_t1 B_s1 ∧ Set.MapsTo R1.P.angleInv B_s1 B_t1 ∧
      q1 ∈ B_t1 ∧ R.P.angle q ∈ B_s2 ∧ q ∈ B_t2 ∧
      OpModDomLiftsInto O1 0 i1 Us1 (h1SymbolCone B_s1) ∧
      OpModDomLiftsInto O1 0 i2 Us (h1SymbolCone B_s2) ∧
      OpModDomLiftsInto O2 x2 j2 Ut (h1SymbolCone B_t2) ∧
      OpModDomLiftsInto O2 x2 j1 U_ov (h1SymbolCone B_t1) ∧
      OpModOvPair O1 0 i1 i2 (h1SymbolCone B_s2) (h1SymbolCone B_s1) ∧
      OpModOvPair O2 x2 j1 j2 (h1SymbolCone B_t2) (h1SymbolCone B_t1) ∧
      IsOpen U_ov ∧ f1IsConic U_ov ∧ U_ov ⊆ opCompDov O1 O2 h i1 i2 j1 j2 ∧
      opModEqOn (h1SymbolCone B_t1)
        (comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val))
        (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val))) := by
  dsimp only
  let h := comp.affHom; let x2 := h.base 0
  set i1 := R1.P.i; set i2 := R.P.i; set j1 := R1.P.j; set j2 := R.P.j
  set σ1 := O1.modPatch i1; set σ2 := O1.modPatch i2
  set τ1 := O2.modPatch j1; set τ2 := O2.modPatch j2
  set p1_q := R1.P.angle q1; set p2_q := R.P.angle q
  set p1_2 : ℂ × ℂ := (p1_q 0, p1_q 1)
  rcases hComp with ⟨hArr, hMod2, _, _, _, _, _, _, hComp_ov, _, _⟩
  rcases hArr with ⟨_, _, _, _, _, _, _, hfInv_map, hMaps_fwd, _, _, _, _, _⟩
  rcases hO1 with ⟨_, _, _, _, _, _, _, _, ⟨W1_op, hW1_op_mem, _, hW1_op⟩, _, _, _, hAff1,
    ⟨⟨W1_mod, hW1_mod_mem, _, hW1_mod, _⟩, _⟩⟩
  rcases hO2 with ⟨hStruct2, _, _, _, _, _, _, _, _, _, _, _, hAff2, _⟩
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hAff1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hAff2.1.1
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 := hAff1.1.2.2.2.self_of_nhds
  have hSkyPhase1 := hW1_op 0 (mem_of_mem_nhds hW1_op_mem)
  have hMod1_dom := (hW1_mod 0 (mem_of_mem_nhds hW1_mod_mem)).2.1
  have hMod2_dom := hMod2.2.1
  have hLoc2_orig := hLoc2
  obtain ⟨W2_loc, hW2_loc_mem, _, _, hW2_loc⟩ := hLoc2
  have hW2_at := hW2_loc x2 (mem_of_mem_nhds hW2_loc_mem)
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 := hW2_at.1
  have hSkyPhase2 := hW2_at.2.1
  rcases R.P.spec with ⟨_, _, _, hR_Ws, hR_Wt, _, _, hR_ang, _, _⟩
  rcases R1.P.spec with ⟨_, _, _, _, hR1_Wt, hR1_angAn, hR1_angInvAn, hR1_ang, hR1_angInv, _⟩
  have hCoord_t12 := h4c2c_p1p1Coord_of_same (h4c2c_p1p1Same_symm hSame_t)
  have hCoord_t21 := h4c2c_p1p1Coord_of_same hSame_t
  have hCoord_s12 := h4c2c_p1p1Coord_of_same hSame_s12
  have hCoord_s21 := h4c2c_p1p1Coord_of_same (h4c2c_p1p1Same_symm hSame_s12)
  let U_ov : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ B_y}
  have hUov_open : IsOpen U_ov := by
    have hcont : ContinuousOn f1PhaseToContact f1ConicSector :=
      continuousOn_pi.mpr fun a => by
        fin_cases a
        · exact ((continuous_apply 0).comp continuous_fst).continuousOn
        · exact ((continuous_apply 1).comp continuous_fst).continuousOn
        · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ hz => hz)
        · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ hz => hz)
        · exact ((continuous_apply 2).comp continuous_fst).continuousOn
    have hSecOpen : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    exact hcont.isOpen_inter_preimage hSecOpen hBy_open
  have hUov_conic : f1IsConic U_ov := fun z ⟨hzs, hzB⟩ c hc => by
    refine ⟨mul_ne_zero hc hzs, ?_⟩
    have heq : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
      ext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
    rwa [heq]
  obtain ⟨Vs1, Vt1, Us1, _, hVs1o, hVt1o, _, hq1_Vt1, hVs1_sub, hVt1_sub,
    hMap1, _, Ls1, Lt1⟩ := hR1_ex q1 hq1
  have hQ2_hol1 : IsAtlasHolAt O2.OY O2.phiY (fun w : ℂ × ℂ => O2.Q x2 τ1.1 τ1.2 w) (q1 0, q1 1) j1 :=
    h4c2c_Q_chartHol hAt2 hLoc2_orig hQ2_j1
  have hB_t1_ev : ∀ᶠ u : H3ModQ in 𝓝 q1,
      u ∈ Vt1 ∧
      (τ1.1 ≠ τ2.1 → u 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ Vt ∧
      (σ1.1 ≠ σ2.1 → R1.P.angle u 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → R1.P.angle u 1 ≠ 0) ∧
      (![(p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).1,
         (p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).2] : H3ModQ) ∈ Vs ∧
      AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∧
      atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∈ B_y := by
    have hu2 : Continuous (fun u : H3ModQ => (u 0, u 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    have h2u : Continuous (fun w : ℂ × ℂ => (![w.1, w.2] : H3ModQ)) :=
      continuous_pi fun a => by fin_cases a; exact continuous_fst; exact continuous_snd
    have hang_cont : ContinuousAt R1.P.angle q1 :=
      hR1_angAn.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (R1.in_parent hq1))
    have ht12_cont : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ)) q1 :=
      h2u.continuousAt.comp
        ((h4c2c_p1p1Coord_cont (q := (q1 0, q1 1)) hCoord_t12.1 hCoord_t12.2.1).comp
          (f := fun u : H3ModQ => (u 0, u 1)) (x := q1) hu2.continuousAt)
    have hs12_cont : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).1,
           (p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).2] : H3ModQ)) q1 :=
      h2u.continuousAt.comp
        ((h4c2c_p1p1Coord_cont (q := (R1.P.angle q1 0, R1.P.angle q1 1)) hCoord_s12.1 hCoord_s12.2.1).comp
          (f := fun u : H3ModQ => (R1.P.angle u 0, R1.P.angle u 1)) (x := q1)
          (hu2.continuousAt.comp hang_cont))
    have e1 : ∀ᶠ u in 𝓝 q1, u ∈ Vt1 := hVt1o.mem_nhds hq1_Vt1
    have e2 : ∀ᶠ u in 𝓝 q1, τ1.1 ≠ τ2.1 → u 0 ≠ 0 := by
      by_cases hne : τ1.1 = τ2.1
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · exact ((continuous_apply 0).continuousAt.eventually_ne (hCoord_t12.1 hne)).mono fun _ h _ => h
    have e3 : ∀ᶠ u in 𝓝 q1, τ1.2 ≠ τ2.2 → u 1 ≠ 0 := by
      by_cases hne : τ1.2 = τ2.2
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · exact ((continuous_apply 1).continuousAt.eventually_ne (hCoord_t12.2.1 hne)).mono fun _ h _ => h
    have e4 : ∀ᶠ u in 𝓝 q1,
        (![(p1p1Coord τ1 τ2 (u 0, u 1)).1, (p1p1Coord τ1 τ2 (u 0, u 1)).2] : H3ModQ) ∈ Vt := by
      have hq_eq : (![(p1p1Coord τ1 τ2 (q1 0, q1 1)).1, (p1p1Coord τ1 τ2 (q1 0, q1 1)).2] : H3ModQ) = q := by
        rw [hCoord_t12.2.2]; exact h4c2c_fin2_eta q
      exact ht12_cont.eventually (by dsimp only; rw [hq_eq]; exact hVto.mem_nhds hqt_Vt)
    have e5 : ∀ᶠ u in 𝓝 q1, σ1.1 ≠ σ2.1 → R1.P.angle u 0 ≠ 0 := by
      by_cases hne : σ1.1 = σ2.1
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · exact (((continuous_apply 0).continuousAt.comp hang_cont).eventually_ne (hCoord_s12.1 hne)).mono
          fun _ h _ => h
    have e6 : ∀ᶠ u in 𝓝 q1, σ1.2 ≠ σ2.2 → R1.P.angle u 1 ≠ 0 := by
      by_cases hne : σ1.2 = σ2.2
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · exact (((continuous_apply 1).continuousAt.comp hang_cont).eventually_ne (hCoord_s12.2.1 hne)).mono
          fun _ h _ => h
    have e7 : ∀ᶠ u in 𝓝 q1,
        (![(p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).1,
           (p1p1Coord σ1 σ2 (R1.P.angle u 0, R1.P.angle u 1)).2] : H3ModQ) ∈ Vs := by
      have hp_eq : (![(p1p1Coord σ1 σ2 (R1.P.angle q1 0, R1.P.angle q1 1)).1,
           (p1p1Coord σ1 σ2 (R1.P.angle q1 0, R1.P.angle q1 1)).2] : H3ModQ) = p2_q := by
        change (![(p1p1Coord σ1 σ2 p1_2).1, (p1p1Coord σ1 σ2 p1_2).2] : H3ModQ) = p2_q
        rw [hCoord_s12.2.2]; exact h4c2c_fin2_eta p2_q
      exact hs12_cont.eventually (by dsimp only; rw [hp_eq]; exact hVso.mem_nhds hps_Vs)
    have e8 : ∀ᶠ u in 𝓝 q1, AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 :=
      hu2.continuousAt.eventually hQ2_hol1.1
    have e9 : ∀ᶠ u in 𝓝 q1, atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (u 0, u 1)) j1 ∈ B_y :=
      (hQ2_hol1.2.continuousAt.comp (f := fun u : H3ModQ => (u 0, u 1)) (x := q1)
        hu2.continuousAt).eventually (hBy_open.mem_nhds hy1'_By)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with u h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨B_t1, hBt1_sub, hBt1_open, hq1_Bt1⟩ := mem_nhds_iff.mp hB_t1_ev
  let B_s1 : Set H3ModQ := Vs1 ∩ R1.P.angleInv ⁻¹' B_t1
  have hBs1_open : IsOpen B_s1 :=
    (hR1_angInvAn.continuousOn.mono (fun u hu => (hVs1_sub hu).1)).isOpen_inter_preimage
      hVs1o hBt1_open
  have hBt1_sub_Vt1 : B_t1 ⊆ Vt1 := fun u hu => (hBt1_sub hu).1
  have hBs1_sub_Vs1 : B_s1 ⊆ Vs1 := inter_subset_left
  have hMap_B1 : Set.MapsTo R1.P.angle B_t1 B_s1 := fun u hu => by
    have huVt1 := hBt1_sub_Vt1 hu
    have hA := hR1_ang u (R1.in_parent (hVt1_sub huVt1))
    exact ⟨hMap1 huVt1, by simpa [hA.2.1] using hu⟩
  have hMapInv_B1 : Set.MapsTo R1.P.angleInv B_s1 B_t1 := fun u hu => hu.2
  let B_t2 : Set H3ModQ := {u ∈ Vt | (τ2.1 ≠ τ1.1 → u 0 ≠ 0) ∧ (τ2.2 ≠ τ1.2 → u 1 ≠ 0) ∧
    (![(p1p1Coord τ2 τ1 (u 0, u 1)).1, (p1p1Coord τ2 τ1 (u 0, u 1)).2] : H3ModQ) ∈ B_t1}
  let B_s2 : Set H3ModQ := {u ∈ Vs | (σ2.1 ≠ σ1.1 → u 0 ≠ 0) ∧ (σ2.2 ≠ σ1.2 → u 1 ≠ 0) ∧
    (![(p1p1Coord σ2 σ1 (u 0, u 1)).1, (p1p1Coord σ2 σ1 (u 0, u 1)).2] : H3ModQ) ∈ B_s1}
  have hBt2_open : IsOpen B_t2 := h4c2c_p1p1_preimage_open hVto hBt1_open
  have hBs2_open : IsOpen B_s2 := h4c2c_p1p1_preimage_open hVso hBs1_open
  have hp1p1_inv : ∀ (α β : P1P1Chart) (z : ℂ × ℂ),
      (α.1 ≠ β.1 → z.1 ≠ 0) → (α.2 ≠ β.2 → z.2 ≠ 0) →
      (β.1 ≠ α.1 → (p1p1Coord α β z).1 ≠ 0) ∧ (β.2 ≠ α.2 → (p1p1Coord α β z).2 ≠ 0) ∧
      p1p1Coord β α (p1p1Coord α β z) = z := fun α β z h1 h2 =>
    h4c2c_p1p1Coord_of_same (h4c2c_p1p1Same_symm (h4c2c_p1p1Same_p1p1Coord h1 h2))
  have hOv_s : OpModOvPair O1 0 i1 i2 (h1SymbolCone B_s2) (h1SymbolCone B_s1) := by
    refine ⟨h4c2c_isOpen_h1SymbolCone hBs2_open,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_,
      h4c2c_isOpen_h1SymbolCone hBs1_open,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_, ?_⟩
    · intro p hp
      have hB1 : (![(p1p1Coord σ2 σ1 p.1).1, (p1p1Coord σ2 σ1 p.1).2] : H3ModQ) ∈ B_s1 := hp.1.2.2.2
      have hSame := h4c2c_p1p1Same_p1p1Coord hp.1.2.1 hp.1.2.2.1
      have hIn2 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p.1) i2 := (Ls.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩).1
      have hIn1' : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 (p1p1Coord σ2 σ1 p.1)) i1 :=
        (Ls1.2.2.2.2.2.2 (p1p1Coord σ2 σ1 p.1, p.2) ⟨hB1.1, hp.2⟩).1
      have hIn1 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 p.1) i1 :=
        (h4c2c_atlasSame_trans hAt1 (hSky1.1 σ2.1 σ2.2 _ σ1.1 σ1.2 _ hSame)
          (h4c2c_atlasInChart_same hIn1')).1
      exact ⟨(hMod1_dom i2 p.1 p.2).mpr ⟨hp.2, hIn2⟩, hp.1.2.1, hp.1.2.2.1, hIn2, hIn1,
        (hSkyPhase1 σ2.1 σ2.2 p.1 p.2 hp.2).2.1 i2 i1 hIn2 hIn1,
        (hMod1_dom i1 _ p.2).mpr ⟨hp.2, hIn1'⟩⟩
    · intro p hp
      set u := (![p.1.1, p.1.2] : H3ModQ)
      have huB : u ∈ B_s1 := hp.1
      have hAngInv := hR1_angInv u (hVs1_sub huB.1).1
      have hSub := hBt1_sub huB.2
      have hu_eq : R1.P.angle (R1.P.angleInv u) = u := hAngInv.2
      have hne1 : σ1.1 ≠ σ2.1 → p.1.1 ≠ 0 := by
        intro hne; have := hSub.2.2.2.2.1 hne; simpa [u, hu_eq] using this
      have hne2 : σ1.2 ≠ σ2.2 → p.1.2 ≠ 0 := by
        intro hne; have := hSub.2.2.2.2.2.1 hne; simpa [u, hu_eq] using this
      have hVs_mem : (![(p1p1Coord σ1 σ2 p.1).1, (p1p1Coord σ1 σ2 p.1).2] : H3ModQ) ∈ Vs := by
        have := hSub.2.2.2.2.2.2.1; simpa [u, hu_eq] using this
      have hSame := h4c2c_p1p1Same_p1p1Coord hne1 hne2
      have hIn1 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p.1) i1 := (Ls1.2.2.2.2.2.2 p ⟨huB.1, hp.2⟩).1
      have hIn2' : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 (p1p1Coord σ1 σ2 p.1)) i2 :=
        (Ls.2.2.2.2.2.2 (p1p1Coord σ1 σ2 p.1, p.2) ⟨hVs_mem, hp.2⟩).1
      have hIn2 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p.1) i2 :=
        (h4c2c_atlasSame_trans hAt1 (hSky1.1 σ1.1 σ1.2 _ σ2.1 σ2.2 _ hSame)
          (h4c2c_atlasInChart_same hIn2')).1
      exact ⟨(hMod1_dom i1 p.1 p.2).mpr ⟨hp.2, hIn1⟩, hne1, hne2, hIn1, hIn2,
        (hSkyPhase1 σ1.1 σ1.2 p.1 p.2 hp.2).2.1 i1 i2 hIn1 hIn2,
        (hMod1_dom i2 _ p.2).mpr ⟨hp.2, hIn2'⟩⟩
    · intro p hp
      set u := (![p.1.1, p.1.2] : H3ModQ)
      have huB : u ∈ B_s1 := hp.1
      have hAngInv := hR1_angInv u (hVs1_sub huB.1).1
      have hSub := hBt1_sub huB.2
      have hu_eq : R1.P.angle (R1.P.angleInv u) = u := hAngInv.2
      have hne1 : σ1.1 ≠ σ2.1 → p.1.1 ≠ 0 := by
        intro hne; have := hSub.2.2.2.2.1 hne; simpa [u, hu_eq] using this
      have hne2 : σ1.2 ≠ σ2.2 → p.1.2 ≠ 0 := by
        intro hne; have := hSub.2.2.2.2.2.1 hne; simpa [u, hu_eq] using this
      have hinv := hp1p1_inv σ1 σ2 p.1 hne1 hne2
      refine ⟨⟨by have := hSub.2.2.2.2.2.2.1; simpa [u, hu_eq] using this,
        hinv.1, hinv.2.1, ?_⟩, hp.2⟩
      change (![(p1p1Coord σ2 σ1 (p1p1Coord σ1 σ2 p.1)).1,
        (p1p1Coord σ2 σ1 (p1p1Coord σ1 σ2 p.1)).2] : H3ModQ) ∈ B_s1
      rw [hinv.2.2]; exact huB
  have hOv_t : OpModOvPair O2 x2 j1 j2 (h1SymbolCone B_t2) (h1SymbolCone B_t1) := by
    refine ⟨h4c2c_isOpen_h1SymbolCone hBt2_open,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_,
      h4c2c_isOpen_h1SymbolCone hBt1_open,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_, ?_⟩
    · intro p hp
      have hSame := h4c2c_p1p1Same_p1p1Coord hp.1.2.1 hp.1.2.2.1
      have hIn2 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 p.1) j2 := (Lt.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩).1
      have hIn1' : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 (p1p1Coord τ2 τ1 p.1)) j1 :=
        (Lt1.2.2.2.2.2.2 (p1p1Coord τ2 τ1 p.1, p.2) ⟨hBt1_sub_Vt1 hp.1.2.2.2, hp.2⟩).1
      have hIn1 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 p.1) j1 :=
        (h4c2c_atlasSame_trans hAt2 (hSky2.1 τ2.1 τ2.2 _ τ1.1 τ1.2 _ hSame)
          (h4c2c_atlasInChart_same hIn1')).1
      exact ⟨(hMod2_dom j2 p.1 p.2).mpr ⟨hp.2, hIn2⟩, hp.1.2.1, hp.1.2.2.1, hIn2, hIn1,
        (hSkyPhase2 τ2.1 τ2.2 p.1 p.2 hp.2).2.1 j2 j1 hIn2 hIn1,
        (hMod2_dom j1 _ p.2).mpr ⟨hp.2, hIn1'⟩⟩
    · intro p hp
      have hSub := hBt1_sub hp.1
      have hSame := h4c2c_p1p1Same_p1p1Coord hSub.2.1 hSub.2.2.1
      have hIn1 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 p.1) j1 := hSub.2.2.2.2.2.2.2.1
      have hIn2' : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2 :=
        (Lt.2.2.2.2.2.2 (p1p1Coord τ1 τ2 p.1, p.2) ⟨hSub.2.2.2.1, hp.2⟩).1
      have hIn2 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 p.1) j2 :=
        (h4c2c_atlasSame_trans hAt2 (hSky2.1 τ1.1 τ1.2 _ τ2.1 τ2.2 _ hSame)
          (h4c2c_atlasInChart_same hIn2')).1
      exact ⟨(hMod2_dom j1 p.1 p.2).mpr ⟨hp.2, hIn1⟩, hSub.2.1, hSub.2.2.1, hIn1, hIn2,
        (hSkyPhase2 τ1.1 τ1.2 p.1 p.2 hp.2).2.1 j1 j2 hIn1 hIn2,
        (hMod2_dom j2 _ p.2).mpr ⟨hp.2, hIn2'⟩⟩
    · intro p hp
      have hSub := hBt1_sub hp.1
      have hinv := hp1p1_inv τ1 τ2 p.1 hSub.2.1 hSub.2.2.1
      refine ⟨⟨hSub.2.2.2.1, hinv.1, hinv.2.1, ?_⟩, hp.2⟩
      change (![(p1p1Coord τ2 τ1 (p1p1Coord τ1 τ2 p.1)).1,
        (p1p1Coord τ2 τ1 (p1p1Coord τ1 τ2 p.1)).2] : H3ModQ) ∈ B_t1
      rw [hinv.2.2]; exact hp.1
  have hLov : OpModDomLiftsInto O2 x2 j1 U_ov (h1SymbolCone B_t1) := by
    refine ⟨hUov_open, hUov_conic,
      fun z hz => (hStruct2.2.1 j1 j2).2.2 (hBy_sub hz).1,
      h4c2c_isOpen_h1SymbolCone hBt1_open,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => Lt1.2.2.2.2.2.1 ⟨hBt1_sub_Vt1 hp.1, hp.2⟩,
      fun p hp => ⟨(hBt1_sub hp.1).2.2.2.2.2.2.2.1, ?_⟩⟩
    refine ⟨hp.2, ?_⟩
    simpa [h4c2c_contact_phase_recovers _ hp.2] using (hBt1_sub hp.1).2.2.2.2.2.2.2.2
  have hv2 : opModIsAnalytic 0 (h1SymbolCone B_s2) v.val :=
    h4c2c_opModIsAnalytic_mono (W2 := h1SymbolCone Vs) (h4c2c_isOpen_h1SymbolCone hBs2_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hp.1.1, hp.2⟩) v.property
  have hDescent : opModEqOn (h1SymbolCone B_t1)
      (comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val))
      (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val))) := by
    refine hComp_ov i1 i2 j1 j2 (h1SymbolCone B_s2) (h1SymbolCone B_t1)
      ⟨h4c2c_isOpen_h1SymbolCone hBs2_open,
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩⟩
      (fun p hp => ⟨hR_Ws ⟨(hVs hp.1.1).1, hp.2⟩, hOv_s.2.2.1 hp⟩)
      ⟨h4c2c_isOpen_h1SymbolCone hBt1_open,
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩⟩
      ?_ ?_ 0 v.val hv2
    · intro pt' hpt'
      have hSub := hBt1_sub hpt'.1
      have hTgt1 : pt' ∈ opCompModDtgtV2 O1 O2 h i1 j1 :=
        hR1_Wt ⟨R1.in_parent (hVt1_sub hSub.1), hpt'.2⟩
      have hTgt2 : (p1p1Coord τ1 τ2 pt'.1, pt'.2) ∈ opCompModDtgtV2 O1 O2 h i2 j2 :=
        hR_Wt ⟨R.in_parent (hVt hSub.2.2.2.1), hpt'.2⟩
      have hOv_pt : pt' ∈ opCompModDov O1 O2 h i1 i2 j1 j2 :=
        ⟨hTgt1.1, hSub.2.1, hSub.2.2.1, (hOv_t.2.2.2.2.2.1 hpt').2.2.2.2.1, hTgt2.1,
          hBy_sub (hLov.2.2.2.2.2.2 pt' hpt').2⟩
      exact ⟨hOv_pt, hTgt1, hTgt2⟩
    · intro pt' hpt' q_s1 hMaps
      set u := (![pt'.1.1, pt'.1.2] : H3ModQ)
      have hSub := hBt1_sub hpt'.1
      have hA1 := hR1_ang u (R1.in_parent (hVt1_sub hSub.1))
      have hq_same : AtlasSame O1.OY O1.phiY (O1.Q 0 σ1.1 σ1.2 q_s1)
          (O1.Q 0 σ1.1 σ1.2 (R1.P.angle u 0, R1.P.angle u 1)) := by
        obtain ⟨r1, hr1_s, hr1_in, hr1_m⟩ := hMaps_fwd _ _ hMaps
        have hA1' : AtlasMapsTo (opToCalibratedAffine O1).O (opToCalibratedAffine O1).phi
            (opToCalibratedAffine O2).O (opToCalibratedAffine O2).phi h.Vsrc h.f
            (O1.Q 0 σ1.1 σ1.2 (R1.P.angle u 0, R1.P.angle u 1)) (O2.Q x2 τ1.1 τ1.2 pt'.1) := by
          change AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f
            (O1.Q 0 (O1.modPatch R1.P.i).1 (O1.modPatch R1.P.i).2 (R1.P.angle u 0, R1.P.angle u 1))
            (O2.Q (comp.affHom.base 0) (O2.modPatch R1.P.j).1 (O2.modPatch R1.P.j).2 pt'.1)
          simpa [u] using hA1.2.2
        obtain ⟨r2, hr2_s, hr2_in, hr2_m⟩ := hMaps_fwd _ _ hA1'
        have hr12 := h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hr1_s) hr2_s
        exact h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 hr1_m)
          (h4c2c_atlasSame_trans hAt1 (hfInv_map.1 r1 r2 hr1_in hr2_in hr12) hr2_m)
      have hq_p1 := hSky1.2.1.1 σ1.1 σ1.2 q_s1 σ1.1 σ1.2 (R1.P.angle u 0, R1.P.angle u 1) hq_same
      have hq_eq : q_s1 = (R1.P.angle u 0, R1.P.angle u 1) := by
        have := (h4c2c_p1p1Coord_of_same hq_p1).2.2
        simpa [p1p1Coord, p1FactorCoord] using this
      rw [hq_eq]
      have hInBs1 : ((R1.P.angle u 0, R1.P.angle u 1), pt'.2) ∈ h1SymbolCone B_s1 :=
        ⟨by simpa [u, h4c2c_fin2_eta] using hMap_B1 hpt'.1, hpt'.2⟩
      exact hOv_s.2.2.2.2.2.2 _ hInBs1
  have hLs1' : OpModDomLiftsInto O1 0 i1 Us1 (h1SymbolCone B_s1) :=
    h4c2c_lifts_mono Ls1 (h4c2c_isOpen_h1SymbolCone hBs1_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hBs1_sub_Vs1 hp.1, hp.2⟩)
  have hLs2' : OpModDomLiftsInto O1 0 i2 Us (h1SymbolCone B_s2) :=
    h4c2c_lifts_mono Ls (h4c2c_isOpen_h1SymbolCone hBs2_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hp.1.1, hp.2⟩)
  have hLt2' : OpModDomLiftsInto O2 x2 j2 Ut (h1SymbolCone B_t2) :=
    h4c2c_lifts_mono Lt (h4c2c_isOpen_h1SymbolCone hBt2_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hp.1.1, hp.2⟩)
  have hp2_Bs2 : p2_q ∈ B_s2 :=
    ⟨hps_Vs, hCoord_s21.1, hCoord_s21.2.1, by
      simpa [p1_2, p1_q, hCoord_s21.2.2, h4c2c_fin2_eta] using hMap_B1 hq1_Bt1⟩
  have hq2_Bt2 : q ∈ B_t2 :=
    ⟨hqt_Vt, hCoord_t21.1, hCoord_t21.2.1, by
      simpa [hCoord_t21.2.2, h4c2c_fin2_eta] using hq1_Bt1⟩
  exact ⟨Us1, U_ov, B_s1, B_s2, B_t1, B_t2, hBs1_open, hBs2_open, hBt1_open, hBt2_open,
    hBs1_sub_Vs1.trans hVs1_sub, hBt1_sub_Vt1.trans hVt1_sub,
    fun _ hu => hu.1, fun _ hu => hu.1,
    hMap_B1, hMapInv_B1, hq1_Bt1, hp2_Bs2, hq2_Bt2,
    hLs1', hLs2', hLt2', hLov, hOv_s, hOv_t,
    hUov_open, hUov_conic, hBy_sub, hDescent⟩

/-! ### 3. Universal Rooted Slit-Mark Overlap Propagation & Strict Scaling Rejection -/

private lemma h4c2c_clause2_propagate {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0))
    (hComp : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct)
    (R : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct) :
    h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod := by
  let h := comp.affHom; let x2 := h.base 0
  have hComp_orig := hComp
  rcases hComp with ⟨_, hMod2, _, _, _, hComp_TOp, _, hComp_FMod, _, ⟨_, hhF⟩,
    ⟨cover, hCoverSky, hCoverSlit⟩⟩
  have hhF0 := hhF.self_of_nhds
  obtain ⟨W1_mod, hW1_mod_mem, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_mem)
  rcases hMod1 with ⟨_, hMod1_dom, _, _, _, _, _, _, _, _, _, _, _, _, hMod1_tau,
    _, _, _, _, _, hMod1_sky, hMod1_skyCoc⟩
  rcases hMod2 with ⟨_, hMod2_dom, _, _, _, hMod2_an, _, _, _, _, _, _, _, _, hMod2_tau,
    _, _, _, _, _, hMod2_sky, hMod2_skyCoc⟩
  refine ⟨h4c2c_window_exists_subpairs R, ?_⟩
  intro q hq Vs Vt hVso hVs hVto hVt hMap _ Us Ut Ls Lt Is It zs zt hzs hzt
    ps pt hps hpt hs ht v
  set i2 := R.P.i; set j2 := R.P.j
  set σ2 := O1.modPatch i2; set τ2 := O2.modPatch j2
  rcases R.P.spec with ⟨_, _, _, hR_Ws, hR_Wt, _, _, hR_ang, _, _⟩
  have hPair2 : OpCompModPair O1 O2 h i2 j2 (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h4c2c_isOpen_h1SymbolCone hVso,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => hR_Ws ⟨(hVs hp.1).1, hp.2⟩,
      h4c2c_isOpen_h1SymbolCone hVto,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => hR_Wt ⟨R.in_parent (hVt hp.1), hp.2⟩,
      fun pt' hpt' => by
        set u := (![pt'.1.1, pt'.1.2] : H3ModQ)
        have hu : u ∈ Vt := hpt'.1
        have hA := hR_ang u (R.in_parent (hVt hu))
        refine ⟨(R.P.angle u 0, R.P.angle u 1), ⟨?_, hpt'.2⟩, ?_⟩
        · simpa [u, h4c2c_fin2_eta] using hMap hu
        · simpa [u] using hA.2.2⟩
  have hf2 : opModIsAnalytic 0 (h1SymbolCone Vt) (comp.FMod i2 j2 v.val) :=
    ((hComp_FMod i2 j2).1 _ _ hPair2).2.2.2 0 v.val v.property
  refine ⟨hf2, ?_⟩
  obtain ⟨R1, hR1_mem, w1, hSame_t, hw1_mem⟩ := hCoverSky τ2.1 τ2.2 (q 0, q 1)
  set i1 := R1.P.i; set j1 := R1.P.j
  set σ1 := O1.modPatch i1; set τ1 := O2.modPatch j1
  set q1 : H3ModQ := ![w1.1, w1.2]
  have hq1_mem : q1 ∈ R1.window := hw1_mem
  set p1_2 : ℂ × ℂ := (R1.P.angle q1 0, R1.P.angle q1 1)
  set p2_2 : ℂ × ℂ := (R.P.angle q 0, R.P.angle q 1)
  have hSame_t' : P1P1Same τ2.1 τ2.2 (q 0, q 1) τ1.1 τ1.2 (q1 0, q1 1) := by
    simpa [q1] using hSame_t
  obtain ⟨hSame_s12, hQ2_j1, _, hQ1_i1, hQ1_i2', hu1_ne, hu2_ne, hc2_ne, hUnitCoc,
    ⟨B_y, hBy_open, hy1'_By, hBy_sub⟩⟩ :=
    h4c2c_prop_point_and_dov hO1 hO2 hLoc2 hComp_orig R R1 hq hq1_mem hSame_t'
  have hps_Vs : R.P.angle q ∈ Vs := by
    have : (![ps.1.1, ps.1.2] : H3ModQ) = R.P.angle q := by rw [hps]; exact h4c2c_fin2_eta _
    rw [← this]; exact hs.1
  have hqt_Vt : q ∈ Vt := by
    have : (![pt.1.1, pt.1.2] : H3ModQ) = q := by rw [hpt]; exact h4c2c_fin2_eta _
    rw [← this]; exact ht.1
  obtain ⟨Us1, U_ov, B_s1, B_s2, B_t1, B_t2, hBs1o, hBs2o, hBt1o, hBt2o,
    hBs1_sub, hBt1_sub, hBs2_sub, hBt2_sub, hMap_B1, hMapInv_B1,
    hq1_Bt1, hp2_Bs2, hq2_Bt2, hLs1', hLs2', hLt2', hLov, hOv_s, hOv_t,
    hUov_open, hUov_conic, hUov_sub_dov, hDescent⟩ :=
    h4c2c_prop_overlap_boxes hO1 hO2 hLoc2 hComp_orig R R1 (hCoverSlit R1 hR1_mem).1
      hq hq1_mem hSame_t' hSame_s12 hQ2_j1 hBy_open hy1'_By hBy_sub
      hVso hVs hVto hVt hMap Ls Lt hps_Vs hqt_Vt v
  have hCoord_t12 := h4c2c_p1p1Coord_of_same (h4c2c_p1p1Same_symm hSame_t')
  have hCoord_s12 := h4c2c_p1p1Coord_of_same hSame_s12
  have hCoord_s12' : p1p1Coord σ1 σ2 p1_2 = p2_2 := hCoord_s12.2.2
  have hv2 : opModIsAnalytic 0 (h1SymbolCone B_s2) v.val :=
    h4c2c_opModIsAnalytic_mono (W2 := h1SymbolCone Vs) (h4c2c_isOpen_h1SymbolCone hBs2o)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hBs2_sub hp.1, hp.2⟩) v.property
  have hf2_B : opModIsAnalytic 0 (h1SymbolCone B_t2) (comp.FMod i2 j2 v.val) :=
    h4c2c_opModIsAnalytic_mono (W2 := h1SymbolCone Vt) (h4c2c_isOpen_h1SymbolCone hBt2o)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hBt2_sub hp.1, hp.2⟩) hf2
  have hTau1_ana : opModIsAnalytic 0 (h1SymbolCone B_s1) (O1.tauMod 0 i1 i2 v.val) :=
    (hMod1_tau i1 i2 _ _ hOv_s).2.2.2 0 v.val hv2
  have hTau2_ana : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val)) :=
    (hMod2_tau j1 j2 _ _ hOv_t).2.2.2 0 _ hf2_B
  have hTOp_ana : f1ZIsAnalytic 0 U_ov (comp.TOp i1 i2 j1 j2) :=
    h4c2c_f1ZIsAnalytic_mono hUov_open hUov_conic hUov_sub_dov (hComp_TOp i1 i2 j1 j2).1
  have hTOp_unit : f1FirstUnitClass U_ov (comp.TOp i1 i2 j1 j2) :=
    h4c2c_f1FirstUnitClass_mono hUov_sub_dov (hComp_TOp i1 i2 j1 j2).2.1
  have hAct_ana : opModIsAnalytic 0 (h1SymbolCone B_t1)
      (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val))) := by
    simpa using hMod2_an j1 U_ov (h1SymbolCone B_t1) 0 0 _ _ hLov hTOp_ana hTau2_ana
  obtain ⟨Is1', zs1', hzs1', hps1'⟩ := h4c2c_slit_cover σ1 p1_2 hs.2
  obtain ⟨It1', zt1', hzt1', hpt1'⟩ := h4c2c_slit_cover τ1 (q1 0, q1 1) ht.2
  have hp1'_Bs1 : h1RootOpMarkV1 Is1' zs1' ∈ h1SymbolCone B_s1 := by
    rw [hps1']; exact ⟨by simpa [p1_2, h4c2c_fin2_eta] using hMap_B1 hq1_Bt1, hs.2⟩
  have hq1'_Bt1 : h1RootOpMarkV1 It1' zt1' ∈ h1SymbolCone B_t1 := by
    rw [hpt1']; exact ⟨by simpa [h4c2c_fin2_eta] using hq1_Bt1, ht.2⟩
  have hp2'_Bs2 : ps ∈ h1SymbolCone B_s2 :=
    ⟨by rw [hps]; simpa [p2_2, h4c2c_fin2_eta] using hp2_Bs2, hs.2⟩
  have hq2'_Bt2 : pt ∈ h1SymbolCone B_t2 :=
    ⟨by rw [hpt]; simpa [h4c2c_fin2_eta] using hq2_Bt2, ht.2⟩
  obtain ⟨hf1_tau', hR1_eq', _⟩ := (hCoverSlit R1 hR1_mem).2 q1 hq1_mem B_s1 B_t1 hBs1o
    hBs1_sub hBt1o hBt1_sub hMap_B1 hMapInv_B1 Us1 U_ov hLs1' hLov Is1' It1' zs1' zt1' hzs1' hzt1'
    (by simp [hps1', p1_2]) (by simp [hpt1']) hp1'_Bs1 hq1'_Bt1
    ⟨O1.tauMod 0 i1 i2 v.val, hTau1_ana⟩
  have hνs1'_ne : h1ProjectiveFlatReadV1 (Cs.flat 0) Is1' zs1' ≠ 0 :=
    h4c2c_flat_read_ne_zero (Cs.flat_iso 0 ⟨R1.s, R1.source_base⟩) hzs1'
  have hνt1'_ne : h1ProjectiveFlatReadV1 (Ct.flat x2) It1' zt1' ≠ 0 :=
    h4c2c_flat_read_ne_zero (Ct.flat_iso x2 ⟨R1.t, R1.target_base⟩) hzt1'
  have hSingleT1 := h4c2c_singleLine_angular_eq Ct R1.target_base R1.target_index
    ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
    (Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
      ⟨comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hf1_tau'⟩⟩)
  have hSingleS1 := h4c2c_singleLine_angular_eq Cs R1.source_base R1.source_index
    ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
    (Quot.mk _ ⟨Us1, h1SymbolCone B_s1, hLs1', hp1'_Bs1, ⟨O1.tauMod 0 i1 i2 v.val, hTau1_ana⟩⟩)
  have hAng1' :
      h1GermAngularReadV1 (Ct.line R1.t) x2 R1.target_base (h1RootOpMarkV1 It1' zt1')
        ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
        (R1.target_index ▸ Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
          ⟨comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hf1_tau'⟩⟩) =
      ((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (h1RootOpMarkV1 Is1' zs1')
          ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
          (R1.source_index ▸ Quot.mk _ ⟨Us1, h1SymbolCone B_s1, hLs1', hp1'_Bs1,
            ⟨O1.tauMod 0 i1 i2 v.val, hTau1_ana⟩⟩) := by
    simp only [h1GermSlitReadV1] at hR1_eq'
    rw [hSingleT1, hSingleS1] at hR1_eq'
    have hmul :
        h1GermAngularReadV1 (Ct.line R1.t) x2 R1.target_base (h1RootOpMarkV1 It1' zt1')
          ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
          (R1.target_index ▸ Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
            ⟨comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hf1_tau'⟩⟩) *
        (h1ProjectiveFlatReadV1 (Ct.flat x2) It1' zt1' *
          h1ProjectiveFlatReadV1 (Cs.flat 0) Is1' zs1') =
        (((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
          h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (h1RootOpMarkV1 Is1' zs1')
            ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
            (R1.source_index ▸ Quot.mk _ ⟨Us1, h1SymbolCone B_s1, hLs1', hp1'_Bs1,
              ⟨O1.tauMod 0 i1 i2 v.val, hTau1_ana⟩⟩)) *
        (h1ProjectiveFlatReadV1 (Ct.flat x2) It1' zt1' *
          h1ProjectiveFlatReadV1 (Cs.flat 0) Is1' zs1') := by
      linear_combination hR1_eq'
    exact mul_right_cancel₀ (mul_ne_zero hνt1'_ne hνs1'_ne) hmul
  have hGerm_lhs' :
      (Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j1) (p := h1RootOpMarkV1 It1' zt1'))
        ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
          ⟨comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hf1_tau'⟩⟩ :
        H1RootGermV1 O2 x2 j1 (h1RootOpMarkV1 It1' zt1')) =
      Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
        ⟨O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val), hTau2_ana⟩⟩ := by
    have h1 := h4c2c_germ_restrict_eq O2 x2 j1 hLov hLov hq1'_Bt1 hq1'_Bt1 Subset.rfl Subset.rfl
      ⟨comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v.val), hf1_tau'⟩
      ⟨O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val)), hAct_ana⟩
      hDescent
    exact h1.trans (h4c2c_germ_unit_invariant O2 x2 j1 U_ov (h1SymbolCone B_t1) _ hLov hq1'_Bt1
      (comp.TOp i1 i2 j1 j2) hTOp_ana hTOp_unit ⟨_, hTau2_ana⟩ hAct_ana)
  rw [hGerm_lhs'] at hAng1'
  have hCt_ang :
      h1GermAngularReadV1 (Ct.line R1.t) x2 R1.target_base (h1RootOpMarkV1 It1' zt1')
        ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
        (R1.target_index ▸ Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, hLov, hq1'_Bt1,
          ⟨O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v.val), hTau2_ana⟩⟩) =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
        h1GermAngularReadV1 (Ct.line R.t) x2 R.target_base pt
          ⟨R.in_target (hVt ht.1), ht.2⟩
          (R.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone B_t2, hLt2', hq2'_Bt2,
            ⟨comp.FMod i2 j2 v.val, hf2_B⟩⟩) := by
    have haux : ∀ (j1' j2' : κ) (hT1 : Ct.index R1.t = j1') (hT2 : Ct.index R.t = j2')
        (hov : OpModOvPair O2 x2 j1' j2' (h1SymbolCone B_t2) (h1SymbolCone B_t1))
        (La : OpModDomLiftsInto O2 x2 j1' U_ov (h1SymbolCone B_t1))
        (Lb : OpModDomLiftsInto O2 x2 j2' Ut (h1SymbolCone B_t2))
        (hf0 : opModIsAnalytic 0 (h1SymbolCone B_t1) (O2.tauMod x2 j1' j2' (comp.FMod i2 j2 v.val)))
        (hpt0 : p1p1Coord (O2.modPatch j1') (O2.modPatch j2') (h1RootOpMarkV1 It1' zt1').1 = pt.1),
        h1GermAngularReadV1 (Ct.line R1.t) x2 R1.target_base (h1RootOpMarkV1 It1' zt1')
          ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
          (hT1 ▸ Quot.mk _ ⟨U_ov, h1SymbolCone B_t1, La, hq1'_Bt1,
            ⟨O2.tauMod x2 j1' j2' (comp.FMod i2 j2 v.val), hf0⟩⟩) =
        O2.rootTrans j1' j2' x2 (O2.modPatch j1').1 (O2.modPatch j1').2 (h1RootOpMarkV1 It1' zt1').1 *
          h1GermAngularReadV1 (Ct.line R.t) x2 R.target_base pt
            ⟨R.in_target (hVt ht.1), ht.2⟩
            (hT2 ▸ Quot.mk _ ⟨Ut, h1SymbolCone B_t2, Lb, hq2'_Bt2,
              ⟨comp.FMod i2 j2 v.val, hf2_B⟩⟩) := by
      intro j1' j2' hT1 hT2 hov La Lb hf0 hpt0
      subst hT1 hT2
      exact Ct.angular R1.t R.t x2 R1.target_base R.target_base U_ov Ut
        (h1SymbolCone B_t1) (h1SymbolCone B_t2) hov La Lb
        (fun x hx => ⟨R1.in_target (hBt1_sub hx.1), hx.2⟩)
        (fun x hx => ⟨R.in_target (hVt (hBt2_sub hx.1)), hx.2⟩)
        (h1RootOpMarkV1 It1' zt1') pt hpt0 hq1'_Bt1 hq2'_Bt2
        ⟨R1.in_target (hBt1_sub hq1'_Bt1.1), hq1'_Bt1.2⟩
        ⟨R.in_target (hVt ht.1), ht.2⟩ ⟨comp.FMod i2 j2 v.val, hf2_B⟩ hf0
    simpa [hpt1', τ1] using haux j1 j2 R1.target_index R.target_index hOv_t hLov hLt2' hTau2_ana
      (by simp [hpt1', hpt, τ1, τ2, hCoord_t12.2.2])
  have hCs_ang :
      h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (h1RootOpMarkV1 Is1' zs1')
        ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
        (R1.source_index ▸ Quot.mk _ ⟨Us1, h1SymbolCone B_s1, hLs1', hp1'_Bs1,
          ⟨O1.tauMod 0 i1 i2 v.val, hTau1_ana⟩⟩) =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 *
        h1GermAngularReadV1 (Cs.line R.s) 0 R.source_base ps
          ⟨(hVs hs.1).2, hs.2⟩
          (R.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone B_s2, hLs2', hp2'_Bs2, ⟨v.val, hv2⟩⟩) := by
    have haux : ∀ (i1' i2' : ι) (hS1 : Cs.index R1.s = i1') (hS2 : Cs.index R.s = i2')
        (hov : OpModOvPair O1 0 i1' i2' (h1SymbolCone B_s2) (h1SymbolCone B_s1))
        (La : OpModDomLiftsInto O1 0 i1' Us1 (h1SymbolCone B_s1))
        (Lb : OpModDomLiftsInto O1 0 i2' Us (h1SymbolCone B_s2))
        (hf0 : opModIsAnalytic 0 (h1SymbolCone B_s1) (O1.tauMod 0 i1' i2' v.val))
        (hps0 : p1p1Coord (O1.modPatch i1') (O1.modPatch i2') (h1RootOpMarkV1 Is1' zs1').1 = ps.1),
        h1GermAngularReadV1 (Cs.line R1.s) 0 R1.source_base (h1RootOpMarkV1 Is1' zs1')
          ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
          (hS1 ▸ Quot.mk _ ⟨Us1, h1SymbolCone B_s1, La, hp1'_Bs1,
            ⟨O1.tauMod 0 i1' i2' v.val, hf0⟩⟩) =
        O1.rootTrans i1' i2' 0 (O1.modPatch i1').1 (O1.modPatch i1').2 (h1RootOpMarkV1 Is1' zs1').1 *
          h1GermAngularReadV1 (Cs.line R.s) 0 R.source_base ps
            ⟨(hVs hs.1).2, hs.2⟩
            (hS2 ▸ Quot.mk _ ⟨Us, h1SymbolCone B_s2, Lb, hp2'_Bs2, ⟨v.val, hv2⟩⟩) := by
      intro i1' i2' hS1 hS2 hov La Lb hf0 hps0
      subst hS1 hS2
      exact Cs.angular R1.s R.s 0 R1.source_base R.source_base Us1 Us
        (h1SymbolCone B_s1) (h1SymbolCone B_s2) hov La Lb
        (fun x hx => ⟨(hBs1_sub hx.1).2, hx.2⟩)
        (fun x hx => ⟨(hVs (hBs2_sub hx.1)).2, hx.2⟩)
        (h1RootOpMarkV1 Is1' zs1') ps hps0 hp1'_Bs1 hp2'_Bs2
        ⟨(hBs1_sub hp1'_Bs1.1).2, hp1'_Bs1.2⟩
        ⟨(hVs hs.1).2, hs.2⟩ ⟨v.val, hv2⟩ hf0
    simpa [hps1', σ1] using haux i1 i2 R1.source_index R.source_index hOv_s hLs1' hLs2' hTau1_ana
      (by rw [hps1', hps]; exact hCoord_s12')
  have hGerm_s2 :
      (Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i2) (p := ps))
        ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩ : H1RootGermV1 O1 0 i2 ps) =
      Quot.mk _ ⟨Us, h1SymbolCone B_s2, hLs2', hp2'_Bs2, ⟨v.val, hv2⟩⟩ :=
    h4c2c_germ_restrict_eq O1 0 i2 Ls hLs2' hs hp2'_Bs2 Subset.rfl
      (fun p hp => ⟨hBs2_sub hp.1, hp.2⟩) v ⟨v.val, hv2⟩ h4c2c_opModEqOn_refl
  have hGerm_t2 :
      (Quot.mk (H1RootGermRelV1 (O := O2) (x := x2) (i := j2) (p := pt))
        ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨comp.FMod i2 j2 v.val, hf2⟩⟩ :
        H1RootGermV1 O2 x2 j2 pt) =
      Quot.mk _ ⟨Ut, h1SymbolCone B_t2, hLt2', hq2'_Bt2, ⟨comp.FMod i2 j2 v.val, hf2_B⟩⟩ :=
    h4c2c_germ_restrict_eq O2 x2 j2 Lt hLt2' ht hq2'_Bt2 Subset.rfl
      (fun p hp => ⟨hBt2_sub hp.1, hp.2⟩) ⟨comp.FMod i2 j2 v.val, hf2⟩ ⟨comp.FMod i2 j2 v.val, hf2_B⟩
      h4c2c_opModEqOn_refl
  set y1' := atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (q1 0, q1 1)) j1
  set y1 := atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p1_2) i1
  set y2 := atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p2_2) i2
  have hSkyCoc1 : O1.cY i1 i2 y1 * O1.skyFrame 0 i1 p1_2 =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * O1.skyFrame 0 i2 p2_2 := by
    have hmem : (p1_2, (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2 :=
      hOv_s.2.2.2.2.2.1 ⟨by simpa [p1_2, h4c2c_fin2_eta] using hMap_B1 hq1_Bt1, one_ne_zero⟩
    have h1 := hMod1_skyCoc i1 i2 (p1_2, 1) hmem
    change O1.cY i1 i2 y1 * O1.skyFrame 0 i1 p1_2 =
      O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * O1.skyFrame 0 i2 (p1p1Coord σ1 σ2 p1_2) at h1
    rwa [hCoord_s12'] at h1
  have hSkyCoc2 : O2.cY j1 j2 y1' * O2.skyFrame x2 j1 (q1 0, q1 1) =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * O2.skyFrame x2 j2 (q 0, q 1) := by
    have hmem : ((q1 0, q1 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j1 j2 :=
      hOv_t.2.2.2.2.2.1 ⟨by simpa [h4c2c_fin2_eta] using hq1_Bt1, one_ne_zero⟩
    simpa [y1', τ1, τ2, hCoord_t12.2.2] using hMod2_skyCoc j1 j2 _ hmem
  have hSk1_ne : O1.skyFrame 0 i1 p1_2 ≠ 0 :=
    (hMod1_sky i1 (p1_2, 1) ((hMod1_dom i1 p1_2 1).mpr ⟨one_ne_zero, hQ1_i1⟩)).2
  have hSk1'_ne : O1.skyFrame 0 i2 p2_2 ≠ 0 :=
    (hMod1_sky i2 (p2_2, 1) ((hMod1_dom i2 p2_2 1).mpr ⟨one_ne_zero, hQ1_i2'⟩)).2
  have hSk2_ne : O2.skyFrame x2 j1 (q1 0, q1 1) ≠ 0 :=
    (hMod2_sky j1 ((q1 0, q1 1), 1) ((hMod2_dom j1 (q1 0, q1 1) 1).mpr ⟨one_ne_zero, hQ2_j1⟩)).2
  have hRoot2_ne : O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hSkyCoc2; exact mul_ne_zero hc2_ne hSk2_ne hSkyCoc2
  have hCF : R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 =
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R.contactFactor q := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor]
    exact h4c2c_prop_cocycle_cancel hu1_ne hu2_ne hSk1_ne hSk1'_ne hc2_ne hSkyCoc1 hSkyCoc2 hUnitCoc
  have hAng2 :
      h1GermAngularReadV1 (Ct.line R.t) x2 R.target_base pt
        ⟨R.in_target (hVt ht.1), ht.2⟩
        (R.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨comp.FMod i2 j2 v.val, hf2⟩⟩) =
      ((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) *
        h1GermAngularReadV1 (Cs.line R.s) 0 R.source_base ps
          ⟨(hVs hs.1).2, hs.2⟩
          (R.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by
    rw [hCt_ang, hCs_ang] at hAng1'
    rw [hGerm_t2, hGerm_s2]
    set A2 := h1GermAngularReadV1 (Ct.line R.t) x2 R.target_base pt
      ⟨R.in_target (hVt ht.1), ht.2⟩
      (R.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone B_t2, hLt2', hq2'_Bt2,
        ⟨comp.FMod i2 j2 v.val, hf2_B⟩⟩)
    set S2 := h1GermAngularReadV1 (Cs.line R.s) 0 R.source_base ps
      ⟨(hVs hs.1).2, hs.2⟩
      (R.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone B_s2, hLs2', hp2'_Bs2, ⟨v.val, hv2⟩⟩)
    have hmul : O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * A2 =
        O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
          (((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) * S2) := by
      calc O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * A2
          = ((O2.coneFrame x2 / O1.coneFrame 0) * R1.contactFactor q1) *
              (O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2 * S2) := hAng1'
        _ = (O2.coneFrame x2 / O1.coneFrame 0) *
              (R1.contactFactor q1 * O1.rootTrans i1 i2 0 σ1.1 σ1.2 p1_2) * S2 := by ring
        _ = (O2.coneFrame x2 / O1.coneFrame 0) *
              (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) * R.contactFactor q) * S2 := by rw [hCF]
        _ = O2.rootTrans j1 j2 x2 τ1.1 τ1.2 (q1 0, q1 1) *
              (((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) * S2) := by ring
    exact mul_left_cancel₀ hRoot2_ne hmul
  have hSingleT := h4c2c_singleLine_angular_eq Ct R.target_base R.target_index
    ⟨R.in_target (hVt ht.1), ht.2⟩
    (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨comp.FMod i2 j2 v.val, hf2⟩⟩)
  have hSingleS := h4c2c_singleLine_angular_eq Cs R.source_base R.source_index
    ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩)
  have hSlit1 :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
        x2 (Set.mem_singleton _) (Ct.flat x2) It zt ⟨R.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨comp.FMod i2 j2 v.val, hf2⟩⟩) *
        h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs =
      ((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) *
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
          0 (Set.mem_singleton _) (Cs.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩
          (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) *
        h1ProjectiveFlatReadV1 (Ct.flat x2) It zt := by
    simp only [h1GermSlitReadV1]
    rw [hSingleT, hSingleS, hAng2]
    ring
  refine ⟨hSlit1, ?_⟩
  intro hSrc
  have hνs_ne : h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs ≠ 0 :=
    h4c2c_flat_read_ne_zero (Cs.flat_iso 0 ⟨R.s, R.source_base⟩) hzs
  rw [hSrc] at hSlit1
  have h2 :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
        x2 (Set.mem_singleton _) (Ct.flat x2) It zt ⟨R.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨comp.FMod i2 j2 v.val, hf2⟩⟩) *
        h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs =
      ((h.unit i2 j2 (atlasCoord O1.phiY
          (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps.1) i2))⁻¹ *
        (O2.skyFrame x2 j2 pt.1 * O2.coneFrame x2) *
        h1ProjectiveFlatReadV1 (Ct.flat x2) It zt) *
        h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs := by
    rw [hSlit1]
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, hps, hpt]
    change ((O2.coneFrame x2 / O1.coneFrame 0) *
        ((h.unit i2 j2 y2)⁻¹ * O2.skyFrame x2 j2 (q 0, q 1) / O1.skyFrame 0 i2 p2_2)) *
        (O1.skyFrame 0 i2 p2_2 * O1.coneFrame 0 * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs) *
        h1ProjectiveFlatReadV1 (Ct.flat x2) It zt =
      ((h.unit i2 j2 y2)⁻¹ * (O2.skyFrame x2 j2 (q 0, q 1) * O2.coneFrame x2) *
        h1ProjectiveFlatReadV1 (Ct.flat x2) It zt) * h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
    field_simp [hhF0.1, hSk1'_ne]
  exact mul_right_cancel₀ hνs_ne h2

private lemma h4c2c_clause2_scaling_reject {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (comp.affHom.base 0))
    (hComp : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs Ct)
    (hStdT : h4RootSliceStandardAtV1 Ct)
    (s : ℂ) (hs_ne : s ≠ 1)
    (hCompS : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi
      ⟨comp.affHom, comp.spin, comp.kOp, comp.TOp,
        fun i j v => opModSmul s (comp.FMod i j v)⟩ Cs Ct) : False := by
  let h := comp.affHom
  let x2 := h.base 0
  obtain ⟨cover_s, hCoverS_sky, hCoverS_slit⟩ := hCompS.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R, hR_mem, w0, _, hw0⟩ := hCoverS_sky false false (0, 0)
  set q : H3ModQ := ![w0.1, w0.2]
  have hq : q ∈ R.window := hw0
  have hR_orig : h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod :=
    h4c2c_clause2_propagate hO1 hO2 hLoc2 hComp R
  have hR_scaled : h4GluedSliceWindowSlitMarkComparisonV1 R
      (fun i j v => opModSmul s (comp.FMod i j v)) := hCoverS_slit R hR_mem
  rcases hComp with ⟨hArr, hMod2, hQ1_Vsrc, _, _, _, _, _, _, ⟨_, hhF⟩, _⟩
  have hhF0 := hhF.self_of_nhds
  rcases hArr with ⟨_, _, _, _, _, _, hf_map, _, _, _, _, hUnit_pullback, _, _⟩
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨W1_mod, hW1_mod_mem, _, hW1_mod, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMod1 : OpIsLocallyStandardModuleAtV2 O1 0 := hW1_mod 0 (mem_of_mem_nhds hW1_mod_mem)
  rcases hMod1 with ⟨_, hMod1_dom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMod1_sky, _⟩
  rcases hMod2 with ⟨_, hMod2_dom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMod2_sky, _⟩
  obtain ⟨Vs, Vt, _, Ut, hVso, hVto, hp_Vs, hq_Vt, hVs, hVt, _, _, _, Lt⟩ := hR_orig.1 q hq
  rcases R.P.spec with ⟨_, _, _, hR_Ws, hR_Wt, hR_angAn, hR_angInvAn, hR_ang, _, _⟩
  let Is : F1ConeCoverIdx := (O1.modPatch R.P.i, false)
  let It : F1ConeCoverIdx := (O2.modPatch R.P.j, false)
  let zs : F1QuadricPt := f1SkyConeChartInv (O1.modPatch R.P.i) (R.P.angle q 0, R.P.angle q 1, 1)
  let zt : F1QuadricPt := f1SkyConeChartInv (O2.modPatch R.P.j) (q 0, q 1, 1)
  have h1_slit : (1 : ℂ) ∈ f1SlitPlane false := by simp [f1SlitPlane]
  have hzs : zs ∈ f1SkyConeSlitDom Is :=
    h4c2c_slit_pt_mem_gen (O1.modPatch R.P.i) false (R.P.angle q 0, R.P.angle q 1) one_ne_zero h1_slit
  have hzt : zt ∈ f1SkyConeSlitDom It :=
    h4c2c_slit_pt_mem_gen (O2.modPatch R.P.j) false (q 0, q 1) one_ne_zero h1_slit
  have hps : h1RootOpMarkV1 Is zs = ((R.P.angle q 0, R.P.angle q 1), 1) :=
    h4c2c_root_mark_slit_pt_gen (O1.modPatch R.P.i) false (R.P.angle q 0, R.P.angle q 1) one_ne_zero
  have hpt : h1RootOpMarkV1 It zt = ((q 0, q 1), 1) :=
    h4c2c_root_mark_slit_pt_gen (O2.modPatch R.P.j) false (q 0, q 1) one_ne_zero
  have hs' : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cs.V R.s) := by
    rw [hps]; exact ⟨by simpa [h4c2c_fin2_eta] using (hVs hp_Vs).2, one_ne_zero⟩
  let g_germ : H1RootGermV1 O1 0 (Cs.index R.s) (h1RootOpMarkV1 Is zs) :=
    ((Cs.line R.s).model 0 R.source_base (h1RootOpMarkV1 Is zs) hs').symm 1
  obtain ⟨rep, hrep⟩ := Quot.exists_rep g_germ
  have hrep_W_open : IsOpen rep.W := rep.lift.2.2.2.1
  have hrep_W_conic := rep.lift.2.2.2.2.1
  let Bs : Set H3ModQ := {u : H3ModQ | ((u 0, u 1), (1 : ℂ)) ∈ rep.W}
  have hBs_open : IsOpen Bs :=
    hrep_W_open.preimage (Continuous.prodMk
      ((continuous_apply 0).prodMk (continuous_apply 1)) continuous_const)
  have hp_Bs : R.P.angle q ∈ Bs := by
    change ((R.P.angle q 0, R.P.angle q 1), (1 : ℂ)) ∈ rep.W
    exact Set.mem_of_eq_of_mem hps.symm rep.at_point
  have hBs_cone : h1SymbolCone Bs ⊆ rep.W := fun p hp => by
    have h1 := (hrep_W_conic _ hp.1).2 p.2 hp.2
    simpa [mul_one] using h1
  let Vt' : Set H3ModQ := Vt ∩ R.P.angle ⁻¹' (Vs ∩ Bs)
  let Vs' : Set H3ModQ := (Vs ∩ Bs) ∩ R.P.angleInv ⁻¹' Vt'
  have hVt'_open : IsOpen Vt' :=
    (hR_angAn.continuousOn.mono (hVt.trans R.in_parent)).isOpen_inter_preimage hVto (hVso.inter hBs_open)
  have hVs'_open : IsOpen Vs' :=
    (hR_angInvAn.continuousOn.mono (fun u hu => (hVs hu.1).1)).isOpen_inter_preimage
      (hVso.inter hBs_open) hVt'_open
  have hq_Vt' : q ∈ Vt' := ⟨hq_Vt, hp_Vs, hp_Bs⟩
  have hp_Vs' : R.P.angle q ∈ Vs' := by
    have hA := hR_ang q (R.in_parent hq)
    exact ⟨⟨hp_Vs, hp_Bs⟩, by simpa [hA.2.1] using hq_Vt'⟩
  have hVs'_sub : Vs' ⊆ R.P.source ∩ Cs.V R.s := fun u hu => hVs hu.1.1
  have hVt'_sub : Vt' ⊆ R.window := fun u hu => hVt hu.1
  have hMap' : Set.MapsTo R.P.angle Vt' Vs' := fun u hu => by
    have hA := hR_ang u (R.in_parent (hVt hu.1))
    exact ⟨hu.2, by simpa [hA.2.1] using hu⟩
  have hMapInv' : Set.MapsTo R.P.angleInv Vs' Vt' := fun u hu => hu.2
  have hConeVs'_sub : h1SymbolCone Vs' ⊆ rep.W := fun p hp => hBs_cone ⟨hp.1.1.2, hp.2⟩
  have hLs' : OpModDomLiftsInto O1 0 R.P.i rep.U (h1SymbolCone Vs') := by
    have hLift : OpModDomLiftsInto O1 0 R.P.i rep.U rep.W := by
      simpa [R.source_index] using rep.lift
    exact h4c2c_lifts_mono hLift (h4c2c_isOpen_h1SymbolCone hVs'_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩) hConeVs'_sub
  have hLt' : OpModDomLiftsInto O2 x2 R.P.j Ut (h1SymbolCone Vt') :=
    h4c2c_lifts_mono Lt (h4c2c_isOpen_h1SymbolCone hVt'_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun p hp => ⟨hp.1.1, hp.2⟩)
  have hv'_ana : opModIsAnalytic 0 (h1SymbolCone Vs') rep.rep.val :=
    h4c2c_opModIsAnalytic_mono (h4c2c_isOpen_h1SymbolCone hVs'_open)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩) hConeVs'_sub rep.rep.property
  let v' : H1SymbolSection (h1SymbolCone Vs') := ⟨rep.rep.val, hv'_ana⟩
  have hs_cone : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs' := by
    rw [hps]; exact ⟨by simpa [h4c2c_fin2_eta] using hp_Vs', one_ne_zero⟩
  have ht_cone : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt' := by
    rw [hpt]; exact ⟨by simpa [h4c2c_fin2_eta] using hq_Vt', one_ne_zero⟩
  obtain ⟨hf_orig, hEq_orig, _⟩ := hR_orig.2 q hq Vs' Vt' hVs'_open hVs'_sub hVt'_open hVt'_sub
    hMap' hMapInv' rep.U Ut hLs' hLt' Is It zs zt hzs hzt
    (by simp [hps]) (by simp [hpt]) hs_cone ht_cone v'
  obtain ⟨hf_scal, hEq_scal, _⟩ := hR_scaled.2 q hq Vs' Vt' hVs'_open hVs'_sub hVt'_open hVt'_sub
    hMap' hMapInv' rep.U Ut hLs' hLt' Is It zs zt hzs hzt
    (by simp [hps]) (by simp [hpt]) hs_cone ht_cone v'
  have hTarget_scal :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
        x2 (Set.mem_singleton _) (Ct.flat x2) It zt ⟨R.in_target (hVt'_sub ht_cone.1), ht_cone.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', ht_cone,
          ⟨opModSmul s (comp.FMod R.P.i R.P.j v'.val), hf_scal⟩⟩) =
      s * h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
        x2 (Set.mem_singleton _) (Ct.flat x2) It zt ⟨R.in_target (hVt'_sub ht_cone.1), ht_cone.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', ht_cone, ⟨comp.FMod R.P.i R.P.j v'.val, hf_orig⟩⟩) := by
    have hSubCone : h1SymbolCone Vt' ⊆ h1SymbolCone (Ct.V R.t) :=
      fun p hp => ⟨R.in_target (hVt'_sub hp.1), hp.2⟩
    have hsmul_std := (hStdT R.t R.target_base Vt' hVt'_open (hVt'_sub.trans R.in_target)).2
      s (comp.FMod R.P.i R.P.j v'.val) hf_orig
    have hreads1 := (h4SingleRootSliceLineV1 Ct R.target_base R.target_index).model_reads
      x2 (Set.mem_singleton _) (h1RootOpMarkV1 It zt) ⟨R.in_target (hVt'_sub ht_cone.1), ht_cone.2⟩
      ⟨Ut, h1SymbolCone Vt', hLt', ht_cone, ⟨opModSmul s (comp.FMod R.P.i R.P.j v'.val), hf_scal⟩⟩
      hSubCone
    have hreads2 := (h4SingleRootSliceLineV1 Ct R.target_base R.target_index).model_reads
      x2 (Set.mem_singleton _) (h1RootOpMarkV1 It zt) ⟨R.in_target (hVt'_sub ht_cone.1), ht_cone.2⟩
      ⟨Ut, h1SymbolCone Vt', hLt', ht_cone, ⟨comp.FMod R.P.i R.P.j v'.val, hf_orig⟩⟩
      hSubCone
    simp only [h1GermSlitReadV1, h1GermAngularReadV1]
    rw [hreads1, hreads2]
    have hpt_eq : opModPrincipal 0 (Ct.standard R.t x2 (opModSmul s (comp.FMod R.P.i R.P.j v'.val)))
        (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2 =
        s * opModPrincipal 0 (Ct.standard R.t x2 (comp.FMod R.P.i R.P.j v'.val))
        (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2 := by
      have h0 := hsmul_std 0 (h1RootOpMarkV1 It zt) ht_cone
      simpa [opModPrincipal, opModSmul] using h0
    rw [hpt_eq]
    have hlin : (h4SingleRootSliceLineV1 Ct R.target_base R.target_index).frame.line
        (x2, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))
        (s * opModPrincipal 0 (Ct.standard R.t x2 (comp.FMod R.P.i R.P.j v'.val))
          (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2) =
      s * (h4SingleRootSliceLineV1 Ct R.target_base R.target_index).frame.line
        (x2, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))
        (opModPrincipal 0 (Ct.standard R.t x2 (comp.FMod R.P.i R.P.j v'.val))
          (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2) := by
      simpa [smul_eq_mul] using
        ((h4SingleRootSliceLineV1 Ct R.target_base R.target_index).frame.line
          (x2, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))).map_smul s
          (opModPrincipal 0 (Ct.standard R.t x2 (comp.FMod R.P.i R.P.j v'.val))
            (h1RootOpMarkV1 It zt).1 (h1RootOpMarkV1 It zt).2)
    rw [hlin]; ring
  have hSrc_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
      0 (Set.mem_singleton _) (Cs.flat 0) Is zs ⟨(hVs'_sub hs_cone.1).2, hs_cone.2⟩
      (Quot.mk _ ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩) ≠ 0 := by
    have hSingleS := h4c2c_singleLine_angular_eq Cs R.source_base R.source_index
      ⟨(hVs'_sub hs_cone.1).2, hs_cone.2⟩
      (Quot.mk _ ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩)
    simp only [h1GermSlitReadV1]
    rw [hSingleS]
    have hGerm_eq :
        (R.source_index ▸ Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := R.P.i)
            (p := h1RootOpMarkV1 Is zs)) ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩ :
          H1RootGermV1 O1 0 (Cs.index R.s) (h1RootOpMarkV1 Is zs)) = g_germ := by
      rw [← hrep]
      have hsub : ∀ (i0 : ι) (hi : Cs.index R.s = i0)
          (Ls0 : OpModDomLiftsInto O1 0 i0 rep.U (h1SymbolCone Vs')),
          (hi ▸ Quot.mk (H1RootGermRelV1 (O := O1) (x := 0) (i := i0)
              (p := h1RootOpMarkV1 Is zs)) ⟨rep.U, h1SymbolCone Vs', Ls0, hs_cone, v'⟩ :
            H1RootGermV1 O1 0 (Cs.index R.s) (h1RootOpMarkV1 Is zs)) = Quot.mk _ rep := by
        intro i0 hi Ls0
        subst hi
        exact (h4c2c_germ_restrict_eq O1 0 (Cs.index R.s) rep.lift Ls0 rep.at_point hs_cone
          Subset.rfl hConeVs'_sub rep.rep v' h4c2c_opModEqOn_refl).symm
      exact hsub R.P.i R.source_index hLs'
    rw [hGerm_eq]
    have hmod1 : (Cs.line R.s).model 0 R.source_base (h1RootOpMarkV1 Is zs) hs' g_germ = 1 :=
      Equiv.apply_symm_apply _ 1
    have hline_ne : (Cs.line R.s).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 Is zs)) 1 ≠ 0 := by
      intro hz
      have h0 := congrArg ((Cs.line R.s).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 Is zs))).symm hz
      simp at h0
    have hνs_ne : h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs ≠ 0 :=
      h4c2c_flat_read_ne_zero (Cs.flat_iso 0 ⟨R.s, R.source_base⟩) hzs
    exact mul_ne_zero (by simp only [h1GermAngularReadV1, hmod1]; exact hline_ne) hνs_ne
  have hνt_ne : h1ProjectiveFlatReadV1 (Ct.flat x2) It zt ≠ 0 :=
    h4c2c_flat_read_ne_zero (Ct.flat_iso x2 ⟨R.t, R.target_base⟩) hzt
  have hCF_ne : R.contactFactor q ≠ 0 := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor]
    set qs := (R.P.angle q 0, R.P.angle q 1)
    set y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 qs) R.P.i
    have hqs_cone : (qs, (1 : ℂ)) ∈ h1SymbolCone R.P.source :=
      ⟨by simpa [qs, h4c2c_fin2_eta] using (hR_ang q (R.in_parent hq)).1, one_ne_zero⟩
    have hq_cone : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone R.P.target :=
      ⟨by simpa [h4c2c_fin2_eta] using R.in_parent hq, one_ne_zero⟩
    have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 qs) R.P.i :=
      ((hMod1_dom R.P.i qs 1).mp (hR_Ws hqs_cone).1.1).2
    have hIn2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) R.P.j :=
      ((hMod2_dom R.P.j (q 0, q 1) 1).mp (hR_Wt hq_cone).1.1).2
    have hVsrc : y ∈ h.Vsrc R.P.i := hQ1_Vsrc _ _ qs R.P.i hIn1
    obtain ⟨r, hr_s, hr_in, hr_m⟩ := (hR_ang q (R.in_parent hq)).2.2
    have hf_same : AtlasSame O2.OY O2.phiY (h.f (R.P.i, y))
        (R.P.j, atlasCoord O2.phiY (O2.Q x2 (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) R.P.j) :=
      h4c2c_atlasSame_trans hAt2
        (hf_map.1 (R.P.i, y) r hVsrc hr_in
          (h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasInChart_same hIn1)) hr_s))
        (h4c2c_atlasSame_trans hAt2 hr_m (h4c2c_atlasInChart_same hIn2))
    have hu_ne : h.unit R.P.i R.P.j y ≠ 0 := (hUnit_pullback R.P.i y R.P.j hVsrc hf_same.1).1
    have hSk1_ne : O1.skyFrame 0 R.P.i qs ≠ 0 :=
      (hMod1_sky R.P.i (qs, 1) ((hMod1_dom R.P.i qs 1).mpr ⟨one_ne_zero, hIn1⟩)).2
    have hSk2_ne : O2.skyFrame x2 R.P.j (q 0, q 1) ≠ 0 :=
      (hMod2_sky R.P.j ((q 0, q 1), 1) ((hMod2_dom R.P.j (q 0, q 1) 1).mpr ⟨one_ne_zero, hIn2⟩)).2
    exact div_ne_zero (mul_ne_zero (inv_ne_zero hu_ne) hSk2_ne) hSk1_ne
  rw [hTarget_scal] at hEq_scal
  have hRHS_ne : ((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) *
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs ⟨(hVs'_sub hs_cone.1).2, hs_cone.2⟩
        (Quot.mk _ ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩) *
      h1ProjectiveFlatReadV1 (Ct.flat x2) It zt ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hhF0.2.1 hhF0.1) hCF_ne) hSrc_ne) hνt_ne
  have hEq_s : s * (((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) *
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs ⟨(hVs'_sub hs_cone.1).2, hs_cone.2⟩
        (Quot.mk _ ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩) *
      h1ProjectiveFlatReadV1 (Ct.flat x2) It zt) =
    1 * (((O2.coneFrame x2 / O1.coneFrame 0) * R.contactFactor q) *
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs ⟨(hVs'_sub hs_cone.1).2, hs_cone.2⟩
        (Quot.mk _ ⟨rep.U, h1SymbolCone Vs', hLs', hs_cone, v'⟩) *
      h1ProjectiveFlatReadV1 (Ct.flat x2) It zt) := by
    exact ((congrArg (s * ·) hEq_orig.symm).trans ((mul_assoc _ _ _).symm.trans hEq_scal)).trans (one_mul _).symm
  exact hs_ne (mul_right_cancel₀ hRHS_ne hEq_s)

theorem S_h_4c2c_rooted_slit_propagation_and_scaling_v1_v1 :
    T_h_4c2c_rooted_slit_propagation_and_scaling_v1 := by
  intro Lam ι κ α β _ _ O1 O2 rho E phi psi comp rs rt Cs Ct hO1 hO2 hLoc2 hComp
  exact ⟨fun R => h4c2c_clause2_propagate hO1 hO2 hLoc2 hComp R,
    fun hStdT s hs hCompS => h4c2c_clause2_scaling_reject hO1 hO2 hLoc2 hComp hStdT s hs hCompS⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
