module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_master_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_reduction_v1

/-!
# Proof of S3.4a1m2a (`S_h_4c2d_lorentz_family_mod_unitary_reduction_v1_v1`)

Slim assembly proving `T_h_4c2d_lorentz_family_mod_unitary_reduction_v1` from:
- S3.4a1m2a2 (`T_h_4c2d_lorentz_family_mod_master_nbhd_v1`): 8 nested open conic phase
  neighborhoods, normalized unitaries `(U₁, U₂, Q_un)`, sheaf-local `(psi_op, Φ)`, and master
  angular neighborhood `V_t0 ∋ ![q_t1.1, q_t1.2]`;
- S3.4a1m2a3 (`T_h_4c2d_lorentz_family_mod_unitary_factor_v1`): 8-chart `OpCompModBiPair` /
  `OpModOvPair` geometry, unitary factorization of `(L_raw, R_raw)`, and linearity;
- S3.4a1m1 (`T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1`): `End(ℳ_0) = ℂ` yielding `(V_t', c)`;
- `c = 1` descent via the common normalized unitary `Q_un` and `O_p.tauMod 0 b₁' b₁` invertibility.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Compact Primitives -/

private lemma s34r_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun l => by fin_cases l <;> rfl

private lemma s34r_h1SymbolCone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have hc : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun l => by
      fin_cases l
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  exact (hV.preimage hc).inter (isOpen_ne.preimage continuous_snd)

private lemma s34r_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s34r_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (h : opModEqOn W u v) : opModEqOn W v u := fun d pt hpt => (h d pt hpt).symm

private lemma s34r_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)

private lemma s34r_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW'o : IsOpen W')
    (hW'c : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W' v := by
  have hToH3 : Continuous (fun p : H3ModPt => ((p.1 0, p.1 1), p.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hSubH : opModToH3Set W' ⊆ opModToH3Set W := fun p hp => hSub hp
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt), hW'o.preimage hToH3,
    fun p hp c hc => (hW'c _ hp).2 c hc, fun p hp => (hW'c _ hp).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun p hp c hc => (hv.2.2.2.2.1 r).2 p (hSubH hp) c hc⟩,
    fun K hKc hKsub => hv.2.2.2.2.2 K hKc (hKsub.trans hSubH)⟩

private lemma s34r_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (hEq : opModEqOn W u v) : opModIsAnalytic d W v := by
  have hEqH : ∀ r p, p ∈ opModToH3Set W → opModToH3Form d u r p.1 p.2 = opModToH3Form d v r p.1 p.2 :=
    fun r p hp => hEq (d - r) ((p.1 0, p.1 1), p.2) hp
  refine ⟨fun k hk pt hpt => (hEq k pt hpt).symm.trans (hu.1 k hk pt hpt), hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun x hx => ((hu.2.2.2.2.1 r).1 x hx).congr
        (Filter.eventuallyEq_of_mem (hu.2.1.mem_nhds hx) fun p hp => hEqH r p hp),
      fun p hp c hc => by
        change opModToH3Form d v r p.1 (c * p.2) = c ^ (d - r) * opModToH3Form d v r p.1 p.2
        rw [← hEqH r p hp, ← hEqH r (p.1, c * p.2) (hu.2.2.1 p hp c hc)]; exact (hu.2.2.2.2.1 r).2 p hp c hc⟩,
    fun K hKc hKsub => by
      obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hKsub
      exact ⟨M, A, hM, hA, fun r p hp => by rw [← hEqH r p (hKsub hp)]; exact hG r p hp⟩⟩

private lemma s34r_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u : OpModSec}
    (c : ℂ) (hu : opModIsAnalytic d W u) : opModIsAnalytic d W (opModSmul c u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt],
    hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ?_, fun K hKc hKs => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hu.2.2.2.2.1 r).1, fun qt hqt s hs => ?_⟩
    have h := (hu.2.2.2.2.1 r).2 qt hqt s hs
    change u (d - r) (qt.1 0, qt.1 1) (s * qt.2) = s ^ (d - r) * u (d - r) (qt.1 0, qt.1 1) qt.2 at h
    change c * u (d - r) (qt.1 0, qt.1 1) (s * qt.2) = s ^ (d - r) * (c * u (d - r) (qt.1 0, qt.1 1) qt.2)
    rw [h]; ring
  · obtain ⟨M, A, hM, hA, hB⟩ := hu.2.2.2.2.2 K hKc hKs
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    calc ‖opModToH3Form d (opModSmul c u) r qt.1 qt.2‖
        = ‖c‖ * ‖opModToH3Form d u r qt.1 qt.2‖ := norm_mul c _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg c)
      _ = (‖c‖ * M) * A ^ r * (r.factorial : ℝ) := by ring

private lemma s34r_opModSmul_one {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) :
    opModEqOn W (opModSmul 1 v) v := fun _ _ _ => one_mul _

private lemma s34r_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34r_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34r_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun {x y u v} hxy => by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hu, by rw [hinv, inv_inv]⟩
  exact ⟨hs h.1, hs h.2⟩

private lemma s34r_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t := by
    intro x y w u v t hxy hyw
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne1, hu, hv⟩
    · exact hyw
    · rcases hyw with ⟨rfl, rfl⟩ | ⟨hne2, _, ht⟩
      · exact Or.inr ⟨hne1, hu, hv⟩
      · have hxw : x = w := by cases x <;> cases y <;> cases w <;> simp_all
        exact Or.inl ⟨hxw, by rw [ht, hv, inv_inv]⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩

private lemma s34r_p1p1Same_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' := by
  have hf : ∀ {a b : Bool} {u v : ℂ}, P1Same a u b v → (a ≠ b → u ≠ 0) ∧ p1FactorCoord a b u = v := by
    intro a b u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact ⟨fun h => absurd rfl h, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu, by simp only [p1FactorCoord, hne, ↓reduceIte, hinv]⟩
  exact ⟨(hf h.1).1, (hf h.2).1, Prod.ext (hf h.1).2 (hf h.2).2⟩

private lemma s34r_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  have hf : ∀ {a b : Bool} {u : ℂ}, (a ≠ b → u ≠ 0) → P1Same a u b (p1FactorCoord a b u) := fun {a b u} hu => by
    by_cases h : a = b
    · subst h; exact Or.inl ⟨rfl, by simp [p1FactorCoord]⟩
    · exact Or.inr ⟨h, hu h, by simp [p1FactorCoord, h]⟩
  exact ⟨hf h1, hf h2⟩

private lemma s34r_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  ext <;> simp [p1p1Coord, p1FactorCoord]

private def s34r_p1Vec (σ τ : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  let z := p1p1Coord σ τ (q 0, q 1); ![z.1, z.2]

private lemma s34r_p1Vec_contAt (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (s34r_p1Vec σ τ) q := by
  have hf : ∀ (a b : Bool) (idx : Fin 2), (a ≠ b → q idx ≠ 0) →
      ContinuousAt (fun w : H3ModQ => p1FactorCoord a b (w idx)) q := fun a b idx hnz => by
    by_cases h : a = b
    · subst h; simpa [p1FactorCoord] using (continuous_apply idx).continuousAt
    · have hInv : ContinuousAt (fun w : H3ModQ => (w idx)⁻¹) q :=
        ContinuousAt.inv₀ (f := fun w : H3ModQ => w idx) (continuous_apply idx).continuousAt (hnz h)
      simpa [p1FactorCoord, h] using hInv
  exact continuousAt_pi.mpr fun l => by
    fin_cases l
    · exact hf σ.1 τ.1 0 h1
    · exact hf σ.2 τ.2 1 h2

private lemma s34r_p1Vec_invol (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    s34r_p1Vec τ σ (s34r_p1Vec σ τ q) = q := by
  have hS := s34r_p1p1Same_symm (s34r_p1p1Same_of_coord (q := (q 0, q 1)) h1 h2)
  have hC := (s34r_p1p1Same_coord hS).2.2
  dsimp only [s34r_p1Vec]; rw [show (![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2] 0,
    ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2] 1) = p1p1Coord σ τ (q 0, q 1) from rfl, hC]
  exact s34r_vec2_eta q

private lemma s34r_p1Vec_comp (σ₁ σ₂ σ₃ : P1P1Chart) (q : H3ModQ)
    (h12_1 : σ₁.1 ≠ σ₂.1 → q 0 ≠ 0) (h12_2 : σ₁.2 ≠ σ₂.2 → q 1 ≠ 0)
    (h23_1 : σ₂.1 ≠ σ₃.1 → (p1p1Coord σ₁ σ₂ (q 0, q 1)).1 ≠ 0)
    (h23_2 : σ₂.2 ≠ σ₃.2 → (p1p1Coord σ₁ σ₂ (q 0, q 1)).2 ≠ 0) :
    s34r_p1Vec σ₂ σ₃ (s34r_p1Vec σ₁ σ₂ q) = s34r_p1Vec σ₁ σ₃ q := by
  have hT := s34r_p1p1Same_trans (s34r_p1p1Same_of_coord (q := (q 0, q 1)) h12_1 h12_2) (s34r_p1p1Same_of_coord h23_1 h23_2)
  dsimp only [s34r_p1Vec]
  change ![(p1p1Coord σ₂ σ₃ (p1p1Coord σ₁ σ₂ (q 0, q 1))).1, (p1p1Coord σ₂ σ₃ (p1p1Coord σ₁ σ₂ (q 0, q 1))).2] = _
  rw [(s34r_p1p1Same_coord hT).2.2]

private lemma s34r_p1Vec_image_open (σ τ : P1P1Chart) {V : Set H3ModQ} (hVo : IsOpen V)
    (hNz : ∀ q ∈ V, (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)) :
    IsOpen (s34r_p1Vec σ τ '' V) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨q, hq, rfl⟩
  have hS := s34r_p1p1Same_symm (s34r_p1p1Same_of_coord (q := (q 0, q 1)) (hNz q hq).1 (hNz q hq).2)
  have hC := s34r_p1p1Same_coord hS
  have hCont := s34r_p1Vec_contAt τ σ (s34r_p1Vec σ τ q) hC.1 hC.2.1
  have hInv : s34r_p1Vec τ σ (s34r_p1Vec σ τ q) = q := s34r_p1Vec_invol σ τ q (hNz q hq).1 (hNz q hq).2
  have hEv1 : ∀ᶠ w in 𝓝 (s34r_p1Vec σ τ q), s34r_p1Vec τ σ w ∈ V :=
    hCont.eventually (hVo.mem_nhds (hInv.symm ▸ hq))
  have hEv2 : ∀ᶠ w in 𝓝 (s34r_p1Vec σ τ q), (τ.1 ≠ σ.1 → w 0 ≠ 0) ∧ (τ.2 ≠ σ.2 → w 1 ≠ 0) := by
    have ha : ∀ᶠ w in 𝓝 (s34r_p1Vec σ τ q), τ.1 ≠ σ.1 → w 0 ≠ 0 := by
      by_cases h : τ.1 = σ.1
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_apply 0).continuousAt (x := s34r_p1Vec σ τ q)).eventually
          (isOpen_ne.mem_nhds (show s34r_p1Vec σ τ q 0 ≠ 0 from hC.1 h))).mono fun _ hw _ => hw
    have hb : ∀ᶠ w in 𝓝 (s34r_p1Vec σ τ q), τ.2 ≠ σ.2 → w 1 ≠ 0 := by
      by_cases h : τ.2 = σ.2
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_apply 1).continuousAt (x := s34r_p1Vec σ τ q)).eventually
          (isOpen_ne.mem_nhds (show s34r_p1Vec σ τ q 1 ≠ 0 from hC.2.1 h))).mono fun _ hw _ => hw
    exact ha.and hb
  filter_upwards [hEv1, hEv2] with w hwV hwnz
  exact ⟨s34r_p1Vec τ σ w, hwV, s34r_p1Vec_invol τ σ w hwnz.1 hwnz.2⟩

private lemma s34r_preimage_open_conic {U_t U_s : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    (hUt_o : IsOpen U_t) (hUt_c : f1IsConic U_t)
    (hUs_o : IsOpen U_s) (hUs_c : f1IsConic U_s)
    (hCont : ContinuousOn Φ U_t)
    (hConic : ∀ q ∈ U_t, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) :
    IsOpen (U_t ∩ Φ ⁻¹' U_s) ∧ f1IsConic (U_t ∩ Φ ⁻¹' U_s) := by
  refine ⟨?_, fun q ⟨hqt, hqs⟩ c hc => ⟨hUt_c q hqt c hc, by
    change Φ (q.1, c • q.2) ∈ U_s; rw [hConic q hqt c hc]; exact hUs_c (Φ q) hqs c hc⟩⟩
  rw [isOpen_iff_mem_nhds]; intro q ⟨hqt, hqs⟩
  exact Filter.inter_mem (hUt_o.mem_nhds hqt)
    (((hCont q hqt).continuousAt (hUt_o.mem_nhds hqt)).preimage_mem_nhds (hUs_o.mem_nhds hqs))

private lemma s34r_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34r_contactSymplect_sky {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q q' : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hP : P1P1Same (O.modPatch i).1 (O.modPatch i).2 q (O.modPatch j).1 (O.modPatch j).2 q')
    (hi : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q) i)
    (hj : AtlasInChart O.OY (O.Q 0 (O.modPatch j).1 (O.modPatch j).2 q') j) :
    let yi := atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q) i
    let yj := atlasCoord O.phiY (O.Q 0 (O.modPatch j).1 (O.modPatch j).2 q') j
    ∃ t' : ℂ, t' ≠ 0 ∧
      f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase yi t) = f1ContactToPhase yj t' := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hL : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hSky := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hS := s34r_atlas_trans hA
    (s34r_atlas_symm hA (show AtlasSame O.OY O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q)
      (i, atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q) i) from ⟨hi, rfl⟩))
    (s34r_atlas_trans hA (hSky.1 _ _ _ _ _ _ hP)
      (show AtlasSame O.OY O.phiY (O.Q 0 (O.modPatch j).1 (O.modPatch j).2 q')
        (j, atlasCoord O.phiY (O.Q 0 (O.modPatch j).1 (O.modPatch j).2 q') j) from ⟨hj, rfl⟩))
  have hc_ne : O.cY i j (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 q) i) ≠ 0 := by
    have h1 := hL.2.2 i j i _ hS.1 (hA.2.2.2.2.1 i j hS.1)
    rw [hL.2.1 i _ ((hA.2.1 i j).2 hS.1)] at h1; exact right_ne_zero_of_mul_eq_one h1
  refine ⟨(O.cY i j _)⁻¹ * t, mul_ne_zero (inv_ne_zero hc_ne) ht, ?_⟩
  dsimp only [f1ContactSymplect]
  rw [s34r_phaseToContact_contactToPhase _ ht, hS.2]; rfl

private lemma s34r_compPhaseMap_sky {Lam : ℂ} {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {i : ι} {j : κ} {qs qt : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hi : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i)
    (hj : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j)
    (hVs : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i ∈ h.Vsrc i)
    (hVt : atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j ∈ h.Vtgt j)
    (hMap : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt)) :
    let ys := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i
    let yt := atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j
    AtlasInChart O1.OY (h.fInv (j, yt)) i ∧
    atlasCoord O1.phiY (h.fInv (j, yt)) i = ys ∧
    AtlasInChart O2.OY (h.f (i, ys)) j ∧
    atlasCoord O2.phiY (h.f (i, ys)) j = yt ∧
    h.unit i j ys ≠ 0 ∧
    opCompPhaseMap O1 h i j (f1ContactToPhase yt t) = f1ContactToPhase ys (h.unit i j ys * t) := by
  have hA1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hA2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  rcases hMap with ⟨⟨k, u⟩, hk_s, hu_v, hk_f⟩
  have hF : AtlasSame O2.OY O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i))
      (j, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j) :=
    s34r_atlas_trans hA2 (hC.2.2.2.2.2.1.1 _ (k, u) hVs hu_v
      (s34r_atlas_trans hA1 (s34r_atlas_symm hA1 ⟨hi, rfl⟩) hk_s))
      (s34r_atlas_trans hA2 hk_f ⟨hj, rfl⟩)
  have hMInv := hC.2.2.2.2.2.2.2.1 _ _ ⟨(k, u), hk_s, hu_v, hk_f⟩
  rcases hMInv with ⟨⟨l, w⟩, hl_s, hw_v, hl_f⟩
  have hFInv : AtlasSame O1.OY O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j))
      (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i) :=
    s34r_atlas_trans hA1 (hC.2.2.2.2.2.2.1.1 _ (l, w) hVt hw_v
      (s34r_atlas_trans hA2 (s34r_atlas_symm hA2 ⟨hj, rfl⟩) hl_s))
      (s34r_atlas_trans hA1 hl_f ⟨hi, rfl⟩)
  have hUne : h.unit i j _ ≠ 0 := (hC.2.2.2.2.2.2.2.2.2.2.1 i _ j hVs hF.1).1
  refine ⟨hFInv.1, hFInv.2, hF.1, hF.2, hUne, ?_⟩
  dsimp only [opCompPhaseMap]
  rw [s34r_phaseToContact_contactToPhase _ ht, show atlasCoord O1.phiY (h.fInv _) i = _ from hFInv.2]; rfl

/-! ### Section 2: Main Theorem Proof (`S_h_4c2d_lorentz_family_mod_unitary_reduction_v1_v1`) -/

theorem S_h_4c2d_lorentz_family_mod_unitary_reduction_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hModRig : T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1)
    (hTools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (hMaster : T_h_4c2d_lorentz_family_mod_master_nbhd_v1)
    (hFactorT : T_h_4c2d_lorentz_family_mod_unitary_factor_v1) :
    T_h_4c2d_lorentz_family_mod_unitary_reduction_v1 := by
  intro Lam ι n₁ n₂ O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
    R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ jMod₁ jMod₂ comp₁ comp₂
    P₁ P₂ i₁ i₂ W_gl P W_src W_tgt pt₀ q_t1 q_t2 d_v v
  dsimp only
  intro hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
    _hComp1_aff hBase1 hComp1_kF hJrev1_comp hVsrc1 hVtgt1 hComp1_kOp hComp1_TOp hComp1_mod hComp1_ov
    _hComp2_aff hBase2 hComp2_kF hJrev2_comp hVsrc2 hVtgt2 hComp2_kOp hComp2_TOp hComp2_mod hComp2_ov
    hWg_o hWg_c _hWg_sec hP_u _hWg_dtgt hWg_oop _hWg_map2 _hWg_map1 hP_eq
    hSkyCross hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps hpt₀ hP_t1 hq1_P1 hP_t2 hq2_P2 hv_an
  let Obar_p := conjOpTuple O_pbar; let Rbar₁ := conjOpTuple R₁_bar; let Rbar₂ := conjOpTuple R₂_bar
  let J_rev₁ := conjCalibratedAffineHom J_aff₁_bar; let J_rev₂ := conjCalibratedAffineHom J_aff₂_bar
  let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
  let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂; let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
  let i₁' := P₁.i; let j₁' := P₁.j; let i₂' := P₂.i; let j₂' := P₂.j
  let a₁' := ref₁_bar i₁'; let b₁' := ref₁ j₁'; let a₂' := ref₂_bar i₂'; let b₂' := ref₂ j₂'
  let U₁ : F1ZSym := f1ZProd 0 0
    (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')))
    (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i₁' i₁ j₁' j₁)) (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')))
  let U₂ : F1ZSym := f1ZProd 0 0
    (f1ZProd 0 0 (O_p.phiOp b₁' b₁ P) (f1ZProd 0 0 (O_p.COp b₁' b₁ b₂) (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂))))
    (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
  let Q_un : F1ZSym := O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)))
  let psi_op : F1ZSym → F1ZSym := fun A => O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₁' A)))
  let Φ₁ : F1PhasePt → F1PhasePt := f1ContactSymplect (Obar_p.phiY a₂ a₁') (Obar_p.cY a₂ a₁')
  let Φ₂ : F1PhasePt → F1PhasePt := f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
  let Φ₃ : F1PhasePt → F1PhasePt := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
  let Φ₄ : F1PhasePt → F1PhasePt := f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)
  let Φ : F1PhasePt → F1PhasePt := fun q => Φ₁ (Φ₂ (Φ₃ (Φ₄ q)))
  let ψ_b1 := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₁)
  let ψ_b2 := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂)
  let ψ_b2' := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂')
  let ψ_a1 := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₁)
  let ψ_a2 := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂)
  let ψ_a2' := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂')
  let qb1' : H3ModQ := ![q_t1.1, q_t1.2]
  have hObar : IsIndependentOperatorObjectV2 Lam Obar_p := by have h := hConjOp.1 hOpb; rwa [star_star] at h
  have hRbar1 : IsIndependentOperatorObjectV2 Lam Rbar₁ := by have h := hConjOp.1 hR1b; rwa [star_star] at h
  have hRbar2 : IsIndependentOperatorObjectV2 Lam Rbar₂ := by have h := hConjOp.1 hR2b; rwa [star_star] at h
  have hCref1 := hTools.2.2.1 O_pbar R₁_bar ref₁_bar hOpb hR1b href1b
  have hCref2 := hTools.2.2.1 O_pbar R₂_bar ref₂_bar hOpb hR2b href2b
  have hModOp : OpIsLocallyStandardModuleAtV2 O_p 0 :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModObar : OpIsLocallyStandardModuleAtV2 Obar_p 0 :=
    hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModR1 : OpIsLocallyStandardModuleAtV2 R₁ 0 :=
    hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModR2 : OpIsLocallyStandardModuleAtV2 R₂ 0 :=
    hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModRbar1 : OpIsLocallyStandardModuleAtV2 Rbar₁ 0 :=
    hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModRbar2 : OpIsLocallyStandardModuleAtV2 Rbar₂ 0 :=
    hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyOb := hObar.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hAO : IsHoloAtlas 5 O_p.UY O_p.OY O_p.phiY := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAObar : IsHoloAtlas 5 Obar_p.UY Obar_p.OY Obar_p.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hQ1_0 := href1.2.2.2.2.1.self_of_nhds; have hQ2_0 := href2.2.2.2.2.1.self_of_nhds
  have hM1_0 := href1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds; have hM2_0 := href2.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have hMP_b1 : R₁.modPatch j₁ = O_p.modPatch b₁ := (href1.1 j₁).1
  have hMP_b2 : R₂.modPatch j₂ = O_p.modPatch b₂ := (href2.1 j₂).1
  have hMP_a1 : Rbar₁.modPatch i₁ = Obar_p.modPatch a₁ := (hCref1.1 i₁).1
  have hMP_a2 : Rbar₂.modPatch i₂ = Obar_p.modPatch a₂ := (hCref2.1 i₂).1
  have hU_mono := hTools.1.1; have hU_adj := hTools.1.2.1; have hU_prod := hTools.1.2.2.1; have hU_map := hTools.1.2.2.2.1
  let hModC := fun {κ : Type} (O0 : IndependentOperatorTuple κ) => hTools.1.2.2.2.2.1 O0
  let hModJ := fun {κ : Type} (O0 : IndependentOperatorTuple κ) => hTools.1.2.2.2.2.2 O0
  let hDom3 := fun {L0 : ℂ} {κ : Type} (O0 : IndependentOperatorTuple κ) => hTools.2.2.2.2.2.1 (Lam := L0) O0
  let hLiftR := fun {L0 : ℂ} {κ μ : Type} [Fintype μ] (O0 : IndependentOperatorTuple κ) (R0 : IndependentOperatorTuple μ) =>
    hTools.2.2.2.2.2.2 (Lam := L0) O0 R0
  have hSy_a2_a1' := hTools.2.1.1 Obar_p hObar a₂ a₁'
  have hSy_a1_a2 := hTools.2.1.1 Obar_p hObar a₁ a₂
  have hSy_b1_b2 := hTools.2.1.1 O_p hOp b₁ b₂
  have hSy_b1'_b1 := hTools.2.1.1 O_p hOp b₁' b₁
  have hD1p := hTools.2.1.2 Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp i₁ j₁
  have hD2p := hTools.2.1.2 Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp i₂ j₂
  -- Step 1: Invoke S3.4a1m2a2 (`hMaster`) to obtain all 8 open conic phase neighborhoods, unitaries, `(psi_op, Φ)`, and `V_t0`!
  obtain ⟨U_a1', U_a2, U_a1, U_a2', U_b2', U_b2, U_b1, U_b1', V_t0,
    hUa1', hUa2, hUa1, hUa2', hUb2, hUb2', hUb1, hUb1', hUn,
    hVt0_o, hqb1'_Vt0, hVs0_o, hψ_b1_0,
    hLb1'_0, hLb1_0, hLb2_0, hLb2'_0, hLa1'_0, hLa1_0, hLa2_0, hLa2'_0, hVt0_sub⟩ :=
    hMaster O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
      R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ comp₁ comp₂
      P₁ P₂ i₁ i₂ W_gl P W_src W_tgt pt₀ q_t1 q_t2
      hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
      hBase1 (fun i => (hComp1_kF i).1) hJrev1_comp hVsrc1 hVtgt1 hComp1_kOp hComp1_TOp
      hBase2 (fun i => (hComp2_kF i).1) hJrev2_comp hVsrc2 hVtgt2 hComp2_kOp hComp2_TOp
      hWg_o hWg_c hP_u hWg_oop hSkyCross hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps hpt₀ hP_t1 hq1_P1 hP_t2 hq2_P2
  rcases hUa1' with ⟨_hUa1'_o, _hUa1'_c, hUa1'_O3, hUa1'_subR, _hUa1'_subO⟩
  rcases hUa2 with ⟨hUa2_o, hUa2_c, hUa2_O3, hUa2_subR, hUa2_OOp, _hUa2_map⟩
  rcases hUa1 with ⟨hUa1_o, hUa1_c, _hUa1_O3, hUa1_subR, hUa1_OOp, hUa1_map⟩
  rcases hUa2' with ⟨hUa2'_o, hUa2'_c, hUa2'_O3, hUa2'_subR, _hUa2'_OOp⟩
  rcases hUb2 with ⟨hUb2_o, hUb2_c, hUb2_dtgt, hUb2_subR, hUb2_subO, hUb2_vsrc, hUb2_map⟩
  rcases hUb2' with ⟨_hUb2'_o, _hUb2'_c, hUb2'_dtgt, hUb2'_dov, hUb2'_subR, _hUb2'_subO, hUb2'_map⟩
  rcases hUb1 with ⟨hUb1_o, hUb1_c, hUb1_dtgt, hUb1_Wgl, hUb1_OOp, hUb1_subR, hUb1_subO, hUb1_vsrc, hUb1_mapA1, hUb1_mapB2⟩
  rcases hUb1' with ⟨hUb1'_o, hUb1'_c, hUb1'_dtgt, hUb1'_dov, _hUb1'_O31, _hUb1'_O32,
    hUb1'_OOp1, hUb1'_OOp2, hUb1'_subR, _hUb1'_subO, hUb1'_mapA1', hUb1'_mapB1, hUb1'_mapB2'⟩
  rcases hUn with ⟨hU1_u, hU2_u, hQ_u, hC1_u, hJC1_u, hU1_f1, hT1_u, hC1'_u, hPhiP_u, hCOp1_u, hCOp2_u,
    hT2_u, hC2'_u, hU2_rhs, hSl_psi, hΦ_cont, hΦ_conic, hΦ_maps⟩
  let hVt0_sub := fun {w : H3ModQ} (hw : w ∈ V_t0) => hVt0_sub w hw
  let ptEq := fun {v : H3ModQ} {pt : (ℂ × ℂ) × ℂ} (h : v = ![pt.1.1, pt.1.2]) =>
    show ((v 0, v 1), pt.2) = pt from Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) rfl
  let V_s0 := P₁.angle '' V_t0
  let L_raw : OpModSec → OpModSec := fun u =>
    O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u)))
  let R_raw : OpModSec → OpModSec := fun u =>
    O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
  obtain ⟨inv1', hInv1'⟩ := (hComp1_mod i₁' j₁').2.1
  let LInv : OpModSec → OpModSec := fun w => inv1' (O_p.modAct 0 b₁' (f1ZAdjoint 0 U₁) w)
  -- Step 2: Instantiate S3.4a1m2a3 (`hFactorT`) as a reusable factorization helper for any matched `(V1, V2)`!
  have hFactor := fun (V1 V2 : Set H3ModQ) (hV1o : IsOpen V1) (hV1s : V1 ⊆ V_s0)
      (hV2o : IsOpen V2) (hV2t : V2 ⊆ V_t0) (hMa : Set.MapsTo P₁.angle V2 V1) (hMai : Set.MapsTo P₁.angleInv V1 V2) =>
    hFactorT O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
      R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ jMod₁ jMod₂ comp₁ comp₂
      P₁ P₂ i₁ i₂ W_gl P U_a1' U_a2 U_a1 U_a2' U_b2' U_b2 U_b1 U_b1' V_t0 V1 V2
      hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
      hBase1 hComp1_kF hJrev1_comp hVsrc1 (fun a b z j h => (hVtgt1 a b z j h).1)
      (fun i j => ⟨(hComp1_mod i j).1, (hComp1_mod i j).2.2⟩) hComp1_ov
      hBase2 hComp2_kF hJrev2_comp hVsrc2 (fun a b z j h => (hVtgt2 a b z j h).1) hComp2_mod hComp2_ov
      hP_u ⟨hUa1'_O3, hUa1'_subR, hUa2_subR, hUa1_subR, hUa2'_o, hUa2'_c, hUa2'_O3, hUa2'_subR⟩
      ⟨hUb2_dtgt, hUb2_subR, hUb2'_dtgt, hUb2'_dov, hUb2'_subR, hUb2'_map⟩
      ⟨hUb1_o, hUb1_c, hUb1_dtgt, hUb1_Wgl, hUb1_subR, hUb1_mapA1⟩
      ⟨hUb1'_dtgt, hUb1'_dov, hUb1'_OOp1, hUb1'_OOp2, hUb1'_subR, hUb1'_mapA1', hUb1'_mapB1, hUb1'_mapB2'⟩
      ⟨hU1_u, hU2_u, hC1_u, hJC1_u, hU1_f1, hT1_u, hC1'_u, hPhiP_u, hCOp1_u, hCOp2_u, hT2_u, hC2'_u, hU2_rhs⟩
      hLb1'_0 hLb1_0 hLb2_0 hLb2'_0 hLa1'_0 hLa1_0 hLa2_0 hLa2'_0
      (fun w hw => ⟨(hVt0_sub hw).1.1,
        fun t ht => let h := (hVt0_sub hw).2.1 t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
        (hVt0_sub hw).2.2.1, (hVt0_sub hw).2.2.2.1, (hVt0_sub hw).2.2.2.2.1⟩)
      hV1o hV1s hV2o hV2t hMa hMai
  let liftRes := fun {κ : Type} {O0 : IndependentOperatorTuple κ} {i0 : κ} {U0 : Set F1PhasePt} {V0 V : Set H3ModQ}
      (hL : OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V0)) (hVo : IsOpen V) (hSub : V ⊆ V0) =>
    show OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V) from
      ⟨hL.1, hL.2.1, hL.2.2.1, s34r_h1SymbolCone_open hVo, s34r_h1SymbolCone_conic,
       fun pt hpt => hL.2.2.2.2.2.1 ⟨hSub hpt.1, hpt.2⟩,
       fun pt hpt => hL.2.2.2.2.2.2 pt ⟨hSub hpt.1, hpt.2⟩⟩
  have hLiftRb : ∀ {n : ℕ} {R_b : IndependentOperatorTuple (Fin n)} {ref_b : Fin n → ι}
      (hRb : IsIndependentOperatorObjectV2 (star Lam) R_b) (href_b : IsOpFiniteRefinementV2 O_pbar R_b ref_b)
      (hMb : OpIsLocallyStandardModuleAtV2 (conjOpTuple R_b) 0) (c : Fin n)
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
      OpModDomLiftsInto Obar_p 0 (ref_b c) U W → U ⊆ (conjOpTuple R_b).UOp c → W ⊆ (conjOpTuple R_b).modDom 0 c →
      OpModDomLiftsInto (conjOpTuple R_b) 0 c U W := fun {n R_b ref_b} hRb href_b hMb c U W hLO hUs hWs => by
    have hCr := hTools.2.2.1 O_pbar R_b ref_b hOpb hRb href_b
    refine ⟨hLO.1, hLO.2.1, hUs, hLO.2.2.2.1, hLO.2.2.2.2.1, hWs, fun pt hpt => ?_⟩
    have hIn := ((hMb.2.1 c pt.1 pt.2).mp (hWs hpt)).2
    have hSym := s34r_atlas_symm hAObar (hCr.2.2.2.2.2.2 _ _ _ c hIn)
    refine ⟨hIn, ?_⟩
    have hP := (hLO.2.2.2.2.2.2 pt hpt).2; rw [← (hCr.1 c).1] at hP
    have hEqC : atlasCoord Obar_p.phiY (Obar_p.Q 0 ((conjOpTuple R_b).modPatch c).1 ((conjOpTuple R_b).modPatch c).2 pt.1) (ref_b c) =
        atlasCoord (conjOpTuple R_b).phiY ((conjOpTuple R_b).Q 0 ((conjOpTuple R_b).modPatch c).1 ((conjOpTuple R_b).modPatch c).2 pt.1) c := hSym.2
    rwa [hEqC] at hP
  -- Step 3: Invoke `hModRig.1` (`End(ℳ_0) = ℂ`)!
  have hFactor_0 := hFactor V_s0 V_t0 hVs0_o Subset.rfl hVt0_o Subset.rfl (fun w hw => ⟨w, hw, rfl⟩)
    (fun _ ⟨w, hw, hr⟩ => by rw [← hr, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1]; exact hw)
  obtain ⟨V_t', c, hVt'_o, hqb1'_Vt', hVt'_sub, hVs'_o, hVs'_sub0, hRig_eq⟩ :=
    hModRig.1 Obar_p O_p a₁' b₁' V_s0 V_t0 qb1' P₁.angle P₁.angleInv U_a1' U_b1' Φ psi_op L_raw R_raw LInv
      (fun a => (hObar.2.2.2.2.1 a).1) (fun b => (hOp.2.2.2.2.1 b).1) hModObar hModOp
      hVs0_o hVt0_o hqb1'_Vt0
      (P₁.spec.2.2.2.2.2.1.mono fun w hw => (hVt0_sub hw).1.1).continuousOn
      (P₁.spec.2.2.2.2.2.2.1.mono fun q (hq : q ∈ V_s0) => by rcases hq with ⟨w, hw, rfl⟩; exact (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).1).continuousOn
      (fun w hw => ⟨⟨w, hw, rfl⟩, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1⟩)
      (fun _ ⟨w, hw, hr⟩ => ⟨by rw [← hr, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1]; exact hw,
        by rw [← hr, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1]⟩)
      hFactor_0.2.2.2.2.1.2.2.2.2.2.1 hFactor_0.2.2.2.1.2.2.2.2.2.1
      hFactor_0.2.2.2.2.1 hFactor_0.2.2.2.1 hΦ_cont hΦ_conic hΦ_maps
      (fun q hq => (hVt0_sub hq).2.2.2.2.2) hSl_psi
      (fun V1 V2 hV1o hV1s hV2o hV2t hMa hMai => by
        have hF := hFactor V1 V2 hV1o hV1s hV2o hV2t hMa hMai
        have hI := hInv1' (h1SymbolCone V1) (h1SymbolCone V2) hF.1
        have hU1adj := hU_adj _ _ hU1_u
        refine ⟨hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2,
          fun d u hu => ⟨(hF.2.2.2.2.2.2.1 d u hu).1, (hF.2.2.2.2.2.2.1 d u hu).2.1⟩,
          fun d m1 m2 hm1 hm2 heq => hI.1 d _ _
            (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ m1 hF.2.2.2.1 hU1adj.1 hm1)
            (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ m2 hF.2.2.2.1 hU1adj.1 hm2)
            (hModOp.2.2.2.2.1 b₁' U_b1' _ 0 d _ _ m1 m2 hF.2.2.2.1 hU1adj.1 hU1adj.1 hm1 hm2 (fun _ _ _ => rfl) heq),
          fun d a w hw =>
            have hAw : opModIsAnalytic d (h1SymbolCone V2) (O_p.modAct 0 b₁' (f1ZAdjoint 0 U₁) w) := by
              simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ w hF.2.2.2.1 hU1adj.1 hw
            s34r_opModEqOn_trans
              (hI.1 d _ _
                (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ _ hF.2.2.2.1 hU1adj.1 (s34r_opModIsAnalytic_smul a hw))
                (s34r_opModIsAnalytic_smul a hAw)
                (hModOp.2.2.2.2.2.2.2.2.2.2.2.1 b₁' U_b1' _ 0 d a _ w hF.2.2.2.1 hU1adj.1 hw))
              (hI.2.1 d a _ hAw),
          fun d w hw =>
            have hAw : opModIsAnalytic d (h1SymbolCone V2) (O_p.modAct 0 b₁' (f1ZAdjoint 0 U₁) w) := by
              simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ w hF.2.2.2.1 hU1adj.1 hw
            have hLw := hI.2.2.1 d _ hAw
            ⟨hLw, s34r_opModEqOn_trans (hF.2.2.2.2.2.2.1 d _ hLw).2.2.1
              (s34r_opModEqOn_trans
                (hModOp.2.2.2.2.1 b₁' U_b1' _ 0 d _ _ _ _ hF.2.2.2.1 hU1_u.1 hU1_u.1
                  (((hComp1_mod i₁' j₁').1 _ _ hF.1.1).2.2.2 d _ hLw) hAw (fun _ _ _ => rfl) (hI.2.2.2.2 d _ hAw))
                (s34r_opModEqOn_trans
                  (s34r_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' _ 0 0 d U₁ (f1ZAdjoint 0 U₁) w hF.2.2.2.1 hU1_u.1 hU1adj.1 hw))
                  (s34r_opModEqOn_trans
                    (hModOp.2.2.2.2.1 b₁' U_b1' _ 0 d _ _ w w hF.2.2.2.1 (hU_prod _ _ _ hU1_u hU1adj).1
                      (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_b1' hUb1'_o hUb1'_c).1 hw hw hU1_u.2.2.2 (fun _ _ _ => rfl))
                    (hModOp.2.2.2.2.2.2.1 b₁' U_b1' _ d w hF.2.2.2.1 hw))))⟩,
          fun d u hu =>
            have hFu := ((hComp1_mod i₁' j₁').1 _ _ hF.1.1).2.2.2 d u hu
            have hCancel := hModC O_p hModOp b₁' U_b1' _ d U₁ _ _ hF.2.2.2.1 hU1_u hFu (hF.2.2.2.2.2.2.1 d u hu).1
              (s34r_opModEqOn_symm (hF.2.2.2.2.2.2.1 d u hu).2.2.1)
            s34r_opModEqOn_trans
              (hI.1 d _ _ (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' _ 0 d _ _ hF.2.2.2.1 hU1adj.1 (hF.2.2.2.2.2.2.1 d u hu).1)
                hFu (s34r_opModEqOn_symm hCancel))
              (hI.2.2.2.1 d u hu)⟩)
      (fun U1' U2' V1' V2' _hU1's hU2's hV1'o hV1's hV2'o hV2't hMa hMai hL1' hL2' _hM_phi m d A u hA hu => by
        let W1' := h1SymbolCone V1'; let W2' := h1SymbolCone V2'
        let Vb1 := ψ_b1 '' V2'; let Vb2 := ψ_b2 '' V2'; let Va1 := ψ_a1 '' V1'; let Va2 := ψ_a2 '' V1'
        let Wb1 := h1SymbolCone Vb1; let Wb2 := h1SymbolCone Vb2; let Wa1 := h1SymbolCone Va1; let Wa2 := h1SymbolCone Va2
        have hF := hFactor V1' V2' hV1'o hV1's hV2'o hV2't hMa hMai
        have hBi1 := hF.2.1; have hBi2 := hF.2.2.1
        rcases hF.2.2.2.2.2.1 with ⟨hOv_a2a1', hOv_a1a2, hOv_b1'b1, hOv_b1b2⟩
        have hV1'_eq : V1' = P₁.angle '' V2' := Set.ext fun q =>
          ⟨fun hq => ⟨P₁.angleInv q, hMai hq, by rcases hV1's hq with ⟨w, hw, rfl⟩; exact (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1.symm ▸ rfl⟩,
           fun ⟨w, hw, hq⟩ => hq ▸ hMa hw⟩
        have hVb1o : IsOpen Vb1 := s34r_p1Vec_image_open _ _ hV2'o fun w hw =>
          ⟨((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).1.2.2.1⟩
        have hVb2o : IsOpen Vb2 := s34r_p1Vec_image_open _ _ hV2'o fun w hw =>
          ⟨((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).2.2.1.2.1, ((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).2.2.1.2.2.1⟩
        have hVa1o : IsOpen Va1 := s34r_p1Vec_image_open _ _ hV1'o fun q hq => by
          rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          exact ⟨((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).1.2.2.1⟩
        have hVa2o : IsOpen Va2 := s34r_p1Vec_image_open _ _ hV1'o fun q hq => by
          rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          exact ⟨((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).2.1.2.1, ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).2.1.2.2.1⟩
        let Ua2' := U_a2 ∩ Φ₁ ⁻¹' U1'
        have hUa2'_oc := s34r_preimage_open_conic hUa2_o hUa2_c hL1'.1 hL1'.2.1
          (hSy_a2_a1'.1.mono hUa2_OOp) (fun q hq => hSy_a2_a1'.2 q (hUa2_OOp hq))
        let Ua1' := U_a1 ∩ Φ₂ ⁻¹' Ua2'
        have hUa1'_oc := s34r_preimage_open_conic hUa1_o hUa1_c hUa2'_oc.1 hUa2'_oc.2
          (hSy_a1_a2.1.mono hUa1_OOp) (fun q hq => hSy_a1_a2.2 q (hUa1_OOp hq))
        let Ub1L := U_b1 ∩ Φ₃ ⁻¹' Ua1'
        have hUb1L_oc := s34r_preimage_open_conic hUb1_o hUb1_c hUa1'_oc.1 hUa1'_oc.2
          (hD1p.2.2.1.mono fun q hq => ⟨hUb1_dtgt hq, hUb1_vsrc q hq⟩) (fun q hq => hD1p.2.2.2 q (hUb1_dtgt hq))
        let Ub1'L := U2' ∩ Φ₄ ⁻¹' Ub1L
        have hUb1'L_oc := s34r_preimage_open_conic hL2'.1 hL2'.2.1 hUb1L_oc.1 hUb1L_oc.2
          (hSy_b1'_b1.1.mono fun _ h => hUb1'_OOp1 (hU2's h)) (fun q hq => hSy_b1'_b1.2 q (hUb1'_OOp1 (hU2's hq)))
        let Ub2' := U_b2 ∩ (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) ⁻¹' Ua2'
        have hUb2'_oc' := s34r_preimage_open_conic hUb2_o hUb2_c hUa2'_oc.1 hUa2'_oc.2
          (hD2p.2.2.1.mono fun q hq => ⟨hUb2_dtgt hq, hUb2_vsrc q hq⟩) (fun q hq => hD2p.2.2.2 q (hUb2_dtgt hq))
        let Ub1R := U_b1 ∩ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) ⁻¹' Ub2'
        have hUb1R_oc := s34r_preimage_open_conic hUb1_o hUb1_c hUb2'_oc'.1 hUb2'_oc'.2
          (hSy_b1_b2.1.mono hUb1_OOp) (fun q hq => hSy_b1_b2.2 q (hUb1_OOp hq))
        let Ub1'R := U2' ∩ Φ₄ ⁻¹' Ub1R
        have hUb1'R_oc := s34r_preimage_open_conic hL2'.1 hL2'.2.1 hUb1R_oc.1 hUb1R_oc.2
          (hSy_b1'_b1.1.mono fun _ h => hUb1'_OOp1 (hU2's h)) (fun q hq => hSy_b1'_b1.2 q (hUb1'_OOp1 (hU2's hq)))
        have hL_a2' : OpModDomLiftsInto Obar_p 0 a₂ Ua2' Wa2 := by
          have hBase := liftRes hLa2_0 hVa2o (Set.image_mono hV1's)
          refine ⟨hUa2'_oc.1, hUa2'_oc.2, fun _ h => (hObar.1.2.1 a₂ a₁').2.2 (hUa2_OOp h.1), hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
            fun pt hpt => ⟨(hBase.2.2.2.2.2.2 pt hpt).1, (hBase.2.2.2.2.2.2 pt hpt).2, ?_⟩⟩
          rcases hpt with ⟨⟨q, hq, hqr⟩, ht⟩; rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          have hOv := ((hVt0_sub (hV2't hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.1
          have hComp : s34r_p1Vec (Obar_p.modPatch a₂) (Obar_p.modPatch a₁') (ψ_a2 (P₁.angle w)) = P₁.angle w :=
            s34r_p1Vec_invol _ _ _ ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).2.1.2.1 ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).2.1.2.2.1
          have hIn1' := (hL1'.2.2.2.2.2.2 ((P₁.angle w 0, P₁.angle w 1), pt.2) ⟨by rw [s34r_vec2_eta]; exact hMa hw, ht⟩).1
          have hIn2 := (hBase.2.2.2.2.2.2 pt ⟨⟨P₁.angle w, hMa hw, hqr⟩, ht⟩).1
          have hpt1 : pt.1 = (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqr; simpa using this.symm
          obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky Obar_p hObar ht
            (by rw [hpt1]; exact (show p1p1Coord (Obar_p.modPatch a₂) (Obar_p.modPatch a₁') (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1) = (P₁.angle w 0, P₁.angle w 1) from
              Prod.ext (congrFun hComp 0) (congrFun hComp 1)) ▸ s34r_p1p1Same_of_coord hOv.2.1 hOv.2.2.1) hIn2 hIn1'
          change Φ₁ _ ∈ U1'; dsimp only [Φ₁, a₂]; rw [hEq]
          exact (hL1'.2.2.2.2.2.2 ((P₁.angle w 0, P₁.angle w 1), t') ⟨by rw [s34r_vec2_eta]; exact hMa hw, ht'⟩).2
        have hL_a1' : OpModDomLiftsInto Obar_p 0 a₁ Ua1' Wa1 := by
          have hBase := liftRes hLa1_0 hVa1o (Set.image_mono hV1's)
          refine ⟨hUa1'_oc.1, hUa1'_oc.2, fun _ h => (hObar.1.2.1 a₁ a₂).2.2 (hUa1_OOp h.1), hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
            fun pt hpt => ⟨(hBase.2.2.2.2.2.2 pt hpt).1, (hBase.2.2.2.2.2.2 pt hpt).2, ?_⟩⟩
          rcases hpt with ⟨⟨q, hq, hqr⟩, ht⟩; rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          have hOv := ((hVt0_sub (hV2't hw)).2.2.2.1 pt.2 ht).2.2.2.1
          have hComp : s34r_p1Vec (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) (ψ_a1 (P₁.angle w)) = ψ_a2 (P₁.angle w) :=
            s34r_p1Vec_comp _ _ _ _ ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).1.2.1 ((hVt0_sub (hV2't hw)).2.2.2.1 1 one_ne_zero).1.2.2.1 hOv.2.1 hOv.2.2.1
          have hIn2 := (hL_a2'.2.2.2.2.2.2 ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), pt.2) ⟨by rw [s34r_vec2_eta]; exact ⟨P₁.angle w, hMa hw, rfl⟩, ht⟩).1
          have hIn1 := (hBase.2.2.2.2.2.2 pt ⟨⟨P₁.angle w, hMa hw, hqr⟩, ht⟩).1
          have hpt1 : pt.1 = (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqr; simpa using this.symm
          obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky Obar_p hObar ht
            (by rw [hpt1]; exact (show p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1) = (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1) from
              Prod.ext (congrFun hComp 0) (congrFun hComp 1)) ▸ s34r_p1p1Same_of_coord hOv.2.1 hOv.2.2.1) hIn1 hIn2
          change Φ₂ _ ∈ Ua2'; dsimp only [Φ₂, a₁, a₂]; rw [hEq]
          exact (hL_a2'.2.2.2.2.2.2 ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t') ⟨by rw [s34r_vec2_eta]; exact ⟨P₁.angle w, hMa hw, rfl⟩, ht'⟩).2
        have hL_b1L : OpModDomLiftsInto O_p 0 b₁ Ub1L Wb1 := by
          have hBase := liftRes hLb1_0 hVb1o (Set.image_mono hV2't)
          refine ⟨hUb1L_oc.1, hUb1L_oc.2, fun _ h => hUb1_subO h.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
            fun pt hpt => ⟨(hBase.2.2.2.2.2.2 pt hpt).1, (hBase.2.2.2.2.2.2 pt hpt).2, ?_⟩⟩
          rcases hpt with ⟨⟨w, hw, hq⟩, ht⟩
          have hpt1 : pt.1 = (ψ_b1 w 0, ψ_b1 w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hq; simpa using this.symm
          have hIn1R := ((hModR1.2.1 j₁ _ _).mp ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.1).2
          have hIna1R := ((hModRbar1.2.1 i₁ _ _).mp ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.2.2.2.1).2
          have hSk := s34r_compPhaseMap_sky Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp ht hIna1R hIn1R
            (hVsrc1 _ _ _ i₁ hIna1R) (hVtgt1 _ _ _ j₁ hIn1R).1 (hVt0_sub (hV2't hw)).2.2.2.2.1.2.1
          have hYb : atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt.1) b₁ =
              atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)) j₁ := by
            rw [hpt1, ← hMP_b1]; exact (s34r_atlas_symm hAO ((hQ1_0 _ _ _).2 j₁ hIn1R).1).2
          have hYa : atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)) a₁ =
              atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)) i₁ := by
            rw [← hMP_a1]; exact (s34r_atlas_symm hAObar (hCref1.2.2.2.2.2.2 _ _ _ i₁ hIna1R)).2
          change opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ _ ∈ Ua1'
          rw [hYb]
          have hSkEq : opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
              (f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)) j₁) pt.2) =
              f1ContactToPhase (atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)) i₁)
                (J_rev₁.unit i₁ j₁ (atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)) i₁) * pt.2) :=
            hSk.2.2.2.2.2
          have hU1_ne : J_rev₁.unit i₁ j₁ (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)) a₁) ≠ 0 := by
            rw [hYa]; exact hSk.2.2.2.2.1
          rw [hSkEq, ← hYa]
          exact (hL_a1'.2.2.2.2.2.2 ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), _)
            ⟨by rw [s34r_vec2_eta]; exact ⟨P₁.angle w, hMa hw, rfl⟩, mul_ne_zero hU1_ne ht⟩).2
        have hL_b1'L : OpModDomLiftsInto O_p 0 b₁' Ub1'L W2' :=
          ⟨hUb1'L_oc.1, hUb1'L_oc.2, fun _ h => hL2'.2.2.1 h.1, hL2'.2.2.2.1, hL2'.2.2.2.2.1, hL2'.2.2.2.2.2.1,
           fun pt hpt => ⟨(hL2'.2.2.2.2.2.2 pt hpt).1, (hL2'.2.2.2.2.2.2 pt hpt).2, by
            have hOv := ((hVt0_sub (hV2't hpt.1)).2.2.1 pt.2 hpt.2).1
            have hIn1 := (hL_b1L.2.2.2.2.2.2 ((ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1), pt.2)
              ⟨by rw [s34r_vec2_eta]; exact ⟨![pt.1.1, pt.1.2], hpt.1, rfl⟩, hpt.2⟩).1
            obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky O_p hOp hpt.2
              (s34r_p1p1Same_of_coord hOv.2.1 hOv.2.2.1) (hL2'.2.2.2.2.2.2 pt hpt).1 hIn1
            have hEq' : f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)
                (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt.1) b₁') pt.2) =
                f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2
                  (ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1)) b₁) t' := by
              have hP : (ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1) =
                  p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₁) pt.1 := by
                dsimp only [ψ_b1, s34r_p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
              rw [hP]; exact hEq
            change f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁) _ ∈ Ub1L; rw [hEq']
            exact (hL_b1L.2.2.2.2.2.2 ((ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1), t')
              ⟨by rw [s34r_vec2_eta]; exact ⟨![pt.1.1, pt.1.2], hpt.1, rfl⟩, ht'⟩).2⟩⟩
        have hL_b2' : OpModDomLiftsInto O_p 0 b₂ Ub2' Wb2 := by
          have hBase := liftRes hLb2_0 hVb2o (Set.image_mono hV2't)
          refine ⟨hUb2'_oc'.1, hUb2'_oc'.2, fun _ h => hUb2_subO h.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
            fun pt hpt => ⟨(hBase.2.2.2.2.2.2 pt hpt).1, (hBase.2.2.2.2.2.2 pt hpt).2, ?_⟩⟩
          rcases hpt with ⟨⟨w, hw, hq⟩, ht⟩
          have hpt1 : pt.1 = (ψ_b2 w 0, ψ_b2 w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hq; simpa using this.symm
          have hIn2R := ((hModR2.2.1 j₂ _ _).mp ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.1).2
          have hIna2R := ((hModRbar2.2.1 i₂ _ _).mp ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.2.2.2.2.1).2
          have hSk := s34r_compPhaseMap_sky Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp ht hIna2R hIn2R
            (hVsrc2 _ _ _ i₂ hIna2R) (hVtgt2 _ _ _ j₂ hIn2R).1 (hVt0_sub (hV2't hw)).2.2.2.2.1.2.2.1
          have hYb : atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₂).1 (O_p.modPatch b₂).2 pt.1) b₂ =
              atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)) j₂ := by
            rw [hpt1, ← hMP_b2]; exact (s34r_atlas_symm hAO ((hQ2_0 _ _ _).2 j₂ hIn2R).1).2
          have hYa : atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)) a₂ =
              atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)) i₂ := by
            rw [← hMP_a2]; exact (s34r_atlas_symm hAObar (hCref2.2.2.2.2.2.2 _ _ _ i₂ hIna2R)).2
          change opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂ _ ∈ Ua2'
          rw [hYb]
          have hSkEq : opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
              (f1ContactToPhase (atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)) j₂) pt.2) =
              f1ContactToPhase (atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)) i₂)
                (J_rev₂.unit i₂ j₂ (atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)) i₂) * pt.2) :=
            hSk.2.2.2.2.2
          have hU2_ne : J_rev₂.unit i₂ j₂ (atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)) a₂) ≠ 0 := by
            rw [hYa]; exact hSk.2.2.2.2.1
          rw [hSkEq, ← hYa]
          exact (hL_a2'.2.2.2.2.2.2 ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), _)
            ⟨by rw [s34r_vec2_eta]; exact ⟨P₁.angle w, hMa hw, rfl⟩, mul_ne_zero hU2_ne ht⟩).2
        have hL_b1R' : OpModDomLiftsInto O_p 0 b₁ Ub1R Wb1 := by
          have hBase := liftRes hLb1_0 hVb1o (Set.image_mono hV2't)
          refine ⟨hUb1R_oc.1, hUb1R_oc.2, fun _ h => hUb1_subO h.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
            fun pt hpt => ⟨(hBase.2.2.2.2.2.2 pt hpt).1, (hBase.2.2.2.2.2.2 pt hpt).2, ?_⟩⟩
          rcases hpt with ⟨⟨w, hw, hq⟩, ht⟩
          have hOv := ((hVt0_sub (hV2't hw)).2.2.1 pt.2 ht).2.2.2.2.1
          have hComp : s34r_p1Vec (O_p.modPatch b₁) (O_p.modPatch b₂) (ψ_b1 w) = ψ_b2 w :=
            s34r_p1Vec_comp _ _ _ w ((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).1.2.1 ((hVt0_sub (hV2't hw)).2.2.1 1 one_ne_zero).1.2.2.1 hOv.2.1 hOv.2.2.1
          have hpt1 : pt.1 = (ψ_b1 w 0, ψ_b1 w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hq; simpa using this.symm
          have hIn2 := (hL_b2'.2.2.2.2.2.2 ((ψ_b2 w 0, ψ_b2 w 1), pt.2) ⟨by rw [s34r_vec2_eta]; exact ⟨w, hw, rfl⟩, ht⟩).1
          obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky O_p hOp ht
            (by
              rw [hpt1]
              have hEq_c : p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₂) (ψ_b1 w 0, ψ_b1 w 1) = (ψ_b2 w 0, ψ_b2 w 1) :=
                Prod.ext (congrFun hComp 0) (congrFun hComp 1)
              dsimp only; rw [← hEq_c]
              exact s34r_p1p1Same_of_coord hOv.2.1 hOv.2.2.1) (hBase.2.2.2.2.2.2 pt ⟨⟨w, hw, hq⟩, ht⟩).1 hIn2
          change f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) _ ∈ Ub2'; rw [hEq]
          exact (hL_b2'.2.2.2.2.2.2 ((ψ_b2 w 0, ψ_b2 w 1), t') ⟨by rw [s34r_vec2_eta]; exact ⟨w, hw, rfl⟩, ht'⟩).2
        have hL_b1'R' : OpModDomLiftsInto O_p 0 b₁' Ub1'R W2' :=
          ⟨hUb1'R_oc.1, hUb1'R_oc.2, fun _ h => hL2'.2.2.1 h.1, hL2'.2.2.2.1, hL2'.2.2.2.2.1, hL2'.2.2.2.2.2.1,
           fun pt hpt => ⟨(hL2'.2.2.2.2.2.2 pt hpt).1, (hL2'.2.2.2.2.2.2 pt hpt).2, by
            have hOv := ((hVt0_sub (hV2't hpt.1)).2.2.1 pt.2 hpt.2).1
            have hIn1 := (hL_b1R'.2.2.2.2.2.2 ((ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1), pt.2)
              ⟨by rw [s34r_vec2_eta]; exact ⟨![pt.1.1, pt.1.2], hpt.1, rfl⟩, hpt.2⟩).1
            obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky O_p hOp hpt.2
              (s34r_p1p1Same_of_coord hOv.2.1 hOv.2.2.1) (hL2'.2.2.2.2.2.2 pt hpt).1 hIn1
            have hEq' : f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)
                (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt.1) b₁') pt.2) =
                f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2
                  (ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1)) b₁) t' := by
              have hP : (ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1) =
                  p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₁) pt.1 := by
                dsimp only [ψ_b1, s34r_p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
              rw [hP]; exact hEq
            change f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁) _ ∈ Ub1R; rw [hEq']
            exact (hL_b1R'.2.2.2.2.2.2 ((ψ_b1 ![pt.1.1, pt.1.2] 0, ψ_b1 ![pt.1.1, pt.1.2] 1), t')
              ⟨by rw [s34r_vec2_eta]; exact ⟨![pt.1.1, pt.1.2], hpt.1, rfl⟩, ht'⟩).2⟩⟩
        have hLa1R := hLiftRb hR1b href1b hModRbar1 i₁ Ua1' Wa1 hL_a1' (fun _ h => hUa1_subR h.1)
          (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.2.2.2.1)
        have hLa2R := hLiftRb hR2b href2b hModRbar2 i₂ Ua2' Wa2 hL_a2' (fun _ h => hUa2_subR h.1)
          (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1'_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.2.2.2.2.1)
        have hLb1LR := hLiftR O_p R₁ ref₁ hOp hModR1 href1 j₁ Ub1L Wb1 hL_b1L (fun _ h => hUb1_subR h.1)
          (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.1)
        have hLb2R' := hLiftR O_p R₂ ref₂ hOp hModR2 href2 j₂ Ub2' Wb2 hL_b2' (fun _ h => hUb2_subR h.1)
          (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2't hw)).2.1 pt.2 ht).2.2.1)
        let B := Obar_p.phiOp a₂ a₁' A
        have hB_an : f1ZIsAnalytic m Ua2' B :=
          ((hObar.2.1 a₂ a₁' U1' Ua2' hL1'.1 hL1'.2.1 hL1'.2.2.1 hUa2'_oc.1 hUa2'_oc.2 (fun _ h => hUa2_OOp h.1) (fun _ h => h.2)).2.2.2.2.1 m A hA).1
        have hAu_an := hModObar.2.2.2.2.2.1 a₁' U1' W1' m d A u hL1' hA hu
        have hu_a2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' W1' Wa2 hOv_a2a1').2.2.2 d u hu
        have hStep0 : opModEqOn Wa2 (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u))
            (Obar_p.modAct 0 a₂ B (Obar_p.tauMod 0 a₂ a₁' u)) :=
          hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' U1' Ua2' W1' Wa2 hOv_a2a1' hL1' hL_a2'
            (fun _ h => hUa2_OOp h.1) (fun _ h => h.2) m d A u hA hu
        have hStep0_an1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' W1' Wa2 hOv_a2a1').2.2.2 (m + d) _ hAu_an
        have hStep0_an2 := hModObar.2.2.2.2.2.1 a₂ Ua2' Wa2 m d B _ hL_a2' hB_an hu_a2
        let B1 := Obar_p.phiOp a₁ a₂ B
        have hB1_an : f1ZIsAnalytic m Ua1' B1 :=
          ((hObar.2.1 a₁ a₂ Ua2' Ua1' hUa2'_oc.1 hUa2'_oc.2 (fun _ h => (hObar.1.2.1 a₂ a₁').2.2 (hUa2_OOp h.1))
            hUa1'_oc.1 hUa1'_oc.2 (fun _ h => hUa1_OOp h.1) (fun _ h => h.2)).2.2.2.2.1 m B hB_an).1
        have hJB1_an : f1ZIsAnalytic m Ub1L (JOp₁ i₁ B1) := by
          rw [← (hComp1_kF i₁).1]
          exact ((hComp1_kOp i₁ j₁ Ua1' Ub1L hUa1'_oc.1 hUa1'_oc.2 (fun _ h => hUa1_subR h.1)
            hUb1L_oc.1 hUb1L_oc.2 (fun _ h => hUb1_dtgt h.1) (fun _ h => h.2)).2.2.2.2.1 m B1 hB1_an).1
        have hL_st1 : opModEqOn Wa1 (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u)))
            (Obar_p.modAct 0 a₁ B1 (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u))) :=
          s34r_opModEqOn_trans
            ((hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2 Wa1 hOv_a1a2).1 (m + d) _ _ hStep0_an1 hStep0_an2 hStep0)
            (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Ua2' Ua1' Wa2 Wa1 hOv_a1a2 hL_a2' hL_a1'
              (fun _ h => hUa1_OOp h.1) (fun _ h => h.2) m d B _ hB_an hu_a2)
        have hu_a1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2 Wa1 hOv_a1a2).2.2.2 d _ hu_a2
        have hL_st1_an1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2 Wa1 hOv_a1a2).2.2.2 (m + d) _ hStep0_an1
        have hL_st1_an2 := hModObar.2.2.2.2.2.1 a₁ Ua1' Wa1 m d B1 _ hL_a1' hB1_an hu_a1
        have hL_st2 : opModEqOn Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u))))
            (O_p.modAct 0 b₁ (JOp₁ i₁ B1) (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u)))) := by
          rw [← (hComp1_kF i₁).1, ← (hComp1_kF i₁).2]
          have hRm := s34r_opModEqOn_symm (hCref1.2.2.2.2.1 i₁ Ua1' Wa1 m d B1 _ hLa1R hB1_an hu_a1)
          exact s34r_opModEqOn_trans
            (((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi1.1).1 (m + d) _ _ hL_st1_an1
              (s34r_opModIsAnalytic_congr hL_st1_an2 hRm) (s34r_opModEqOn_trans hL_st1 hRm))
            (s34r_opModEqOn_trans
              ((hComp1_mod i₁ j₁).2.2 Ua1' Ub1L Wa1 Wb1 hBi1.1 hLa1R hLb1LR (fun _ h => hUb1_dtgt h.1) (fun _ h => h.2) m d B1 _ hB1_an hu_a1)
              (hM1_0.2.1 j₁ Ub1L Wb1 m d _ _ hLb1LR ((hComp1_kF i₁).1.symm ▸ hJB1_an) (((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi1.1).2.2.2 d _ hu_a1)))
        have hL_j1_an1 : opModIsAnalytic (m + d) Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u)))) := by
          rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi1.1).2.2.2 (m + d) _ hL_st1_an1
        have hL_j1_u : opModIsAnalytic d Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u))) := by
          rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi1.1).2.2.2 d _ hu_a1
        have hL_int : opModEqOn W2' (L_raw (Obar_p.modAct 0 a₁' A u)) (O_p.modAct 0 b₁' (psi_op A) (L_raw u)) :=
          s34r_opModEqOn_trans
            ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2' hOv_b1'b1).1 (m + d) _ _ hL_j1_an1
              (hModOp.2.2.2.2.2.1 b₁ Ub1L Wb1 m d _ _ hL_b1L hJB1_an hL_j1_u) hL_st2)
            (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Ub1L Ub1'L Wb1 W2' hOv_b1'b1 hL_b1L hL_b1'L
              (fun _ h => hUb1'_OOp1 (hU2's h.1)) (fun _ h => h.2) m d _ _ hJB1_an hL_j1_u)
        have hJB2_an : f1ZIsAnalytic m Ub2' (JOp₂ i₂ B) := by
          rw [← (hComp2_kF i₂).1]
          exact ((hComp2_kOp i₂ j₂ Ua2' Ub2' hUa2'_oc.1 hUa2'_oc.2 (fun _ h => hUa2_subR h.1)
            hUb2'_oc'.1 hUb2'_oc'.2 (fun _ h => hUb2_dtgt h.1) (fun _ h => h.2)).2.2.2.2.1 m B hB_an).1
        have hPB2_an : f1ZIsAnalytic m Ub1R (O_p.phiOp b₁ b₂ (JOp₂ i₂ B)) :=
          ((hOp.2.1 b₁ b₂ Ub2' Ub1R hUb2'_oc'.1 hUb2'_oc'.2 (fun _ h => hUb2_subO h.1)
            hUb1R_oc.1 hUb1R_oc.2 (fun _ h => hUb1_OOp h.1) (fun _ h => h.2)).2.2.2.2.1 m _ hJB2_an).1
        have hR_st1 : opModEqOn Wb2 (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u)))
            (O_p.modAct 0 b₂ (JOp₂ i₂ B) (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))) := by
          rw [← (hComp2_kF i₂).1, ← (hComp2_kF i₂).2]
          have hRm := s34r_opModEqOn_symm (hCref2.2.2.2.2.1 i₂ Ua2' Wa2 m d B _ hLa2R hB_an hu_a2)
          exact s34r_opModEqOn_trans
            (((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi2.1).1 (m + d) _ _ hStep0_an1
              (s34r_opModIsAnalytic_congr hStep0_an2 hRm) (s34r_opModEqOn_trans hStep0 hRm))
            (s34r_opModEqOn_trans
              ((hComp2_mod i₂ j₂).2 Ua2' Ub2' Wa2 Wb2 hBi2.1 hLa2R hLb2R' (fun _ h => hUb2_dtgt h.1) (fun _ h => h.2) m d B _ hB_an hu_a2)
              (hM2_0.2.1 j₂ Ub2' Wb2 m d _ _ hLb2R' ((hComp2_kF i₂).1.symm ▸ hJB2_an) (((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi2.1).2.2.2 d _ hu_a2)))
        have hR_j2_an1 : opModIsAnalytic (m + d) Wb2 (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u))) := by
          rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi2.1).2.2.2 (m + d) _ hStep0_an1
        have hR_j2_u : opModIsAnalytic d Wb2 (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)) := by
          rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi2.1).2.2.2 d _ hu_a2
        have hR_st2 : opModEqOn Wb1 (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u))))
            (O_p.modAct 0 b₁ (O_p.phiOp b₁ b₂ (JOp₂ i₂ B)) (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))) :=
          s34r_opModEqOn_trans
            ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2 Wb1 hOv_b1b2).1 (m + d) _ _ hR_j2_an1
              (hModOp.2.2.2.2.2.1 b₂ Ub2' Wb2 m d _ _ hL_b2' hJB2_an hR_j2_u) hR_st1)
            (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Ub2' Ub1R Wb2 Wb1 hOv_b1b2 hL_b2' hL_b1R'
              (fun _ h => hUb1_OOp h.1) (fun _ h => h.2) m d _ _ hJB2_an hR_j2_u)
        have hP_Ub1R := hU_mono _ _ _ hUb1R_oc.1 hUb1R_oc.2 (fun _ h => hUb1_Wgl h.1) hP_u
        have hR_tb_u := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2 Wb1 hOv_b1b2).2.2.2 d _ hR_j2_u
        have hR_tb_an1 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2 Wb1 hOv_b1b2).2.2.2 (m + d) _ hR_j2_an1
        have hAd_eq : f1ZEqOn Ub1R (JOp₁ i₁ B1) (g5Ad P m (O_p.phiOp b₁ b₂ (JOp₂ i₂ B))) :=
          hP_eq Ua2' Ub1R hUa2'_oc.1 hUa2'_oc.2 (fun _ h => hUa2_subR h.1) hUb1R_oc.1 hUb1R_oc.2
            (fun _ h => hUb1_Wgl h.1) (fun q hq => hq.2.2) m B hB_an
        have hAd_an : f1ZIsAnalytic m Ub1R (g5Ad P m (O_p.phiOp b₁ b₂ (JOp₂ i₂ B))) := by
          have h1 := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m Ub1R P _ hP_Ub1R.1 hPB2_an
          rw [zero_add] at h1
          simpa only [g5Ad, add_zero] using hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m 0 Ub1R _ _ h1 (hU_adj _ _ hP_Ub1R).1
        have hJB1_Ub1R : f1ZIsAnalytic m Ub1R (JOp₁ i₁ B1) :=
          hB2a.2.2.2.2.2.2.2.2.2.2.2.1 m Ub1R _ _ hAd_an (fun k q hq => (hAd_eq k q hq).symm)
        have hP_tb_u : opModIsAnalytic d Wb1 (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))) := by
          simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ Ub1R Wb1 0 d P _ hL_b1R' hP_Ub1R.1 hR_tb_u
        have hR_st3 : opModEqOn Wb1 (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' (Obar_p.modAct 0 a₁' A u)))))
            (O_p.modAct 0 b₁ (JOp₁ i₁ B1) (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))) :=
          s34r_opModEqOn_trans
            (hModOp.2.2.2.2.1 b₁ Ub1R Wb1 0 (m + d) P P _ _ hL_b1R' hP_Ub1R.1 hP_Ub1R.1 hR_tb_an1
              (hModOp.2.2.2.2.2.1 b₁ Ub1R Wb1 m d _ _ hL_b1R' hPB2_an hR_tb_u) (fun _ _ _ => rfl) hR_st2)
            (s34r_opModEqOn_trans
              (hModJ O_p hModOp b₁ Ub1R Wb1 m d P _ _ hL_b1R' hP_Ub1R hPB2_an hR_tb_u)
              (hModOp.2.2.2.2.1 b₁ Ub1R Wb1 m d _ _ _ _ hL_b1R' hAd_an hJB1_Ub1R hP_tb_u hP_tb_u
                (fun k q hq => (hAd_eq k q hq).symm) (fun _ _ _ => rfl)))
        have hR_int : opModEqOn W2' (R_raw (Obar_p.modAct 0 a₁' A u)) (O_p.modAct 0 b₁' (psi_op A) (R_raw u)) :=
          s34r_opModEqOn_trans
            ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2' hOv_b1'b1).1 (m + d) _ _
              (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ Ub1R Wb1 0 (m + d) P _ hL_b1R' hP_Ub1R.1 hR_tb_an1)
              (hModOp.2.2.2.2.2.1 b₁ Ub1R Wb1 m d _ _ hL_b1R' hJB1_Ub1R hP_tb_u) hR_st3)
            (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Ub1R Ub1'R Wb1 W2' hOv_b1'b1 hL_b1R' hL_b1'R'
              (fun _ h => hUb1'_OOp1 (hU2's h.1)) (fun _ h => h.2) m d _ _ hJB1_Ub1R hP_tb_u)
        exact ⟨hL_int, hR_int⟩)
  -- Step 4: Package `(V_t', U_a1', U_b1', U₁, U₂, c)` + `d = 0` equation + `c = 1` descent!
  have hFactor_f := hFactor (P₁.angle '' V_t') V_t' hVs'_o hVs'_sub0 hVt'_o hVt'_sub
    (fun w hw => ⟨w, hw, rfl⟩)
    (fun _ ⟨w, hw, hr⟩ => by rw [← hr, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hVt'_sub hw)).1.1).2.1]; exact hw)
  refine ⟨V_t', U_a1', U_b1', U₁, U₂, c, hVt'_o, hqb1'_Vt', fun w hw => (hVt0_sub (hVt'_sub hw)).1.1,
    hVs'_o, fun _ ⟨w, hw, hr⟩ => hr ▸ (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hVt'_sub hw)).1.1).1,
    fun w hw => ⟨w, hw, rfl⟩,
    fun _ ⟨w, hw, hr⟩ => by rw [← hr, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hVt'_sub hw)).1.1).2.1]; exact hw,
    hFactor_f.2.2.2.2.1, hFactor_f.2.2.2.1, hU1_u.1, hU1_u.2.1, hU2_u.1, hU2_u.2.1, ?_, ?_⟩
  · intro u hu
    have hF := hFactor_f.2.2.2.2.2.2.1 0 u hu
    have hE := hRig_eq 0 u hu
    exact s34r_opModEqOn_trans (s34r_opModEqOn_symm hF.2.2.2)
      (s34r_opModEqOn_trans hE (fun k pt hpt => by dsimp only [opModSmul]; congr 1; exact hF.2.2.1 k pt hpt))
  · intro hc1 k
    let Vt' := V_t'; let Vs' := P₁.angle '' Vt'
    let Vb1' := ψ_b1 '' Vt'; let Vb2' := ψ_b2 '' Vt'
    let Va1' := ψ_a1 '' Vs'; let Va2' := ψ_a2 '' Vs'
    let Wt' := h1SymbolCone Vt'; let Ws' := h1SymbolCone Vs'
    let Wb1' := h1SymbolCone Vb1'; let Wb2' := h1SymbolCone Vb2'
    let Wa1' := h1SymbolCone Va1'; let Wa2' := h1SymbolCone Va2'
    have hBi1 := hFactor_f.2.1; have hBi2 := hFactor_f.2.2.1
    rcases hFactor_f.2.2.2.2.2.1 with ⟨hOv_a2a1', hOv_a1a2, hOv_b1'b1, hOv_b1b2⟩
    have hVb1'o : IsOpen Vb1' := s34r_p1Vec_image_open _ _ hVt'_o fun w hw =>
      ⟨((hVt0_sub (hVt'_sub hw)).2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub (hVt'_sub hw)).2.2.1 1 one_ne_zero).1.2.2.1⟩
    have hVb2'o : IsOpen Vb2' := s34r_p1Vec_image_open _ _ hVt'_o fun w hw =>
      ⟨((hVt0_sub (hVt'_sub hw)).2.2.1 1 one_ne_zero).2.2.1.2.1, ((hVt0_sub (hVt'_sub hw)).2.2.1 1 one_ne_zero).2.2.1.2.2.1⟩
    have hVa1'o : IsOpen Va1' := s34r_p1Vec_image_open _ _ hVs'_o fun _ ⟨w, hw, hr⟩ =>
      ⟨hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 1 one_ne_zero).1.2.1, hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 1 one_ne_zero).1.2.2.1⟩
    have hVa2'o : IsOpen Va2' := s34r_p1Vec_image_open _ _ hVs'_o fun _ ⟨w, hw, hr⟩ =>
      ⟨hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 1 one_ne_zero).2.1.2.1, hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 1 one_ne_zero).2.1.2.2.1⟩
    have hv_Wa2 : opModIsAnalytic d_v Wa2' v :=
      s34r_opModIsAnalytic_mono (s34r_h1SymbolCone_open hVa2'o) s34r_h1SymbolCone_conic
        (by rintro pt ⟨⟨u, ⟨w, hw, rfl⟩, hr⟩, ht⟩; exact ptEq hr ▸ ((hVt0_sub (hVt'_sub hw)).2.1 pt.2 ht).2.2.2.2.2.2.2.2.2) hv_an
    have hOv_a1'a2 : OpModOvPair Obar_p 0 a₁' a₂ Wa2' Ws' :=
      ⟨s34r_h1SymbolCone_open hVa2'o, s34r_h1SymbolCone_conic,
       by rintro pt ⟨⟨u, ⟨w, hw, rfl⟩, hr⟩, ht⟩; exact ptEq hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.1,
       s34r_h1SymbolCone_open hVs'_o, s34r_h1SymbolCone_conic,
       by rintro pt ⟨⟨w, hw, hr⟩, ht⟩; exact ptEq hr ▸ ((hVt0_sub (hVt'_sub hw)).2.2.2.1 pt.2 ht).2.1,
       fun pt ⟨⟨w, hw, hr⟩, ht⟩ => ⟨by
         have hM : ψ_a2 ![pt.1.1, pt.1.2] ∈ Va2' := ⟨P₁.angle w, ⟨w, hw, rfl⟩, hr ▸ rfl⟩
         simpa only [ψ_a2, s34r_p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hM, ht⟩⟩
    have hOv_b1b1' : OpModOvPair O_p 0 b₁ b₁' Wt' Wb1' :=
      ⟨s34r_h1SymbolCone_open hVt'_o, s34r_h1SymbolCone_conic,
       fun pt hpt => ((hVt0_sub (hVt'_sub hpt.1)).2.2.1 pt.2 hpt.2).1,
       s34r_h1SymbolCone_open hVb1'o, s34r_h1SymbolCone_conic,
       fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hVt'_sub hw)).2.2.1 pt.2 ht).2.1,
       fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ⟨by
         have h1 := ((hVt0_sub (hVt'_sub hw)).2.2.1 1 one_ne_zero).1
         have hI := s34r_p1Vec_invol (O_p.modPatch b₁') (O_p.modPatch b₁) w h1.2.1 h1.2.2.1
         have hI' : s34r_p1Vec (O_p.modPatch b₁) (O_p.modPatch b₁') ![pt.1.1, pt.1.2] = w := by
           rw [← hq]; exact hI
         have hMem : s34r_p1Vec (O_p.modPatch b₁) (O_p.modPatch b₁') ![pt.1.1, pt.1.2] ∈ Vt' := hI'.symm ▸ hw
         simpa only [s34r_p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hMem, ht⟩⟩
    let u0 := Obar_p.tauMod 0 a₁' a₂ v
    have hu0_an : opModIsAnalytic d_v Ws' u0 :=
      (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁' a₂ Wa2' Ws' hOv_a1'a2).2.2.2 d_v v hv_Wa2
    have hRL : opModEqOn Wt' (R_raw u0) (L_raw u0) :=
      s34r_opModEqOn_trans (hRig_eq d_v u0 hu0_an) (hc1.symm ▸ s34r_opModSmul_one _)
    have hL_a2 := liftRes hLa2_0 hVa2'o (Set.image_mono hVs'_sub0)
    have hL_a1 := liftRes hLa1_0 hVa1'o (Set.image_mono hVs'_sub0)
    have hL_b1 := liftRes hLb1_0 hVb1'o (Set.image_mono hVt'_sub)
    have hL_b2 := liftRes hLb2_0 hVb2'o (Set.image_mono hVt'_sub)
    have hL_b1' := hFactor_f.2.2.2.1
    have hSelf_a2 : OpModOvPair Obar_p 0 a₂ a₂ Wa2' Wa2' :=
      ⟨s34r_h1SymbolCone_open hVa2'o, s34r_h1SymbolCone_conic, fun pt hpt => by
        have hdom := hL_a2.2.2.2.2.2.1 hpt; have hIn := ((hModObar.2.1 a₂ pt.1 pt.2).mp hdom).2
        exact ⟨hdom, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn, (hSkyOb _ _ _ pt.2 hpt.2).2.1 a₂ a₂ hIn hIn, by rwa [s34r_p1p1Coord_self]⟩,
       s34r_h1SymbolCone_open hVa2'o, s34r_h1SymbolCone_conic, fun pt hpt => by
        have hdom := hL_a2.2.2.2.2.2.1 hpt; have hIn := ((hModObar.2.1 a₂ pt.1 pt.2).mp hdom).2
        exact ⟨hdom, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn, (hSkyOb _ _ _ pt.2 hpt.2).2.1 a₂ a₂ hIn hIn, by rwa [s34r_p1p1Coord_self]⟩,
       fun pt hpt => by rwa [s34r_p1p1Coord_self]⟩
    have hCa2_u : g5IsNormalizedUnitary U_a2 (Obar_p.COp a₂ a₁' a₂) :=
      hU_mono _ _ _ hUa2_o hUa2_c hUa2_O3 (hObar.1.2.2.2.2.2.2.2.1 a₂ a₁' a₂)
    have hU0_sim : opModEqOn Wa2' (Obar_p.tauMod 0 a₂ a₁' u0) (Obar_p.modAct 0 a₂ (Obar_p.COp a₂ a₁' a₂) v) :=
      s34r_opModEqOn_trans
        (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' a₂ Wa2' Wa2'
          ⟨s34r_h1SymbolCone_open hVa2'o, s34r_h1SymbolCone_conic⟩ (fun pt hpt => ⟨hOv_a1'a2.2.2.1 hpt, hSelf_a2.2.2.1 hpt⟩)
          ⟨s34r_h1SymbolCone_open hVa2'o, s34r_h1SymbolCone_conic⟩
          (fun pt hpt => hDom3 Obar_p hObar a₂ a₁' a₂ pt (hOv_a2a1'.2.2.2.2.2.1 hpt) (hSelf_a2.2.2.1 hpt)
            (hOv_a1'a2.2.2.2.2.2.1 (hOv_a2a1'.2.2.2.2.2.2 pt hpt)))
          (fun pt hpt => by rwa [s34r_p1p1Coord_self]) d_v v hv_Wa2)
        (hModObar.2.2.2.2.1 a₂ U_a2 Wa2' 0 d_v _ _ _ _ hL_a2 hCa2_u.1 hCa2_u.1
          ((hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₂ Wa2' Wa2' hSelf_a2).2.2.2 d_v v hv_Wa2) hv_Wa2
          (fun _ _ _ => rfl) (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ Wa2' d_v v hSelf_a2 hv_Wa2))
    have hLa1R := hLiftRb hR1b href1b hModRbar1 i₁ U_a1 Wa1' hL_a1 hUa1_subR
      (by rintro pt ⟨⟨u, ⟨w, hw, rfl⟩, hr⟩, ht⟩; exact ptEq hr ▸ ((hVt0_sub (hVt'_sub hw)).2.1 pt.2 ht).2.2.2.2.2.1)
    have hLa2R := hLiftRb hR2b href2b hModRbar2 i₂ U_a2 Wa2' hL_a2 hUa2_subR
      (by rintro pt ⟨⟨u, ⟨w, hw, rfl⟩, hr⟩, ht⟩; exact ptEq hr ▸ ((hVt0_sub (hVt'_sub hw)).2.1 pt.2 ht).2.2.2.2.2.2.1)
    have hLb1R := hLiftR O_p R₁ ref₁ hOp hModR1 href1 j₁ U_b1 Wb1' hL_b1 hUb1_subR
      (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hVt'_sub hw)).2.1 pt.2 ht).2.1)
    have hLb2R := hLiftR O_p R₂ ref₂ hOp hModR2 href2 j₂ U_b2 Wb2' hL_b2 hUb2_subR
      (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hVt'_sub hw)).2.1 pt.2 ht).2.2.1)
    have hu0_a2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' Ws' Wa2' hOv_a2a1').2.2.2 d_v u0 hu0_an
    have hCa2v_an : opModIsAnalytic d_v Wa2' (Obar_p.modAct 0 a₂ (Obar_p.COp a₂ a₁' a₂) v) := by
      simpa only [zero_add] using hModObar.2.2.2.2.2.1 a₂ U_a2 Wa2' 0 d_v _ v hL_a2 hCa2_u.1 hv_Wa2
    have hPa1_u : g5IsNormalizedUnitary U_a1 (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)) :=
      hU_map _ _ _ _ _ _ _ (hObar.2.1 a₁ a₂) hUa2_o hUa2_c (fun _ h => (hObar.1.2.1 a₂ a₁').2.2 (hUa2_OOp h))
        hUa1_o hUa1_c hUa1_OOp hUa1_map hCa2_u
    have hJb1_u : g5IsNormalizedUnitary U_b1 (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂))) := by
      rw [← (hComp1_kF i₁).1]
      exact hU_map _ _ _ _ _ _ _ (hComp1_kOp i₁ j₁) hUa1_o hUa1_c hUa1_subR hUb1_o hUb1_c hUb1_dtgt hUb1_mapA1 hPa1_u
    have hv_a1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2' Wa1' hOv_a1a2).2.2.2 d_v v hv_Wa2
    have hL_v_b1 : opModIsAnalytic d_v Wb1' (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v)) := by
      rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1' Wb1' hBi1.1).2.2.2 d_v _ hv_a1
    have hLu0_Q : opModEqOn Wt' (L_raw u0) (O_p.modAct 0 b₁' Q_un (O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v)))) := by
      have h1 : opModEqOn Wa1' (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u0))
          (Obar_p.modAct 0 a₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)) (Obar_p.tauMod 0 a₁ a₂ v)) :=
        s34r_opModEqOn_trans
          ((hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2' Wa1' hOv_a1a2).1 d_v _ _ hu0_a2 hCa2v_an hU0_sim)
          (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ U_a2 U_a1 Wa2' Wa1' hOv_a1a2 hL_a2 hL_a1
            hUa1_OOp hUa1_map 0 d_v _ v hCa2_u.1 hv_Wa2)
      have h1_an1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2' Wa1' hOv_a1a2).2.2.2 d_v _ hu0_a2
      have h1_an2 : opModIsAnalytic d_v Wa1' (Obar_p.modAct 0 a₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)) (Obar_p.tauMod 0 a₁ a₂ v)) := by
        simpa only [zero_add] using hModObar.2.2.2.2.2.1 a₁ U_a1 Wa1' 0 d_v _ _ hL_a1 hPa1_u.1 hv_a1
      have h2 : opModEqOn Wb1' (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u0)))
          (O_p.modAct 0 b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂))) (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v))) := by
        rw [← (hComp1_kF i₁).1, ← (hComp1_kF i₁).2]
        have hRm := s34r_opModEqOn_symm (hCref1.2.2.2.2.1 i₁ U_a1 Wa1' 0 d_v _ _ hLa1R hPa1_u.1 hv_a1)
        exact s34r_opModEqOn_trans
          (((hComp1_mod i₁ j₁).1 Wa1' Wb1' hBi1.1).1 d_v _ _ h1_an1 (s34r_opModIsAnalytic_congr h1_an2 hRm) (s34r_opModEqOn_trans h1 hRm))
          (s34r_opModEqOn_trans
            ((hComp1_mod i₁ j₁).2.2 U_a1 U_b1 Wa1' Wb1' hBi1.1 hLa1R hLb1R hUb1_dtgt hUb1_mapA1 0 d_v _ _ hPa1_u.1 hv_a1)
            (hM1_0.2.1 j₁ U_b1 Wb1' 0 d_v _ _ hLb1R ((hComp1_kF i₁).1.symm ▸ hJb1_u).1 (((hComp1_mod i₁ j₁).1 Wa1' Wb1' hBi1.1).2.2.2 d_v _ hv_a1)))
      have h2_an1 : opModIsAnalytic d_v Wb1' (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u0))) := by
        rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1' Wb1' hBi1.1).2.2.2 d_v _ h1_an1
      exact s34r_opModEqOn_trans
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1' Wt' hOv_b1'b1).1 d_v _ _ h2_an1
          (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v _ _ hL_b1 hJb1_u.1 hL_v_b1) h2)
        (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ U_b1 U_b1' Wb1' Wt' hOv_b1'b1 hL_b1 hL_b1'
          hUb1'_OOp1 hUb1'_mapB1 0 d_v _ _ hJb1_u.1 hL_v_b1)
    have hR_v_b2 : opModIsAnalytic d_v Wb2' (jMod₂ i₂ v) := by
      rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2' Wb2' hBi2.1).2.2.2 d_v v hv_Wa2
    have hR_v_tb := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2' Wb1' hOv_b1b2).2.2.2 d_v _ hR_v_b2
    have hP_Ub1 := hU_mono _ _ _ hUb1_o hUb1_c hUb1_Wgl hP_u
    have hR_v_b1 : opModIsAnalytic d_v Wb1' (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v P _ hL_b1 hP_Ub1.1 hR_v_tb
    have hRu0_Q : opModEqOn Wt' (R_raw u0) (O_p.modAct 0 b₁' Q_un (O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))))) := by
      have hJb2_u : g5IsNormalizedUnitary U_b2 (JOp₂ i₂ (Obar_p.COp a₂ a₁' a₂)) := by
        rw [← (hComp2_kF i₂).1]
        exact hU_map _ _ _ _ _ _ _ (hComp2_kOp i₂ j₂) hUa2_o hUa2_c hUa2_subR hUb2_o hUb2_c hUb2_dtgt hUb2_map hCa2_u
      have hPb1_u : g5IsNormalizedUnitary U_b1 (O_p.phiOp b₁ b₂ (JOp₂ i₂ (Obar_p.COp a₂ a₁' a₂))) :=
        hU_map _ _ _ _ _ _ _ (hOp.2.1 b₁ b₂) hUb2_o hUb2_c hUb2_subO hUb1_o hUb1_c hUb1_OOp hUb1_mapB2 hJb2_u
      have h1 : opModEqOn Wb2' (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u0))
          (O_p.modAct 0 b₂ (JOp₂ i₂ (Obar_p.COp a₂ a₁' a₂)) (jMod₂ i₂ v)) := by
        rw [← (hComp2_kF i₂).1, ← (hComp2_kF i₂).2]
        have hRm := s34r_opModEqOn_symm (hCref2.2.2.2.2.1 i₂ U_a2 Wa2' 0 d_v _ v hLa2R hCa2_u.1 hv_Wa2)
        exact s34r_opModEqOn_trans
          (((hComp2_mod i₂ j₂).1 Wa2' Wb2' hBi2.1).1 d_v _ _ hu0_a2 (s34r_opModIsAnalytic_congr hCa2v_an hRm) (s34r_opModEqOn_trans hU0_sim hRm))
          (s34r_opModEqOn_trans
            ((hComp2_mod i₂ j₂).2 U_a2 U_b2 Wa2' Wb2' hBi2.1 hLa2R hLb2R hUb2_dtgt hUb2_map 0 d_v _ v hCa2_u.1 hv_Wa2)
            (hM2_0.2.1 j₂ U_b2 Wb2' 0 d_v _ _ hLb2R ((hComp2_kF i₂).1.symm ▸ hJb2_u).1 (((hComp2_mod i₂ j₂).1 Wa2' Wb2' hBi2.1).2.2.2 d_v v hv_Wa2)))
      have h1_an1 : opModIsAnalytic d_v Wb2' (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u0)) := by
        rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2' Wb2' hBi2.1).2.2.2 d_v _ hu0_a2
      have h2 : opModEqOn Wb1' (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u0)))
          (O_p.modAct 0 b₁ (O_p.phiOp b₁ b₂ (JOp₂ i₂ (Obar_p.COp a₂ a₁' a₂))) (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))) :=
        s34r_opModEqOn_trans
          ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2' Wb1' hOv_b1b2).1 d_v _ _ h1_an1
            (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₂ U_b2 Wb2' 0 d_v _ _ hL_b2 hJb2_u.1 hR_v_b2) h1)
          (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ U_b2 U_b1 Wb2' Wb1' hOv_b1b2 hL_b2 hL_b1
            hUb1_OOp hUb1_mapB2 0 d_v _ _ hJb2_u.1 hR_v_b2)
      have hAd_eq := hP_eq U_a2 U_b1 hUa2_o hUa2_c hUa2_subR hUb1_o hUb1_c hUb1_Wgl
        (fun q hq => hUb2_map (hUb1_mapB2 hq)) 0 (Obar_p.COp a₂ a₁' a₂) hCa2_u.1
      have hAd_an : f1ZIsAnalytic 0 U_b1 (g5Ad P 0 (O_p.phiOp b₁ b₂ (JOp₂ i₂ (Obar_p.COp a₂ a₁' a₂)))) :=
        (hU_prod _ _ _ (hU_prod _ _ _ hP_Ub1 hPb1_u) (hU_adj _ _ hP_Ub1)).1
      have h2_an1 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2' Wb1' hOv_b1b2).2.2.2 d_v _ h1_an1
      have h3 : opModEqOn Wb1' (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u0))))
          (O_p.modAct 0 b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)))
            (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)))) :=
        s34r_opModEqOn_trans
          (hModOp.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v P P _ _ hL_b1 hP_Ub1.1 hP_Ub1.1 h2_an1
            (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v _ _ hL_b1 hPb1_u.1 hR_v_tb)
            (fun _ _ _ => rfl) h2)
          (s34r_opModEqOn_trans (hModJ O_p hModOp b₁ U_b1 Wb1' 0 d_v P _ _ hL_b1 hP_Ub1 hPb1_u.1 hR_v_tb)
            (hModOp.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v _ _ _ _ hL_b1 hAd_an hJb1_u.1 hR_v_b1 hR_v_b1
              (fun j q hq => (hAd_eq j q hq).symm) (fun _ _ _ => rfl)))
      exact s34r_opModEqOn_trans
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1' Wt' hOv_b1'b1).1 d_v _ _
          (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v P _ hL_b1 hP_Ub1.1 h2_an1)
          (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1' 0 d_v _ _ hL_b1 hJb1_u.1 hR_v_b1) h3)
        (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ U_b1 U_b1' Wb1' Wt' hOv_b1'b1 hL_b1 hL_b1'
          hUb1'_OOp1 hUb1'_mapB1 0 d_v _ _ hJb1_u.1 hR_v_b1)
    have hTauL_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1' Wt' hOv_b1'b1).2.2.2 d_v _ hL_v_b1
    have hTauR_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1' Wt' hOv_b1'b1).2.2.2 d_v _ hR_v_b1
    have hQ_eq : opModEqOn Wt' (O_p.modAct 0 b₁' Q_un (O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v))))
        (O_p.modAct 0 b₁' Q_un (O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))))) :=
      s34r_opModEqOn_trans (s34r_opModEqOn_symm hLu0_Q) (s34r_opModEqOn_trans (s34r_opModEqOn_symm hRL) hRu0_Q)
    have hCancelQ : opModEqOn Wt' (O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v)))
        (O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)))) := by
      have h1 := hModC O_p hModOp b₁' U_b1' Wt' d_v Q_un _ _ hL_b1' hQ_u hTauL_an
        (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' Wt' 0 d_v Q_un _ hL_b1' hQ_u.1 hTauR_an) hQ_eq
      have h2 := hModC O_p hModOp b₁' U_b1' Wt' d_v Q_un _ _ hL_b1' hQ_u hTauR_an
        (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' Wt' 0 d_v Q_un _ hL_b1' hQ_u.1 hTauR_an)
        (fun _ _ _ => rfl)
      exact s34r_opModEqOn_trans h1 (s34r_opModEqOn_symm h2)
    obtain ⟨inv_b1', hInv_b1'⟩ := hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁
    have hIb := hInv_b1' Wb1' Wt' hOv_b1'b1 hOv_b1b1'
    have hWb1_eq : opModEqOn Wb1' (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v))
        (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))) :=
      s34r_opModEqOn_trans (s34r_opModEqOn_symm (hIb.2.2.2.2.1 d_v _ hL_v_b1))
        (s34r_opModEqOn_trans (hIb.1 d_v _ _ hTauL_an hTauR_an hCancelQ) (hIb.2.2.2.2.1 d_v _ hR_v_b1))
    have hpt0_in : pt₀ ∈ Wb1' := ⟨⟨qb1', hqb1'_Vt', hψ_b1_0⟩, (hWt_oc.2 pt₀ hpt₀).1⟩
    exact hWb1_eq k pt₀ hpt0_in

end ProjectiveTwistorEinsteinGerms.Cards

end
