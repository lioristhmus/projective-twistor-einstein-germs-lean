module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_factor_v1

/-!
# Proof of S3.4a1m2a3 (`S_h_4c2d_lorentz_family_mod_unitary_factor_v1_v1`)

Builds the 8-chart `OpCompModBiPair` / `OpModOvPair` geometry for any matched open pair
`(V1, V2)` inside `(P₁.angle '' V_t0, V_t0)`, proves the normalized unitary factorizations of
`L_raw` and `R_raw`, and derives their analyticity, congruence, additivity, and scalar linearity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Compact Primitives -/

private lemma s34f_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun l => by fin_cases l <;> rfl

private lemma s34f_h1SymbolCone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have hc : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun l => by
      fin_cases l
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  exact (hV.preimage hc).inter (isOpen_ne.preimage continuous_snd)

private lemma s34f_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s34f_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (h : opModEqOn W u v) : opModEqOn W v u := fun d pt hpt => (h d pt hpt).symm

private lemma s34f_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)

private lemma s34f_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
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

private lemma s34f_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34f_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34f_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun {x y u v} hxy => by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hu, by rw [hinv, inv_inv]⟩
  exact ⟨hs h.1, hs h.2⟩

private lemma s34f_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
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

private lemma s34f_p1p1Same_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' := by
  have hf : ∀ {a b : Bool} {u v : ℂ}, P1Same a u b v → (a ≠ b → u ≠ 0) ∧ p1FactorCoord a b u = v := by
    intro a b u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact ⟨fun h => absurd rfl h, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu, by simp only [p1FactorCoord, hne, ↓reduceIte, hinv]⟩
  exact ⟨(hf h.1).1, (hf h.2).1, Prod.ext (hf h.1).2 (hf h.2).2⟩

private lemma s34f_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  have hf : ∀ {a b : Bool} {u : ℂ}, (a ≠ b → u ≠ 0) → P1Same a u b (p1FactorCoord a b u) := fun {a b u} hu => by
    by_cases h : a = b
    · subst h; exact Or.inl ⟨rfl, by simp [p1FactorCoord]⟩
    · exact Or.inr ⟨h, hu h, by simp [p1FactorCoord, h]⟩
  exact ⟨hf h1, hf h2⟩

private lemma s34f_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  ext <;> simp [p1p1Coord, p1FactorCoord]

private def s34f_p1Vec (σ τ : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  let z := p1p1Coord σ τ (q 0, q 1); ![z.1, z.2]

private lemma s34f_p1Vec_contAt (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (s34f_p1Vec σ τ) q := by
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

private lemma s34f_p1Vec_invol (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    s34f_p1Vec τ σ (s34f_p1Vec σ τ q) = q := by
  have hS := s34f_p1p1Same_symm (s34f_p1p1Same_of_coord (q := (q 0, q 1)) h1 h2)
  have hC := (s34f_p1p1Same_coord hS).2.2
  dsimp only [s34f_p1Vec]; rw [show (![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2] 0,
    ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2] 1) = p1p1Coord σ τ (q 0, q 1) from rfl, hC]
  exact s34f_vec2_eta q

private lemma s34f_p1Vec_comp (σ₁ σ₂ σ₃ : P1P1Chart) (q : H3ModQ)
    (h12_1 : σ₁.1 ≠ σ₂.1 → q 0 ≠ 0) (h12_2 : σ₁.2 ≠ σ₂.2 → q 1 ≠ 0)
    (h23_1 : σ₂.1 ≠ σ₃.1 → (p1p1Coord σ₁ σ₂ (q 0, q 1)).1 ≠ 0)
    (h23_2 : σ₂.2 ≠ σ₃.2 → (p1p1Coord σ₁ σ₂ (q 0, q 1)).2 ≠ 0) :
    s34f_p1Vec σ₂ σ₃ (s34f_p1Vec σ₁ σ₂ q) = s34f_p1Vec σ₁ σ₃ q := by
  have hT := s34f_p1p1Same_trans (s34f_p1p1Same_of_coord (q := (q 0, q 1)) h12_1 h12_2) (s34f_p1p1Same_of_coord h23_1 h23_2)
  dsimp only [s34f_p1Vec]
  change ![(p1p1Coord σ₂ σ₃ (p1p1Coord σ₁ σ₂ (q 0, q 1))).1, (p1p1Coord σ₂ σ₃ (p1p1Coord σ₁ σ₂ (q 0, q 1))).2] = _
  rw [(s34f_p1p1Same_coord hT).2.2]

private lemma s34f_p1Vec_image_open (σ τ : P1P1Chart) {V : Set H3ModQ} (hVo : IsOpen V)
    (hNz : ∀ q ∈ V, (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)) :
    IsOpen (s34f_p1Vec σ τ '' V) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨q, hq, rfl⟩
  have hS := s34f_p1p1Same_symm (s34f_p1p1Same_of_coord (q := (q 0, q 1)) (hNz q hq).1 (hNz q hq).2)
  have hC := s34f_p1p1Same_coord hS
  have hCont := s34f_p1Vec_contAt τ σ (s34f_p1Vec σ τ q) hC.1 hC.2.1
  have hInv : s34f_p1Vec τ σ (s34f_p1Vec σ τ q) = q := s34f_p1Vec_invol σ τ q (hNz q hq).1 (hNz q hq).2
  have hEv1 : ∀ᶠ w in 𝓝 (s34f_p1Vec σ τ q), s34f_p1Vec τ σ w ∈ V :=
    hCont.eventually (hVo.mem_nhds (hInv.symm ▸ hq))
  have hEv2 : ∀ᶠ w in 𝓝 (s34f_p1Vec σ τ q), (τ.1 ≠ σ.1 → w 0 ≠ 0) ∧ (τ.2 ≠ σ.2 → w 1 ≠ 0) := by
    have ha : ∀ᶠ w in 𝓝 (s34f_p1Vec σ τ q), τ.1 ≠ σ.1 → w 0 ≠ 0 := by
      by_cases h : τ.1 = σ.1
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_apply 0).continuousAt (x := s34f_p1Vec σ τ q)).eventually
          (isOpen_ne.mem_nhds (show s34f_p1Vec σ τ q 0 ≠ 0 from hC.1 h))).mono fun _ hw _ => hw
    have hb : ∀ᶠ w in 𝓝 (s34f_p1Vec σ τ q), τ.2 ≠ σ.2 → w 1 ≠ 0 := by
      by_cases h : τ.2 = σ.2
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · exact (((continuous_apply 1).continuousAt (x := s34f_p1Vec σ τ q)).eventually
          (isOpen_ne.mem_nhds (show s34f_p1Vec σ τ q 1 ≠ 0 from hC.2.1 h))).mono fun _ hw _ => hw
    exact ha.and hb
  filter_upwards [hEv1, hEv2] with w hwV hwnz
  exact ⟨s34f_p1Vec τ σ w, hwV, s34f_p1Vec_invol τ σ w hwnz.1 hwnz.2⟩

private lemma s34f_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, mul_assoc]

private lemma s34f_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34f_compPhaseMap_sky {Lam : ℂ} {ι κ : Type}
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
    s34f_atlas_trans hA2 (hC.2.2.2.2.2.1.1 _ (k, u) hVs hu_v
      (s34f_atlas_trans hA1 (s34f_atlas_symm hA1 ⟨hi, rfl⟩) hk_s))
      (s34f_atlas_trans hA2 hk_f ⟨hj, rfl⟩)
  have hMInv := hC.2.2.2.2.2.2.2.1 _ _ ⟨(k, u), hk_s, hu_v, hk_f⟩
  rcases hMInv with ⟨⟨l, w⟩, hl_s, hw_v, hl_f⟩
  have hFInv : AtlasSame O1.OY O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 qt) j))
      (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs) i) :=
    s34f_atlas_trans hA1 (hC.2.2.2.2.2.2.1.1 _ (l, w) hVt hw_v
      (s34f_atlas_trans hA2 (s34f_atlas_symm hA2 ⟨hj, rfl⟩) hl_s))
      (s34f_atlas_trans hA1 hl_f ⟨hi, rfl⟩)
  have hUne : h.unit i j _ ≠ 0 := (hC.2.2.2.2.2.2.2.2.2.2.1 i _ j hVs hF.1).1
  refine ⟨hFInv.1, hFInv.2, hF.1, hF.2, hUne, ?_⟩
  dsimp only [opCompPhaseMap]
  rw [s34f_phaseToContact_contactToPhase _ ht, show atlasCoord O1.phiY (h.fInv _) i = _ from hFInv.2]; rfl

private lemma s34f_compMod_pair {Lam : ℂ} {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hM1 : OpIsLocallyStandardModuleAtV2 O1 0) (hM2 : OpIsLocallyStandardModuleAtV2 O2 0)
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hBase : h.base 0 = 0)
    (hVsrc : ∀ ab1 ab2 z i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i → atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h.Vsrc i)
    (hVtgt : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q 0 ab1 ab2 z) j → atlasCoord O2.phiY (O2.Q 0 ab1 ab2 z) j ∈ h.Vtgt j)
    {i : ι} {j : κ} {Vs Vt : Set H3ModQ} {Us Ut : Set F1PhasePt} {f g : H3ModQ → H3ModQ}
    (hVso : IsOpen Vs) (hVto : IsOpen Vt)
    (hLs : OpModDomLiftsInto O1 0 i Us (h1SymbolCone Vs))
    (hLt : OpModDomLiftsInto O2 0 j Ut (h1SymbolCone Vt))
    (hUt_sub : Ut ⊆ opCompDtgt O1 O2 h i j)
    (hf : ∀ q ∈ Vt, f q ∈ Vs ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (f q 0, f q 1))
      (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)))
    (hg : ∀ q ∈ Vs, g q ∈ Vt ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (q 0, q 1))
      (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (g q 0, g q 1))) :
    OpCompModBiPair O1 O2 h i j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
  have hDtgt : ∀ pt ∈ h1SymbolCone Vt, pt ∈ opCompModDtgt O1 O2 h i j := fun pt hpt => by
    have hdom := hLt.2.2.2.2.2.1 hpt
    have hL := hLt.2.2.2.2.2.2 pt hpt
    exact ⟨hBase.symm ▸ hdom, hBase.symm ▸ hL.1, hBase.symm ▸ hUt_sub hL.2⟩
  have hDsrc : ∀ pt ∈ h1SymbolCone Vs, pt ∈ opCompModDsrc O1 O2 h i j := fun pt hpt => by
    have hdom := hLs.2.2.2.2.2.1 hpt
    have hi := ((hM1.2.1 i pt.1 pt.2).mp hdom).2
    have hq' := hg ![pt.1.1, pt.1.2] hpt.1
    let q' : ℂ × ℂ := (g ![pt.1.1, pt.1.2] 0, g ![pt.1.1, pt.1.2] 1)
    have hpt' : (q', pt.2) ∈ h1SymbolCone Vt :=
      ⟨by rw [s34f_vec2_eta]; exact hq'.1, hpt.2⟩
    have hj := ((hM2.2.1 j _ _).mp (hLt.2.2.2.2.2.1 hpt')).2
    have hSk := s34f_compPhaseMap_sky O1 O2 h hO1 hO2 hC hpt.2 hi hj
      (hVsrc _ _ _ i hi) (hVtgt _ _ _ j hj) hq'.2
    have hL := hUt_sub (hLt.2.2.2.2.2.2 _ hpt').2
    refine ⟨hdom, hi, hVsrc _ _ _ i hi, hSk.2.2.1, ?_⟩
    rw [hSk.2.2.2.1]
    let ys := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i
    let yt := atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 q') j
    have hSc : f1ContactToPhase yt ((h.unit i j ys)⁻¹ * pt.2) =
        ((f1ContactToPhase yt pt.2).1, (h.unit i j ys)⁻¹ • (f1ContactToPhase yt pt.2).2) :=
      s34f_contactToPhase_scale yt pt.2 (h.unit i j ys)⁻¹
    have hConic : ∀ q ∈ opCompDtgt O1 O2 h i j, ∀ c : ℂ, c ≠ 0 → (q.1, c • q.2) ∈ opCompDtgt O1 O2 h i j := by
      intro q hq c hc
      have hPeq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
        ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
      refine ⟨(hO2.1.1 j).2 q hq.1 c hc, hPeq.symm ▸ hq.2.1, hPeq.symm ▸ hq.2.2.1, ?_⟩
      dsimp only [opCompPhaseMap]; rw [hPeq]
      change f1ContactToPhase _ (_ * (c * q.2 0)) ∈ O1.UOp i
      rw [show h.unit i j _ * (c * q.2 0) = c * (h.unit i j _ * q.2 0) by ring, s34f_contactToPhase_scale]
      exact (hO1.1.1 i).2 _ hq.2.2.2 c hc
    rw [hSc]; exact hConic _ hL _ (inv_ne_zero hSk.2.2.2.2.1)
  refine ⟨⟨s34f_h1SymbolCone_open hVso, s34f_h1SymbolCone_conic,
    fun pt hpt => ⟨hDsrc pt hpt, (g ![pt.1.1, pt.1.2] 0, g ![pt.1.1, pt.1.2] 1),
      hDtgt _ ⟨by rw [s34f_vec2_eta]; exact (hg _ hpt.1).1, hpt.2⟩, hBase.symm ▸ (hg _ hpt.1).2⟩,
    s34f_h1SymbolCone_open hVto, s34f_h1SymbolCone_conic,
    fun pt hpt => ⟨hDtgt pt hpt, (f ![pt.1.1, pt.1.2] 0, f ![pt.1.1, pt.1.2] 1),
      hDsrc _ ⟨by rw [s34f_vec2_eta]; exact (hf _ hpt.1).1, hpt.2⟩, hBase.symm ▸ (hf _ hpt.1).2⟩,
    fun pt hpt => ⟨(f ![pt.1.1, pt.1.2] 0, f ![pt.1.1, pt.1.2] 1),
      ⟨by rw [s34f_vec2_eta]; exact (hf _ hpt.1).1, hpt.2⟩, hBase.symm ▸ (hf _ hpt.1).2⟩⟩,
    fun pt hpt => ⟨(g ![pt.1.1, pt.1.2] 0, g ![pt.1.1, pt.1.2] 1),
      ⟨by rw [s34f_vec2_eta]; exact (hg _ hpt.1).1, hpt.2⟩, hBase.symm ▸ (hg _ hpt.1).2⟩⟩

/-! ### Section 2: Main Theorem Proof (`S_h_4c2d_lorentz_family_mod_unitary_factor_v1_v1`) -/

theorem S_h_4c2d_lorentz_family_mod_unitary_factor_v1_v1
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hTools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_h_4c2d_lorentz_family_mod_unitary_factor_v1 := by
  intro Lam ι n₁ n₂ O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
    R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ jMod₁ jMod₂ comp₁ comp₂
    P₁ P₂ i₁ i₂ W_gl P U_a1' U_a2 U_a1 U_a2' U_b2' U_b2 U_b1 U_b1' V_t0 V1 V2
  dsimp only
  intro hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
    hBase1 hComp1_kF hJrev1_comp hVsrc1 hVtgt1 hComp1_mod hComp1_ov
    hBase2 hComp2_kF hJrev2_comp hVsrc2 hVtgt2 hComp2_mod hComp2_ov
    hP_u hUa hUb2 hUb1 hUb1' hUn
    hLb1'_0 hLb1_0 hLb2_0 hLb2'_0 hLa1'_0 hLa1_0 hLa2_0 hLa2'_0
    hVt0_sub hV1o hV1s hV2o hV2t hM_a hM_ai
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
  let ψ_b1 := s34f_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₁)
  let ψ_b2 := s34f_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂)
  let ψ_b2' := s34f_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂')
  let ψ_a1 := s34f_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₁)
  let ψ_a2 := s34f_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂)
  let ψ_a2' := s34f_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂')
  let L_raw : OpModSec → OpModSec := fun u =>
    O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u)))
  let R_raw : OpModSec → OpModSec := fun u =>
    O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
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
  have hSkyR1p := hR1.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hR1.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyR2p := hR2.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hR2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyRb1p := hRbar1.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hRbar1.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hAObar : IsHoloAtlas 5 Obar_p.UY Obar_p.OY Obar_p.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR1 : IsHoloAtlas 5 R₁.UY R₁.OY R₁.phiY := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR2 : IsHoloAtlas 5 R₂.UY R₂.OY R₂.phiY := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARb1 : IsHoloAtlas 5 Rbar₁.UY Rbar₁.OY Rbar₁.phiY := hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARb2 : IsHoloAtlas 5 Rbar₂.UY Rbar₂.OY Rbar₂.phiY := hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hM1_0 := href1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds; have hM2_0 := href2.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have hMP_b1 : R₁.modPatch j₁ = O_p.modPatch b₁ := (href1.1 j₁).1
  have hMP_b1' : R₁.modPatch j₁' = O_p.modPatch b₁' := (href1.1 j₁').1
  have hMP_b2 : R₂.modPatch j₂ = O_p.modPatch b₂ := (href2.1 j₂).1
  have hMP_b2' : R₂.modPatch j₂' = O_p.modPatch b₂' := (href2.1 j₂').1
  have hMP_a1 : Rbar₁.modPatch i₁ = Obar_p.modPatch a₁ := (hCref1.1 i₁).1
  have hMP_a1' : Rbar₁.modPatch i₁' = Obar_p.modPatch a₁' := (hCref1.1 i₁').1
  have hMP_a2 : Rbar₂.modPatch i₂ = Obar_p.modPatch a₂ := (hCref2.1 i₂).1
  have hMP_a2' : Rbar₂.modPatch i₂' = Obar_p.modPatch a₂' := (hCref2.1 i₂').1
  have hU_mono := hTools.1.1; have hU_adj := hTools.1.2.1; have hU_prod := hTools.1.2.2.1
  let hModC := fun {κ : Type} (O0 : IndependentOperatorTuple κ) => hTools.1.2.2.2.2.1 O0
  let hDom3 := fun {L0 : ℂ} {κ : Type} (O0 : IndependentOperatorTuple κ) => hTools.2.2.2.2.2.1 (Lam := L0) O0
  let hLiftR := fun {L0 : ℂ} {κ μ : Type} [Fintype μ] (O0 : IndependentOperatorTuple κ) (R0 : IndependentOperatorTuple μ) =>
    hTools.2.2.2.2.2.2 (Lam := L0) O0 R0
  have hInQ : ∀ {κ : Type} {O0 : IndependentOperatorTuple κ} (hO0 : IsIndependentOperatorObjectV2 Lam O0)
      {c1 c2 : κ} {q1 q2 : ℂ × ℂ},
      P1P1Same (O0.modPatch c1).1 (O0.modPatch c1).2 q1 (O0.modPatch c2).1 (O0.modPatch c2).2 q2 →
      AtlasInChart O0.OY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2) c2 →
      AtlasInChart O0.OY (O0.Q 0 (O0.modPatch c1).1 (O0.modPatch c1).2 q1) c2 := by
    intro κ O0 hO0 c1 c2 q1 q2 hP hc2
    exact (s34f_atlas_trans hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      (hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hP)
      (show AtlasSame O0.OY O0.phiY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2)
        (c2, atlasCoord O0.phiY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2) c2) from ⟨hc2, rfl⟩)).1
  rcases hUa with ⟨hUa1'_O3, hUa1'_subR, _hUa2_subR, _hUa1_subR, hUa2'_o, hUa2'_c, hUa2'_O3, hUa2'_subR⟩
  rcases hUb2 with ⟨hUb2_dtgt, hUb2_subR, hUb2'_dtgt, hUb2'_dov, hUb2'_subR, hUb2'_map⟩
  rcases hUb1 with ⟨hUb1_o, hUb1_c, hUb1_dtgt, hUb1_Wgl, hUb1_subR, hUb1_mapA1⟩
  rcases hUb1' with ⟨hUb1'_dtgt, hUb1'_dov, hUb1'_OOp1, hUb1'_OOp2, hUb1'_subR, hUb1'_mapA1', hUb1'_mapB1, hUb1'_mapB2'⟩
  rcases hUn with ⟨hU1_u, hU2_u, hC1_u, hJC1_u, hU1_f1, hT1_u, hC1'_u, hPhiP_u, hCOp1_u, hCOp2_u, hT2_u, hC2'_u, hU2_rhs⟩
  let hVt0_sub := fun {w : H3ModQ} (hw : w ∈ V_t0) => hVt0_sub w hw
  let ptEq := fun {v : H3ModQ} {pt : (ℂ × ℂ) × ℂ} (h : v = ![pt.1.1, pt.1.2]) =>
    show ((v 0, v 1), pt.2) = pt from Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) rfl
  let W1 := h1SymbolCone V1; let W2 := h1SymbolCone V2
  let Vb1 := ψ_b1 '' V2; let Vb2 := ψ_b2 '' V2; let Vb2' := ψ_b2' '' V2
  let Va1 := ψ_a1 '' V1; let Va2 := ψ_a2 '' V1; let Va2' := ψ_a2' '' V1
  let Wb1 := h1SymbolCone Vb1; let Wb2 := h1SymbolCone Vb2; let Wb2' := h1SymbolCone Vb2'
  let Wa1 := h1SymbolCone Va1; let Wa2 := h1SymbolCone Va2; let Wa2' := h1SymbolCone Va2'
  have hV1_eq : V1 = P₁.angle '' V2 := Set.ext fun q =>
    ⟨fun hq => ⟨P₁.angleInv q, hM_ai hq, by
      rcases hV1s hq with ⟨w, hw, rfl⟩; exact (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1).2.1.symm ▸ rfl⟩,
     fun ⟨w, hw, hq⟩ => hq ▸ hM_a hw⟩
  have hVb1o : IsOpen Vb1 := s34f_p1Vec_image_open _ _ hV2o fun w hw =>
    ⟨((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1.2.2.1⟩
  have hVb2o : IsOpen Vb2 := s34f_p1Vec_image_open _ _ hV2o fun w hw =>
    ⟨((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.1.2.1, ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.1.2.2.1⟩
  have hVb2'o : IsOpen Vb2' := s34f_p1Vec_image_open _ _ hV2o fun w hw =>
    ⟨((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1.2.1, ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1.2.2.1⟩
  have hVa1o : IsOpen Va1 := s34f_p1Vec_image_open _ _ hV1o fun q hq => by
    rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
    exact ⟨((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).1.2.2.1⟩
  have hVa2o : IsOpen Va2 := s34f_p1Vec_image_open _ _ hV1o fun q hq => by
    rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
    exact ⟨((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.1.2.1, ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.1.2.2.1⟩
  have hVa2'o : IsOpen Va2' := s34f_p1Vec_image_open _ _ hV1o fun q hq => by
    rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
    exact ⟨((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1.2.1, ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1.2.2.1⟩
  let liftRes := fun {κ : Type} {O0 : IndependentOperatorTuple κ} {i0 : κ} {U0 : Set F1PhasePt} {V0 V : Set H3ModQ}
      (hL : OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V0)) (hVo : IsOpen V) (hSub : V ⊆ V0) =>
    show OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V) from
      ⟨hL.1, hL.2.1, hL.2.2.1, s34f_h1SymbolCone_open hVo, s34f_h1SymbolCone_conic,
       fun pt hpt => hL.2.2.2.2.2.1 ⟨hSub hpt.1, hpt.2⟩,
       fun pt hpt => hL.2.2.2.2.2.2 pt ⟨hSub hpt.1, hpt.2⟩⟩
  have hL_b1' := liftRes hLb1'_0 hV2o hV2t
  have hL_b1 := liftRes hLb1_0 hVb1o (Set.image_mono hV2t)
  have hL_b2 := liftRes hLb2_0 hVb2o (Set.image_mono hV2t)
  have hL_b2' := liftRes hLb2'_0 hVb2'o (Set.image_mono hV2t)
  have hL_a1' := liftRes hLa1'_0 hV1o hV1s
  have hL_a1 := liftRes hLa1_0 hVa1o (Set.image_mono hV1s)
  have hL_a2 := liftRes hLa2_0 hVa2o (Set.image_mono hV1s)
  have hL_a2' := liftRes hLa2'_0 hVa2'o (Set.image_mono hV1s)
  have hL_b1'R := hLiftR O_p R₁ ref₁ hOp hModR1 href1 j₁' U_b1' W2 hL_b1' hUb1'_subR
    (fun pt hpt => ((hVt0_sub (hV2t hpt.1)).2.1 pt.2 hpt.2).1)
  have hL_b1R := hLiftR O_p R₁ ref₁ hOp hModR1 href1 j₁ U_b1 Wb1 hL_b1 hUb1_subR
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.1)
  have hL_b2R := hLiftR O_p R₂ ref₂ hOp hModR2 href2 j₂ U_b2 Wb2 hL_b2 hUb2_subR
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.1)
  have hL_b2'R := hLiftR O_p R₂ ref₂ hOp hModR2 href2 j₂' U_b2' Wb2' hL_b2' hUb2'_subR
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.2.1)
  have hLiftRb : ∀ {n : ℕ} {R_b : IndependentOperatorTuple (Fin n)} {ref_b : Fin n → ι}
      (hRb : IsIndependentOperatorObjectV2 (star Lam) R_b) (href_b : IsOpFiniteRefinementV2 O_pbar R_b ref_b)
      (hMb : OpIsLocallyStandardModuleAtV2 (conjOpTuple R_b) 0) (c : Fin n)
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
      OpModDomLiftsInto Obar_p 0 (ref_b c) U W → U ⊆ (conjOpTuple R_b).UOp c → W ⊆ (conjOpTuple R_b).modDom 0 c →
      OpModDomLiftsInto (conjOpTuple R_b) 0 c U W := fun {n R_b ref_b} hRb href_b hMb c U W hLO hUs hWs => by
    have hCr := hTools.2.2.1 O_pbar R_b ref_b hOpb hRb href_b
    refine ⟨hLO.1, hLO.2.1, hUs, hLO.2.2.2.1, hLO.2.2.2.2.1, hWs, fun pt hpt => ?_⟩
    have hIn := ((hMb.2.1 c pt.1 pt.2).mp (hWs hpt)).2
    have hSym := s34f_atlas_symm hAObar (hCr.2.2.2.2.2.2 _ _ _ c hIn)
    refine ⟨hIn, ?_⟩
    have hP := (hLO.2.2.2.2.2.2 pt hpt).2
    rw [← (hCr.1 c).1] at hP
    have hEqC : atlasCoord Obar_p.phiY (Obar_p.Q 0 ((conjOpTuple R_b).modPatch c).1 ((conjOpTuple R_b).modPatch c).2 pt.1) (ref_b c) =
        atlasCoord (conjOpTuple R_b).phiY ((conjOpTuple R_b).Q 0 ((conjOpTuple R_b).modPatch c).1 ((conjOpTuple R_b).modPatch c).2 pt.1) c := hSym.2
    rwa [hEqC] at hP
  have hL_a1'R := hLiftRb hR1b href1b hModRbar1 i₁' U_a1' W1 hL_a1' hUa1'_subR
    (fun pt hpt => by have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩; exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 hpt.2).2.2.2.2.1)
  have hL_a1R := hLiftRb hR1b href1b hModRbar1 i₁ U_a1 Wa1 hL_a1 _hUa1_subR
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.2.2.2.1)
  have hL_a2R := hLiftRb hR2b href2b hModRbar2 i₂ U_a2 Wa2 hL_a2 _hUa2_subR
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.2.2.2.2.1)
  have hL_a2'R := hLiftRb hR2b href2b hModRbar2 i₂' U_a2' Wa2' hL_a2' hUa2'_subR
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.2.2.2.2.2)
  have hOvPair : ∀ {κ : Type} {O0 : IndependentOperatorTuple κ} {c1 c2 : κ} {Vs Vt : Set H3ModQ},
      IsOpen Vs → IsOpen Vt →
      (h1SymbolCone Vs ⊆ opModDomOv O0 0 c2 c1) → (h1SymbolCone Vt ⊆ opModDomOv O0 0 c1 c2) →
      (∀ q ∈ Vt, s34f_p1Vec (O0.modPatch c1) (O0.modPatch c2) q ∈ Vs) →
      OpModOvPair O0 0 c1 c2 (h1SymbolCone Vs) (h1SymbolCone Vt) := fun hVso hVto hS hT hM =>
    ⟨s34f_h1SymbolCone_open hVso, s34f_h1SymbolCone_conic, hS,
     s34f_h1SymbolCone_open hVto, s34f_h1SymbolCone_conic, hT,
     fun pt hpt => ⟨by simpa [s34f_p1Vec] using hM ![pt.1.1, pt.1.2] hpt.1, hpt.2⟩⟩
  have hOv_a2a1' : OpModOvPair Obar_p 0 a₂ a₁' W1 Wa2 := hOvPair hV1o hVa2o
    (fun pt hpt => by have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩; exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.1)
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.1)
    (fun _ ⟨q, hq, hr⟩ => by
      rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
      have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.1
      rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]; exact hM_a hw)
  have hOv_a1a2 : OpModOvPair Obar_p 0 a₁ a₂ Wa2 Wa1 := hOvPair hVa2o hVa1o
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.1)
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.1)
    (fun _ ⟨q, hq, hr⟩ => by
      rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
      have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).1
      have h2 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.2.1
      exact ⟨P₁.angle w, hM_a hw, (s34f_p1Vec_comp _ _ _ _ h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1).symm⟩)
  have hOv_a1a1' : OpModOvPair Obar_p 0 a₁ a₁' W1 Wa1 := hOvPair hV1o hVa1o
    (fun pt hpt => by have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩; exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).1)
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.1)
    (fun _ ⟨q, hq, hr⟩ => by
      rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
      have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).1
      rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]; exact hM_a hw)
  have hOv_a2'a1' : OpModOvPair Obar_p 0 a₂' a₁' W1 Wa2' := hOvPair hV1o hVa2'o
    (fun pt hpt => by have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩; exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.2.1)
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.1)
    (fun _ ⟨q, hq, hr⟩ => by
      rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
      have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1
      rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]; exact hM_a hw)
  have hOv_a2'a2 : OpModOvPair Obar_p 0 a₂' a₂ Wa2 Wa2' := hOvPair hVa2o hVa2'o
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.1)
    (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.1)
    (fun _ ⟨q, hq, hr⟩ => by
      rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
      have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1
      have h2 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.2.2.2.2.2.2.1
      exact ⟨P₁.angle w, hM_a hw, (s34f_p1Vec_comp _ _ _ _ h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1).symm⟩)
  have hOv_b1'b1 : OpModOvPair O_p 0 b₁' b₁ Wb1 W2 := hOvPair hVb1o hV2o
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.1)
    (fun pt hpt => ((hVt0_sub (hV2t hpt.1)).2.2.1 pt.2 hpt.2).1)
    (fun w hw => ⟨w, hw, rfl⟩)
  have hOv_b1b2 : OpModOvPair O_p 0 b₁ b₂ Wb2 Wb1 := hOvPair hVb2o hVb1o
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.2.1)
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.1)
    (fun _ ⟨w, hw, hq⟩ => by
      rw [← hq]; have h1 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1
      have h2 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.2.1
      exact ⟨w, hw, (s34f_p1Vec_comp _ _ _ _ h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1).symm⟩)
  have hOv_b1'b2 : OpModOvPair O_p 0 b₁' b₂ Wb2 W2 := hOvPair hVb2o hV2o
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.2.2.1)
    (fun pt hpt => ((hVt0_sub (hV2t hpt.1)).2.2.1 pt.2 hpt.2).2.2.1)
    (fun w hw => ⟨w, hw, rfl⟩)
  have hOv_b1'b2' : OpModOvPair O_p 0 b₁' b₂' Wb2' W2 := hOvPair hVb2'o hV2o
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.1)
    (fun pt hpt => ((hVt0_sub (hV2t hpt.1)).2.2.1 pt.2 hpt.2).2.2.2.1)
    (fun w hw => ⟨w, hw, rfl⟩)
  have hOv_b2'b2 : OpModOvPair O_p 0 b₂' b₂ Wb2 Wb2' := hOvPair hVb2o hVb2'o
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2)
    (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.1)
    (fun _ ⟨w, hw, hq⟩ => by
      rw [← hq]; have h1 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1
      have h2 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.2.2.1
      exact ⟨w, hw, (s34f_p1Vec_comp _ _ _ _ h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1).symm⟩)
  have hBi_1' : OpCompModBiPair Rbar₁ R₁ J_rev₁ i₁' j₁' W1 W2 :=
    s34f_compMod_pair Rbar₁ R₁ J_rev₁ hRbar1 hR1 hModRbar1 hModR1 hJrev1_comp hBase1 hVsrc1 hVtgt1
      hV1o hV2o hL_a1'R hL_b1'R hUb1'_dtgt
      (fun w hw => ⟨hM_a hw, (hVt0_sub (hV2t hw)).2.2.2.2.1⟩)
      (fun q hq => ⟨hM_ai hq, by
        have hq' := hq; rw [hV1_eq] at hq'; rcases hq' with ⟨w, hw, rfl⟩
        have hInv := (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hV2t hw)).1).2.1
        rw [hInv]; exact (hVt0_sub (hV2t hw)).2.2.2.2.1⟩)
  have hBi_1 : OpCompModBiPair Rbar₁ R₁ J_rev₁ i₁ j₁ Wa1 Wb1 :=
    s34f_compMod_pair Rbar₁ R₁ J_rev₁ hRbar1 hR1 hModRbar1 hModR1 hJrev1_comp hBase1 hVsrc1 hVtgt1
      hVa1o hVb1o hL_a1R hL_b1R hUb1_dtgt
      (f := fun q => ψ_a1 (P₁.angle (s34f_p1Vec (O_p.modPatch b₁) (O_p.modPatch b₁') q)))
      (g := fun q => ψ_b1 (P₁.angleInv (s34f_p1Vec (Obar_p.modPatch a₁) (Obar_p.modPatch a₁') q)))
      (fun _ ⟨w, hw, hq⟩ => by
        rw [← hq]; have h1 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]
        exact ⟨⟨P₁.angle w, hM_a hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.1⟩)
      (fun _ ⟨q, hq, hr⟩ => by
        rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
        have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hV2t hw)).1).2.1]
        exact ⟨⟨w, hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.1⟩)
  have hBi_2 : OpCompModBiPair Rbar₂ R₂ J_rev₂ i₂ j₂ Wa2 Wb2 :=
    s34f_compMod_pair Rbar₂ R₂ J_rev₂ hRbar2 hR2 hModRbar2 hModR2 hJrev2_comp hBase2 hVsrc2 hVtgt2
      hVa2o hVb2o hL_a2R hL_b2R hUb2_dtgt
      (f := fun q => ψ_a2 (P₁.angle (s34f_p1Vec (O_p.modPatch b₂) (O_p.modPatch b₁') q)))
      (g := fun q => ψ_b2 (P₁.angleInv (s34f_p1Vec (Obar_p.modPatch a₂) (Obar_p.modPatch a₁') q)))
      (fun _ ⟨w, hw, hq⟩ => by
        rw [← hq]; have h1 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]
        exact ⟨⟨P₁.angle w, hM_a hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.2.1⟩)
      (fun _ ⟨q, hq, hr⟩ => by
        rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
        have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hV2t hw)).1).2.1]
        exact ⟨⟨w, hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.2.1⟩)
  have hBi_2' : OpCompModBiPair Rbar₂ R₂ J_rev₂ i₂' j₂' Wa2' Wb2' :=
    s34f_compMod_pair Rbar₂ R₂ J_rev₂ hRbar2 hR2 hModRbar2 hModR2 hJrev2_comp hBase2 hVsrc2 hVtgt2
      hVa2'o hVb2'o hL_a2'R hL_b2'R hUb2'_dtgt
      (f := fun q => ψ_a2' (P₁.angle (s34f_p1Vec (O_p.modPatch b₂') (O_p.modPatch b₁') q)))
      (g := fun q => ψ_b2' (P₁.angleInv (s34f_p1Vec (Obar_p.modPatch a₂') (Obar_p.modPatch a₁') q)))
      (fun _ ⟨w, hw, hq⟩ => by
        rw [← hq]; have h1 := ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1]
        exact ⟨⟨P₁.angle w, hM_a hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.2.2⟩)
      (fun _ ⟨q, hq, hr⟩ => by
        rw [← hr]; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
        have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1
        rw [s34f_p1Vec_invol _ _ _ h1.2.1 h1.2.2.1, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub (hV2t hw)).1).2.1]
        exact ⟨⟨w, hw, rfl⟩, (hVt0_sub (hV2t hw)).2.2.2.2.2.2.2⟩)
  have hL_an : ∀ d u, opModIsAnalytic d W1 u → opModIsAnalytic d W2 (L_raw u) := fun d u hu => by
    have h1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' W1 Wa2 hOv_a2a1').2.2.2 d u hu
    have h2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2 Wa1 hOv_a1a2).2.2.2 d _ h1
    have h3 : opModIsAnalytic d Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u))) := by
      rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).2.2.2 d _ h2
    exact (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2 hOv_b1'b1).2.2.2 d _ h3
  have hR_an : ∀ d u, opModIsAnalytic d W1 u → opModIsAnalytic d W2 (R_raw u) := fun d u hu => by
    have h1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' W1 Wa2 hOv_a2a1').2.2.2 d u hu
    have h2 : opModIsAnalytic d Wb2 (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)) := by
      rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi_2.1).2.2.2 d _ h1
    have h3 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2 Wb1 hOv_b1b2).2.2.2 d _ h2
    have h4 : opModIsAnalytic d Wb1 (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1 0 d P _ hL_b1
        (hU_mono _ _ _ hUb1_o hUb1_c hUb1_Wgl hP_u).1 h3
    exact (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2 hOv_b1'b1).2.2.2 d _ h4
  have hFactLR : ∀ d u, opModIsAnalytic d W1 u →
      opModEqOn W2 (L_raw u) (O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)) ∧
      opModEqOn W2 (R_raw u)
        (O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))) := by
    intro d u hu
    -- Part L: `L_raw u = O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)`
    have hu_a2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂ a₁' W1 Wa2 hOv_a2a1').2.2.2 d u hu
    have hu_a1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ Wa2 Wa1 hOv_a1a2).2.2.2 d _ hu_a2
    have hu_a1_dir := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₁' W1 Wa1 hOv_a1a1').2.2.2 d u hu
    have hL1 : opModEqOn Wa1 (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u))
        (Obar_p.modAct 0 a₁ (Obar_p.COp a₁ a₂ a₁') (Obar_p.tauMod 0 a₁ a₁' u)) :=
      hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ a₂ a₁' W1 Wa1
        ⟨s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hOv_a2a1'.2.2.1 hpt, hOv_a1a1'.2.2.1 hpt⟩)
        ⟨s34f_h1SymbolCone_open hVa1o, s34f_h1SymbolCone_conic⟩
        (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by
          rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht)
          have h12 := ptEq hqr ▸ h1.2.2.2.1
          have h13 := ptEq hqr ▸ h1.2.2.2.2.1
          have h23 : (p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) pt.1, pt.2) ∈ opModDomOv Obar_p 0 a₂ a₁' := by
            have hc : s34f_p1Vec (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) (ψ_a1 (P₁.angle w)) = ψ_a2 (P₁.angle w) :=
              s34f_p1Vec_comp _ _ _ _ h1.1.2.1 h1.1.2.2.1 h1.2.2.2.1.2.1 h1.2.2.2.1.2.2.1
            have hp : p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) pt.1 = (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1) := by
              have hq0 : pt.1 = (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1) := by
                have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqr; simpa using this.symm
              rw [hq0, ← hc]; rfl
            rw [hp]; exact h1.2.2.2.2.2.1
          exact hDom3 Obar_p hObar a₁ a₂ a₁' pt h12 h13 h23)
        (fun pt hpt => hOv_a1a1'.2.2.2.2.2.2 pt hpt) d u hu
    have hL1_an : opModIsAnalytic d Wa1 (Obar_p.modAct 0 a₁ (Obar_p.COp a₁ a₂ a₁') (Obar_p.tauMod 0 a₁ a₁' u)) := by
      simpa only [zero_add] using hModObar.2.2.2.2.2.1 a₁ U_a1 Wa1 0 d _ _ hL_a1 hC1_u.1 hu_a1_dir
    have hOv_i1i1' : OpModOvPair Rbar₁ 0 i₁ i₁' W1 Wa1 := hOvPair hV1o hVa1o
      (fun pt hpt => by have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩; exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun q hq => by rw [hMP_a1, hMP_a1']; exact (hOv_a1a1'.2.2.2.2.2.2 ((q 0, q 1), 1) ⟨by rw [s34f_vec2_eta]; exact hq, one_ne_zero⟩).1)
    have hL2 : opModEqOn Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (O_p.modAct 0 b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')) (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u))) := by
      rw [← (hComp1_kF i₁).1, ← (hComp1_kF i₁).2]
      have hEq_m : opModEqOn Wa1 (Obar_p.modAct 0 a₁ (Obar_p.COp a₁ a₂ a₁') (Obar_p.tauMod 0 a₁ a₁' u))
          (Rbar₁.modAct 0 i₁ (Obar_p.COp a₁ a₂ a₁') (Obar_p.tauMod 0 a₁ a₁' u)) :=
        s34f_opModEqOn_symm (hCref1.2.2.2.2.1 i₁ U_a1 Wa1 0 d _ _ hL_a1R hC1_u.1 hu_a1_dir)
      have hS1 := ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).1 d _ _ hu_a1
        (s34f_opModIsAnalytic_congr hL1_an hEq_m) (s34f_opModEqOn_trans hL1 hEq_m)
      have hS2 := (hComp1_mod i₁ j₁).2 U_a1 U_b1 Wa1 Wb1 hBi_1.1 hL_a1R hL_b1R
        hUb1_dtgt hUb1_mapA1 0 d _ _ hC1_u.1 hu_a1_dir
      have hEq_t : opModEqOn Wa1 (Rbar₁.tauMod 0 i₁ i₁' u) (Obar_p.tauMod 0 a₁ a₁' u) :=
        hCref1.2.2.2.2.2.1 i₁ i₁' W1 Wa1 d u hOv_i1i1' hu
      have hF1_an1 := ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).2.2.2 d _ hu_a1_dir
      have hF1_an2 := ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).2.2.2 d _ (s34f_opModIsAnalytic_congr hu_a1_dir (s34f_opModEqOn_symm hEq_t))
      have hS3 := hM1_0.2.1 j₁ U_b1 Wb1 0 d (comp₁.kOp i₁ j₁ (Obar_p.COp a₁ a₂ a₁')) _ hL_b1R ((hComp1_kF i₁).1.symm ▸ hJC1_u).1 hF1_an1
      have hS4 := hModOp.2.2.2.2.1 b₁ U_b1 Wb1 0 d _ _ _ _ hL_b1 ((hComp1_kF i₁).1.symm ▸ hJC1_u).1
        ((hComp1_kF i₁).1.symm ▸ hJC1_u).1 hF1_an1 hF1_an2 (fun _ _ _ => rfl)
        (((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).1 d _ _ hu_a1_dir
          (s34f_opModIsAnalytic_congr hu_a1_dir (s34f_opModEqOn_symm hEq_t)) (s34f_opModEqOn_symm hEq_t))
      exact s34f_opModEqOn_trans hS1 (s34f_opModEqOn_trans hS2 (s34f_opModEqOn_trans hS3 hS4))
    have hRt_u : opModIsAnalytic d Wa1 (Rbar₁.tauMod 0 i₁ i₁' u) :=
      (hModRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁ i₁' W1 Wa1 hOv_i1i1').2.2.2 d u hu
    have hF1Rt_an := ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).2.2.2 d _ hRt_u
    have hL3 : opModEqOn W2 (L_raw u)
        (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')))
          (O_p.tauMod 0 b₁' b₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u)))) := by
      have hLHS_an : opModIsAnalytic d Wb1 (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u))) := by
        rw [← (hComp1_kF i₁).2]; exact ((hComp1_mod i₁ j₁).1 Wa1 Wb1 hBi_1.1).2.2.2 d _ hu_a1
      have hRHS_an : opModIsAnalytic d Wb1 (O_p.modAct 0 b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')) (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u))) := by
        simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁ U_b1 Wb1 0 d _ _ hL_b1 hJC1_u.1 hF1Rt_an
      exact s34f_opModEqOn_trans
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2 hOv_b1'b1).1 d _ _ hLHS_an hRHS_an hL2)
        (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ U_b1 U_b1' Wb1 W2 hOv_b1'b1 hL_b1 hL_b1'
          hUb1'_OOp1 hUb1'_mapB1 0 d _ _ hJC1_u.1 hF1Rt_an)
    have hOv1'_mod : opModEqOn W2 (comp₁.FMod i₁' j₁' (Rbar₁.tauMod 0 i₁' i₁ (Rbar₁.tauMod 0 i₁ i₁' u)))
        (R₁.modAct 0 j₁' (comp₁.TOp i₁' i₁ j₁' j₁) (R₁.tauMod 0 j₁' j₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u)))) :=
      hComp1_ov i₁' i₁ j₁' j₁ Wa1 W2 ⟨s34f_h1SymbolCone_open hVa1o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hBi_1.1.2.2.1 hpt, by
          rcases hpt with ⟨⟨q, hq, hqr⟩, ht⟩; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        ⟨s34f_h1SymbolCone_open hV2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt =>
          have h1 := ((hVt0_sub (hV2t hpt.1)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.1
          have hDt1 := hBi_1'.1.2.2.2.2.2.1 hpt
          have hDt2 : (p1p1Coord (R₁.modPatch j₁') (R₁.modPatch j₁) pt.1, pt.2) ∈ opCompModDtgtV2 Rbar₁ R₁ J_rev₁ i₁ j₁ :=
            hBi_1.1.2.2.2.2.2.1 ⟨⟨![pt.1.1, pt.1.2], hpt.1, by dsimp only [ψ_b1, s34f_p1Vec]; rw [hMP_b1', hMP_b1]; rfl⟩, hpt.2⟩
          ⟨⟨hDt1.1, h1.2.1, h1.2.2.1, hBase1.symm ▸ h1.2.2.2.2.1, hDt2.1, hBase1.symm ▸ hUb1'_dov (hL_b1'R.2.2.2.2.2.2 pt hpt).2⟩,
           hDt1, hDt2⟩)
        (fun pt hpt q1 hMap => by
          have hM1' := (hVt0_sub (hV2t hpt.1)).2.2.2.2.1
          have hMInv := hJrev1_comp.2.2.2.2.2.2.2.1 _ _ hMap
          have hMInv' := hJrev1_comp.2.2.2.2.2.2.2.1 _ _ hM1'
          rcases hMInv with ⟨⟨k, u0⟩, hks, huv, hkf⟩; rcases hMInv' with ⟨⟨k', u0'⟩, hks', huv', hkf'⟩
          have hSameQ := s34f_atlas_trans hARb1 (s34f_atlas_symm hARb1 hkf)
            (s34f_atlas_trans hARb1 (hJrev1_comp.2.2.2.2.2.2.1.1 (k, u0) (k', u0') huv huv'
              (s34f_atlas_trans hAR1 (s34f_atlas_symm hAR1 hks) hks')) hkf')
          have hPeq := hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSameQ
          have hq1_eq : q1 = (P₁.angle ![pt.1.1, pt.1.2] 0, P₁.angle ![pt.1.1, pt.1.2] 1) := by
            have hc := (s34f_p1p1Same_coord hPeq).2.2; rwa [s34f_p1p1Coord_self] at hc
          exact ⟨⟨P₁.angle ![pt.1.1, pt.1.2], hM_a hpt.1, by dsimp only [ψ_a1, s34f_p1Vec]; rw [hq1_eq, hMP_a1', hMP_a1]⟩, hpt.2⟩)
        d _ hRt_u
    have hRb1_3 : opModEqOn W1 (Rbar₁.tauMod 0 i₁' i₁ (Rbar₁.tauMod 0 i₁ i₁' u))
        (Rbar₁.modAct 0 i₁' (Rbar₁.COp i₁' i₁ i₁') u) := by
      have hSelfP : OpModOvPair Rbar₁ 0 i₁' i₁' W1 W1 :=
        ⟨s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic, fun pt hpt => by
          have hdom := hL_a1'R.2.2.2.2.2.1 hpt; have hIn := ((hModRbar1.2.1 i₁' pt.1 pt.2).mp hdom).2
          exact ⟨hdom, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn,
            (hSkyRb1p _ _ _ pt.2 hpt.2).2.1 i₁' i₁' hIn hIn, by rwa [s34f_p1p1Coord_self]⟩,
         s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic, fun pt hpt => by
          have hdom := hL_a1'R.2.2.2.2.2.1 hpt; have hIn := ((hModRbar1.2.1 i₁' pt.1 pt.2).mp hdom).2
          exact ⟨hdom, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn,
            (hSkyRb1p _ _ _ pt.2 hpt.2).2.1 i₁' i₁' hIn hIn, by rwa [s34f_p1p1Coord_self]⟩,
         fun pt hpt => by rwa [s34f_p1p1Coord_self]⟩
      have hSelf := hModRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁' W1 d u hSelfP hu
      have hTrip := hModRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁' i₁ i₁' W1 W1
        ⟨s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨by
          have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩
          exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.2.2.1, hSelfP.2.2.1 hpt⟩)
        ⟨s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt =>
          have h12 : pt ∈ opModDomOv Rbar₁ 0 i₁' i₁ := by
            have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩
            exact ptEq hqw ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.2.2.1
          have h23 : (p1p1Coord (Rbar₁.modPatch i₁') (Rbar₁.modPatch i₁) pt.1, pt.2) ∈ opModDomOv Rbar₁ 0 i₁ i₁' := by
            have hq := hpt.1; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, hqw⟩
            have h := ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hp : p1p1Coord (Rbar₁.modPatch i₁') (Rbar₁.modPatch i₁) pt.1 = (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1) := by
              have hq0 : pt.1 = (P₁.angle w 0, P₁.angle w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqw; simpa using this.symm
              rw [hq0, hMP_a1', hMP_a1]; rfl
            rw [hp]; exact h
          hDom3 Rbar₁ hRbar1 i₁' i₁ i₁' pt h12 (hSelfP.2.2.1 hpt) h23)
        (fun pt hpt => by rwa [s34f_p1p1Coord_self]) d u hu
      have hSelf_an := (hModRbar1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁' i₁' W1 W1 hSelfP).2.2.2 d u hu
      have hCOp_Rb1_u := hU_mono _ _ _ hL_a1'R.1 hL_a1'R.2.1 hUa1'_O3 (hRbar1.1.2.2.2.2.2.2.2.1 i₁' i₁ i₁')
      exact s34f_opModEqOn_trans hTrip
        (hModRbar1.2.2.2.2.1 i₁' U_a1' W1 0 d _ _ _ _ hL_a1'R hCOp_Rb1_u.1
          hCOp_Rb1_u.1 hSelf_an hu (fun _ _ _ => rfl) hSelf)
    have hCOp_Rb1_u := hU_mono _ _ _ hL_a1'R.1 hL_a1'R.2.1 hUa1'_O3 (hRbar1.1.2.2.2.2.2.2.2.1 i₁' i₁ i₁')
    have hRb1_3_an : opModIsAnalytic d W1 (Rbar₁.modAct 0 i₁' (Rbar₁.COp i₁' i₁ i₁') u) := by
      simpa only [zero_add] using hModRbar1.2.2.2.2.2.1 i₁' U_a1' W1 0 d _ _ hL_a1'R hCOp_Rb1_u.1 hu
    have hF1'_u := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d u hu
    have hF1'_lhs : opModEqOn W2 (comp₁.FMod i₁' j₁' (Rbar₁.tauMod 0 i₁' i₁ (Rbar₁.tauMod 0 i₁ i₁' u)))
        (O_p.modAct 0 b₁' (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')) (comp₁.FMod i₁' j₁' u)) :=
      s34f_opModEqOn_trans
        (((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).1 d _ _ (s34f_opModIsAnalytic_congr hRb1_3_an (s34f_opModEqOn_symm hRb1_3)) hRb1_3_an hRb1_3)
        (s34f_opModEqOn_trans
          ((hComp1_mod i₁' j₁').2 U_a1' U_b1' W1 W2 hBi_1'.1 hL_a1'R hL_b1'R
            hUb1'_dtgt hUb1'_mapA1' 0 d _ u hCOp_Rb1_u.1 hu)
          (hM1_0.2.1 j₁' U_b1' W2 0 d _ _ hL_b1'R hC1'_u.1 hF1'_u))
    have hTau1'_eq : opModEqOn W2 (R₁.tauMod 0 j₁' j₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u)))
        (O_p.tauMod 0 b₁' b₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u))) :=
      hM1_0.2.2.1 j₁' j₁ Wb1 W2 d _
        (hOvPair hVb1o hV2o
          (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => by
            have h1 := ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.1
            have hR := ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.1
            have hR' := ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).1
            have hIn1 := ((hModR1.2.1 j₁ _ _).mp hR).2; have hIn1' := ((hModR1.2.1 j₁' _ _).mp hR').2
            have hInv := s34f_p1Vec_invol (O_p.modPatch b₁') (O_p.modPatch b₁) w ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1.2.1 ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).1.2.2.1
            have hInvP : p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₁') (ψ_b1 w 0, ψ_b1 w 1) = (w 0, w 1) :=
              Prod.ext (congrFun hInv 0) (congrFun hInv 1)
            rw [← ptEq hq]; refine ⟨hR, by rw [hMP_b1, hMP_b1']; exact h1.2.1, by rw [hMP_b1, hMP_b1']; exact h1.2.2.1, hIn1,
              hInQ hR1 (by rw [hMP_b1, hMP_b1']; exact hInvP ▸ s34f_p1p1Same_of_coord h1.2.1 h1.2.2.1) hIn1',
              (hSkyR1p _ _ _ pt.2 ht).2.1 j₁ j₁' hIn1 (hInQ hR1 (by rw [hMP_b1, hMP_b1']; exact hInvP ▸ s34f_p1p1Same_of_coord h1.2.1 h1.2.2.1) hIn1'),
              by rw [hMP_b1, hMP_b1', hInvP]; exact hR'⟩)
          (fun pt hpt => ((hVt0_sub (hV2t hpt.1)).2.2.2.1 pt.2 hpt.2).2.2.2.2.2.2.2.2.2.2.1)
          (fun w hw => ⟨w, hw, by dsimp only [ψ_b1, s34f_p1Vec]; rw [hMP_b1', hMP_b1]⟩))
        hF1Rt_an
    have hTau1'_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2 hOv_b1'b1).2.2.2 d _ hF1Rt_an
    have hC1'F_an : opModIsAnalytic d W2 (O_p.modAct 0 b₁' (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')) (comp₁.FMod i₁' j₁' u)) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ hL_b1' hC1'_u.1 hF1'_u
    have hT1_eq : opModEqOn W2 (O_p.modAct 0 b₁' (comp₁.TOp i₁' i₁ j₁' j₁) (O_p.tauMod 0 b₁' b₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u))))
        (O_p.modAct 0 b₁' (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')) (comp₁.FMod i₁' j₁' u)) := by
      have hR1_to_O := hM1_0.2.1 j₁' U_b1' W2 0 d (comp₁.TOp i₁' i₁ j₁' j₁) _ hL_b1'R hT1_u.1
        (s34f_opModIsAnalytic_congr hTau1'_an (s34f_opModEqOn_symm hTau1'_eq))
      have hCgr := hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hT1_u.1 hT1_u.1
        (s34f_opModIsAnalytic_congr hTau1'_an (s34f_opModEqOn_symm hTau1'_eq)) hTau1'_an (fun _ _ _ => rfl) hTau1'_eq
      exact s34f_opModEqOn_trans (s34f_opModEqOn_symm hCgr)
        (s34f_opModEqOn_trans (s34f_opModEqOn_symm hR1_to_O) (s34f_opModEqOn_trans (s34f_opModEqOn_symm hOv1'_mod) hF1'_lhs))
    have hL4 : opModEqOn W2 (O_p.tauMod 0 b₁' b₁ (comp₁.FMod i₁ j₁ (Rbar₁.tauMod 0 i₁ i₁' u)))
        (O_p.modAct 0 b₁' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i₁' i₁ j₁' j₁)) (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')))
          (comp₁.FMod i₁' j₁' u)) :=
      s34f_opModEqOn_trans (hModC O_p hModOp b₁' U_b1' W2 d _ _ _ hL_b1' hT1_u hTau1'_an hC1'F_an hT1_eq)
        (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 0 d _ _ _ hL_b1' (hU_adj _ _ hT1_u).1 hC1'_u.1 hF1'_u))
    have hL4_rhs_an : opModIsAnalytic d W2 (O_p.modAct 0 b₁'
        (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i₁' i₁ j₁' j₁)) (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')))
        (comp₁.FMod i₁' j₁' u)) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ hL_b1'
        (hU_prod _ _ _ (hU_adj _ _ hT1_u) hC1'_u).1 hF1'_u
    have hL_final : opModEqOn W2 (L_raw u) (O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)) :=
      s34f_opModEqOn_trans hL3
        (s34f_opModEqOn_trans
          (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU1_f1.1 hU1_f1.1 hTau1'_an
            hL4_rhs_an (fun _ _ _ => rfl) hL4)
          (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 0 d _ _ _ hL_b1' hU1_f1.1
            (hU_prod _ _ _ (hU_adj _ _ hT1_u) hC1'_u).1 hF1'_u)))
    -- Part R: `R_raw u = O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))`
    have hj2_u : opModIsAnalytic d Wb2 (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)) := by
      rw [← (hComp2_kF i₂).2]; exact ((hComp2_mod i₂ j₂).1 Wa2 Wb2 hBi_2.1).2.2.2 d _ hu_a2
    have htb12_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁ b₂ Wb2 Wb1 hOv_b1b2).2.2.2 d _ hj2_u
    have hR1 : opModEqOn W2 (R_raw u)
        (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₁ P)
          (O_p.tauMod 0 b₁' b₁ (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))) :=
      hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ U_b1 U_b1' Wb1 W2 hOv_b1'b1 hL_b1 hL_b1'
        hUb1'_OOp1 hUb1'_mapB1 0 d P _ (hU_mono _ _ _ hUb1_o hUb1_c hUb1_Wgl hP_u).1 htb12_an
    have hR2_step : opModEqOn W2 (O_p.tauMod 0 b₁' b₁ (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
        (O_p.modAct 0 b₁' (O_p.COp b₁' b₁ b₂) (O_p.tauMod 0 b₁' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))) :=
      hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ b₂ Wb2 W2
        ⟨s34f_h1SymbolCone_open hVb2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hOv_b1b2.2.2.1 hpt, hOv_b1'b2.2.2.1 hpt⟩)
        ⟨s34f_h1SymbolCone_open hV2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt =>
          have h1 := ((hVt0_sub (hV2t hpt.1)).2.2.1 pt.2 hpt.2)
          hDom3 O_p hOp b₁' b₁ b₂ pt h1.1 h1.2.2.1 h1.2.2.2.2.1)
        (fun pt hpt => hOv_b1'b2.2.2.2.2.2.2 pt hpt) d _ hj2_u
    have hR3_raw : opModEqOn W2 (O_p.tauMod 0 b₁' b₂' (O_p.tauMod 0 b₂' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
        (O_p.modAct 0 b₁' (O_p.COp b₁' b₂' b₂) (O_p.tauMod 0 b₁' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))) :=
      hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' b₂ Wb2 W2
        ⟨s34f_h1SymbolCone_open hVb2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hOv_b2'b2.2.2.1 hpt, hOv_b1'b2.2.2.1 hpt⟩)
        ⟨s34f_h1SymbolCone_open hV2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt =>
          have h1 := ((hVt0_sub (hV2t hpt.1)).2.2.1 pt.2 hpt.2)
          hDom3 O_p hOp b₁' b₂' b₂ pt h1.2.2.2.1 h1.2.2.1 h1.2.2.2.2.2.1)
        (fun pt hpt => hOv_b1'b2.2.2.2.2.2.2 pt hpt) d _ hj2_u
    have htb1'2_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂ Wb2 W2 hOv_b1'b2).2.2.2 d _ hj2_u
    have htb2'2_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₂' b₂ Wb2 Wb2' hOv_b2'b2).2.2.2 d _ hj2_u
    have htb1'2'2_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ htb2'2_an
    have hR3 := hModC O_p hModOp b₁' U_b1' W2 d _ _ _ hL_b1' hCOp2_u htb1'2_an htb1'2'2_an (s34f_opModEqOn_symm hR3_raw)
    have hOv2'_mod : opModEqOn Wb2' (comp₂.FMod i₂' j₂' (Rbar₂.tauMod 0 i₂' i₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (R₂.modAct 0 j₂' (comp₂.TOp i₂' i₂ j₂' j₂) (R₂.tauMod 0 j₂' j₂ (comp₂.FMod i₂ j₂ (Obar_p.tauMod 0 a₂ a₁' u)))) :=
      hComp2_ov i₂' i₂ j₂' j₂ Wa2 Wb2' ⟨s34f_h1SymbolCone_open hVa2o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hBi_2.1.2.2.1 hpt, by
          rcases hpt with ⟨⟨q, hq, hqr⟩, ht⟩; rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        ⟨s34f_h1SymbolCone_open hVb2'o, s34f_h1SymbolCone_conic⟩
        (fun pt ⟨⟨w, hw, hqw⟩, ht⟩ => by
          have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.1
          have hDt1 := hBi_2'.1.2.2.2.2.2.1 ⟨⟨w, hw, hqw⟩, ht⟩
          have hCompB : s34f_p1Vec (O_p.modPatch b₂') (O_p.modPatch b₂) (ψ_b2' w) = ψ_b2 w :=
            s34f_p1Vec_comp _ _ _ w ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1.2.1
              ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.1.2.2.1
              ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.2.2.1.2.1
              ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.2.2.2.1.2.2.1
          have hDt2 : (p1p1Coord (R₂.modPatch j₂') (R₂.modPatch j₂) pt.1, pt.2) ∈ opCompModDtgtV2 Rbar₂ R₂ J_rev₂ i₂ j₂ :=
            hBi_2.1.2.2.2.2.2.1 ⟨⟨w, hw, by
              have hpt1 : pt.1 = (ψ_b2' w 0, ψ_b2' w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqw; simpa using this.symm
              rw [hpt1, hMP_b2', hMP_b2]; exact hCompB.symm⟩, ht⟩
          have h1' : pt ∈ opModDomOv R₂ 0 j₂' j₂ := ptEq hqw ▸ h1
          exact ⟨⟨hDt1.1, h1'.2.1, h1'.2.2.1, hBase2.symm ▸ h1'.2.2.2.2.1, hDt2.1,
            hBase2.symm ▸ hUb2'_dov (hL_b2'R.2.2.2.2.2.2 pt ⟨⟨w, hw, hqw⟩, ht⟩).2⟩, hDt1, hDt2⟩)
        (fun pt ⟨⟨w, hw, hqw⟩, ht⟩ q2 hMap => by
          have hM2' := (hVt0_sub (hV2t hw)).2.2.2.2.2.2.2
          have hpt1 : pt.1 = (ψ_b2' w 0, ψ_b2' w 1) := by have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqw; simpa using this.symm
          rw [hpt1] at hMap
          have hMInv := hJrev2_comp.2.2.2.2.2.2.2.1 _ _ hMap
          have hMInv' := hJrev2_comp.2.2.2.2.2.2.2.1 _ _ hM2'
          rcases hMInv with ⟨⟨k, u0⟩, hks, huv, hkf⟩; rcases hMInv' with ⟨⟨k', u0'⟩, hks', huv', hkf'⟩
          have hSameQ := s34f_atlas_trans hARb2 (s34f_atlas_symm hARb2 hkf)
            (s34f_atlas_trans hARb2 (hJrev2_comp.2.2.2.2.2.2.1.1 (k, u0) (k', u0') huv huv'
              (s34f_atlas_trans hAR2 (s34f_atlas_symm hAR2 hks) hks')) hkf')
          have hPeq := hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSameQ
          have hq2_eq : q2 = (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1) := by
            have hc := (s34f_p1p1Same_coord hPeq).2.2; rwa [s34f_p1p1Coord_self] at hc
          have hCompA : s34f_p1Vec (Obar_p.modPatch a₂') (Obar_p.modPatch a₂) (ψ_a2' (P₁.angle w)) = ψ_a2 (P₁.angle w) :=
            s34f_p1Vec_comp _ _ _ _ ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1.2.1
              ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.1.2.2.1
              ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.2.2.2.2.2.2.1.2.1
              ((hVt0_sub (hV2t hw)).2.2.2.1 1 one_ne_zero).2.2.2.2.2.2.2.2.1.2.2.1
          exact ⟨⟨P₁.angle w, hM_a hw, by rw [hq2_eq, hMP_a2', hMP_a2]; exact hCompA.symm⟩, ht⟩)
        d _ hu_a2
    have hu_a2' := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d u hu
    have hF2'_u := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ hu_a2'
    have hRb2_t : opModEqOn Wa2' (Rbar₂.tauMod 0 i₂' i₂ (Obar_p.tauMod 0 a₂ a₁' u))
        (Obar_p.tauMod 0 a₂' a₂ (Obar_p.tauMod 0 a₂ a₁' u)) :=
      hCref2.2.2.2.2.2.1 i₂' i₂ Wa2 Wa2' d _
        (hOvPair hVa2o hVa2'o
          (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
          (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩; exact ptEq hqr ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun q hq => by rw [hMP_a2', hMP_a2]; exact (hOv_a2'a2.2.2.2.2.2.2 ((q 0, q 1), 1) ⟨by rw [s34f_vec2_eta]; exact hq, one_ne_zero⟩).1))
        hu_a2
    have hOb_2'21' : opModEqOn Wa2' (Obar_p.tauMod 0 a₂' a₂ (Obar_p.tauMod 0 a₂ a₁' u))
        (Obar_p.modAct 0 a₂' (Obar_p.COp a₂' a₂ a₁') (Obar_p.tauMod 0 a₂' a₁' u)) :=
      hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₂ a₁' W1 Wa2'
        ⟨s34f_h1SymbolCone_open hV1o, s34f_h1SymbolCone_conic⟩
        (fun pt hpt => ⟨hOv_a2a1'.2.2.1 hpt, hOv_a2'a1'.2.2.1 hpt⟩)
        ⟨s34f_h1SymbolCone_open hVa2'o, s34f_h1SymbolCone_conic⟩
        (fun pt ⟨⟨q, hq, hqr⟩, ht⟩ => by
          rw [hV1_eq] at hq; rcases hq with ⟨w, hw, rfl⟩
          have h1 := ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht)
          have h12 := ptEq hqr ▸ h1.2.2.2.2.2.2.2.2.1
          have h13 := ptEq hqr ▸ h1.2.2.2.2.2.2.2.2.2.1
          have h23 : (p1p1Coord (Obar_p.modPatch a₂') (Obar_p.modPatch a₂) pt.1, pt.2) ∈ opModDomOv Obar_p 0 a₂ a₁' := by
            have hc : s34f_p1Vec (Obar_p.modPatch a₂') (Obar_p.modPatch a₂) (ψ_a2' (P₁.angle w)) = ψ_a2 (P₁.angle w) :=
              s34f_p1Vec_comp _ _ _ _ h1.2.2.1.2.1 h1.2.2.1.2.2.1 h1.2.2.2.2.2.2.2.2.1.2.1 h1.2.2.2.2.2.2.2.2.1.2.2.1
            have hp : p1p1Coord (Obar_p.modPatch a₂') (Obar_p.modPatch a₂) pt.1 = (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1) := by
              have hq0 : pt.1 = (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1) := by
                have := congrArg (fun z : H3ModQ => (z 0, z 1)) hqr; simpa using this.symm
              rw [hq0, ← hc]; rfl
            rw [hp]; exact h1.2.2.2.2.2.1
          exact hDom3 Obar_p hObar a₂' a₂ a₁' pt h12 h13 h23)
        (fun pt hpt => hOv_a2'a1'.2.2.2.2.2.2 pt hpt) d u hu
    have hC2'_a2'_u := hU_mono _ _ _ hUa2'_o hUa2'_c hUa2'_O3 (hObar.1.2.2.2.2.2.2.2.1 a₂' a₂ a₁')
    have hC2'_an_a2' : opModIsAnalytic d Wa2' (Obar_p.modAct 0 a₂' (Obar_p.COp a₂' a₂ a₁') (Obar_p.tauMod 0 a₂' a₁' u)) := by
      simpa only [zero_add] using hModObar.2.2.2.2.2.1 a₂' U_a2' Wa2' 0 d _ _ hL_a2' hC2'_a2'_u.1 hu_a2'
    have hEq_m2' := s34f_opModEqOn_symm (hCref2.2.2.2.2.1 i₂' U_a2' Wa2' 0 d _ _ hL_a2'R hC2'_a2'_u.1 hu_a2')
    have hF2'_lhs : opModEqOn Wb2' (comp₂.FMod i₂' j₂' (Rbar₂.tauMod 0 i₂' i₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (O_p.modAct 0 b₂' (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')) (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))) :=
      s34f_opModEqOn_trans
        (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).1 d _ _
          (s34f_opModIsAnalytic_congr hC2'_an_a2' (s34f_opModEqOn_symm (s34f_opModEqOn_trans hRb2_t hOb_2'21')))
          (s34f_opModIsAnalytic_congr hC2'_an_a2' hEq_m2')
          (s34f_opModEqOn_trans hRb2_t (s34f_opModEqOn_trans hOb_2'21' hEq_m2')))
        (s34f_opModEqOn_trans
          ((hComp2_mod i₂' j₂').2 U_a2' U_b2' Wa2' Wb2' hBi_2'.1 hL_a2'R hL_b2'R
            hUb2'_dtgt hUb2'_map 0 d _ _ hC2'_a2'_u.1 hu_a2')
          (hM2_0.2.1 j₂' U_b2' Wb2' 0 d _ _ hL_b2'R hC2'_u.1 hF2'_u))
    have hTau2'_eq : opModEqOn Wb2' (R₂.tauMod 0 j₂' j₂ (comp₂.FMod i₂ j₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (O_p.tauMod 0 b₂' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))) := by
      rw [← (hComp2_kF i₂).2]
      exact hM2_0.2.2.1 j₂' j₂ Wb2 Wb2' d _
        (hOvPair hVb2o hVb2'o
          (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => by
            have h1 := ((hVt0_sub (hV2t hw)).2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2
            have hR := ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.1
            have hR' := ((hVt0_sub (hV2t hw)).2.1 pt.2 ht).2.2.2.1
            have hIn2 := ((hModR2.2.1 j₂ _ _).mp hR).2; have hIn2' := ((hModR2.2.1 j₂' _ _).mp hR').2
            have hCompB : s34f_p1Vec (O_p.modPatch b₂) (O_p.modPatch b₂') (ψ_b2 w) = ψ_b2' w :=
              s34f_p1Vec_comp _ _ _ w ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.1.2.1
                ((hVt0_sub (hV2t hw)).2.2.1 1 one_ne_zero).2.2.1.2.2.1 h1.2.1 h1.2.2.1
            have hCompB' : p1p1Coord (O_p.modPatch b₂) (O_p.modPatch b₂') (ψ_b2 w 0, ψ_b2 w 1) = (ψ_b2' w 0, ψ_b2' w 1) :=
              Prod.ext (congrFun hCompB 0) (congrFun hCompB 1)
            rw [← ptEq hq]; refine ⟨hR, by rw [hMP_b2, hMP_b2']; exact h1.2.1, by rw [hMP_b2, hMP_b2']; exact h1.2.2.1, hIn2,
              hInQ hR2 (by rw [hMP_b2, hMP_b2']; exact hCompB' ▸ s34f_p1p1Same_of_coord h1.2.1 h1.2.2.1) hIn2',
              (hSkyR2p _ _ _ pt.2 ht).2.1 j₂ j₂' hIn2 (hInQ hR2 (by rw [hMP_b2, hMP_b2']; exact hCompB' ▸ s34f_p1p1Same_of_coord h1.2.1 h1.2.2.1) hIn2'),
              by rw [hMP_b2, hMP_b2', hCompB']; exact hR'⟩)
          (fun pt ⟨⟨w, hw, hq⟩, ht⟩ => ptEq hq ▸ ((hVt0_sub (hV2t hw)).2.2.2.1 pt.2 ht).2.2.2.2.2.2.2.2.2.2.2.1)
          (fun q hq => by rw [hMP_b2', hMP_b2]; exact (hOv_b2'b2.2.2.2.2.2.2 ((q 0, q 1), 1) ⟨by rw [s34f_vec2_eta]; exact hq, one_ne_zero⟩).1))
        ((hComp2_kF i₂).2.symm ▸ hj2_u)
    have hC2'F_an : opModIsAnalytic d Wb2' (O_p.modAct 0 b₂' (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')) (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₂' U_b2' Wb2' 0 d _ _ hL_b2' hC2'_u.1 hF2'_u
    have hT2_eq : opModEqOn Wb2' (O_p.modAct 0 b₂' (comp₂.TOp i₂' i₂ j₂' j₂) (O_p.tauMod 0 b₂' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
        (O_p.modAct 0 b₂' (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')) (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))) := by
      have hR2_to_O := hM2_0.2.1 j₂' U_b2' Wb2' 0 d (comp₂.TOp i₂' i₂ j₂' j₂) _ hL_b2'R hT2_u.1
        (s34f_opModIsAnalytic_congr htb2'2_an (s34f_opModEqOn_symm hTau2'_eq))
      have hCgr := hModOp.2.2.2.2.1 b₂' U_b2' Wb2' 0 d _ _ _ _ hL_b2' hT2_u.1 hT2_u.1
        (s34f_opModIsAnalytic_congr htb2'2_an (s34f_opModEqOn_symm hTau2'_eq)) htb2'2_an (fun _ _ _ => rfl) hTau2'_eq
      exact s34f_opModEqOn_trans (s34f_opModEqOn_symm hCgr)
        (s34f_opModEqOn_trans (s34f_opModEqOn_symm hR2_to_O) (s34f_opModEqOn_trans (s34f_opModEqOn_symm hOv2'_mod) hF2'_lhs))
    have hR4 : opModEqOn Wb2' (O_p.tauMod 0 b₂' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (O_p.modAct 0 b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')))
          (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))) :=
      s34f_opModEqOn_trans (hModC O_p hModOp b₂' U_b2' Wb2' d _ _ _ hL_b2' hT2_u htb2'2_an hC2'F_an hT2_eq)
        (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₂' U_b2' Wb2' 0 0 d _ _ _ hL_b2' (hU_adj _ _ hT2_u).1 hC2'_u.1 hF2'_u))
    have hT2C2_u := hU_prod _ _ _ (hU_adj _ _ hT2_u) hC2'_u
    have hT2C2F_an : opModIsAnalytic d Wb2' (O_p.modAct 0 b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂))
        (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))) (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₂' U_b2' Wb2' 0 d _ _ hL_b2' hT2C2_u.1 hF2'_u
    have hTauF2'_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2'_u
    have hR5 : opModEqOn W2 (O_p.tauMod 0 b₁' b₂' (O_p.tauMod 0 b₂' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
        (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂))
          (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
          (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))) :=
      s34f_opModEqOn_trans
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').1 d _ _ htb2'2_an hT2C2F_an hR4)
        (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' U_b2' U_b1' Wb2' W2 hOv_b1'b2' hL_b2' hL_b1'
          hUb1'_OOp2 hUb1'_mapB2' 0 d _ _ hT2C2_u.1 hF2'_u)
    have hU2_rhs_an : opModIsAnalytic d W2 (O_p.modAct 0 b₁'
        (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
        (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ hL_b1' hU2_rhs.1 hTauF2'_an
    have hR35 : opModEqOn W2 (O_p.tauMod 0 b₁' b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u)))
        (O_p.modAct 0 b₁' (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂))
          (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂))
            (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
            (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))))) :=
      s34f_opModEqOn_trans hR3
        (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' (hU_adj _ _ hCOp2_u).1 (hU_adj _ _ hCOp2_u).1
          htb1'2'2_an hU2_rhs_an (fun _ _ _ => rfl) hR5)
    have hR_pre := hU_prod _ _ _ hCOp1_u (hU_adj _ _ hCOp2_u)
    have hR_lhs := hU_prod _ _ _ hPhiP_u hR_pre
    have hC2_U2r_an : opModIsAnalytic d W2 (O_p.modAct 0 b₁' (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂))
        (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂))
          (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
          (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))))) := by
      simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ hL_b1' (hU_adj _ _ hCOp2_u).1 hU2_rhs_an
    have hR235 : opModEqOn W2 (O_p.tauMod 0 b₁' b₁ (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
        (O_p.modAct 0 b₁' (f1ZProd 0 0 (O_p.COp b₁' b₁ b₂) (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂)))
          (O_p.modAct 0 b₁' (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂))
            (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
            (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))))) :=
      s34f_opModEqOn_trans hR2_step
        (s34f_opModEqOn_trans
          (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hCOp1_u.1 hCOp1_u.1 htb1'2_an hC2_U2r_an (fun _ _ _ => rfl) hR35)
          (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 0 d _ _ _ hL_b1' hCOp1_u.1 (hU_adj _ _ hCOp2_u).1 hU2_rhs_an)))
    have hR_final : opModEqOn W2 (R_raw u)
        (O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))) :=
      s34f_opModEqOn_trans hR1
        (s34f_opModEqOn_trans
          (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hPhiP_u.1 hPhiP_u.1
            ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₁ Wb1 W2 hOv_b1'b1).2.2.2 d _ htb12_an)
            (by simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ hL_b1' hR_pre.1 hU2_rhs_an)
            (fun _ _ _ => rfl) hR235)
          (s34f_opModEqOn_trans
            (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 0 d _ _ _ hL_b1' hPhiP_u.1 hR_pre.1 hU2_rhs_an))
            (s34f_opModEqOn_symm (hModOp.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 0 d _ _ _ hL_b1' hR_lhs.1 hU2_rhs.1 hTauF2'_an))))
    exact ⟨hL_final, hR_final⟩
  refine ⟨hBi_1', hBi_1, hBi_2, hL_b1', hL_a1', ⟨hOv_a2a1', hOv_a1a2, hOv_b1'b1, hOv_b1b2⟩,
    fun d u hu => ⟨hL_an d u hu, hR_an d u hu, hFactLR d u hu⟩, ?_, ?_, ?_⟩
  · intro d m1 m2 hm1 hm2 heq
    have h1 := hFactLR d m1 hm1; have h2 := hFactLR d m2 hm2
    have hF1_eq := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).1 d m1 m2 hm1 hm2 heq
    have hL := s34f_opModEqOn_trans h1.1 (s34f_opModEqOn_trans
      (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU1_u.1 hU1_u.1
        (((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d m1 hm1)
        (((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d m2 hm2) (fun _ _ _ => rfl) hF1_eq)
      (s34f_opModEqOn_symm h2.1))
    have ht_m1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d m1 hm1
    have ht_m2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d m2 hm2
    have hF2_eq := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).1 d _ _ ht_m1 ht_m2
      ((hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').1 d m1 m2 hm1 hm2 heq)
    have hTau_eq := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').1 d _ _
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht_m1)
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht_m2) hF2_eq
    have hR := s34f_opModEqOn_trans h1.2 (s34f_opModEqOn_trans
      (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU2_u.1 hU2_u.1
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht_m1))
        ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht_m2))
        (fun _ _ _ => rfl) hTau_eq)
      (s34f_opModEqOn_symm h2.2))
    exact ⟨hL, hR⟩
  · intro d m1 m2 hm1 hm2
    have hAdd_an : opModIsAnalytic d W1 (opModAdd m1 m2) :=
      ⟨fun k hk pt hpt => by dsimp only [opModAdd]; rw [hm1.1 k hk pt hpt, hm2.1 k hk pt hpt, add_zero],
       hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, fun r => ⟨(hm1.2.2.2.2.1 r).1.add (hm2.2.2.2.2.1 r).1, fun p hp c hc => by
         change m1 (d - r) (p.1 0, p.1 1) (c * p.2) + m2 (d - r) (p.1 0, p.1 1) (c * p.2) =
           c ^ (d - r) * (m1 (d - r) (p.1 0, p.1 1) p.2 + m2 (d - r) (p.1 0, p.1 1) p.2)
         have h1 := (hm1.2.2.2.2.1 r).2 p hp c hc; have h2 := (hm2.2.2.2.2.1 r).2 p hp c hc
         dsimp only [h3ModPiece, opModToH3Form] at h1 h2; rw [h1, h2, mul_add]⟩,
       fun K hKc hKs => by
         obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hm1.2.2.2.2.2 K hKc hKs
         obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hm2.2.2.2.2.2 K hKc hKs
         refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r p hp => ?_⟩
         calc ‖opModToH3Form d (opModAdd m1 m2) r p.1 p.2‖
             ≤ ‖opModToH3Form d m1 r p.1 p.2‖ + ‖opModToH3Form d m2 r p.1 p.2‖ := norm_add_le _ _
           _ ≤ M1 * A1 ^ r * (Nat.factorial r : ℝ) + M2 * A2 ^ r * (Nat.factorial r : ℝ) := add_le_add (hG1 r p hp) (hG2 r p hp)
           _ ≤ M1 * (max A1 A2) ^ r * (Nat.factorial r : ℝ) + M2 * (max A1 A2) ^ r * (Nat.factorial r : ℝ) := by
               have h1 := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r
               have h2 := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r
               gcongr
           _ = (M1 + M2) * (max A1 A2) ^ r * (Nat.factorial r : ℝ) := by ring⟩
    have h1 := hFactLR d m1 hm1; have h2 := hFactLR d m2 hm2; have h12 := hFactLR d _ hAdd_an
    have hF1_1 := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d m1 hm1
    have hF1_2 := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d m2 hm2
    have hF1_add := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.1 d m1 m2 hm1 hm2
    have hF1_add_an := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d _ hAdd_an
    have hL : opModEqOn W2 (L_raw (opModAdd m1 m2)) (opModAdd (L_raw m1) (L_raw m2)) :=
      s34f_opModEqOn_trans h12.1 (s34f_opModEqOn_trans
        (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU1_u.1 hU1_u.1 hF1_add_an
          (s34f_opModIsAnalytic_congr hF1_add_an hF1_add) (fun _ _ _ => rfl) hF1_add)
        (s34f_opModEqOn_trans (hModOp.2.2.2.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 d U₁ _ _ hL_b1' hU1_u.1 hF1_1 hF1_2)
          fun k pt hpt => by dsimp only [opModAdd]; rw [← h1.1 k pt hpt, ← h2.1 k pt hpt]))
    have ht1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d m1 hm1
    have ht2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d m2 hm2
    have ht12 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d _ hAdd_an
    have ht_add := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.1 d m1 m2 hm1 hm2
    have hF2_1 := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht1
    have hF2_2 := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht2
    have hF2_12 := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht12
    have hF2_add := s34f_opModEqOn_trans
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).1 d _ _ ht12 (s34f_opModIsAnalytic_congr ht12 ht_add) ht_add)
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.1 d _ _ ht1 ht2)
    have hTau1 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2_1
    have hTau2 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2_2
    have hTau12 := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2_12
    have hTau_add := s34f_opModEqOn_trans
      ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').1 d _ _ hF2_12 (s34f_opModIsAnalytic_congr hF2_12 hF2_add) hF2_add)
      ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.1 d _ _ hF2_1 hF2_2)
    have hR : opModEqOn W2 (R_raw (opModAdd m1 m2)) (opModAdd (R_raw m1) (R_raw m2)) :=
      s34f_opModEqOn_trans h12.2 (s34f_opModEqOn_trans
        (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU2_u.1 hU2_u.1 hTau12 (s34f_opModIsAnalytic_congr hTau12 hTau_add) (fun _ _ _ => rfl) hTau_add)
        (s34f_opModEqOn_trans (hModOp.2.2.2.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 d U₂ _ _ hL_b1' hU2_u.1 hTau1 hTau2)
          fun k pt hpt => by dsimp only [opModAdd]; rw [← h1.2 k pt hpt, ← h2.2 k pt hpt]))
    exact ⟨hL, hR⟩
  · intro d c u hu
    have hSm_an : opModIsAnalytic d W1 (opModSmul c u) :=
      ⟨fun k hk pt hpt => by dsimp only [opModSmul]; rw [hu.1 k hk pt hpt, mul_zero],
       hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hu.2.2.2.2.1 r).1, fun p hp a ha => by
         change c * u (d - r) (p.1 0, p.1 1) (a * p.2) = a ^ (d - r) * (c * u (d - r) (p.1 0, p.1 1) p.2)
         have h1 := (hu.2.2.2.2.1 r).2 p hp a ha
         dsimp only [h3ModPiece, opModToH3Form] at h1; rw [h1]; ring⟩,
       fun K hKc hKs => by
         obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hKs
         refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r p hp => ?_⟩
         calc ‖opModToH3Form d (opModSmul c u) r p.1 p.2‖ = ‖c‖ * ‖opModToH3Form d u r p.1 p.2‖ := norm_mul c _
           _ ≤ ‖c‖ * (M * A ^ r * (Nat.factorial r : ℝ)) := mul_le_mul_of_nonneg_left (hG r p hp) (norm_nonneg c)
           _ = (‖c‖ * M) * A ^ r * (Nat.factorial r : ℝ) := by ring⟩
    have h1 := hFactLR d u hu; have h2 := hFactLR d _ hSm_an
    have hF1_u := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d u hu
    have hF1_sm := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.1 d c u hu
    have hF1_sm_an := ((hComp1_mod i₁' j₁').1 W1 W2 hBi_1'.1).2.2.2 d _ hSm_an
    have hL : opModEqOn W2 (L_raw (opModSmul c u)) (opModSmul c (L_raw u)) :=
      s34f_opModEqOn_trans h2.1 (s34f_opModEqOn_trans
        (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU1_u.1 hU1_u.1 hF1_sm_an (s34f_opModIsAnalytic_congr hF1_sm_an hF1_sm) (fun _ _ _ => rfl) hF1_sm)
        (s34f_opModEqOn_trans (hModOp.2.2.2.2.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 d c U₁ _ hL_b1' hU1_u.1 hF1_u)
          fun k pt hpt => by dsimp only [opModSmul]; rw [← h1.1 k pt hpt]))
    have ht1 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d u hu
    have ht2 := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.2 d _ hSm_an
    have ht_sm := (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' W1 Wa2' hOv_a2'a1').2.2.1 d c u hu
    have hF2_u := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht1
    have hF2_sm_an := ((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.2 d _ ht2
    have hF2_sm := s34f_opModEqOn_trans
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).1 d _ _ ht2 (s34f_opModIsAnalytic_congr ht2 ht_sm) ht_sm)
      (((hComp2_mod i₂' j₂').1 Wa2' Wb2' hBi_2'.1).2.2.1 d c _ ht1)
    have hTau_u := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2_u
    have hTau_sm_an := (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.2 d _ hF2_sm_an
    have hTau_sm := s34f_opModEqOn_trans
      ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').1 d _ _ hF2_sm_an (s34f_opModIsAnalytic_congr hF2_sm_an hF2_sm) hF2_sm)
      ((hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' Wb2' W2 hOv_b1'b2').2.2.1 d c _ hF2_u)
    have hR : opModEqOn W2 (R_raw (opModSmul c u)) (opModSmul c (R_raw u)) :=
      s34f_opModEqOn_trans h2.2 (s34f_opModEqOn_trans
        (hModOp.2.2.2.2.1 b₁' U_b1' W2 0 d _ _ _ _ hL_b1' hU2_u.1 hU2_u.1 hTau_sm_an (s34f_opModIsAnalytic_congr hTau_sm_an hTau_sm) (fun _ _ _ => rfl) hTau_sm)
        (s34f_opModEqOn_trans (hModOp.2.2.2.2.2.2.2.2.2.2.2.1 b₁' U_b1' W2 0 d c U₂ _ hL_b1' hU2_u.1 hTau_u)
          fun k pt hpt => by dsimp only [opModSmul]; rw [← h1.2 k pt hpt]))
    exact ⟨hL, hR⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
