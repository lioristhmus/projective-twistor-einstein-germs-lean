module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_master_nbhd_v1

/-!
# Proof of S3.4a1m2a2 (`S_h_4c2d_lorentz_family_mod_master_nbhd_v1_v1`)

Constructs the 8 nested open conic phase neighborhoods, verifies `g5IsNormalizedUnitary` for
`U₁, U₂, Q_un` and all their factors, builds the 4-fold sheaf-local operator morphism `(psi_op, Φ)`,
and shrinks the master open angular neighborhood `V_t0 ∋ ![q_t1.1, q_t1.2]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma s34r_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := funext fun l => by fin_cases l <;> rfl
private lemma s34r_h1SymbolCone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun l => by fin_cases l; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
private lemma s34r_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
private lemma s34r_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s34r_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34r_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z :=
  have hs : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun hxy => by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hu, by rw [hinv, inv_inv]⟩
  ⟨hs h.1, hs h.2⟩
private lemma s34r_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) : P1P1Same a1 b1 z1 a3 b3 z3 :=
  have ht : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t := fun {x y w} {u v t} hxy hyw => by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hne1, hu, hv⟩
    · exact hyw
    · rcases hyw with ⟨rfl, rfl⟩ | ⟨hne2, _, ht⟩
      · exact Or.inr ⟨hne1, hu, hv⟩
      · exact Or.inl ⟨by cases x <;> cases y <;> cases w <;> simp_all, by rw [ht, hv, inv_inv]⟩
  ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩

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

private lemma s34r_sheafOp_mono {D1 D2 D1' D2' : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D1 D2 φ Φ) (h1 : D1' ⊆ D1) (h2 : D2' ⊆ D2) :
    f1IsSheafLocalOpMap D1' D2' φ Φ :=
  fun Vs Vt hVso hVsc hVs hVto hVtc hVt hMap =>
    h Vs Vt hVso hVsc (hVs.trans h1) hVto hVtc (hVt.trans h2) hMap

private lemma s34r_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, mul_assoc]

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

theorem S_h_4c2d_lorentz_family_mod_master_nbhd_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hTools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_h_4c2d_lorentz_family_mod_master_nbhd_v1 := by
  intro Lam ι n₁ n₂ O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar chartSwap₁ chartSwap₂
    R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar JOp₁ JOp₂ comp₁ comp₂
    P₁ P₂ i₁ i₂ W_gl P W_src W_tgt pt₀ q_t1 q_t2
  dsimp only
  intro hOp hOpb hR1 hR1b hR2 hR2b href1 href1b href2 href2b
    hBase1 hComp1_kF hJrev1_comp hVsrc1 hVtgt1 hComp1_kOp hComp1_TOp
    hBase2 _hComp2_kF hJrev2_comp hVsrc2 hVtgt2 hComp2_kOp hComp2_TOp
    hWg_o hWg_c hP_u hWg_oop hSkyCross hWs_oc hWs_sub hWt_oc hWt_sub hWt_maps hpt₀ hP_t1 hq1_P1 hP_t2 hq2_P2
  let Obar_p := conjOpTuple O_pbar; let Rbar₁ := conjOpTuple R₁_bar; let Rbar₂ := conjOpTuple R₂_bar
  let J_rev₁ := conjCalibratedAffineHom J_aff₁_bar; let J_rev₂ := conjCalibratedAffineHom J_aff₂_bar
  let j₁ := chartSwap₁ i₁; let j₂ := chartSwap₂ i₂
  let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂; let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
  let i₁' := P₁.i; let j₁' := P₁.j; let i₂' := P₂.i; let j₂' := P₂.j
  let a₁' := ref₁_bar i₁'; let b₁' := ref₁ j₁'; let a₂' := ref₂_bar i₂'; let b₂' := ref₂ j₂'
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
  have hSkyOp := hOp.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyOb := hObar.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyR1p := hR1.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hR1.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyR2p := hR2.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hR2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyRb1p := hRbar1.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hRbar1.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyRb2p := hRbar2.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hRbar2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hAO : IsHoloAtlas 5 O_p.UY O_p.OY O_p.phiY := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAObar : IsHoloAtlas 5 Obar_p.UY Obar_p.OY Obar_p.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR1 : IsHoloAtlas 5 R₁.UY R₁.OY R₁.phiY := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAR2 : IsHoloAtlas 5 R₂.UY R₂.OY R₂.phiY := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARb1 : IsHoloAtlas 5 Rbar₁.UY Rbar₁.OY Rbar₁.phiY := hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hARb2 : IsHoloAtlas 5 Rbar₂.UY Rbar₂.OY Rbar₂.phiY := hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSkyAtOb := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyAtR1 := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyAtR2 := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hQ1_0 := href1.2.2.2.2.1.self_of_nhds; have hQ2_0 := href2.2.2.2.2.1.self_of_nhds
  have hM1_0 := href1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds; have hM2_0 := href2.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  -- ModPatch identities linking refinements and originals.
  have hMP_b1 : R₁.modPatch j₁ = O_p.modPatch b₁ := (href1.1 j₁).1
  have hMP_b1' : R₁.modPatch j₁' = O_p.modPatch b₁' := (href1.1 j₁').1
  have hMP_b2 : R₂.modPatch j₂ = O_p.modPatch b₂ := (href2.1 j₂).1
  have hMP_b2' : R₂.modPatch j₂' = O_p.modPatch b₂' := (href2.1 j₂').1
  have hMP_a1 : Rbar₁.modPatch i₁ = Obar_p.modPatch a₁ := (hCref1.1 i₁).1
  have hMP_a1' : Rbar₁.modPatch i₁' = Obar_p.modPatch a₁' := (hCref1.1 i₁').1
  have hMP_a2 : Rbar₂.modPatch i₂ = Obar_p.modPatch a₂ := (hCref2.1 i₂).1
  have hMP_a2' : Rbar₂.modPatch i₂' = Obar_p.modPatch a₂' := (hCref2.1 i₂').1
  -- Basepoint coordinates across all 8 charts!
  let qb1' : H3ModQ := ![q_t1.1, q_t1.2]
  let qb1 : H3ModQ := ![pt₀.1.1, pt₀.1.2]
  let qb2 : H3ModQ := s34r_p1Vec (O_p.modPatch b₁) (O_p.modPatch b₂) qb1
  let qb2' : H3ModQ := ![q_t2.1, q_t2.2]
  let qa1' : H3ModQ := P₁.angle qb1'
  let qa2' : H3ModQ := P₂.angle qb2'
  obtain ⟨qa1_pair, hqa1_dsrc, hqa1_map⟩ := (hWt_sub hpt₀).1.2
  let qa1 : H3ModQ := ![qa1_pair.1, qa1_pair.2]
  let qa2 : H3ModQ := s34r_p1Vec (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) qa1
  have hpt0_ne : pt₀.2 ≠ 0 := (hWt_oc.2 pt₀ hpt₀).1
  have hOv_b1_b2 : pt₀ ∈ opModDomOv O_p 0 b₁ b₂ := (hWt_sub hpt₀).2
  have hP_b1_b1' : P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 (qb1 0, qb1 1)
      (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 (qb1' 0, qb1' 1) := by rw [← hMP_b1']; exact hP_t1
  have hP_b1_b2 : P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 (qb1 0, qb1 1)
      (O_p.modPatch b₂).1 (O_p.modPatch b₂).2 (qb2 0, qb2 1) :=
    s34r_p1p1Same_of_coord hOv_b1_b2.2.1 hOv_b1_b2.2.2.1
  have hP_b1_b2' : P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 (qb1 0, qb1 1)
      (O_p.modPatch b₂').1 (O_p.modPatch b₂').2 (qb2' 0, qb2' 1) := by rw [← hMP_b2']; exact hP_t2
  have hP_b1'_b1 := s34r_p1p1Same_symm hP_b1_b1'
  have hP_b1'_b2 := s34r_p1p1Same_trans hP_b1'_b1 hP_b1_b2
  have hP_b1'_b2' := s34r_p1p1Same_trans hP_b1'_b1 hP_b1_b2'
  have hP_b2'_b2 := s34r_p1p1Same_trans (s34r_p1p1Same_symm hP_b1_b2') hP_b1_b2
  -- Target chart memberships at basepoint (with t = 1).
  have hDom_b1'_R1 : ((qb1' 0, qb1' 1), (1 : ℂ)) ∈ R₁.modDom 0 j₁' := by
    have h : ((qb1' 0, qb1' 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar₁ R₁ J_rev₁ 0 i₁' j₁' := by
      exact P₁.spec.2.2.2.2.1 ⟨by rw [s34r_vec2_eta]; exact hq1_P1, one_ne_zero⟩
    have h1 := h.1.1; rwa [hBase1] at h1
  have hDom_b2'_R2 : ((qb2' 0, qb2' 1), (1 : ℂ)) ∈ R₂.modDom 0 j₂' := by
    have h : ((qb2' 0, qb2' 1), (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar₂ R₂ J_rev₂ 0 i₂' j₂' := by
      exact P₂.spec.2.2.2.2.1 ⟨by rw [s34r_vec2_eta]; exact hq2_P2, one_ne_zero⟩
    have h1 := h.1.1; rwa [hBase2] at h1
  have hDom_b1_R1 : ((qb1 0, qb1 1), (1 : ℂ)) ∈ R₁.modDom 0 j₁ := by
    have h := (hWt_sub hpt₀).1.1.1; rw [hBase1] at h
    simpa [qb1, inv_mul_cancel₀ hpt0_ne] using ((hModR1.1 j₁).2 _ h).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  have hDom_b2_R2 : ((qb2 0, qb2 1), (1 : ℂ)) ∈ R₂.modDom 0 j₂ := by
    have h := (hWt_maps pt₀ hpt₀).2.1.1.1; rw [hBase2] at h
    simpa [qb2, qb1, s34r_p1Vec, inv_mul_cancel₀ hpt0_ne] using ((hModR2.1 j₂).2 _ h).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  have hDom_b1'_O : ((qb1' 0, qb1' 1), (1 : ℂ)) ∈ O_p.modDom 0 b₁' := hM1_0.1 j₁' hDom_b1'_R1
  have hDom_b1_O : ((qb1 0, qb1 1), (1 : ℂ)) ∈ O_p.modDom 0 b₁ := hM1_0.1 j₁ hDom_b1_R1
  have hDom_b2_O : ((qb2 0, qb2 1), (1 : ℂ)) ∈ O_p.modDom 0 b₂ := hM2_0.1 j₂ hDom_b2_R2
  have hDom_b2'_O : ((qb2' 0, qb2' 1), (1 : ℂ)) ∈ O_p.modDom 0 b₂' := hM2_0.1 j₂' hDom_b2'_R2
  -- Source chart memberships at basepoint (with t = 1).
  have hSpecP1_0 := P₁.spec.2.2.2.2.2.2.2.1 qb1' hq1_P1
  have hSpecP2_0 := P₂.spec.2.2.2.2.2.2.2.1 qb2' hq2_P2
  have hDom_a1'_Rb1 : ((qa1' 0, qa1' 1), (1 : ℂ)) ∈ Rbar₁.modDom 0 i₁' :=
    (show ((qa1' 0, qa1' 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Rbar₁ R₁ J_rev₁ 0 i₁' j₁' from
      P₁.spec.2.2.2.1 ⟨by rw [s34r_vec2_eta]; exact hSpecP1_0.1, one_ne_zero⟩).1.1
  have hDom_a2'_Rb2 : ((qa2' 0, qa2' 1), (1 : ℂ)) ∈ Rbar₂.modDom 0 i₂' :=
    (show ((qa2' 0, qa2' 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Rbar₂ R₂ J_rev₂ 0 i₂' j₂' from
      P₂.spec.2.2.2.1 ⟨by rw [s34r_vec2_eta]; exact hSpecP2_0.1, one_ne_zero⟩).1.1
  have hDom_a1_Rb1 : ((qa1 0, qa1 1), (1 : ℂ)) ∈ Rbar₁.modDom 0 i₁ := by
    simpa [qa1, inv_mul_cancel₀ hpt0_ne] using ((hModRbar1.1 i₁).2 _ hqa1_dsrc.1).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  have hqa2_Ws : ((qa2 0, qa2 1), pt₀.2) ∈ W_src := by
    have h := (hWt_maps pt₀ hpt₀).2.2 qa1_pair (by rwa [hBase1] at hqa1_map)
    simpa [qa2, qa1, s34r_p1Vec] using h
  have hDom_a2_Rb2 : ((qa2 0, qa2 1), (1 : ℂ)) ∈ Rbar₂.modDom 0 i₂ := by
    simpa [inv_mul_cancel₀ hpt0_ne] using ((hModRbar2.1 i₂).2 _ (hWs_sub hqa2_Ws).1.1.1).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  have hDom_a1'_O : ((qa1' 0, qa1' 1), (1 : ℂ)) ∈ Obar_p.modDom 0 a₁' := (hCref1.1 i₁').2.2 hDom_a1'_Rb1
  have hDom_a1_O : ((qa1 0, qa1 1), (1 : ℂ)) ∈ Obar_p.modDom 0 a₁ := (hCref1.1 i₁).2.2 hDom_a1_Rb1
  have hDom_a2_O : ((qa2 0, qa2 1), (1 : ℂ)) ∈ Obar_p.modDom 0 a₂ := (hCref2.1 i₂).2.2 hDom_a2_Rb2
  have hDom_a2'_O : ((qa2' 0, qa2' 1), (1 : ℂ)) ∈ Obar_p.modDom 0 a₂' := (hCref2.1 i₂').2.2 hDom_a2'_Rb2
  -- Extract `P1P1Same` on `Obar_p` between all 4 source basepoints via `hSkyCross`!
  have hMap_1'0 : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
      (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qa1' 0, qa1' 1))
      (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (qb1' 0, qb1' 1)) := by
    have h := hSpecP1_0.2.2; rwa [hBase1] at h
  have hMap_2'0 : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
      (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qa2' 0, qa2' 1))
      (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (qb2' 0, qb2' 1)) := by
    have h := hSpecP2_0.2.2; rwa [hBase2] at h
  have hMap_10 : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
      (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (qa1 0, qa1 1))
      (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (qb1 0, qb1 1)) := by
    have h := hqa1_map; rwa [hBase1] at h
  have hIn_b1'R := ((hModR1.2.1 j₁' _ _).mp hDom_b1'_R1).2; have hIn_b1R := ((hModR1.2.1 j₁ _ _).mp hDom_b1_R1).2
  have hIn_b2R := ((hModR2.2.1 j₂ _ _).mp hDom_b2_R2).2; have hIn_b2'R := ((hModR2.2.1 j₂' _ _).mp hDom_b2'_R2).2
  have hIn_a1'R := ((hModRbar1.2.1 i₁' _ _).mp hDom_a1'_Rb1).2; have hIn_a1R := ((hModRbar1.2.1 i₁ _ _).mp hDom_a1_Rb1).2
  have hIn_a2R := ((hModRbar2.2.1 i₂ _ _).mp hDom_a2_Rb2).2; have hIn_a2'R := ((hModRbar2.2.1 i₂' _ _).mp hDom_a2'_Rb2).2
  -- Generic cross-point helper on `O_p.Q 0`: maps `(b_1, b_2)` sky coincidence into `P1P1Same` on `Obar_p.Q 0` + phase commutation.
  have hCrossPt : ∀ (a : Fin n₁) (b : Fin n₁) (c : Fin n₂) (e : Fin n₂)
      (qs1 qt1 qs2 qt2 : ℂ × ℂ),
      P1P1Same (R₁.modPatch b).1 (R₁.modPatch b).2 qt1 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2 →
      AtlasInChart Rbar₁.OY (Rbar₁.Q 0 (Rbar₁.modPatch a).1 (Rbar₁.modPatch a).2 qs1) a →
      AtlasInChart R₁.OY (R₁.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1) b →
      AtlasInChart Rbar₂.OY (Rbar₂.Q 0 (Rbar₂.modPatch c).1 (Rbar₂.modPatch c).2 qs2) c →
      AtlasInChart R₂.OY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) e →
      AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
        (Rbar₁.Q 0 (Rbar₁.modPatch a).1 (Rbar₁.modPatch a).2 qs1) (R₁.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1) →
      AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch c).1 (Rbar₂.modPatch c).2 qs2) (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) →
      P1P1Same (Obar_p.modPatch (ref₁_bar a)).1 (Obar_p.modPatch (ref₁_bar a)).2 qs1
        (Obar_p.modPatch (ref₂_bar c)).1 (Obar_p.modPatch (ref₂_bar c)).2 qs2 ∧
      ∀ t : ℂ, t ≠ 0 →
        f1ContactSymplect (Obar_p.phiY (ref₁_bar a) (ref₂_bar c)) (Obar_p.cY (ref₁_bar a) (ref₂_bar c))
          (opCompPhaseMap Rbar₁ J_rev₁ a b (f1ContactToPhase (atlasCoord O_p.phiY
            (O_p.Q 0 (O_p.modPatch (ref₁ b)).1 (O_p.modPatch (ref₁ b)).2 qt1) (ref₁ b)) t)) =
        opCompPhaseMap Rbar₂ J_rev₂ c e
          (f1ContactSymplect (O_p.phiY (ref₁ b) (ref₂ e)) (O_p.cY (ref₁ b) (ref₂ e))
            (f1ContactToPhase (atlasCoord O_p.phiY
              (O_p.Q 0 (O_p.modPatch (ref₁ b)).1 (O_p.modPatch (ref₁ b)).2 qt1) (ref₁ b)) t)) := by
    intro a b c e qs1 qt1 qs2 qt2 hPt ha1 hb1 hc2 he2 hM1 hM2
    have hSk1 := s34r_compPhaseMap_sky Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp one_ne_zero
      ha1 hb1 (hVsrc1 _ _ _ a ha1) (hVtgt1 _ _ _ b hb1).1 hM1
    have hSk2 := s34r_compPhaseMap_sky Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp one_ne_zero
      hc2 he2 (hVsrc2 _ _ _ c hc2) (hVtgt2 _ _ _ e he2).1 hM2
    have hQ2_same : AtlasSame R₂.OY R₂.phiY (R₂.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1)
        (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) := hSkyAtR2.1 _ _ _ _ _ _ hPt
    have he2' : AtlasInChart R₂.OY (R₂.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1) e :=
      (s34r_atlas_trans hAR2 hQ2_same
        (show AtlasSame R₂.OY R₂.phiY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2)
          (e, atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) e) from ⟨he2, rfl⟩)).1
    have hy2'_eq : atlasCoord R₂.phiY (R₂.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1) e =
        atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) e :=
      (s34r_atlas_trans hAR2 hQ2_same
        (show AtlasSame R₂.OY R₂.phiY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2)
          (e, atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch e).1 (R₂.modPatch e).2 qt2) e) from ⟨he2, rfl⟩)).2
    have hCr := hSkyCross a b c e (R₁.modPatch b).1 (R₁.modPatch b).2 qt1 hb1 he2'
      hSk1.1 (hy2'_eq.symm ▸ hSk2.1)
    have hS_a := hCref1.2.2.2.2.2.2 _ _ _ a ha1
    have hS_c := hCref2.2.2.2.2.2.2 _ _ _ c hc2
    have hCr1 := hCr.1
    rw [show atlasCoord Rbar₁.phiY (J_rev₁.fInv _) a = _ from hSk1.2.1,
      hy2'_eq, show atlasCoord Rbar₂.phiY (J_rev₂.fInv _) c = _ from hSk2.2.1] at hCr1
    have hSameQ := s34r_atlas_trans hAObar (s34r_atlas_symm hAObar hS_a) (s34r_atlas_trans hAObar hCr1 hS_c)
    have hPb := hSkyAtOb.2.1.1 _ _ _ _ _ _ hSameQ
    rw [(hCref1.1 a).1, (hCref2.1 c).1] at hPb
    have hy1'_eq : atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch (ref₁ b)).1 (O_p.modPatch (ref₁ b)).2 qt1) (ref₁ b) =
        atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch b).1 (R₁.modPatch b).2 qt1) b := by
      rw [← (href1.1 b).1]; exact (s34r_atlas_symm hAO ((hQ1_0 _ _ _).2 b hb1).1).2
    exact ⟨hPb, fun t ht => by rw [hy1'_eq]; exact hCr.2 t ht⟩
  have hMap_20 : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
      (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (qa2 0, qa2 1))
      (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (qb2 0, qb2 1)) := by
    obtain ⟨q2, hq2_ds, hq2_m⟩ := (hWt_maps pt₀ hpt₀).2.1.2
    have hq2_in : AtlasInChart Rbar₂.OY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 q2) i₂ := hq2_ds.2.1
    have hPt12 : P1P1Same (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (qb1 0, qb1 1)
        (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (qb2 0, qb2 1) := by rw [hMP_b1, hMP_b2]; exact hP_b1_b2
    have hq2_m' : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 q2)
        (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (qb2 0, qb2 1)) := by
      rw [hBase2] at hq2_m; simpa [qb2, qb1, s34r_p1Vec] using hq2_m
    have hP12s := (hCrossPt i₁ j₁ i₂ j₂ (qa1 0, qa1 1) (qb1 0, qb1 1) q2 (qb2 0, qb2 1)
      hPt12 hIn_a1R hIn_b1R hq2_in hIn_b2R hMap_10 hq2_m').1
    have hEq2 : q2 = (qa2 0, qa2 1) := (s34r_p1p1Same_coord hP12s).2.2.symm
    exact hEq2 ▸ hq2_m'
  have hP_a1'_a2' : P1P1Same (Obar_p.modPatch a₁').1 (Obar_p.modPatch a₁').2 (qa1' 0, qa1' 1)
      (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 (qa2' 0, qa2' 1) :=
    (hCrossPt i₁' j₁' i₂' j₂' _ _ _ _ (by rw [hMP_b1', hMP_b2']; exact hP_b1'_b2')
      hIn_a1'R hIn_b1'R hIn_a2'R hIn_b2'R hMap_1'0 hMap_2'0).1
  have hP_a1'_a2 : P1P1Same (Obar_p.modPatch a₁').1 (Obar_p.modPatch a₁').2 (qa1' 0, qa1' 1)
      (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 (qa2 0, qa2 1) :=
    (hCrossPt i₁' j₁' i₂ j₂ _ _ _ _ (by rw [hMP_b1', hMP_b2]; exact hP_b1'_b2)
      hIn_a1'R hIn_b1'R hIn_a2R hIn_b2R hMap_1'0 hMap_20).1
  have hP_a1_a2 : P1P1Same (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 (qa1 0, qa1 1)
      (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 (qa2 0, qa2 1) :=
    (hCrossPt i₁ j₁ i₂ j₂ _ _ _ _ (by rw [hMP_b1, hMP_b2]; exact hP_b1_b2)
      hIn_a1R hIn_b1R hIn_a2R hIn_b2R hMap_10 hMap_20).1
  have hP_a1'_a1 := s34r_p1p1Same_trans hP_a1'_a2 (s34r_p1p1Same_symm hP_a1_a2)
  have hP_a2'_a2 := s34r_p1p1Same_trans (s34r_p1p1Same_symm hP_a1'_a2') hP_a1'_a2
  have hP_a2_a1' := s34r_p1p1Same_symm hP_a1'_a2
  have hP_a1_a1' := s34r_p1p1Same_symm hP_a1'_a1
  have hP_a2'_a1' := s34r_p1p1Same_symm hP_a1'_a2'
  -- Step 1: Construct the 8 open conic phase-space neighborhoods by reverse preimage pullback!
  let yb1' := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 (qb1' 0, qb1' 1)) b₁'
  let yb1 := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 (qb1 0, qb1 1)) b₁
  let yb2 := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₂).1 (O_p.modPatch b₂).2 (qb2 0, qb2 1)) b₂
  let yb2' := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₂').1 (O_p.modPatch b₂').2 (qb2' 0, qb2' 1)) b₂'
  let ya1' := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁').1 (Obar_p.modPatch a₁').2 (qa1' 0, qa1' 1)) a₁'
  let ya1 := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 (qa1 0, qa1 1)) a₁
  let ya2 := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₂).1 (Obar_p.modPatch a₂).2 (qa2 0, qa2 1)) a₂
  let ya2' := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 (qa2' 0, qa2' 1)) a₂'
  let zb1' := f1ContactToPhase yb1' 1; let zb1 := f1ContactToPhase yb1 1
  let zb2 := f1ContactToPhase yb2 1; let zb2' := f1ContactToPhase yb2' 1
  let za1' := f1ContactToPhase ya1' 1; let za1 := f1ContactToPhase ya1 1
  let za2 := f1ContactToPhase ya2 1; let za2' := f1ContactToPhase ya2' 1
  -- Helpers showing `R.atlasCoord = O.atlasCoord` at basepoints and `AtlasInChart` across the 4 sky charts.
  have hY_b1' : yb1' = atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (qb1' 0, qb1' 1)) j₁' := by
    dsimp only [yb1']; rw [← hMP_b1']; exact (s34r_atlas_symm hAO ((hQ1_0 _ _ _).2 j₁' hIn_b1'R).1).2
  have hY_b1 : yb1 = atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (qb1 0, qb1 1)) j₁ := by
    dsimp only [yb1]; rw [← hMP_b1]; exact (s34r_atlas_symm hAO ((hQ1_0 _ _ _).2 j₁ hIn_b1R).1).2
  have hY_b2 : yb2 = atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (qb2 0, qb2 1)) j₂ := by
    dsimp only [yb2]; rw [← hMP_b2]; exact (s34r_atlas_symm hAO ((hQ2_0 _ _ _).2 j₂ hIn_b2R).1).2
  have hY_b2' : yb2' = atlasCoord R₂.phiY (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (qb2' 0, qb2' 1)) j₂' := by
    dsimp only [yb2']; rw [← hMP_b2']; exact (s34r_atlas_symm hAO ((hQ2_0 _ _ _).2 j₂' hIn_b2'R).1).2
  have hY_a1' : ya1' = atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (qa1' 0, qa1' 1)) i₁' := by
    dsimp only [ya1']; rw [← hMP_a1']; exact (s34r_atlas_symm hAObar (hCref1.2.2.2.2.2.2 _ _ _ i₁' hIn_a1'R)).2
  have hY_a1 : ya1 = atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (qa1 0, qa1 1)) i₁ := by
    dsimp only [ya1]; rw [← hMP_a1]; exact (s34r_atlas_symm hAObar (hCref1.2.2.2.2.2.2 _ _ _ i₁ hIn_a1R)).2
  have hY_a2 : ya2 = atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (qa2 0, qa2 1)) i₂ := by
    dsimp only [ya2]; rw [← hMP_a2]; exact (s34r_atlas_symm hAObar (hCref2.2.2.2.2.2.2 _ _ _ i₂ hIn_a2R)).2
  have hY_a2' : ya2' = atlasCoord Rbar₂.phiY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (qa2' 0, qa2' 1)) i₂' := by
    dsimp only [ya2']; rw [← hMP_a2']; exact (s34r_atlas_symm hAObar (hCref2.2.2.2.2.2.2 _ _ _ i₂' hIn_a2'R)).2
  have hIn_b1'O := ((hModOp.2.1 b₁' _ _).mp hDom_b1'_O).2; have hIn_b1O := ((hModOp.2.1 b₁ _ _).mp hDom_b1_O).2
  have hIn_b2O := ((hModOp.2.1 b₂ _ _).mp hDom_b2_O).2; have hIn_b2'O := ((hModOp.2.1 b₂' _ _).mp hDom_b2'_O).2
  have hIn_a1'O := ((hModObar.2.1 a₁' _ _).mp hDom_a1'_O).2; have hIn_a1O := ((hModObar.2.1 a₁ _ _).mp hDom_a1_O).2
  have hIn_a2O := ((hModObar.2.1 a₂ _ _).mp hDom_a2_O).2; have hIn_a2'O := ((hModObar.2.1 a₂' _ _).mp hDom_a2'_O).2
  have hInQ : ∀ {κ : Type} {O0 : IndependentOperatorTuple κ} (hO0 : IsIndependentOperatorObjectV2 Lam O0)
      {c1 c2 : κ} {q1 q2 : ℂ × ℂ},
      P1P1Same (O0.modPatch c1).1 (O0.modPatch c1).2 q1 (O0.modPatch c2).1 (O0.modPatch c2).2 q2 →
      AtlasInChart O0.OY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2) c2 →
      AtlasInChart O0.OY (O0.Q 0 (O0.modPatch c1).1 (O0.modPatch c1).2 q1) c2 := by
    intro κ O0 hO0 c1 c2 q1 q2 hP hc2
    exact (s34r_atlas_trans hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      (hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hP)
      (show AtlasSame O0.OY O0.phiY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2)
        (c2, atlasCoord O0.phiY (O0.Q 0 (O0.modPatch c2).1 (O0.modPatch c2).2 q2) c2) from ⟨hc2, rfl⟩)).1
  -- Open conic helper for `D(O1, O2, h, i, j)`.
  have hD1'p := hTools.2.1.2 Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp i₁' j₁'
  have hD1p := hTools.2.1.2 Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp i₁ j₁
  have hD2p := hTools.2.1.2 Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp i₂ j₂
  have hD2'p := hTools.2.1.2 Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp i₂' j₂'
  let D1' := {q ∈ opCompDtgt Rbar₁ R₁ J_rev₁ i₁' j₁' | atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁', f1PhaseToContact q)) i₁' ∈ J_rev₁.Vsrc i₁'}
  let D1 := {q ∈ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ | atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, f1PhaseToContact q)) i₁ ∈ J_rev₁.Vsrc i₁}
  let D2 := {q ∈ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ | atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂, f1PhaseToContact q)) i₂ ∈ J_rev₂.Vsrc i₂}
  let D2' := {q ∈ opCompDtgt Rbar₂ R₂ J_rev₂ i₂' j₂' | atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂', f1PhaseToContact q)) i₂' ∈ J_rev₂.Vsrc i₂'}
  have hConicMem : ∀ {U : Set F1PhasePt} (hUc : f1IsConic U) {y : P9Pt} {t : ℂ}, t ≠ 0 →
      f1ContactToPhase y 1 ∈ U → f1ContactToPhase y t ∈ U := fun {U} hUc {y t} ht h1 => by
    rw [show f1ContactToPhase y t = ((f1ContactToPhase y 1).1, t • (f1ContactToPhase y 1).2) by
      simpa [mul_one] using s34r_contactToPhase_scale y 1 t]
    exact hUc _ h1 _ ht
  have hConicMem1 : ∀ {U : Set F1PhasePt} (hUc : f1IsConic U) {y : P9Pt} {t : ℂ}, t ≠ 0 →
      f1ContactToPhase y t ∈ U → f1ContactToPhase y 1 ∈ U := fun {U} hUc {y t} ht htU => by
    have h := hUc _ htU t⁻¹ (inv_ne_zero ht)
    rw [← s34r_contactToPhase_scale, inv_mul_cancel₀ ht] at h; exact h
  -- Check basepoint membership in D1', D1, D2, D2'.
  have hSk_1' := s34r_compPhaseMap_sky Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp one_ne_zero
    hIn_a1'R hIn_b1'R (hVsrc1 _ _ _ i₁' hIn_a1'R) (hVtgt1 _ _ _ j₁' hIn_b1'R).1 hMap_1'0
  have hSk_1 := s34r_compPhaseMap_sky Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp one_ne_zero
    hIn_a1R hIn_b1R (hVsrc1 _ _ _ i₁ hIn_a1R) (hVtgt1 _ _ _ j₁ hIn_b1R).1 hMap_10
  have hSk_2 := s34r_compPhaseMap_sky Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp one_ne_zero
    hIn_a2R hIn_b2R (hVsrc2 _ _ _ i₂ hIn_a2R) (hVtgt2 _ _ _ j₂ hIn_b2R).1 hMap_20
  have hSk_2' := s34r_compPhaseMap_sky Rbar₂ R₂ J_rev₂ hRbar2 hR2 hJrev2_comp one_ne_zero
    hIn_a2'R hIn_b2'R (hVsrc2 _ _ _ i₂' hIn_a2'R) (hVtgt2 _ _ _ j₂' hIn_b2'R).1 hMap_2'0
  have hzb1'_D1' : zb1' ∈ D1' :=
    have hP1 := s34r_phaseToContact_contactToPhase yb1' one_ne_zero
    ⟨⟨by dsimp only [zb1']; rw [hY_b1']; exact (hSkyR1p _ _ _ 1 one_ne_zero).1 j₁' hIn_b1'R,
      by dsimp only [zb1']; rw [hP1, hY_b1']; exact (hVtgt1 _ _ _ j₁' hIn_b1'R).1,
      by dsimp only [zb1']; rw [hP1, hY_b1']; exact hSk_1'.1,
      by dsimp only [zb1']; rw [hY_b1', hSk_1'.2.2.2.2.2]; exact (hSkyRb1p _ _ _ _ (mul_ne_zero hSk_1'.2.2.2.2.1 one_ne_zero)).1 i₁' hIn_a1'R⟩,
      by dsimp only [zb1']; rw [hP1, hY_b1', hSk_1'.2.1]; exact hVsrc1 _ _ _ i₁' hIn_a1'R⟩
  have hzb1_D1 : zb1 ∈ D1 :=
    have hP1 := s34r_phaseToContact_contactToPhase yb1 one_ne_zero
    ⟨⟨by dsimp only [zb1]; rw [hY_b1]; exact (hSkyR1p _ _ _ 1 one_ne_zero).1 j₁ hIn_b1R,
      by dsimp only [zb1]; rw [hP1, hY_b1]; exact (hVtgt1 _ _ _ j₁ hIn_b1R).1,
      by dsimp only [zb1]; rw [hP1, hY_b1]; exact hSk_1.1,
      by dsimp only [zb1]; rw [hY_b1, hSk_1.2.2.2.2.2]; exact (hSkyRb1p _ _ _ _ (mul_ne_zero hSk_1.2.2.2.2.1 one_ne_zero)).1 i₁ hIn_a1R⟩,
      by dsimp only [zb1]; rw [hP1, hY_b1, hSk_1.2.1]; exact hVsrc1 _ _ _ i₁ hIn_a1R⟩
  have hzb2_D2 : zb2 ∈ D2 :=
    have hP1 := s34r_phaseToContact_contactToPhase yb2 one_ne_zero
    ⟨⟨by dsimp only [zb2]; rw [hY_b2]; exact (hSkyR2p _ _ _ 1 one_ne_zero).1 j₂ hIn_b2R,
      by dsimp only [zb2]; rw [hP1, hY_b2]; exact (hVtgt2 _ _ _ j₂ hIn_b2R).1,
      by dsimp only [zb2]; rw [hP1, hY_b2]; exact hSk_2.1,
      by dsimp only [zb2]; rw [hY_b2, hSk_2.2.2.2.2.2]; exact (hSkyRb2p _ _ _ _ (mul_ne_zero hSk_2.2.2.2.2.1 one_ne_zero)).1 i₂ hIn_a2R⟩,
      by dsimp only [zb2]; rw [hP1, hY_b2, hSk_2.2.1]; exact hVsrc2 _ _ _ i₂ hIn_a2R⟩
  have hzb2'_D2' : zb2' ∈ D2' :=
    have hP1 := s34r_phaseToContact_contactToPhase yb2' one_ne_zero
    ⟨⟨by dsimp only [zb2']; rw [hY_b2']; exact (hSkyR2p _ _ _ 1 one_ne_zero).1 j₂' hIn_b2'R,
      by dsimp only [zb2']; rw [hP1, hY_b2']; exact (hVtgt2 _ _ _ j₂' hIn_b2'R).1,
      by dsimp only [zb2']; rw [hP1, hY_b2']; exact hSk_2'.1,
      by dsimp only [zb2']; rw [hY_b2', hSk_2'.2.2.2.2.2]; exact (hSkyRb2p _ _ _ _ (mul_ne_zero hSk_2'.2.2.2.2.1 one_ne_zero)).1 i₂' hIn_a2'R⟩,
      by dsimp only [zb2']; rw [hP1, hY_b2', hSk_2'.2.1]; exact hVsrc2 _ _ _ i₂' hIn_a2'R⟩
  -- Build the 8 nested open conic phase neighborhoods!
  let U_a1' := Rbar₁.O3Op i₁' i₁ i₁'
  have hUa1'_o : IsOpen U_a1' := (hRbar1.1.2.2.1 i₁' i₁ i₁').1
  have hUa1'_c : f1IsConic U_a1' := (hRbar1.1.2.2.1 i₁' i₁ i₁').2.1
  have hUa1'_subR : U_a1' ⊆ Rbar₁.UOp i₁' := (hRbar1.1.2.2.1 i₁' i₁ i₁').2.2.1.trans (hRbar1.1.2.1 i₁' i₁).2.2
  have hUa1'_subO : U_a1' ⊆ Obar_p.UOp a₁' := hUa1'_subR.trans (hCref1.1 i₁').2.1
  have hza1'_mem : za1' ∈ U_a1' := by
    dsimp only [za1']; rw [hY_a1']
    exact (hSkyRb1p _ _ _ 1 one_ne_zero).2.2.1 i₁' i₁ i₁' hIn_a1'R
      (hInQ hRbar1 (by rw [hMP_a1', hMP_a1]; exact hP_a1'_a1) hIn_a1R) hIn_a1'R
  let U_a2_base := (Obar_p.O3Op a₂ a₁' a₂ ∩ Rbar₂.UOp i₂) ∩ Obar_p.OOp a₂ a₁'
  have hUa2b_o : IsOpen U_a2_base := ((hObar.1.2.2.1 a₂ a₁' a₂).1.inter (hRbar2.1.1 i₂).1).inter (hObar.1.2.1 a₂ a₁').1
  have hUa2b_c : f1IsConic U_a2_base := fun q hq c hc =>
    ⟨⟨(hObar.1.2.2.1 a₂ a₁' a₂).2.1 q hq.1.1 c hc, (hRbar2.1.1 i₂).2 q hq.1.2 c hc⟩, (hObar.1.2.1 a₂ a₁').2.1 q hq.2 c hc⟩
  have hSy_a2_a1' := hTools.2.1.1 Obar_p hObar a₂ a₁'
  let U_a2 := U_a2_base ∩ (f1ContactSymplect (Obar_p.phiY a₂ a₁') (Obar_p.cY a₂ a₁')) ⁻¹' U_a1'
  have hUa2_oc := s34r_preimage_open_conic hUa2b_o hUa2b_c hUa1'_o hUa1'_c
    (hSy_a2_a1'.1.mono fun _ h => h.2) (fun q hq => hSy_a2_a1'.2 q hq.2)
  have hza2_mem : za2 ∈ U_a2 := by
    obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky Obar_p hObar one_ne_zero hP_a2_a1' hIn_a2O hIn_a1'O
    refine ⟨⟨⟨(hSkyOb _ _ _ 1 one_ne_zero).2.2.1 a₂ a₁' a₂ hIn_a2O (hInQ hObar hP_a2_a1' hIn_a1'O) hIn_a2O,
      by dsimp only [za2]; rw [hY_a2]; exact (hSkyRb2p _ _ _ 1 one_ne_zero).1 i₂ hIn_a2R⟩,
      (hSkyOb _ _ _ 1 one_ne_zero).2.1 a₂ a₁' hIn_a2O (hInQ hObar hP_a2_a1' hIn_a1'O)⟩, ?_⟩
    change f1ContactSymplect _ _ za2 ∈ U_a1'; rw [hEq]; exact hConicMem hUa1'_c ht' hza1'_mem
  let U_a1_base := (Obar_p.O3Op a₁ a₂ a₁' ∩ Rbar₁.UOp i₁) ∩ Obar_p.OOp a₁ a₂
  have hUa1b_o : IsOpen U_a1_base := ((hObar.1.2.2.1 a₁ a₂ a₁').1.inter (hRbar1.1.1 i₁).1).inter (hObar.1.2.1 a₁ a₂).1
  have hUa1b_c : f1IsConic U_a1_base := fun q hq c hc =>
    ⟨⟨(hObar.1.2.2.1 a₁ a₂ a₁').2.1 q hq.1.1 c hc, (hRbar1.1.1 i₁).2 q hq.1.2 c hc⟩, (hObar.1.2.1 a₁ a₂).2.1 q hq.2 c hc⟩
  have hSy_a1_a2 := hTools.2.1.1 Obar_p hObar a₁ a₂
  let U_a1 := U_a1_base ∩ (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) ⁻¹' U_a2
  have hUa1_oc := s34r_preimage_open_conic hUa1b_o hUa1b_c hUa2_oc.1 hUa2_oc.2
    (hSy_a1_a2.1.mono fun _ h => h.2) (fun q hq => hSy_a1_a2.2 q hq.2)
  have hza1_mem : za1 ∈ U_a1 := by
    obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky Obar_p hObar one_ne_zero hP_a1_a2 hIn_a1O hIn_a2O
    refine ⟨⟨⟨(hSkyOb _ _ _ 1 one_ne_zero).2.2.1 a₁ a₂ a₁' hIn_a1O (hInQ hObar hP_a1_a2 hIn_a2O) (hInQ hObar hP_a1_a1' hIn_a1'O),
      by dsimp only [za1]; rw [hY_a1]; exact (hSkyRb1p _ _ _ 1 one_ne_zero).1 i₁ hIn_a1R⟩,
      (hSkyOb _ _ _ 1 one_ne_zero).2.1 a₁ a₂ hIn_a1O (hInQ hObar hP_a1_a2 hIn_a2O)⟩, ?_⟩
    change f1ContactSymplect _ _ za1 ∈ U_a2; rw [hEq]; exact hConicMem hUa2_oc.2 ht' hza2_mem
  let U_a2' := (Obar_p.O3Op a₂' a₂ a₁' ∩ Rbar₂.UOp i₂') ∩ Rbar₂.OOp i₂' i₂
  have hUa2'_o : IsOpen U_a2' := ((hObar.1.2.2.1 a₂' a₂ a₁').1.inter (hRbar2.1.1 i₂').1).inter (hRbar2.1.2.1 i₂' i₂).1
  have hUa2'_c : f1IsConic U_a2' := fun q hq c hc =>
    ⟨⟨(hObar.1.2.2.1 a₂' a₂ a₁').2.1 q hq.1.1 c hc, (hRbar2.1.1 i₂').2 q hq.1.2 c hc⟩, (hRbar2.1.2.1 i₂' i₂).2.1 q hq.2 c hc⟩
  have hza2'_mem : za2' ∈ U_a2' :=
    ⟨⟨(hSkyOb _ _ _ 1 one_ne_zero).2.2.1 a₂' a₂ a₁' hIn_a2'O (hInQ hObar hP_a2'_a2 hIn_a2O) (hInQ hObar hP_a2'_a1' hIn_a1'O),
      by dsimp only [za2']; rw [hY_a2']; exact (hSkyRb2p _ _ _ 1 one_ne_zero).1 i₂' hIn_a2'R⟩,
      by dsimp only [za2']; rw [hY_a2']; exact (hSkyRb2p _ _ _ 1 one_ne_zero).2.1 i₂' i₂ hIn_a2'R (hInQ hRbar2 (by rw [hMP_a2', hMP_a2]; exact hP_a2'_a2) hIn_a2R)⟩
  let U_b2 := D2 ∩ (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) ⁻¹' U_a2
  have hUb2_oc := s34r_preimage_open_conic hD2p.1 hD2p.2.1 hUa2_oc.1 hUa2_oc.2 hD2p.2.2.1 (fun q hq => hD2p.2.2.2 q hq.1)
  have hzb2_mem : zb2 ∈ U_b2 := ⟨hzb2_D2, by
    change opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂ zb2 ∈ U_a2
    dsimp only [zb2]; rw [hY_b2, hSk_2.2.2.2.2.2]
    exact hConicMem hUa2_oc.2 (mul_ne_zero hSk_2.2.2.2.2.1 one_ne_zero) (by dsimp only [za2] at hza2_mem; rwa [hY_a2] at hza2_mem)⟩
  -- `U_b2'` inside `opCompDov Rbar₂ R₂ J_rev₂ i₂' i₂ j₂' j₂` AND mapping into `U_a2'`, `U_b2`!
  have hSy_b2'_b2_R := hTools.2.1.1 R₂ hR2 j₂' j₂
  let U_b2'_1 := (D2' ∩ R₂.OOp j₂' j₂) ∩ (opCompPhaseMap Rbar₂ J_rev₂ i₂' j₂') ⁻¹' U_a2'
  have hUb2'1_oc := s34r_preimage_open_conic (hD2'p.1.inter (hR2.1.2.1 j₂' j₂).1)
    (fun q hq c hc => ⟨hD2'p.2.1 q hq.1 c hc, (hR2.1.2.1 j₂' j₂).2.1 q hq.2 c hc⟩)
    hUa2'_o hUa2'_c (hD2'p.2.2.1.mono fun _ h => h.1) (fun q hq => hD2'p.2.2.2 q hq.1.1)
  let U_b2' := U_b2'_1 ∩ (f1ContactSymplect (R₂.phiY j₂' j₂) (R₂.cY j₂' j₂)) ⁻¹' U_b2
  have hUb2'_oc := s34r_preimage_open_conic hUb2'1_oc.1 hUb2'1_oc.2 hUb2_oc.1 hUb2_oc.2
    (hSy_b2'_b2_R.1.mono fun _ h => h.1.2) (fun q hq => hSy_b2'_b2_R.2 q hq.1.2)
  have hzb2'_mem : zb2' ∈ U_b2' := by
    have hR2_oo : zb2' ∈ R₂.OOp j₂' j₂ := by
      dsimp only [zb2']; rw [hY_b2']
      exact (hSkyR2p _ _ _ 1 one_ne_zero).2.1 j₂' j₂ hIn_b2'R
        (hInQ hR2 (by rw [hMP_b2', hMP_b2]; exact hP_b2'_b2) hIn_b2R)
    obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky R₂ hR2 one_ne_zero
      (by rw [hMP_b2', hMP_b2]; exact hP_b2'_b2) hIn_b2'R hIn_b2R
    refine ⟨⟨⟨hzb2'_D2', hR2_oo⟩, by
      change opCompPhaseMap Rbar₂ J_rev₂ i₂' j₂' zb2' ∈ U_a2'
      dsimp only [zb2']; rw [hY_b2', hSk_2'.2.2.2.2.2]
      exact hConicMem hUa2'_c (mul_ne_zero hSk_2'.2.2.2.2.1 one_ne_zero) (by dsimp only [za2'] at hza2'_mem; rwa [hY_a2'] at hza2'_mem)⟩, ?_⟩
    change f1ContactSymplect (R₂.phiY j₂' j₂) (R₂.cY j₂' j₂) zb2' ∈ U_b2
    dsimp only [zb2']; rw [hY_b2', hEq, ← hY_b2]; exact hConicMem hUb2_oc.2 ht' hzb2_mem
  have hUb2'_dov : U_b2' ⊆ opCompDov Rbar₂ R₂ J_rev₂ i₂' i₂ j₂' j₂ := fun q hq => by
    have hP_eq : f1PhaseToContact (f1ContactSymplect (R₂.phiY j₂' j₂) (R₂.cY j₂' j₂) q) = R₂.phiY j₂' j₂ (f1PhaseToContact q) := by
      have hSec := (hR2.2.2.2.2.1 j₂').1 ((hR2.1.2.1 j₂' j₂).2.2 hq.1.1.2)
      have hY := (hR2.2.2.2.2.2.1 j₂' j₂).1 hq.1.1.2
      have hL := hR2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
      have hc_ne : R₂.cY j₂' j₂ (f1PhaseToContact q) ≠ 0 := by
        have h1 := hL.2.2 j₂' j₂ j₂' _ hY (hAR2.2.2.2.2.1 j₂' j₂ hY)
        rw [hL.2.1 j₂' _ ((hAR2.2.1 j₂' j₂).2 hY)] at h1; exact right_ne_zero_of_mul_eq_one h1
      exact s34r_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc_ne) hSec)
    exact ⟨hq.1.1.2, hq.1.1.1.1.2.1, hP_eq ▸ hq.2.1.1.2.1, hq.1.1.1.1.2.2.1, hP_eq ▸ hq.2.1.1.2.2.1,
      hq.1.2.2, hq.2.1.1.2.2.2⟩
  -- `U_b1` inside `D1 ∩ W_gl ∩ O_p.OOp b₁ b₂` mapping into `U_a1` and `U_b2`!
  have hSy_b1_b2 := hTools.2.1.1 O_p hOp b₁ b₂
  let U_b1_1 := ((D1 ∩ W_gl) ∩ O_p.OOp b₁ b₂) ∩ (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) ⁻¹' U_a1
  have hUb11_oc := s34r_preimage_open_conic ((hD1p.1.inter hWg_o).inter (hOp.1.2.1 b₁ b₂).1)
    (fun q hq c hc => ⟨⟨hD1p.2.1 q hq.1.1 c hc, hWg_c q hq.1.2 c hc⟩, (hOp.1.2.1 b₁ b₂).2.1 q hq.2 c hc⟩)
    hUa1_oc.1 hUa1_oc.2 (hD1p.2.2.1.mono fun _ h => h.1.1) (fun q hq => hD1p.2.2.2 q hq.1.1.1)
  let U_b1 := U_b1_1 ∩ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) ⁻¹' U_b2
  have hUb1_oc := s34r_preimage_open_conic hUb11_oc.1 hUb11_oc.2 hUb2_oc.1 hUb2_oc.2
    (hSy_b1_b2.1.mono fun _ h => h.1.2) (fun q hq => hSy_b1_b2.2 q hq.1.2)
  have hzb1_mem : zb1 ∈ U_b1 := by
    have hWgl1 : zb1 ∈ W_gl := hConicMem1 hWg_c hpt0_ne (hWt_maps pt₀ hpt₀).1
    obtain ⟨t', ht', hEq⟩ := s34r_contactSymplect_sky O_p hOp one_ne_zero hP_b1_b2 hIn_b1O hIn_b2O
    refine ⟨⟨⟨⟨hzb1_D1, hWgl1⟩, hWg_oop hWgl1⟩, by
      change opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ zb1 ∈ U_a1
      dsimp only [zb1]; rw [hY_b1, hSk_1.2.2.2.2.2]
      exact hConicMem hUa1_oc.2 (mul_ne_zero hSk_1.2.2.2.2.1 one_ne_zero) (by dsimp only [za1] at hza1_mem; rwa [hY_a1] at hza1_mem)⟩, ?_⟩
    change f1ContactSymplect _ _ zb1 ∈ U_b2; rw [hEq]; exact hConicMem hUb2_oc.2 ht' hzb2_mem
  -- `U_b1'` inside `D1' ∩ R₁.OOp j₁' j₁ ∩ O_p.O3Op b₁' b₁ b₂ ∩ O_p.O3Op b₁' b₂' b₂` mapping into `U_a1'`, `U_b1`, `U_b2'`!
  have hSy_b1'_b1 := hTools.2.1.1 O_p hOp b₁' b₁
  have hSy_b1'_b2' := hTools.2.1.1 O_p hOp b₁' b₂'
  let U_b1'_0 := ((D1' ∩ R₁.OOp j₁' j₁) ∩ (O_p.O3Op b₁' b₁ b₂ ∩ O_p.O3Op b₁' b₂' b₂))
  have hUb1'0_o : IsOpen U_b1'_0 := (hD1'p.1.inter (hR1.1.2.1 j₁' j₁).1).inter
    ((hOp.1.2.2.1 b₁' b₁ b₂).1.inter (hOp.1.2.2.1 b₁' b₂' b₂).1)
  have hUb1'0_c : f1IsConic U_b1'_0 := fun q hq c hc =>
    ⟨⟨hD1'p.2.1 q hq.1.1 c hc, (hR1.1.2.1 j₁' j₁).2.1 q hq.1.2 c hc⟩,
     ⟨(hOp.1.2.2.1 b₁' b₁ b₂).2.1 q hq.2.1 c hc, (hOp.1.2.2.1 b₁' b₂' b₂).2.1 q hq.2.2 c hc⟩⟩
  let U_b1'_1 := U_b1'_0 ∩ (opCompPhaseMap Rbar₁ J_rev₁ i₁' j₁') ⁻¹' U_a1'
  have hUb1'1_oc := s34r_preimage_open_conic hUb1'0_o hUb1'0_c hUa1'_o hUa1'_c
    (hD1'p.2.2.1.mono fun _ h => h.1.1) (fun q hq => hD1'p.2.2.2 q hq.1.1.1)
  let U_b1'_2 := U_b1'_1 ∩ (f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)) ⁻¹' U_b1
  have hUb1'2_oc := s34r_preimage_open_conic hUb1'1_oc.1 hUb1'1_oc.2 hUb1_oc.1 hUb1_oc.2
    (hSy_b1'_b1.1.mono fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.2.1)
    (fun q hq => hSy_b1'_b1.2 q ((hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 hq.1.2.1))
  let U_b1' := U_b1'_2 ∩ (f1ContactSymplect (O_p.phiY b₁' b₂') (O_p.cY b₁' b₂')) ⁻¹' U_b2'
  have hUb1'_oc := s34r_preimage_open_conic hUb1'2_oc.1 hUb1'2_oc.2 hUb2'_oc.1 hUb2'_oc.2
    (hSy_b1'_b2'.1.mono fun _ h => (hOp.1.2.2.1 b₁' b₂' b₂).2.2.1 h.1.1.2.2)
    (fun q hq => hSy_b1'_b2'.2 q ((hOp.1.2.2.1 b₁' b₂' b₂).2.2.1 hq.1.1.2.2))
  have hzb1'_mem : zb1' ∈ U_b1' := by
    have hR1_oo : zb1' ∈ R₁.OOp j₁' j₁ := by
      dsimp only [zb1']; rw [hY_b1']
      exact (hSkyR1p _ _ _ 1 one_ne_zero).2.1 j₁' j₁ hIn_b1'R
        (hInQ hR1 (by rw [hMP_b1', hMP_b1]; exact hP_b1'_b1) hIn_b1R)
    have hO3_1 : zb1' ∈ O_p.O3Op b₁' b₁ b₂ :=
      (hSkyOp _ _ _ 1 one_ne_zero).2.2.1 b₁' b₁ b₂ hIn_b1'O (hInQ hOp hP_b1'_b1 hIn_b1O) (hInQ hOp hP_b1'_b2 hIn_b2O)
    have hO3_2 : zb1' ∈ O_p.O3Op b₁' b₂' b₂ :=
      (hSkyOp _ _ _ 1 one_ne_zero).2.2.1 b₁' b₂' b₂ hIn_b1'O (hInQ hOp hP_b1'_b2' hIn_b2'O) (hInQ hOp hP_b1'_b2 hIn_b2O)
    obtain ⟨t1, ht1, hEq1⟩ := s34r_contactSymplect_sky O_p hOp one_ne_zero hP_b1'_b1 hIn_b1'O hIn_b1O
    obtain ⟨t2, ht2, hEq2⟩ := s34r_contactSymplect_sky O_p hOp one_ne_zero hP_b1'_b2' hIn_b1'O hIn_b2'O
    refine ⟨⟨⟨⟨⟨hzb1'_D1', hR1_oo⟩, ⟨hO3_1, hO3_2⟩⟩, by
      change opCompPhaseMap Rbar₁ J_rev₁ i₁' j₁' zb1' ∈ U_a1'
      dsimp only [zb1']; rw [hY_b1', hSk_1'.2.2.2.2.2]
      exact hConicMem hUa1'_c (mul_ne_zero hSk_1'.2.2.2.2.1 one_ne_zero) (by dsimp only [za1'] at hza1'_mem; rwa [hY_a1'] at hza1'_mem)⟩, ?_⟩, ?_⟩
    · change f1ContactSymplect _ _ zb1' ∈ U_b1; rw [hEq1]; exact hConicMem hUb1_oc.2 ht1 hzb1_mem
    · change f1ContactSymplect _ _ zb1' ∈ U_b2'; rw [hEq2]; exact hConicMem hUb2'_oc.2 ht2 hzb2'_mem
  have hUb1'_dov : U_b1' ⊆ opCompDov Rbar₁ R₁ J_rev₁ i₁' i₁ j₁' j₁ := fun q hq => by
    have hEq_symp : f1ContactSymplect (R₁.phiY j₁' j₁) (R₁.cY j₁' j₁) q =
        f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁) q := by
      have hY := (hR1.2.2.2.2.2.1 j₁' j₁).1 hq.1.1.1.1.2
      dsimp only [f1ContactSymplect]
      rw [(href1.2.2.2.2.2.2.1 j₁' j₁ _ hY).1, (href1.2.2.2.2.2.2.1 j₁' j₁ _ hY).2.1]
    have hP_eq : f1PhaseToContact (f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁) q) =
        R₁.phiY j₁' j₁ (f1PhaseToContact q) := by
      have hSec := (hR1.2.2.2.2.1 j₁').1 ((hR1.1.2.1 j₁' j₁).2.2 hq.1.1.1.1.2)
      have hY := (hR1.2.2.2.2.2.1 j₁' j₁).1 hq.1.1.1.1.2
      have hL := hR1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
      have hc_ne : R₁.cY j₁' j₁ (f1PhaseToContact q) ≠ 0 := by
        have h1 := hL.2.2 j₁' j₁ j₁' _ hY (hAR1.2.2.2.2.1 j₁' j₁ hY)
        rw [hL.2.1 j₁' _ ((hAR1.2.1 j₁' j₁).2 hY)] at h1; exact right_ne_zero_of_mul_eq_one h1
      rw [← hEq_symp]; exact s34r_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc_ne) hSec)
    exact ⟨hq.1.1.1.1.2, hq.1.1.1.1.1.1.2.1, hP_eq ▸ hq.1.2.1.1.1.1.1.2.1,
      hq.1.1.1.1.1.1.2.2.1, hP_eq ▸ hq.1.2.1.1.1.1.1.2.2.1,
      (hRbar1.1.2.2.1 i₁' i₁ i₁').2.2.1 hq.1.1.2, hEq_symp.symm ▸ hq.1.2.1.1.1.1.1.2.2.2⟩
  -- Define normalized unitaries `U₁, U₂, Q` on `U_b1'` and verify `g5IsNormalizedUnitary U_b1'`!
  let U₁ : F1ZSym := f1ZProd 0 0
    (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')))
    (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i₁' i₁ j₁' j₁)) (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')))
  let U₂ : F1ZSym := f1ZProd 0 0
    (f1ZProd 0 0 (O_p.phiOp b₁' b₁ P) (f1ZProd 0 0 (O_p.COp b₁' b₁ b₂) (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂))))
    (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
  let Q_un : F1ZSym := O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)))
  have hU_mono := hTools.1.1; have hU_adj := hTools.1.2.1
  have hU_prod := hTools.1.2.2.1; have hU_map := hTools.1.2.2.2.1
  have hC1_u : g5IsNormalizedUnitary U_a1 (Obar_p.COp a₁ a₂ a₁') :=
    hU_mono _ _ _ hUa1_oc.1 hUa1_oc.2 (fun _ h => h.1.1.1) (hObar.1.2.2.2.2.2.2.2.1 a₁ a₂ a₁')
  have hJC1_u : g5IsNormalizedUnitary U_b1 (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')) := by
    rw [← hComp1_kF i₁]
    exact hU_map _ _ _ _ _ _ _ (hComp1_kOp i₁ j₁) hUa1_oc.1 hUa1_oc.2 (fun _ h => h.1.1.2)
      hUb1_oc.1 hUb1_oc.2 (fun _ h => h.1.1.1.1.1) (fun _ h => h.1.2) hC1_u
  have hU1_f1 : g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁'))) :=
    hU_map _ _ _ _ _ _ _ (hOp.2.1 b₁' b₁) hUb1_oc.1 hUb1_oc.2 (fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2)
      hUb1'_oc.1 hUb1'_oc.2 (fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1) (fun _ h => h.1.2) hJC1_u
  have hT1_u : g5IsNormalizedUnitary U_b1' (comp₁.TOp i₁' i₁ j₁' j₁) :=
    hU_mono _ _ _ hUb1'_oc.1 hUb1'_oc.2 hUb1'_dov (hComp1_TOp i₁' i₁ j₁' j₁)
  have hC1'_u : g5IsNormalizedUnitary U_b1' (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')) :=
    hU_map _ _ _ _ _ _ _ (hComp1_kOp i₁' j₁') hUa1'_o hUa1'_c hUa1'_subR
      hUb1'_oc.1 hUb1'_oc.2 (fun _ h => h.1.1.1.1.1.1) (fun _ h => h.1.1.2) (hRbar1.1.2.2.2.2.2.2.2.1 i₁' i₁ i₁')
  have hU1_u : g5IsNormalizedUnitary U_b1' U₁ := hU_prod _ _ _ hU1_f1 (hU_prod _ _ _ (hU_adj _ _ hT1_u) hC1'_u)
  have hPhiP_u : g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₁ P) :=
    hU_map _ _ _ _ _ _ _ (hOp.2.1 b₁' b₁) hUb1_oc.1 hUb1_oc.2 (fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2)
      hUb1'_oc.1 hUb1'_oc.2 (fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1) (fun _ h => h.1.2)
      (hU_mono _ _ _ hUb1_oc.1 hUb1_oc.2 (fun _ h => h.1.1.1.2) hP_u)
  have hCOp1_u : g5IsNormalizedUnitary U_b1' (O_p.COp b₁' b₁ b₂) :=
    hU_mono _ _ _ hUb1'_oc.1 hUb1'_oc.2 (fun _ h => h.1.1.1.2.1) (hOp.1.2.2.2.2.2.2.2.1 b₁' b₁ b₂)
  have hCOp2_u : g5IsNormalizedUnitary U_b1' (O_p.COp b₁' b₂' b₂) :=
    hU_mono _ _ _ hUb1'_oc.1 hUb1'_oc.2 (fun _ h => h.1.1.1.2.2) (hOp.1.2.2.2.2.2.2.2.1 b₁' b₂' b₂)
  have hT2_u : g5IsNormalizedUnitary U_b2' (comp₂.TOp i₂' i₂ j₂' j₂) :=
    hU_mono _ _ _ hUb2'_oc.1 hUb2'_oc.2 hUb2'_dov (hComp2_TOp i₂' i₂ j₂' j₂)
  have hC2'_u : g5IsNormalizedUnitary U_b2' (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')) :=
    hU_map _ _ _ _ _ _ _ (hComp2_kOp i₂' j₂') hUa2'_o hUa2'_c (fun _ h => h.1.2)
      hUb2'_oc.1 hUb2'_oc.2 (fun _ h => h.1.1.1.1) (fun _ h => h.1.2)
      (hU_mono _ _ _ hUa2'_o hUa2'_c (fun _ h => h.1.1) (hObar.1.2.2.2.2.2.2.2.1 a₂' a₂ a₁'))
  have hU2_rhs : g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₂'
      (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')))) :=
    hU_map _ _ _ _ _ _ _ (hOp.2.1 b₁' b₂') hUb2'_oc.1 hUb2'_oc.2 (fun _ h => (href2.1 j₂').2.2 ((hR2.1.2.1 j₂' j₂).2.2 h.1.1.2))
      hUb1'_oc.1 hUb1'_oc.2 (fun _ h => (hOp.1.2.2.1 b₁' b₂' b₂).2.2.1 h.1.1.1.2.2) (fun _ h => h.2)
      (hU_prod _ _ _ (hU_adj _ _ hT2_u) hC2'_u)
  have hU2_u : g5IsNormalizedUnitary U_b1' U₂ :=
    hU_prod _ _ _ (hU_prod _ _ _ hPhiP_u (hU_prod _ _ _ hCOp1_u (hU_adj _ _ hCOp2_u))) hU2_rhs
  have hQ_u : g5IsNormalizedUnitary U_b1' Q_un := by
    have hCa2 : g5IsNormalizedUnitary U_a2 (Obar_p.COp a₂ a₁' a₂) :=
      hU_mono _ _ _ hUa2_oc.1 hUa2_oc.2 (fun _ h => h.1.1.1) (hObar.1.2.2.2.2.2.2.2.1 a₂ a₁' a₂)
    have hPa1 : g5IsNormalizedUnitary U_a1 (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)) :=
      hU_map _ _ _ _ _ _ _ (hObar.2.1 a₁ a₂) hUa2_oc.1 hUa2_oc.2 (fun _ h => (hObar.1.2.1 a₂ a₁').2.2 h.1.2)
        hUa1_oc.1 hUa1_oc.2 (fun _ h => h.1.2) (fun _ h => h.2) hCa2
    have hJb1 : g5IsNormalizedUnitary U_b1 (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂))) := by
      rw [← hComp1_kF i₁]
      exact hU_map _ _ _ _ _ _ _ (hComp1_kOp i₁ j₁) hUa1_oc.1 hUa1_oc.2 (fun _ h => h.1.1.2)
        hUb1_oc.1 hUb1_oc.2 (fun _ h => h.1.1.1.1.1) (fun _ h => h.1.2) hPa1
    exact hU_map _ _ _ _ _ _ _ (hOp.2.1 b₁' b₁) hUb1_oc.1 hUb1_oc.2 (fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2)
      hUb1'_oc.1 hUb1'_oc.2 (fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1) (fun _ h => h.1.2) hJb1
  -- Build sheaf-local operator morphism `(psi_op, Φ)` from `U_a1'` to `U_b1'` via 3 compositions!
  let psi_op : F1ZSym → F1ZSym := fun A => O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₁' A)))
  let Φ₁ : F1PhasePt → F1PhasePt := f1ContactSymplect (Obar_p.phiY a₂ a₁') (Obar_p.cY a₂ a₁')
  let Φ₂ : F1PhasePt → F1PhasePt := f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
  let Φ₃ : F1PhasePt → F1PhasePt := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
  let Φ₄ : F1PhasePt → F1PhasePt := f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)
  let Φ : F1PhasePt → F1PhasePt := fun q => Φ₁ (Φ₂ (Φ₃ (Φ₄ q)))
  have hSl_comp := hB2a.2.2.2.2.1
  have hSl_12 : f1IsSheafLocalOpMap U_a1' U_a1 (fun A => Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₁' A)) (fun q => Φ₁ (Φ₂ q)) :=
    hSl_comp U_a1' U_a2 U_a1 _ _ Φ₁ Φ₂ hUa2_oc.1 hUa2_oc.2 (hSy_a2_a1'.1.mono fun _ h => h.1.2)
      (fun q hq => hSy_a2_a1'.2 q hq.1.2) (fun _ h => h.2)
      (s34r_sheafOp_mono (hObar.2.1 a₂ a₁') hUa1'_subO (fun _ h => h.1.2))
      (s34r_sheafOp_mono (hObar.2.1 a₁ a₂) (fun _ h => (hObar.1.2.1 a₂ a₁').2.2 h.1.2) (fun _ h => h.1.2))
  have hSl_123 : f1IsSheafLocalOpMap U_a1' U_b1 (fun A => JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₁' A)))
      (fun q => Φ₁ (Φ₂ (Φ₃ q))) := by
    rw [← hComp1_kF i₁]
    exact hSl_comp U_a1' U_a1 U_b1 _ _ (fun q => Φ₁ (Φ₂ q)) Φ₃ hUa1_oc.1 hUa1_oc.2
      ((hSy_a2_a1'.1.mono fun _ h => h.1.2).comp (hSy_a1_a2.1.mono fun _ h => h.1.2) (fun _ h => h.2))
      (fun q hq c hc => by dsimp only [Φ₁, Φ₂]; rw [hSy_a1_a2.2 q hq.1.2 c hc, hSy_a2_a1'.2 _ hq.2.1.2 c hc])
      (fun _ h => h.1.2) hSl_12
      (s34r_sheafOp_mono (hComp1_kOp i₁ j₁) (fun _ h => h.1.1.2) (fun _ h => h.1.1.1.1.1))
  have hΦ123_cont : ContinuousOn (fun q => Φ₁ (Φ₂ (Φ₃ q))) U_b1 :=
    ((hSy_a2_a1'.1.mono fun _ h => h.1.2).comp (hSy_a1_a2.1.mono fun _ h => h.1.2) (fun _ h => h.2)).comp
      (hD1p.2.2.1.mono fun _ h => h.1.1.1.1) (fun _ h => h.1.2)
  have hΦ123_conic : ∀ q ∈ U_b1, ∀ c : ℂ, c ≠ 0 →
      Φ₁ (Φ₂ (Φ₃ (q.1, c • q.2))) = ((Φ₁ (Φ₂ (Φ₃ q))).1, c • (Φ₁ (Φ₂ (Φ₃ q))).2) := fun q hq c hc => by
    dsimp only [Φ₁, Φ₂, Φ₃]
    rw [hD1p.2.2.2 q hq.1.1.1.1.1 c hc, hSy_a1_a2.2 _ hq.1.2.1.2 c hc, hSy_a2_a1'.2 _ hq.1.2.2.1.2 c hc]
  have hSl_psi : f1IsSheafLocalOpMap U_a1' U_b1' psi_op Φ :=
    hSl_comp U_a1' U_b1 U_b1' _ _ (fun q => Φ₁ (Φ₂ (Φ₃ q))) Φ₄ hUb1_oc.1 hUb1_oc.2 hΦ123_cont hΦ123_conic
      (fun _ h => h.1.2) hSl_123
      (s34r_sheafOp_mono (hOp.2.1 b₁' b₁) (fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2)
        (fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1))
  have hΦ_cont : ContinuousOn Φ U_b1' :=
    hΦ123_cont.comp (hSy_b1'_b1.1.mono fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1) (fun _ h => h.1.2)
  have hΦ_conic : ∀ q ∈ U_b1', ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2) := fun q hq c hc => by
    dsimp only [Φ, Φ₄]; rw [hSy_b1'_b1.2 q ((hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 hq.1.1.1.2.1) c hc, hΦ123_conic _ hq.1.2 c hc]
  have hΦ_maps : Set.MapsTo Φ U_b1' U_a1' := fun q hq => hq.1.2.1.2.2.2
  -- Step 2: Shrink ONE master open angular neighborhood `V_t0 ∋ qb1'` (`⊆ P₁.target`)!
  let ψ_b1 := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₁)
  let ψ_b2 := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂)
  let ψ_b2' := s34r_p1Vec (O_p.modPatch b₁') (O_p.modPatch b₂')
  let ψ_a1 := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₁)
  let ψ_a2 := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂)
  let ψ_a2' := s34r_p1Vec (Obar_p.modPatch a₁') (Obar_p.modPatch a₂')
  have hC_b1 := s34r_p1p1Same_coord hP_b1'_b1; have hC_b2 := s34r_p1p1Same_coord hP_b1'_b2
  have hC_b2' := s34r_p1p1Same_coord hP_b1'_b2'; have hC_a1 := s34r_p1p1Same_coord hP_a1'_a1
  have hC_a2 := s34r_p1p1Same_coord hP_a1'_a2; have hC_a2' := s34r_p1p1Same_coord hP_a1'_a2'
  have hψ_b1_0 : ψ_b1 qb1' = qb1 := by dsimp only [ψ_b1, s34r_p1Vec]; rw [hC_b1.2.2]; exact s34r_vec2_eta qb1
  have hψ_b2_0 : ψ_b2 qb1' = qb2 := by dsimp only [ψ_b2, s34r_p1Vec]; rw [hC_b2.2.2]; exact s34r_vec2_eta qb2
  have hψ_b2'_0 : ψ_b2' qb1' = qb2' := by dsimp only [ψ_b2', s34r_p1Vec]; rw [hC_b2'.2.2]; exact s34r_vec2_eta qb2'
  have hψ_a1_0 : ψ_a1 qa1' = qa1 := by dsimp only [ψ_a1, s34r_p1Vec]; rw [hC_a1.2.2]; exact s34r_vec2_eta qa1
  have hψ_a2_0 : ψ_a2 qa1' = qa2 := by dsimp only [ψ_a2, s34r_p1Vec]; rw [hC_a2.2.2]; exact s34r_vec2_eta qa2
  have hψ_a2'_0 : ψ_a2' qa1' = qa2' := by dsimp only [ψ_a2', s34r_p1Vec]; rw [hC_a2'.2.2]; exact s34r_vec2_eta qa2'
  have hCont_b1 : ContinuousAt ψ_b1 qb1' := s34r_p1Vec_contAt _ _ qb1' hC_b1.1 hC_b1.2.1
  have hCont_b2 : ContinuousAt ψ_b2 qb1' := s34r_p1Vec_contAt _ _ qb1' hC_b2.1 hC_b2.2.1
  have hCont_b2' : ContinuousAt ψ_b2' qb1' := s34r_p1Vec_contAt _ _ qb1' hC_b2'.1 hC_b2'.2.1
  have hCont_ang : ContinuousAt P₁.angle qb1' := (P₁.spec.2.2.2.2.2.1 qb1' hq1_P1).continuousAt
  have hCont_a1 : ContinuousAt (fun q => ψ_a1 (P₁.angle q)) qb1' := (s34r_p1Vec_contAt _ _ qa1' hC_a1.1 hC_a1.2.1).comp hCont_ang
  have hCont_a2 : ContinuousAt (fun q => ψ_a2 (P₁.angle q)) qb1' := (s34r_p1Vec_contAt _ _ qa1' hC_a2.1 hC_a2.2.1).comp hCont_ang
  have hCont_a2' : ContinuousAt (fun q => ψ_a2' (P₁.angle q)) qb1' := (s34r_p1Vec_contAt _ _ qa1' hC_a2'.1 hC_a2'.2.1).comp hCont_ang
  -- Conic sky lifts via `hTools.2.2.2.1` (`shrink_open_conic`) for all 8 charts!
  obtain ⟨Vb1'_L, hVb1'_Lo, hqb1'_L, hLb1'_0⟩ := hTools.2.2.2.1 O_p hOp hModOp b₁' qb1' U_b1' hUb1'_oc.1 hUb1'_oc.2
    (fun _ h => (hOp.1.2.1 b₁' b₁).2.2 ((hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1)) hDom_b1'_O hzb1'_mem
  obtain ⟨Vb1_L, hVb1_Lo, hqb1_L, hLb1_0⟩ := hTools.2.2.2.1 O_p hOp hModOp b₁ qb1 U_b1 hUb1_oc.1 hUb1_oc.2
    (fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2) hDom_b1_O hzb1_mem
  obtain ⟨Vb2_L, hVb2_Lo, hqb2_L, hLb2_0⟩ := hTools.2.2.2.1 O_p hOp hModOp b₂ qb2 U_b2 hUb2_oc.1 hUb2_oc.2
    (fun _ h => (href2.1 j₂).2.2 h.1.1.1) hDom_b2_O hzb2_mem
  obtain ⟨Vb2'_L, hVb2'_Lo, hqb2'_L, hLb2'_0⟩ := hTools.2.2.2.1 O_p hOp hModOp b₂' qb2' U_b2' hUb2'_oc.1 hUb2'_oc.2
    (fun _ h => (href2.1 j₂').2.2 ((hR2.1.2.1 j₂' j₂).2.2 h.1.1.2)) hDom_b2'_O hzb2'_mem
  obtain ⟨Va1'_L, hVa1'_Lo, hqa1'_L, hLa1'_0⟩ := hTools.2.2.2.1 Obar_p hObar hModObar a₁' qa1' U_a1' hUa1'_o hUa1'_c hUa1'_subO hDom_a1'_O hza1'_mem
  obtain ⟨Va1_L, hVa1_Lo, hqa1_L, hLa1_0⟩ := hTools.2.2.2.1 Obar_p hObar hModObar a₁ qa1 U_a1 hUa1_oc.1 hUa1_oc.2
    (fun _ h => (hObar.1.2.1 a₁ a₂).2.2 h.1.2) hDom_a1_O hza1_mem
  obtain ⟨Va2_L, hVa2_Lo, hqa2_L, hLa2_0⟩ := hTools.2.2.2.1 Obar_p hObar hModObar a₂ qa2 U_a2 hUa2_oc.1 hUa2_oc.2
    (fun _ h => (hObar.1.2.1 a₂ a₁').2.2 h.1.2) hDom_a2_O hza2_mem
  obtain ⟨Va2'_L, hVa2'_Lo, hqa2'_L, hLa2'_0⟩ := hTools.2.2.2.1 Obar_p hObar hModObar a₂' qa2' U_a2' hUa2'_o hUa2'_c
    (fun _ h => (hCref2.1 i₂').2.1 h.1.2) hDom_a2'_O hza2'_mem
  -- Pull back ALL open conditions (refinement `modDom`, `W_tgt`, `W_src`, `P₁.target`, `P₂.target`, pairwise overlaps, lifts) to `qb1'`!
  have hConeMem : ∀ {W : Set ((ℂ × ℂ) × ℂ)} {q : H3ModQ}, IsOpen W →
      (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      ((q 0, q 1), (1 : ℂ)) ∈ W → ∀ᶠ w in 𝓝 q, ∀ t : ℂ, t ≠ 0 → ((w 0, w 1), t) ∈ W := by
    intro W q hWo hWc hq1
    have hC : ContinuousAt (fun w : H3ModQ => ((w 0, w 1), (1 : ℂ))) q :=
      ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt).prodMk continuousAt_const
    exact (hC.eventually (hWo.mem_nhds hq1)).mono fun w hw t ht => by simpa [mul_one] using (hWc _ hw).2 t ht
  have hWt_1 : ((qb1 0, qb1 1), (1 : ℂ)) ∈ W_tgt := by
    simpa [qb1, inv_mul_cancel₀ hpt0_ne] using (hWt_oc.2 pt₀ hpt₀).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  have hWs_1 : ((qa2 0, qa2 1), (1 : ℂ)) ∈ W_src := by
    simpa [inv_mul_cancel₀ hpt0_ne] using (hWs_oc.2 _ hqa2_Ws).2 pt₀.2⁻¹ (inv_ne_zero hpt0_ne)
  -- Helper for `opModDomOv` neighborhoods pulled back to `qb1'`.
  have hOvEv : ∀ {κ : Type} {O0 : IndependentOperatorTuple κ} (hO0 : IsIndependentOperatorObjectV2 Lam O0)
      (hM0 : OpIsLocallyStandardModuleAtV2 O0 0) (c1 c2 : κ) (q0 : H3ModQ) (f : H3ModQ → H3ModQ),
      ContinuousAt f qb1' → f qb1' = q0 →
      ((O0.modPatch c1).1 ≠ (O0.modPatch c2).1 → q0 0 ≠ 0) →
      ((O0.modPatch c1).2 ≠ (O0.modPatch c2).2 → q0 1 ≠ 0) →
      ((q0 0, q0 1), (1 : ℂ)) ∈ O0.modDom 0 c1 →
      (p1p1Coord (O0.modPatch c1) (O0.modPatch c2) (q0 0, q0 1), (1 : ℂ)) ∈ O0.modDom 0 c2 →
      ∀ᶠ w in 𝓝 qb1', ∀ t : ℂ, t ≠ 0 → ((f w 0, f w 1), t) ∈ opModDomOv O0 0 c1 c2 := by
    intro κ O0 hO0 hM0 c1 c2 q0 f hf hfq h1 h2 hc1 hc2
    obtain ⟨V, hVo, hq0V, hVov⟩ := hTools.2.2.2.2.1 O0 hO0 hM0 c1 c2 q0 h1 h2 hc1 hc2
    exact (hf.eventually (hVo.mem_nhds (hfq.symm ▸ hq0V))).mono fun w hw => hVov (f w) hw
  have hC_b1_b2 := s34r_p1p1Same_coord hP_b1_b2; have hC_b2'_b2 := s34r_p1p1Same_coord hP_b2'_b2
  have hC_b1_b1' := s34r_p1p1Same_coord hP_b1_b1'; have hC_a1_a2 := s34r_p1p1Same_coord hP_a1_a2
  have hC_a1_a1' := s34r_p1p1Same_coord hP_a1_a1'; have hC_a2_a1' := s34r_p1p1Same_coord hP_a2_a1'
  have hC_a2'_a2 := s34r_p1p1Same_coord hP_a2'_a2; have hC_a2'_a1' := s34r_p1p1Same_coord hP_a2'_a1'
  have hC_a2_a1 := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_a1_a2)
  have hC_b2_b1 := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_b1_b2)
  have hC_b2_b1' := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_b1'_b2)
  have hC_b2'_b1' := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_b1'_b2')
  have hC_b2_b2' := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_b2'_b2)
  have hC_a2_a2' := s34r_p1p1Same_coord (s34r_p1p1Same_symm hP_a2'_a2)
  -- Collect all finitely many open-neighborhood conditions at `qb1'` into `V_t0`!
  have hEv_all : ∀ᶠ w in 𝓝 qb1',
      (w ∈ P₁.target ∧ ψ_b2' w ∈ P₂.target ∧ w ∈ Vb1'_L ∧ ψ_b1 w ∈ Vb1_L ∧ ψ_b2 w ∈ Vb2_L ∧ ψ_b2' w ∈ Vb2'_L ∧
        P₁.angle w ∈ Va1'_L ∧ ψ_a1 (P₁.angle w) ∈ Va1_L ∧ ψ_a2 (P₁.angle w) ∈ Va2_L ∧ ψ_a2' (P₁.angle w) ∈ Va2'_L) ∧
      (∀ t : ℂ, t ≠ 0 →
        ((w 0, w 1), t) ∈ R₁.modDom 0 j₁' ∧ ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ R₁.modDom 0 j₁ ∧
        ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ R₂.modDom 0 j₂ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ R₂.modDom 0 j₂' ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ Rbar₁.modDom 0 i₁' ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ Rbar₁.modDom 0 i₁ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂ ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂' ∧
        ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ W_tgt ∧ ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ W_src) ∧
      (∀ t : ℂ, t ≠ 0 →
        ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₁ ∧ ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ opModDomOv O_p 0 b₁ b₁' ∧
        ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₂ ∧ ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₂' ∧
        ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ opModDomOv O_p 0 b₁ b₂ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv O_p 0 b₂' b₂ ∧
        ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₁ ∧ ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₁' ∧
        ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv O_p 0 b₂' b₁' ∧ ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₂') ∧
      (∀ t : ℂ, t ≠ 0 →
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₁ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₂ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₂' ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₁ a₂ ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₁ a₁' ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₁' ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₁ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₂' ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂' a₂ ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂' a₁' ∧
        ((w 0, w 1), t) ∈ opModDomOv R₁ 0 j₁' j₁ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv R₂ 0 j₂' j₂ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Rbar₁ 0 i₁' i₁ ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Rbar₁ 0 i₁ i₁' ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Rbar₂ 0 i₂' i₂ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Rbar₂ 0 i₂ i₂') := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hq1_P1)
        (Filter.Eventually.and (hCont_b2'.eventually (Metric.isOpen_ball.mem_nhds (hψ_b2'_0.symm ▸ hq2_P2)))
        (Filter.Eventually.and (hVb1'_Lo.mem_nhds hqb1'_L)
        (Filter.Eventually.and (hCont_b1.eventually (hVb1_Lo.mem_nhds (hψ_b1_0.symm ▸ hqb1_L)))
        (Filter.Eventually.and (hCont_b2.eventually (hVb2_Lo.mem_nhds (hψ_b2_0.symm ▸ hqb2_L)))
        (Filter.Eventually.and (hCont_b2'.eventually (hVb2'_Lo.mem_nhds (hψ_b2'_0.symm ▸ hqb2'_L)))
        (Filter.Eventually.and (hCont_ang.eventually (hVa1'_Lo.mem_nhds hqa1'_L))
        (Filter.Eventually.and (hCont_a1.eventually (hVa1_Lo.mem_nhds (by dsimp only; rw [hψ_a1_0]; exact hqa1_L)))
        (Filter.Eventually.and (hCont_a2.eventually (hVa2_Lo.mem_nhds (by dsimp only; rw [hψ_a2_0]; exact hqa2_L)))
          (hCont_a2'.eventually (hVa2'_Lo.mem_nhds (by dsimp only; rw [hψ_a2'_0]; exact hqa2'_L)))))))))))
    · filter_upwards [hConeMem (hModR1.1 j₁').1 (hModR1.1 j₁').2 hDom_b1'_R1,
        hCont_b1.eventually (hConeMem (hModR1.1 j₁).1 (hModR1.1 j₁).2 (hψ_b1_0.symm ▸ hDom_b1_R1)),
        hCont_b2.eventually (hConeMem (hModR2.1 j₂).1 (hModR2.1 j₂).2 (hψ_b2_0.symm ▸ hDom_b2_R2)),
        hCont_b2'.eventually (hConeMem (hModR2.1 j₂').1 (hModR2.1 j₂').2 (hψ_b2'_0.symm ▸ hDom_b2'_R2)),
        hCont_ang.eventually (hConeMem (hModRbar1.1 i₁').1 (hModRbar1.1 i₁').2 hDom_a1'_Rb1),
        hCont_a1.eventually (hConeMem (hModRbar1.1 i₁).1 (hModRbar1.1 i₁).2 (by dsimp only; rw [hψ_a1_0]; exact hDom_a1_Rb1)),
        hCont_a2.eventually (hConeMem (hModRbar2.1 i₂).1 (hModRbar2.1 i₂).2 (by dsimp only; rw [hψ_a2_0]; exact hDom_a2_Rb2)),
        hCont_a2'.eventually (hConeMem (hModRbar2.1 i₂').1 (hModRbar2.1 i₂').2 (by dsimp only; rw [hψ_a2'_0]; exact hDom_a2'_Rb2)),
        hCont_b1.eventually (hConeMem hWt_oc.1 hWt_oc.2 (hψ_b1_0.symm ▸ hWt_1)),
        hCont_a2.eventually (hConeMem hWs_oc.1 hWs_oc.2 (by dsimp only; rw [hψ_a2_0]; exact hWs_1))] with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t ht
      exact ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht, h5 t ht, h6 t ht, h7 t ht, h8 t ht, h9 t ht, h10 t ht⟩
    · filter_upwards [
        hOvEv hOp hModOp b₁' b₁ qb1' id continuousAt_id rfl hC_b1.1 hC_b1.2.1 hDom_b1'_O (hC_b1.2.2.symm ▸ hDom_b1_O),
        hOvEv hOp hModOp b₁ b₁' qb1 ψ_b1 hCont_b1 hψ_b1_0 hC_b1_b1'.1 hC_b1_b1'.2.1 hDom_b1_O (hC_b1_b1'.2.2.symm ▸ hDom_b1'_O),
        hOvEv hOp hModOp b₁' b₂ qb1' id continuousAt_id rfl hC_b2.1 hC_b2.2.1 hDom_b1'_O (hC_b2.2.2.symm ▸ hDom_b2_O),
        hOvEv hOp hModOp b₁' b₂' qb1' id continuousAt_id rfl hC_b2'.1 hC_b2'.2.1 hDom_b1'_O (hC_b2'.2.2.symm ▸ hDom_b2'_O),
        hOvEv hOp hModOp b₁ b₂ qb1 ψ_b1 hCont_b1 hψ_b1_0 hC_b1_b2.1 hC_b1_b2.2.1 hDom_b1_O (hC_b1_b2.2.2.symm ▸ hDom_b2_O),
        hOvEv hOp hModOp b₂' b₂ qb2' ψ_b2' hCont_b2' hψ_b2'_0 hC_b2'_b2.1 hC_b2'_b2.2.1 hDom_b2'_O (hC_b2'_b2.2.2.symm ▸ hDom_b2_O),
        hOvEv hOp hModOp b₂ b₁ qb2 ψ_b2 hCont_b2 hψ_b2_0 hC_b2_b1.1 hC_b2_b1.2.1 hDom_b2_O (hC_b2_b1.2.2.symm ▸ hDom_b1_O),
        hOvEv hOp hModOp b₂ b₁' qb2 ψ_b2 hCont_b2 hψ_b2_0 hC_b2_b1'.1 hC_b2_b1'.2.1 hDom_b2_O (hC_b2_b1'.2.2.symm ▸ hDom_b1'_O),
        hOvEv hOp hModOp b₂' b₁' qb2' ψ_b2' hCont_b2' hψ_b2'_0 hC_b2'_b1'.1 hC_b2'_b1'.2.1 hDom_b2'_O (hC_b2'_b1'.2.2.symm ▸ hDom_b1'_O),
        hOvEv hOp hModOp b₂ b₂' qb2 ψ_b2 hCont_b2 hψ_b2_0 hC_b2_b2'.1 hC_b2_b2'.2.1 hDom_b2_O (hC_b2_b2'.2.2.symm ▸ hDom_b2'_O)]
        with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t ht
      exact ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht, h5 t ht, h6 t ht, h7 t ht, h8 t ht, h9 t ht, h10 t ht⟩
    · filter_upwards [
        hOvEv hObar hModObar a₁' a₁ qa1' P₁.angle hCont_ang rfl hC_a1.1 hC_a1.2.1 hDom_a1'_O (hC_a1.2.2.symm ▸ hDom_a1_O),
        hOvEv hObar hModObar a₁' a₂ qa1' P₁.angle hCont_ang rfl hC_a2.1 hC_a2.2.1 hDom_a1'_O (hC_a2.2.2.symm ▸ hDom_a2_O),
        hOvEv hObar hModObar a₁' a₂' qa1' P₁.angle hCont_ang rfl hC_a2'.1 hC_a2'.2.1 hDom_a1'_O (hC_a2'.2.2.symm ▸ hDom_a2'_O),
        hOvEv hObar hModObar a₁ a₂ qa1 (fun w => ψ_a1 (P₁.angle w)) hCont_a1 hψ_a1_0 hC_a1_a2.1 hC_a1_a2.2.1 hDom_a1_O (hC_a1_a2.2.2.symm ▸ hDom_a2_O),
        hOvEv hObar hModObar a₁ a₁' qa1 (fun w => ψ_a1 (P₁.angle w)) hCont_a1 hψ_a1_0 hC_a1_a1'.1 hC_a1_a1'.2.1 hDom_a1_O (hC_a1_a1'.2.2.symm ▸ hDom_a1'_O),
        hOvEv hObar hModObar a₂ a₁' qa2 (fun w => ψ_a2 (P₁.angle w)) hCont_a2 hψ_a2_0 hC_a2_a1'.1 hC_a2_a1'.2.1 hDom_a2_O (hC_a2_a1'.2.2.symm ▸ hDom_a1'_O),
        hOvEv hObar hModObar a₂ a₁ qa2 (fun w => ψ_a2 (P₁.angle w)) hCont_a2 hψ_a2_0 hC_a2_a1.1 hC_a2_a1.2.1 hDom_a2_O (hC_a2_a1.2.2.symm ▸ hDom_a1_O),
        hOvEv hObar hModObar a₂ a₂' qa2 (fun w => ψ_a2 (P₁.angle w)) hCont_a2 hψ_a2_0 hC_a2_a2'.1 hC_a2_a2'.2.1 hDom_a2_O (hC_a2_a2'.2.2.symm ▸ hDom_a2'_O),
        hOvEv hObar hModObar a₂' a₂ qa2' (fun w => ψ_a2' (P₁.angle w)) hCont_a2' hψ_a2'_0 hC_a2'_a2.1 hC_a2'_a2.2.1 hDom_a2'_O (hC_a2'_a2.2.2.symm ▸ hDom_a2_O),
        hOvEv hObar hModObar a₂' a₁' qa2' (fun w => ψ_a2' (P₁.angle w)) hCont_a2' hψ_a2'_0 hC_a2'_a1'.1 hC_a2'_a1'.2.1 hDom_a2'_O (hC_a2'_a1'.2.2.symm ▸ hDom_a1'_O),
        hOvEv hR1 hModR1 j₁' j₁ qb1' id continuousAt_id rfl (by rw [hMP_b1', hMP_b1]; exact hC_b1.1) (by rw [hMP_b1', hMP_b1]; exact hC_b1.2.1)
          hDom_b1'_R1 (by rw [hMP_b1', hMP_b1, hC_b1.2.2]; exact hDom_b1_R1),
        hOvEv hR2 hModR2 j₂' j₂ qb2' ψ_b2' hCont_b2' hψ_b2'_0 (by rw [hMP_b2', hMP_b2]; exact hC_b2'_b2.1) (by rw [hMP_b2', hMP_b2]; exact hC_b2'_b2.2.1)
          hDom_b2'_R2 (by rw [hMP_b2', hMP_b2, hC_b2'_b2.2.2]; exact hDom_b2_R2),
        hOvEv hRbar1 hModRbar1 i₁' i₁ qa1' P₁.angle hCont_ang rfl (by rw [hMP_a1', hMP_a1]; exact hC_a1.1) (by rw [hMP_a1', hMP_a1]; exact hC_a1.2.1)
          hDom_a1'_Rb1 (by rw [hMP_a1', hMP_a1, hC_a1.2.2]; exact hDom_a1_Rb1),
        hOvEv hRbar1 hModRbar1 i₁ i₁' qa1 (fun w => ψ_a1 (P₁.angle w)) hCont_a1 hψ_a1_0 (by rw [hMP_a1, hMP_a1']; exact hC_a1_a1'.1) (by rw [hMP_a1, hMP_a1']; exact hC_a1_a1'.2.1)
          hDom_a1_Rb1 (by rw [hMP_a1, hMP_a1', hC_a1_a1'.2.2]; exact hDom_a1'_Rb1),
        hOvEv hRbar2 hModRbar2 i₂' i₂ qa2' (fun w => ψ_a2' (P₁.angle w)) hCont_a2' hψ_a2'_0 (by rw [hMP_a2', hMP_a2]; exact hC_a2'_a2.1) (by rw [hMP_a2', hMP_a2]; exact hC_a2'_a2.2.1)
          hDom_a2'_Rb2 (by rw [hMP_a2', hMP_a2, hC_a2'_a2.2.2]; exact hDom_a2_Rb2),
        hOvEv hRbar2 hModRbar2 i₂ i₂' qa2 (fun w => ψ_a2 (P₁.angle w)) hCont_a2 hψ_a2_0 (by rw [hMP_a2, hMP_a2']; exact hC_a2_a2'.1) (by rw [hMP_a2, hMP_a2']; exact hC_a2_a2'.2.1)
          hDom_a2_Rb2 (by rw [hMP_a2, hMP_a2', hC_a2_a2'.2.2]; exact hDom_a2'_Rb2)]
        with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 t ht
      exact ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht, h5 t ht, h6 t ht, h7 t ht, h8 t ht,
        h9 t ht, h10 t ht, h11 t ht, h12 t ht, h13 t ht, h14 t ht, h15 t ht, h16 t ht⟩
  obtain ⟨V_t0, hVt0_sub, hVt0_o, hqb1'_Vt0⟩ := mem_nhds_iff.mp hEv_all
  let V_s0 := P₁.angle '' V_t0
  have hVs0_o : IsOpen V_s0 := by
    have hEq : V_s0 = P₁.source ∩ P₁.angleInv ⁻¹' V_t0 := Set.ext fun q =>
      ⟨fun ⟨w, hw, hqw⟩ => ⟨hqw ▸ (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).1,
        by change P₁.angleInv q ∈ V_t0; rw [← hqw, (P₁.spec.2.2.2.2.2.2.2.1 w (hVt0_sub hw).1.1).2.1]; exact hw⟩,
       fun ⟨hqs, hqt⟩ => ⟨P₁.angleInv q, hqt, (P₁.spec.2.2.2.2.2.2.2.2.1 q hqs).2⟩⟩
    rw [hEq, isOpen_iff_mem_nhds]; intro q ⟨hqs, hqt⟩
    exact Filter.inter_mem (P₁.spec.2.1.mem_nhds hqs)
      ((P₁.spec.2.2.2.2.2.2.1 q hqs).continuousAt.preimage_mem_nhds (hVt0_o.mem_nhds hqt))
  -- Pointwise `AtlasMapsTo` across all 4 chart pairs `(i₁', j₁')`, `(i₁, j₁)`, `(i₂, j₂)`, `(i₂', j₂')` for every `w ∈ V_t0`!
  have hMapV : ∀ w ∈ V_t0,
      AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
        (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (P₁.angle w 0, P₁.angle w 1))
        (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (w 0, w 1)) ∧
      AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
        (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1))
        (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)) ∧
      AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1))
        (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)) ∧
      AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1))
        (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1)) ∧
      P₂.angle (ψ_b2' w) = ψ_a2' (P₁.angle w) := by
    intro w hw
    have hV := hVt0_sub hw
    have hM1' : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
        (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (P₁.angle w 0, P₁.angle w 1))
        (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (w 0, w 1)) := by
      have h := (P₁.spec.2.2.2.2.2.2.2.1 w hV.1.1).2.2; rwa [hBase1] at h
    have hM2'p : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (P₂.angle (ψ_b2' w) 0, P₂.angle (ψ_b2' w) 1))
        (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1)) := by
      have h := (P₂.spec.2.2.2.2.2.2.2.1 (ψ_b2' w) hV.1.2.1).2.2; rwa [hBase2] at h
    have hIn1's := ((hModRbar1.2.1 i₁' _ _).mp (hV.2.1 1 one_ne_zero).2.2.2.2.1).2
    have hIn1't := ((hModR1.2.1 j₁' _ _).mp (hV.2.1 1 one_ne_zero).1).2
    have hIn2't := ((hModR2.2.1 j₂' _ _).mp (hV.2.1 1 one_ne_zero).2.2.2.1).2
    have hIn2'sp : AtlasInChart Rbar₂.OY (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2
        (P₂.angle (ψ_b2' w) 0, P₂.angle (ψ_b2' w) 1)) i₂' :=
      ((hModRbar2.2.1 i₂' _ _).mp (P₂.spec.2.2.2.1
        (show ((P₂.angle (ψ_b2' w) 0, P₂.angle (ψ_b2' w) 1), (1 : ℂ)) ∈ _ from
          ⟨by rw [s34r_vec2_eta]; exact (P₂.spec.2.2.2.2.2.2.2.1 _ hV.1.2.1).1, one_ne_zero⟩)).1.1).2
    have hOv_b1'b2' := (hV.2.2.1 1 one_ne_zero).2.2.2.1
    have hP_2' := (hCrossPt i₁' j₁' i₂' j₂' _ _ _ _
      (by rw [hMP_b1', hMP_b2']; exact s34r_p1p1Same_of_coord hOv_b1'b2'.2.1 hOv_b1'b2'.2.2.1)
      hIn1's hIn1't hIn2'sp hIn2't hM1' hM2'p).1
    have hEq_2' : P₂.angle (ψ_b2' w) = ψ_a2' (P₁.angle w) := by
      have hc := (s34r_p1p1Same_coord hP_2').2.2
      dsimp only [ψ_a2', s34r_p1Vec]; rw [hc]; exact (s34r_vec2_eta _).symm
    have hM2' : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1))
        (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1)) := hEq_2' ▸ hM2'p
    have hOv_b1'b1 := (hV.2.2.1 1 one_ne_zero).1
    have hOv_a1'a1 := (hV.2.2.2 1 one_ne_zero).1
    have hM1 : AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
        (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1))
        (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)) := by
      rcases hM1' with ⟨⟨k, u⟩, hk_s, hu_v, hk_f⟩
      have hQs := hRbar1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (P₁.angle w 0, P₁.angle w 1) (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1)
        (by rw [hMP_a1', hMP_a1]; exact s34r_p1p1Same_of_coord hOv_a1'a1.2.1 hOv_a1'a1.2.2.1)
      have hQt := hSkyAtR1.1 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (w 0, w 1) (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)
        (by rw [hMP_b1', hMP_b1]; exact s34r_p1p1Same_of_coord hOv_b1'b1.2.1 hOv_b1'b1.2.2.1)
      exact ⟨(k, u), s34r_atlas_trans hARb1 (s34r_atlas_symm hARb1 hQs) hk_s, hu_v, s34r_atlas_trans hAR1 hk_f hQt⟩
    have hOv_b2'b2 := (hV.2.2.1 1 one_ne_zero).2.2.2.2.2.1
    have hOv_a2'a2 := (hV.2.2.2 1 one_ne_zero).2.2.2.2.2.2.2.2.1
    have hOv_a1'a2' := (hV.2.2.2 1 one_ne_zero).2.2.1
    have hM2 : AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
        (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1))
        (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)) := by
      rcases hM2' with ⟨⟨k, u⟩, hk_s, hu_v, hk_f⟩
      have hψ2_eq : s34r_p1Vec (O_p.modPatch b₂') (O_p.modPatch b₂) (ψ_b2' w) = ψ_b2 w :=
        s34r_p1Vec_comp _ _ _ w hOv_b1'b2'.2.1 hOv_b1'b2'.2.2.1 hOv_b2'b2.2.1 hOv_b2'b2.2.2.1
      have hψa2_eq : s34r_p1Vec (Obar_p.modPatch a₂') (Obar_p.modPatch a₂) (ψ_a2' (P₁.angle w)) = ψ_a2 (P₁.angle w) :=
        s34r_p1Vec_comp _ _ _ (P₁.angle w) hOv_a1'a2'.2.1 hOv_a1'a2'.2.2.1 hOv_a2'a2.2.1 hOv_a2'a2.2.2.1
      have hQs := hRbar2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1) (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1)
        (by rw [hMP_a2', hMP_a2]; exact hψa2_eq ▸ s34r_p1p1Same_of_coord hOv_a2'a2.2.1 hOv_a2'a2.2.2.1)
      have hQt := hSkyAtR2.1 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1) (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)
        (by rw [hMP_b2', hMP_b2]; exact hψ2_eq ▸ s34r_p1p1Same_of_coord hOv_b2'b2.2.1 hOv_b2'b2.2.2.1)
      exact ⟨(k, u), s34r_atlas_trans hARb2 (s34r_atlas_symm hARb2 hQs) hk_s, hu_v, s34r_atlas_trans hAR2 hk_f hQt⟩
    exact ⟨hM1', hM1, hM2, hM2', hEq_2'⟩
  -- Helper: given any open `V2 ⊆ V_t0`, construct the 8 matched angular charts and all `OpModDomLiftsInto` / `OpModOvPair` / `OpCompModBiPair`!
  let liftRes := fun {κ : Type} {O0 : IndependentOperatorTuple κ} {i0 : κ} {U0 : Set F1PhasePt} {V0 V : Set H3ModQ}
      (hL : OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V0)) (hVo : IsOpen V) (hSub : V ⊆ V0) =>
    show OpModDomLiftsInto O0 0 i0 U0 (h1SymbolCone V) from
      ⟨hL.1, hL.2.1, hL.2.2.1, s34r_h1SymbolCone_open hVo, s34r_h1SymbolCone_conic,
       fun pt hpt => hL.2.2.2.2.2.1 ⟨hSub hpt.1, hpt.2⟩,
       fun pt hpt => hL.2.2.2.2.2.2 pt ⟨hSub hpt.1, hpt.2⟩⟩
  -- Step 4: Call `hModRig.1` (`End(ℳ_0) = ℂ`) with `(Obar_p, O_p, a₁', b₁', V_s0, V_t0, qb1', P₁.angle, P₁.angleInv, U_a1', U_b1', Φ, psi_op, L_raw, R_raw, LInv)`!
  have hPhi_sky : ∀ q ∈ V_t0, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, t' ≠ 0 ∧
      Φ (h1SymbolSkyLift O_p 0 b₁' ((q 0, q 1), t)) =
        h1SymbolSkyLift Obar_p 0 a₁' ((P₁.angle q 0, P₁.angle q 1), t') := by
    intro q hq t ht
    have hV := hVt0_sub hq
    have hIn_b1' := ((hModOp.2.1 b₁' _ _).mp (hM1_0.1 j₁' (hV.2.1 t ht).1)).2
    have hIn_b1 := ((hModOp.2.1 b₁ _ _).mp (hM1_0.1 j₁ (hV.2.1 t ht).2.1)).2
    have hIn_a1R := ((hModRbar1.2.1 i₁ _ _).mp (hV.2.1 t ht).2.2.2.2.2.1).2
    have hIn_b1R := ((hModR1.2.1 j₁ _ _).mp (hV.2.1 t ht).2.1).2
    have hIn_a1 := ((hModObar.2.1 a₁ _ _).mp ((hCref1.1 i₁).2.2 (hV.2.1 t ht).2.2.2.2.2.1)).2
    have hIn_a2 := ((hModObar.2.1 a₂ _ _).mp ((hCref2.1 i₂).2.2 (hV.2.1 t ht).2.2.2.2.2.2.1)).2
    have hIn_a1' := ((hModObar.2.1 a₁' _ _).mp ((hCref1.1 i₁').2.2 (hV.2.1 t ht).2.2.2.2.1)).2
    have hOv1 := (hV.2.2.1 t ht).1
    obtain ⟨t1, ht1, hEq1⟩ := s34r_contactSymplect_sky O_p hOp ht (s34r_p1p1Same_of_coord hOv1.2.1 hOv1.2.2.1) hIn_b1' hIn_b1
    have hSk1 := s34r_compPhaseMap_sky Rbar₁ R₁ J_rev₁ hRbar1 hR1 hJrev1_comp ht1
      hIn_a1R hIn_b1R (hVsrc1 _ _ _ i₁ hIn_a1R) (hVtgt1 _ _ _ j₁ hIn_b1R).1 (hMapV q hq).2.1
    have hYb1_eq : atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 (ψ_b1 q 0, ψ_b1 q 1)) b₁ =
        atlasCoord R₁.phiY (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 q 0, ψ_b1 q 1)) j₁ := by
      rw [← hMP_b1]; exact (s34r_atlas_symm hAO ((hQ1_0 _ _ _).2 j₁ hIn_b1R).1).2
    have hYa1_eq : atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁).1 (Obar_p.modPatch a₁).2 (ψ_a1 (P₁.angle q) 0, ψ_a1 (P₁.angle q) 1)) a₁ =
        atlasCoord Rbar₁.phiY (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle q) 0, ψ_a1 (P₁.angle q) 1)) i₁ := by
      rw [← hMP_a1]; exact (s34r_atlas_symm hAObar (hCref1.2.2.2.2.2.2 _ _ _ i₁ hIn_a1R)).2
    have hOv2 := (hV.2.2.2 t ht).2.2.2.1
    have hComp2 := Prod.ext (congrFun (s34r_p1Vec_comp _ _ _ _ (hV.2.2.2 t ht).1.2.1 (hV.2.2.2 t ht).1.2.2.1 hOv2.2.1 hOv2.2.2.1) 0)
      (congrFun (s34r_p1Vec_comp _ _ _ _ (hV.2.2.2 t ht).1.2.1 (hV.2.2.2 t ht).1.2.2.1 hOv2.2.1 hOv2.2.2.1) 1)
    obtain ⟨t2, ht2, hEq2⟩ := s34r_contactSymplect_sky Obar_p hObar (mul_ne_zero hSk1.2.2.2.2.1 ht1)
      (by have h1 := s34r_p1p1Same_of_coord hOv2.2.1 hOv2.2.2.1; dsimp only at h1; rwa [hComp2] at h1) hIn_a1 hIn_a2
    have hOv3 := (hV.2.2.2 t ht).2.2.2.2.2.1
    have hComp3 : p1p1Coord (Obar_p.modPatch a₂) (Obar_p.modPatch a₁') (ψ_a2 (P₁.angle q) 0, ψ_a2 (P₁.angle q) 1) = (P₁.angle q 0, P₁.angle q 1) :=
      Prod.ext (congrFun (s34r_p1Vec_invol (Obar_p.modPatch a₁') (Obar_p.modPatch a₂) (P₁.angle q) (hV.2.2.2 t ht).2.1.2.1 (hV.2.2.2 t ht).2.1.2.2.1) 0) (congrFun (s34r_p1Vec_invol (Obar_p.modPatch a₁') (Obar_p.modPatch a₂) (P₁.angle q) (hV.2.2.2 t ht).2.1.2.1 (hV.2.2.2 t ht).2.1.2.2.1) 1)
    obtain ⟨t3, ht3, hEq3⟩ := s34r_contactSymplect_sky Obar_p hObar ht2
      (by have h1 := s34r_p1p1Same_of_coord hOv3.2.1 hOv3.2.2.1; dsimp only at h1; rwa [hComp3] at h1) hIn_a2 hIn_a1'
    have hψ1 : p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₁) (q 0, q 1) = (ψ_b1 q 0, ψ_b1 q 1) := by
      dsimp only [ψ_b1, s34r_p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨t3, ht3, ?_⟩
    dsimp only [Φ, Φ₁, Φ₂, Φ₃, Φ₄, h1SymbolSkyLift]
    rw [← hYa1_eq] at hEq2; rw [hEq1, hψ1, hYb1_eq, hSk1.2.2.2.2.2, ← hYa1_eq, hEq2, hEq3]
  have hVb1o_0 : IsOpen (ψ_b1 '' V_t0) := s34r_p1Vec_image_open _ _ hVt0_o fun w hw =>
    ⟨((hVt0_sub hw).2.2.1 1 one_ne_zero).1.2.1, ((hVt0_sub hw).2.2.1 1 one_ne_zero).1.2.2.1⟩
  have hVb2o_0 : IsOpen (ψ_b2 '' V_t0) := s34r_p1Vec_image_open _ _ hVt0_o fun w hw =>
    ⟨((hVt0_sub hw).2.2.1 1 one_ne_zero).2.2.1.2.1, ((hVt0_sub hw).2.2.1 1 one_ne_zero).2.2.1.2.2.1⟩
  have hVb2'o_0 : IsOpen (ψ_b2' '' V_t0) := s34r_p1Vec_image_open _ _ hVt0_o fun w hw =>
    ⟨((hVt0_sub hw).2.2.1 1 one_ne_zero).2.2.2.1.2.1, ((hVt0_sub hw).2.2.1 1 one_ne_zero).2.2.2.1.2.2.1⟩
  have hVa1o_0 : IsOpen (ψ_a1 '' V_s0) := s34r_p1Vec_image_open _ _ hVs0_o fun _ ⟨w, hw, hr⟩ =>
    ⟨hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).1.2.1, hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).1.2.2.1⟩
  have hVa2o_0 : IsOpen (ψ_a2 '' V_s0) := s34r_p1Vec_image_open _ _ hVs0_o fun _ ⟨w, hw, hr⟩ =>
    ⟨hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).2.1.2.1, hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).2.1.2.2.1⟩
  have hVa2'o_0 : IsOpen (ψ_a2' '' V_s0) := s34r_p1Vec_image_open _ _ hVs0_o fun _ ⟨w, hw, hr⟩ =>
    ⟨hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).2.2.1.2.1, hr ▸ ((hVt0_sub hw).2.2.2 1 one_ne_zero).2.2.1.2.2.1⟩
  refine ⟨U_a1', U_a2, U_a1, U_a2', U_b2', U_b2, U_b1, U_b1', V_t0,
    ⟨hUa1'_o, hUa1'_c, Subset.rfl, hUa1'_subR, hUa1'_subO⟩,
    ⟨hUa2_oc.1, hUa2_oc.2, fun _ h => h.1.1.1, fun _ h => h.1.1.2, fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hUa1_oc.1, hUa1_oc.2, fun _ h => h.1.1.1, fun _ h => h.1.1.2, fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hUa2'_o, hUa2'_c, fun _ h => h.1.1, fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hUb2_oc.1, hUb2_oc.2, fun _ h => h.1.1, fun _ h => h.1.1.1, fun _ h => (href2.1 j₂).2.2 h.1.1.1,
      fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hUb2'_oc.1, hUb2'_oc.2, fun _ h => h.1.1.1.1, hUb2'_dov, fun _ h => h.1.1.1.1.1,
      fun _ h => (href2.1 j₂').2.2 ((hR2.1.2.1 j₂' j₂).2.2 h.1.1.2), fun _ h => h.1.2⟩,
    ⟨hUb1_oc.1, hUb1_oc.2, fun _ h => h.1.1.1.1.1, fun _ h => h.1.1.1.2, fun _ h => h.1.1.2,
      fun _ h => h.1.1.1.1.1.1, fun _ h => (hOp.1.2.1 b₁ b₂).2.2 h.1.1.2,
      fun _ h => h.1.1.1.1.2, fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hUb1'_oc.1, hUb1'_oc.2, fun _ h => h.1.1.1.1.1.1, hUb1'_dov,
      fun _ h => h.1.1.1.2.1, fun _ h => h.1.1.1.2.2,
      fun _ h => (hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1,
      fun _ h => (hOp.1.2.2.1 b₁' b₂' b₂).2.2.1 h.1.1.1.2.2,
      fun _ h => h.1.1.1.1.1.1.1,
      fun _ h => (hOp.1.2.1 b₁' b₁).2.2 ((hOp.1.2.2.1 b₁' b₁ b₂).2.2.1 h.1.1.1.2.1),
      fun _ h => h.1.1.2, fun _ h => h.1.2, fun _ h => h.2⟩,
    ⟨hU1_u, hU2_u, hQ_u, hC1_u, hJC1_u, hU1_f1, hT1_u, hC1'_u, hPhiP_u, hCOp1_u, hCOp2_u,
      hT2_u, hC2'_u, hU2_rhs, hSl_psi, hΦ_cont, hΦ_conic, hΦ_maps⟩,
    hVt0_o, hqb1'_Vt0, hVs0_o, hψ_b1_0,
    liftRes hLb1'_0 hVt0_o (fun w hw => (hVt0_sub hw).1.2.2.1),
    liftRes hLb1_0 hVb1o_0 (fun _ ⟨w, hw, hq⟩ => hq ▸ (hVt0_sub hw).1.2.2.2.1),
    liftRes hLb2_0 hVb2o_0 (fun _ ⟨w, hw, hq⟩ => hq ▸ (hVt0_sub hw).1.2.2.2.2.1),
    liftRes hLb2'_0 hVb2'o_0 (fun _ ⟨w, hw, hq⟩ => hq ▸ (hVt0_sub hw).1.2.2.2.2.2.1),
    liftRes hLa1'_0 hVs0_o (fun _ ⟨w, hw, hq⟩ => hq ▸ (hVt0_sub hw).1.2.2.2.2.2.2.1),
    liftRes hLa1_0 hVa1o_0 (fun _ ⟨_, ⟨w, hw, rfl⟩, hr⟩ => hr ▸ (hVt0_sub hw).1.2.2.2.2.2.2.2.1),
    liftRes hLa2_0 hVa2o_0 (fun _ ⟨_, ⟨w, hw, rfl⟩, hr⟩ => hr ▸ (hVt0_sub hw).1.2.2.2.2.2.2.2.2.1),
    liftRes hLa2'_0 hVa2'o_0 (fun _ ⟨_, ⟨w, hw, rfl⟩, hr⟩ => hr ▸ (hVt0_sub hw).1.2.2.2.2.2.2.2.2.2),
    fun w hw => ⟨⟨(hVt0_sub hw).1.1, (hVt0_sub hw).1.2.1⟩, (hVt0_sub hw).2.1,
      (hVt0_sub hw).2.2.1, (hVt0_sub hw).2.2.2,
      ⟨(hMapV w hw).1, (hMapV w hw).2.1, (hMapV w hw).2.2.1, (hMapV w hw).2.2.2.1⟩,
      hPhi_sky w hw⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
