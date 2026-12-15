module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_b3_scalar_one_v1

/-!
# Proof of S3.4a1m2b (`S_h_4c2d_lorentz_family_b3_scalar_one_v1_v1`)

Proves `T_h_4c2d_lorentz_family_b3_scalar_one_v1`: using S3.4a1m1 Clauses (2a), (2c), (2d),
B3 root-atlas anchoring to `A_orig` at `(p, 0)` and `(h4ConjParamV1 p, 0)`, `A_orig.angular`,
`O_p`/`Obar_p` `skyFrame` transition laws, and the pointwise `J_rev` contact-multiplier cocycle,
forces the local module-gluing scalar `c` to equal `1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Geometric, Analytic, and Root-Germ Helpers -/

private lemma s34a1m2b_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun l => by fin_cases l <;> rfl

private lemma s34a1m2b_conjAngular_invol (q : ℂ × ℂ) : conjAngular (conjAngular q) = q := by
  ext <;> simp [conjAngular]

private lemma s34a1m2b_opModSecConj_invol (m : OpModSec) : opModSecConj (opModSecConj m) = m := by
  funext d q t; simp [opModSecConj, s34a1m2b_conjAngular_invol]

private lemma s34a1m2b_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34a1m2b_p1Factor_star (a b : Bool) (z : ℂ) :
    p1FactorCoord a b (star z) = star (p1FactorCoord a b z) := by
  by_cases h : a = b
  · simp [p1FactorCoord, h]
  · simp [p1FactorCoord, h, star_inv₀]

private lemma s34a1m2b_conjAngular_p1p1Coord (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    conjAngular (p1p1Coord (σ.2, σ.1) (τ.2, τ.1) q) = p1p1Coord σ τ (conjAngular q) := by
  ext <;> simp [conjAngular, p1p1Coord, ← s34a1m2b_p1Factor_star]

private lemma s34a1m2b_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  constructor
  · rcases h.1 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact Or.inl ⟨rfl, hz.symm⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hz, by rw [hinv, inv_inv]⟩
  · rcases h.2 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact Or.inl ⟨rfl, hz.symm⟩
    · exact Or.inr ⟨hne.symm, hinv ▸ inv_ne_zero hz, by rw [hinv, inv_inv]⟩

private lemma s34a1m2b_p1p1Same_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' := by
  have hf : ∀ {a b : Bool} {u v : ℂ}, P1Same a u b v → (a ≠ b → u ≠ 0) ∧ p1FactorCoord a b u = v := by
    intro a b u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨hne, hu, hinv⟩
    · exact ⟨fun h => absurd rfl h, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu, by simp only [p1FactorCoord, hne, ↓reduceIte, hinv]⟩
  exact ⟨(hf h.1).1, (hf h.2).1, Prod.ext (hf h.1).2 (hf h.2).2⟩

private lemma s34a1m2b_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34a1m2b_c_ne_zero {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hA : IsHoloAtlas 5 U O φ) (hL : IsHoloLineBundle U O φ c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma s34a1m2b_c_inv {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hA : IsHoloAtlas 5 U O φ) (hL : IsHoloLineBundle U O φ c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) :
    c j i (φ i j y) = (c i j y)⁻¹ := by
  have h1 := hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma s34a1m2b_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) := by
    refine continuous_pi fun l => ?_
    fin_cases l
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
  exact (hVo.preimage h1).inter (isOpen_ne.preimage continuous_snd)

private lemma s34a1m2b_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s34a1m2b_p1p1Vec_contAt (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (fun w : H3ModQ =>
      let z := p1p1Coord σ τ (w 0, w 1); (![z.1, z.2] : H3ModQ)) q := by
  have hf : ∀ (a b : Bool) (k : Fin 2), (a ≠ b → q k ≠ 0) →
      ContinuousAt (fun w : H3ModQ => p1FactorCoord a b (w k)) q := fun a b k hk => by
    by_cases hab : a = b
    · simp only [p1FactorCoord, hab, ↓reduceIte]; exact (continuous_apply k).continuousAt
    · simp only [p1FactorCoord, hab, ↓reduceIte]
      exact (continuous_apply k).continuousAt.inv₀ (hk hab)
  refine continuousAt_pi.mpr fun l => ?_
  fin_cases l
  · simpa [p1p1Coord] using hf σ.1 τ.1 0 h1
  · simpa [p1p1Coord] using hf σ.2 τ.2 1 h2

private lemma s34a1m2b_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW'o : IsOpen W')
    (hW'c : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W' v := by
  have hH3Sub : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  have hH3o : IsOpen (opModToH3Set W') := by
    have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
      (((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
    exact hW'o.preimage hCont
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hH3o, fun qt hqt c hc => (hW'c _ hqt).2 c hc,
    fun qt hqt => (hW'c _ hqt).1, fun r =>
      ⟨(hv.2.2.2.2.1 r).1.mono hH3Sub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hH3Sub hqt) c hc⟩,
    fun K hK hKW' => hv.2.2.2.2.2 K hK (hKW'.trans hH3Sub)⟩

private lemma s34a1m2b_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1, fun qt hqt s hs => ?_⟩
    have h := (hv.2.2.2.2.1 r).2 qt hqt s hs
    change v (d - r) (qt.1 0, qt.1 1) (s * qt.2) = s ^ (d - r) * v (d - r) (qt.1 0, qt.1 1) qt.2 at h
    change c * v (d - r) (qt.1 0, qt.1 1) (s * qt.2) = s ^ (d - r) * (c * v (d - r) (qt.1 0, qt.1 1) qt.2)
    rw [h]; ring
  · obtain ⟨M, A, hM, hA, hB⟩ := hv.2.2.2.2.2 K hK hKW
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    calc ‖opModToH3Form d (opModSmul c v) r qt.1 qt.2‖
        = ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ := norm_mul c _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg c)
      _ = (‖c‖ * M) * A ^ r * (r.factorial : ℝ) := by ring

private lemma s34a1m2b_opModIsAnalytic_conj (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d (opConjModDom W) (opModSecConj v) := by
  have hConjC : Continuous (fun pt : (ℂ × ℂ) × ℂ => (conjAngular pt.1, star pt.2)) :=
    ((continuous_star.comp continuous_snd).prodMk
      (continuous_star.comp continuous_fst)).comp continuous_fst |>.prodMk
      (continuous_star.comp continuous_snd)
  have hH3o : IsOpen (opModToH3Set (opConjModDom W)) :=
    (hWo.preimage hConjC).preimage
      ((((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
  let σH3 : H3ModPt → H3ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
  have hσ_cont : Continuous σH3 := by
    refine (continuous_pi fun l => ?_).prodMk (continuous_star.comp continuous_snd)
    fin_cases l
    · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
    · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
  have hσ_norm : ∀ w : H3ModPt, ‖σH3 w‖ = ‖w‖ := fun w => by
    have h1 : ‖(![star (w.1 1), star (w.1 0)] : H3ModQ)‖ = ‖w.1‖ :=
      le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg w.1)).mpr fun l => by
          fin_cases l
          · simpa [norm_star] using norm_le_pi_norm w.1 1
          · simpa [norm_star] using norm_le_pi_norm w.1 0)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => by
          fin_cases l
          · simpa [norm_star] using norm_le_pi_norm (![star (w.1 1), star (w.1 0)] : H3ModQ) 1
          · simpa [norm_star] using norm_le_pi_norm (![star (w.1 1), star (w.1 0)] : H3ModQ) 0)
    rw [Prod.norm_def, Prod.norm_def, h1, norm_star]
  have hσ_map : Set.MapsTo σH3 (opModToH3Set (opConjModDom W)) (opModToH3Set W) := fun _ h => h
  refine ⟨fun k hk pt hpt => by
      change star (v k (conjAngular pt.1) (star pt.2)) = 0
      rw [hv.1 k hk _ hpt, star_zero],
    hH3o, fun qt hqt c hc => by
      change (conjAngular (qt.1 0, qt.1 1), star (c * qt.2)) ∈ W
      rw [star_mul']; exact (hWc _ hqt).2 (star c) (star_ne_zero.mpr hc),
    fun qt hqt => star_ne_zero.mp (hWc _ hqt).1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨hC2a.1.1 H3ModPt (opModToH3Set (opConjModDom W)) _ hH3o (fun qt0 hqt0 => ?_), fun qt hqt c hc => ?_⟩
    · have hFD := ((hv.2.2.2.2.1 r).1 (σH3 qt0) (hσ_map hqt0)).differentiableAt.hasFDerivAt
      set L := fderiv ℂ (h3ModPiece (opModToH3Form d v) r) (σH3 qt0)
      let Lc : H3ModPt →L[ℂ] ℂ :=
        { toFun := fun w => star (L (σH3 w))
          map_add' := fun w1 w2 => by
            have hadd : σH3 (w1 + w2) = σH3 w1 + σH3 w2 :=
              Prod.ext (funext fun l => by fin_cases l <;> simp [σH3]) (by simp [σH3])
            rw [hadd, map_add, star_add]
          map_smul' := fun c w => by
            have hsm : σH3 (c • w) = star c • σH3 w :=
              Prod.ext (funext fun l => by fin_cases l <;> simp [σH3]) (by simp [σH3])
            rw [hsm, map_smul, smul_eq_mul, star_mul', star_star]; rfl
          cont := continuous_star.comp (L.continuous.comp hσ_cont) }
      have hFDc : HasFDerivAt (h3ModPiece (opModToH3Form d (opModSecConj v)) r) Lc qt0 := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hFD ⊢
        rw [Asymptotics.isLittleO_iff] at hFD ⊢
        intro c hc
        have hσ0 : σH3 0 = 0 :=
          Prod.ext (funext fun l => by fin_cases l <;> simp [σH3]) (by simp [σH3])
        filter_upwards [(hσ_cont.continuousAt.tendsto.mono_left (le_of_eq rfl)) (hσ0 ▸ hFD hc)] with w hw
        have hadd : σH3 (qt0 + w) = σH3 qt0 + σH3 w :=
          Prod.ext (funext fun l => by fin_cases l <;> simp [σH3]) (by simp [σH3])
        change ‖star (h3ModPiece (opModToH3Form d v) r (σH3 (qt0 + w))) -
            star (h3ModPiece (opModToH3Form d v) r (σH3 qt0)) - star (L (σH3 w))‖ ≤ c * ‖w‖
        rw [hadd, ← star_sub, ← star_sub, norm_star, ← hσ_norm w]; exact hw
      exact hFDc.differentiableAt.differentiableWithinAt
    · change star (v (d - r) (conjAngular (qt.1 0, qt.1 1)) (star (c * qt.2))) =
        c ^ (d - r) * star (v (d - r) (conjAngular (qt.1 0, qt.1 1)) (star qt.2))
      have h := (hv.2.2.2.2.1 r).2 (σH3 qt) (hσ_map hqt) (star c) (star_ne_zero.mpr hc)
      change v (d - r) (conjAngular (qt.1 0, qt.1 1)) (star c * star qt.2) =
        star c ^ (d - r) * v (d - r) (conjAngular (qt.1 0, qt.1 1)) (star qt.2) at h
      rw [star_mul', h, star_mul', star_zpow₀, star_star, mul_comm]
  · obtain ⟨M, A, hM, hA, hB⟩ := hv.2.2.2.2.2 (σH3 '' K) (hK.image hσ_cont)
      (by rintro _ ⟨qt, hqt, rfl⟩; exact hσ_map (hKW hqt))
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    change ‖star (opModToH3Form d v r (σH3 qt).1 (σH3 qt).2)‖ ≤ _
    rw [norm_star]; exact hB r (σH3 qt) ⟨qt, hqt, rfl⟩

private lemma s34a1m2b_lift_to_orig {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (href : IsOpFiniteRefinementV2 O R ref) {a : κ}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto R 0 a U W) :
    OpModDomLiftsInto O 0 (ref a) U W := by
  have hAO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hQ0 := href.2.2.2.2.1.self_of_nhds
  have hM0 := href.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (href.1 a).2.2,
    hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1.trans (hM0.1 a), fun pt hpt => ?_⟩
  have hP := hL.2.2.2.2.2.2 pt hpt
  have hSame := (hQ0 (R.modPatch a).1 (R.modPatch a).2 pt.1).2 a hP.1
  have hSym := s34a1m2b_atlas_symm hAO hSame.1
  have hMP : R.modPatch a = O.modPatch (ref a) := (href.1 a).1
  rw [hMP] at hSym hP
  refine ⟨hSym.1, ?_⟩
  change f1ContactToPhase (O.phiY _ (ref a) _) pt.2 ∈ U
  rw [hSym.2]; exact hP.2

private lemma s34a1m2b_lift_conj {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto (conjOpTuple O) 0 i U W) :
    OpModDomLiftsInto O 0 i (f1ConjPhaseSet U) (opConjModDom W) := by
  have hConjC : Continuous (fun pt : (ℂ × ℂ) × ℂ => (conjAngular pt.1, star pt.2)) :=
    ((continuous_star.comp continuous_snd).prodMk
      (continuous_star.comp continuous_fst)).comp continuous_fst |>.prodMk
      (continuous_star.comp continuous_snd)
  have hPhC : Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
    (continuous_pi fun l => continuous_star.comp ((continuous_apply l).comp continuous_fst)).prodMk
      (continuous_pi fun l => continuous_star.comp ((continuous_apply l).comp continuous_snd))
  have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun _ => by simp [LorentzWavePair.sigma]
  refine ⟨hL.1.preimage hPhC, fun q hq c hc => ?_, fun q hq => by
      have h1 := hL.2.2.1 hq; change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ O.UOp i at h1
      rwa [s34a1m2b_conjVec_invol, s34a1m2b_conjVec_invol] at h1,
    hL.2.2.2.1.preimage hConjC, fun pt hpt => ⟨star_ne_zero.mp (hL.2.2.2.2.1 _ hpt).1, fun c hc => by
      change (conjAngular pt.1, star (c * pt.2)) ∈ W
      rw [star_mul']; exact (hL.2.2.2.2.1 _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩,
    fun pt hpt => by
      have h1 := hL.2.2.2.2.2.1 hpt
      change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ O.modDom (LorentzWavePair.sigma 0) i at h1
      rwa [s34a1m2b_conjAngular_invol, star_star, hSig0] at h1,
    fun pt hpt => ?_⟩
  · have hEq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) :=
      Prod.ext rfl (funext fun l => by
        change star (c * q.2 l) = star c * star (q.2 l)
        rw [star_mul', mul_comm])
    change (conjVec q.1, conjVec (c • q.2)) ∈ U
    rw [hEq]
    exact hL.2.1 _ hq (star c) (star_ne_zero.mpr hc)
  · have hP := hL.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hpt
    have hIn : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i := by
      have h1 := hP.1
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h1
      rw [Set.mem_preimage, s34a1m2b_conjVec_invol, s34a1m2b_conjAngular_invol, hSig0] at h1
      exact h1
    refine ⟨hIn, ?_⟩
    have hCoord : conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i) =
        atlasCoord (conjOpTuple O).phiY
          ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i := by
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
      rw [s34a1m2b_conjVec_invol, s34a1m2b_conjAngular_invol, hSig0]; rfl
    have hEqPh : (conjVec (f1ContactToPhase (atlasCoord O.phiY
          (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2).1,
        conjVec (f1ContactToPhase (atlasCoord O.phiY
          (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2).2) =
      f1ContactToPhase (atlasCoord (conjOpTuple O).phiY
        ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i)
        (star pt.2) := by
      rw [← hCoord]
      exact Prod.ext (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec])
        (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul'])
    change (conjVec _, conjVec _) ∈ U
    rw [hEqPh]; exact hP.2

private lemma s34a1m2b_lift_restrict_W {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W W' : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto O x i U W) (hW'o : IsOpen W')
    (hW'c : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') (hSub : W' ⊆ W) :
    OpModDomLiftsInto O x i U W' :=
  ⟨hL.1, hL.2.1, hL.2.2.1, hW'o, hW'c, hSub.trans hL.2.2.2.2.2.1,
   fun pt hpt => hL.2.2.2.2.2.2 pt (hSub hpt)⟩

private lemma s34a1m2b_lift_inter_U {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U1 U2 : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL1 : OpModDomLiftsInto O x i U1 W) (hL2 : OpModDomLiftsInto O x i U2 W) :
    OpModDomLiftsInto O x i (U1 ∩ U2) W :=
  ⟨hL1.1.inter hL2.1, fun z hz c hc => ⟨hL1.2.1 z hz.1 c hc, hL2.2.1 z hz.2 c hc⟩,
   fun _ h => hL1.2.2.1 h.1, hL1.2.2.2.1, hL1.2.2.2.2.1, hL1.2.2.2.2.2.1,
   fun pt hpt => ⟨(hL1.2.2.2.2.2.2 pt hpt).1, (hL1.2.2.2.2.2.2 pt hpt).2, (hL2.2.2.2.2.2.2 pt hpt).2⟩⟩

private lemma s34a1m2b_eqrec_atlas {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x1 x2 : MPt} (hx : x1 = x2)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x1) r) :
    let C' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x2) r :=
      Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x0) r) C hx
    (∀ c, C'.index c = C.index c ∧ C'.V c = C.V c ∧ C'.X c = C.X c ∧
      C'.standard c = C.standard c ∧
      ∀ s q, (C'.line c).frame.line (s, q) = (C.line c).frame.line (s, q)) ∧
    (h4RootSliceStandardAtV1 C → h4RootSliceStandardAtV1 C') := by
  subst hx; exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, id⟩

private lemma s34a1m2b_rootGerm_eq {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    {v1 v2 : H1SymbolSection W} (hEq : opModEqOn W v1.val v2.val) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) ⟨U, W, L, hp, v1⟩ :
      H1RootGermV1 O x i p) = Quot.mk _ ⟨U, W, L, hp, v2⟩ := by
  apply Quot.sound
  exact ⟨U, W, L, hp, subset_rfl, subset_rfl, subset_rfl, subset_rfl,
    v1, v2, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree hEq)⟩

private lemma s34a1m2b_angularRead_lin {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {i : ι}
    {X : Set B} {V : Set H3ModQ} {iso : B → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 O x i X V iso)
    (s : B) (hs : s ∈ X) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (v : H1RootGermRepV1 (O s) (x s) i p) (hvW : v.W ⊆ h1SymbolCone V) :
    h1GermAngularReadV1 C s hs p hp (Quot.mk _ v) =
      C.frame.line (s, h1ProjectiveAngleV1 p) 1 * opModPrincipal 0 (iso s v.rep.val) p.1 p.2 := by
  dsimp only [h1GermAngularReadV1]
  rw [C.model_reads s hs p hp v hvW]
  conv_lhs => rw [← mul_one (opModPrincipal 0 (iso s v.rep.val) p.1 p.2), ← smul_eq_mul]
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma s34a1m2b_ov_nhds {Lam : ℂ} {ι : Type} {O0 : IndependentOperatorTuple ι}
    (hO0 : IsIndependentOperatorObjectV2 Lam O0) (hM0 : OpIsLocallyStandardModuleAtV2 O0 0)
    (a b : ι) (q0 : H3ModQ)
    (h1 : (O0.modPatch a).1 ≠ (O0.modPatch b).1 → q0 0 ≠ 0)
    (h2 : (O0.modPatch a).2 ≠ (O0.modPatch b).2 → q0 1 ≠ 0)
    (ha : ((q0 0, q0 1), (1 : ℂ)) ∈ O0.modDom 0 a)
    (hb : (p1p1Coord (O0.modPatch a) (O0.modPatch b) (q0 0, q0 1), (1 : ℂ)) ∈ O0.modDom 0 b) :
    ∃ V : Set H3ModQ, IsOpen V ∧ q0 ∈ V ∧
      ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ opModDomOv O0 0 a b := by
  let σ := O0.modPatch a; let τ := O0.modPatch b
  have hP_c : ContinuousAt (fun w : H3ModQ => p1p1Coord σ τ (w 0, w 1)) q0 := by
    have hvc := s34a1m2b_p1p1Vec_contAt σ τ q0 h1 h2
    exact ((continuous_apply 0).continuousAt.comp hvc).prodMk ((continuous_apply 1).continuousAt.comp hvc)
  have hQa_ev : ∀ᶠ w in 𝓝 q0, ((w 0, w 1), (1 : ℂ)) ∈ O0.modDom 0 a :=
    (((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt).prodMk continuousAt_const).eventually
      ((hM0.1 a).1.mem_nhds ha)
  have hQb_ev : ∀ᶠ w in 𝓝 q0, (p1p1Coord σ τ (w 0, w 1), (1 : ℂ)) ∈ O0.modDom 0 b :=
    (hP_c.prodMk continuousAt_const).eventually ((hM0.1 b).1.mem_nhds hb)
  have hnz1 : ∀ᶠ w in 𝓝 q0, σ.1 ≠ τ.1 → w 0 ≠ 0 := by
    by_cases hne : σ.1 = τ.1
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 0).continuousAt.eventually (isOpen_ne.mem_nhds (h1 hne))).mono fun _ hw _ => hw
  have hnz2 : ∀ᶠ w in 𝓝 q0, σ.2 ≠ τ.2 → w 1 ≠ 0 := by
    by_cases hne : σ.2 = τ.2
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · exact ((continuous_apply 1).continuousAt.eventually (isOpen_ne.mem_nhds (h2 hne))).mono fun _ hw _ => hw
  obtain ⟨V, hVsub, hVo, hq0V⟩ := mem_nhds_iff.mp (hQa_ev.and (hQb_ev.and (hnz1.and hnz2)))
  have hSkyO0 := hO0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO0.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkyAt := hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hAO0 := hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  refine ⟨V, hVo, hq0V, fun w hw t ht => ?_⟩
  obtain ⟨hwa, hwb, hwn1, hwn2⟩ := hVsub hw
  have hwa_t : ((w 0, w 1), t) ∈ O0.modDom 0 a := by simpa [mul_one] using ((hM0.1 a).2 _ hwa).2 t ht
  have hwb_t : (p1p1Coord σ τ (w 0, w 1), t) ∈ O0.modDom 0 b := by simpa [mul_one] using ((hM0.1 b).2 _ hwb).2 t ht
  have hIn_a : AtlasInChart O0.OY (O0.Q 0 σ.1 σ.2 (w 0, w 1)) a := ((hM0.2.1 a _ _).mp hwa).2
  have hIn_b_tau : AtlasInChart O0.OY (O0.Q 0 τ.1 τ.2 (p1p1Coord σ τ (w 0, w 1))) b := ((hM0.2.1 b _ _).mp hwb).2
  have hP11 : P1P1Same σ.1 σ.2 (w 0, w 1) τ.1 τ.2 (p1p1Coord σ τ (w 0, w 1)) := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hwn1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hwn2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  have hSameQ := hSkyAt.1 σ.1 σ.2 (w 0, w 1) τ.1 τ.2 (p1p1Coord σ τ (w 0, w 1)) hP11
  have hIn_b : AtlasInChart O0.OY (O0.Q 0 σ.1 σ.2 (w 0, w 1)) b :=
    (hAO0.2.2.2.2.2.2.1 _ _ b _ hSameQ.1 (hSameQ.2.symm ▸ hIn_b_tau)).1
  exact ⟨hwa_t, hwn1, hwn2, hIn_a, hIn_b, (hSkyO0 σ.1 σ.2 (w 0, w 1) t ht).2.1 a b hIn_a hIn_b, hwb_t⟩

private lemma s34a1m2b_ovPair_conj {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι}
    {W_src W_tgt : Set ((ℂ × ℂ) × ℂ)} (hOv : OpModOvPair (conjOpTuple O) 0 i j W_src W_tgt) :
    OpModOvPair O 0 i j (opConjModDom W_src) (opConjModDom W_tgt) := by
  have hConjC : Continuous (fun pt : (ℂ × ℂ) × ℂ => (conjAngular pt.1, star pt.2)) :=
    ((continuous_star.comp continuous_snd).prodMk
      (continuous_star.comp continuous_fst)).comp continuous_fst |>.prodMk
      (continuous_star.comp continuous_snd)
  have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun _ => by simp [LorentzWavePair.sigma]
  have hDomOv : ∀ (a b : ι) (pt : (ℂ × ℂ) × ℂ),
      (conjAngular pt.1, star pt.2) ∈ opModDomOv (conjOpTuple O) 0 a b → pt ∈ opModDomOv O 0 a b := by
    intro a b pt hpt
    have h1 := hpt.1
    change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ O.modDom (LorentzWavePair.sigma 0) a at h1
    rw [s34a1m2b_conjAngular_invol, star_star, hSig0] at h1
    have hIn_a : AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a := by
      have h := hpt.2.2.2.1
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
      rw [Set.mem_preimage, s34a1m2b_conjVec_invol, s34a1m2b_conjAngular_invol, hSig0] at h
      exact h
    have hIn_b : AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) b := by
      have h := hpt.2.2.2.2.1
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
      rw [Set.mem_preimage, s34a1m2b_conjVec_invol, s34a1m2b_conjAngular_invol, hSig0] at h
      exact h
    have hOOp : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a) pt.2 ∈
        O.OOp a b := by
      have h := hpt.2.2.2.2.2.1
      have hCoord : conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a) =
          atlasCoord (conjOpTuple O).phiY
            ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 (conjAngular pt.1)) a := by
        dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
        rw [s34a1m2b_conjVec_invol, s34a1m2b_conjAngular_invol, hSig0]; rfl
      change (conjVec _, conjVec _) ∈ O.OOp a b at h
      convert h using 1
      rw [← hCoord]
      exact Prod.ext (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec])
        (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul'])
    have hDom_b : (p1p1Coord (O.modPatch a) (O.modPatch b) pt.1, pt.2) ∈ O.modDom 0 b := by
      have h := hpt.2.2.2.2.2.2
      change (conjAngular (p1p1Coord ((O.modPatch a).2, (O.modPatch a).1) ((O.modPatch b).2, (O.modPatch b).1)
        (conjAngular pt.1)), star (star pt.2)) ∈ O.modDom (LorentzWavePair.sigma 0) b at h
      rwa [s34a1m2b_conjAngular_p1p1Coord, s34a1m2b_conjAngular_invol, star_star, hSig0] at h
    exact ⟨h1, fun h => star_ne_zero.mp (hpt.2.2.1 h), fun h => star_ne_zero.mp (hpt.2.1 h), hIn_a, hIn_b, hOOp, hDom_b⟩
  refine ⟨hOv.1.preimage hConjC,
    fun pt hpt => ⟨star_ne_zero.mp (hOv.2.1 _ hpt).1, fun c hc => by
      change (conjAngular pt.1, star (c * pt.2)) ∈ W_src
      rw [star_mul']; exact (hOv.2.1 _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩,
    fun pt hpt => hDomOv j i pt (hOv.2.2.1 hpt),
    hOv.2.2.2.1.preimage hConjC,
    fun pt hpt => ⟨star_ne_zero.mp (hOv.2.2.2.2.1 _ hpt).1, fun c hc => by
      change (conjAngular pt.1, star (c * pt.2)) ∈ W_tgt
      rw [star_mul']; exact (hOv.2.2.2.2.1 _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩,
    fun pt hpt => hDomOv i j pt (hOv.2.2.2.2.2.1 hpt),
    fun pt hpt => by
      have h := hOv.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hpt
      change (conjAngular (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1), star pt.2) ∈ W_src
      have hEq : conjAngular (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) =
          p1p1Coord ((O.modPatch i).2, (O.modPatch i).1) ((O.modPatch j).2, (O.modPatch j).1) (conjAngular pt.1) := by
        rw [← s34a1m2b_conjAngular_invol (p1p1Coord _ _ (conjAngular pt.1)), s34a1m2b_conjAngular_p1p1Coord,
          s34a1m2b_conjAngular_invol]
      rw [hEq]; exact h⟩

/-! ### Section 2: Proof of `T_h_4c2d_lorentz_family_b3_scalar_one_v1` -/

theorem S_h_4c2d_lorentz_family_b3_scalar_one_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hModRig : T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1) :
    T_h_4c2d_lorentz_family_b3_scalar_one_v1 := by
  intro k ι α _ Lam O p ret A_orig n₁ n₂ ref₁ ref₁_bar ref₂ ref₂_bar
    R₁ R₁_bar R₂ R₂_bar J_aff₁_bar J_aff₂_bar comp₁ comp₂
    K_ep1 K_epBar1 K_ep2 K_epBar2 γ₁ γBar₁ γ₂ γBar₂ _ _ _ _
    C₁ Cbar₁ C₂ Cbar₂ old₁ oldBar₁ old₂ oldBar₂ hComp1_aff hComp2_aff
    hBase1 hBase2 hOp hOpb hObar href1 href1b href2 href2b
    hKeep1 hKeepBar1 hStd1 hStdBar1 hOld1 hSame1 hLine1 hOldBar1 hReadBar1
    hKeep2 hKeepBar2 hStd2 hStdBar2 hOld2 hSame2 hLine2 hOldBar2 hReadBar2
    W₁ W₂ hGlued1 hGlued2 q_t1 q_t2 hq1_W hq2_W hP12
    V_t' U_t' U₁ U₂ c hVt'_o hq1_Vt' hVs'_o hVs'_sub hLift_Ut'
    hU1_an hU1_fu hU2_an hU2_fu hEq_c hJrevCoc_pt
  let pbar := h4ConjParamV1 p
  let O_p := O p.1 p.2
  let O_pbar := O pbar.1 pbar.2
  let Obar_p := conjOpTuple O_pbar
  let Rbar₁ := conjOpTuple R₁_bar
  let Rbar₂ := conjOpTuple R₂_bar
  let i₁' := W₁.P.i; let j₁' := W₁.P.j
  let i₂' := W₂.P.i; let j₂' := W₂.P.j
  let a₁' := ref₁_bar i₁'; let b₁' := ref₁ j₁'
  let a₂' := ref₂_bar i₂'; let b₂' := ref₂ j₂'
  let q₁ : H3ModQ := ![q_t1.1, q_t1.2]
  let q₂ : H3ModQ := ![q_t2.1, q_t2.2]
  let qs₁ : H3ModQ := W₁.P.angle q₁
  let qs₂ : H3ModQ := W₂.P.angle q₂
  let pt₁ : (ℂ × ℂ) × ℂ := ((q₁ 0, q₁ 1), 1)
  let pt₂ : (ℂ × ℂ) × ℂ := ((q₂ 0, q₂ 1), 1)
  let ps₁ : (ℂ × ℂ) × ℂ := ((qs₁ 0, qs₁ 1), 1)
  let ps₂ : (ℂ × ℂ) × ℂ := ((qs₂ 0, qs₂ 1), 1)
  have hModOp : OpIsLocallyStandardModuleAtV2 O_p 0 :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
      (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModObar : OpIsLocallyStandardModuleAtV2 Obar_p 0 :=
    hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
      (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hAObar : IsHoloAtlas 5 Obar_p.UY Obar_p.OY Obar_p.phiY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLObar : IsHoloLineBundle Obar_p.UY Obar_p.OY Obar_p.phiY Obar_p.cY := hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun _ => by simp [LorentzWavePair.sigma]
  have hBase1' : comp₁.affHom.base 0 = 0 := by rw [hComp1_aff, hBase1]
  have hBase2' : comp₂.affHom.base 0 = 0 := by rw [hComp2_aff, hBase2]
  let C_comp1 := Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ₁)
    (fun _ => R₁) (fun _ => x0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c))
    C₁ (congrArg (·.base 0) hComp1_aff).symm
  let C_comp2 := Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
    (fun _ => R₂) (fun _ => x0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c))
    C₂ (congrArg (·.base 0) hComp2_aff).symm
  have hRec1 := s34a1m2b_eqrec_atlas (congrArg (·.base 0) hComp1_aff).symm C₁
  have hRec2 := s34a1m2b_eqrec_atlas (congrArg (·.base 0) hComp2_aff).symm C₂
  -- Unpack local windows from `hGlued1.1`, `hGlued2.1` and shrink to overlap neighborhoods.
  obtain ⟨Vs1, Vt1, Us1, Ut1, hVs1_o, hVt1_o, hqs1_Vs1, hq1_Vt1, hVs1_sub, hVt1_sub,
    hMap1, _, hLs1, hLt1⟩ := hGlued1.1 q₁ hq1_W
  obtain ⟨Vs2, Vt2, Us2, Ut2, hVs2_o, hVt2_o, hqs2_Vs2, hq2_Vt2, hVs2_sub, hVt2_sub,
    _, _, hLs2, hLt2⟩ := hGlued2.1 q₂ hq2_W
  have hMP_b1' : R₁.modPatch j₁' = O_p.modPatch b₁' := (href1.1 j₁').1
  have hMP_b2' : R₂.modPatch j₂' = O_p.modPatch b₂' := (href2.1 j₂').1
  have hP12_O : P1P1Same (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1
      (O_p.modPatch b₂').1 (O_p.modPatch b₂').2 pt₂.1 := by
    rw [← hMP_b1', ← hMP_b2']; exact hP12
  have hCoord_t := s34a1m2b_p1p1Same_coord hP12_O
  have hCoord_s := s34a1m2b_p1p1Same_coord hJrevCoc_pt.2.2.2.1
  let φ_t : H3ModQ → H3ModQ := fun w =>
    let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₂') (w 0, w 1); ![z.1, z.2]
  let φ_sInv : H3ModQ → H3ModQ := fun w =>
    let z := p1p1Coord (Obar_p.modPatch a₂') (Obar_p.modPatch a₁') (w 0, w 1); ![z.1, z.2]
  have hφt_q1 : φ_t q₁ = q₂ := by
    dsimp only [φ_t]; rw [show (q₁ 0, q₁ 1) = pt₁.1 from rfl, hCoord_t.2.2]; exact s34a1m2b_vec2_eta q₂
  have hφs_qs2 : φ_sInv qs₂ = qs₁ := by
    dsimp only [φ_sInv]; rw [show (qs₂ 0, qs₂ 1) = ps₂.1 from rfl, hCoord_s.2.2]; exact s34a1m2b_vec2_eta qs₁
  have hφt_cont : ContinuousAt φ_t q₁ := s34a1m2b_p1p1Vec_contAt _ _ q₁ hCoord_t.1 hCoord_t.2.1
  have hφs_cont : ContinuousAt φ_sInv qs₂ := s34a1m2b_p1p1Vec_contAt _ _ qs₂ hCoord_s.1 hCoord_s.2.1
  have hLs1_pbar : OpModDomLiftsInto O_pbar 0 a₁' (f1ConjPhaseSet Us1) (opConjModDom (h1SymbolCone Vs1)) :=
    s34a1m2b_lift_to_orig hOpb href1b (s34a1m2b_lift_conj hLs1)
  have hLs2_pbar : OpModDomLiftsInto O_pbar 0 a₂' (f1ConjPhaseSet Us2) (opConjModDom (h1SymbolCone Vs2)) :=
    s34a1m2b_lift_to_orig hOpb href2b (s34a1m2b_lift_conj hLs2)
  have hLt1_0 : OpModDomLiftsInto R₁ 0 j₁' Ut1 (h1SymbolCone Vt1) := hBase1' ▸ hLt1
  have hLt2_0 : OpModDomLiftsInto R₂ 0 j₂' Ut2 (h1SymbolCone Vt2) := hBase2' ▸ hLt2
  have hLt1_O : OpModDomLiftsInto O_p 0 b₁' Ut1 (h1SymbolCone Vt1) := s34a1m2b_lift_to_orig hOp href1 hLt1_0
  have hLt2_O : OpModDomLiftsInto O_p 0 b₂' Ut2 (h1SymbolCone Vt2) := s34a1m2b_lift_to_orig hOp href2 hLt2_0
  have hqs1_dom : ps₁ ∈ Obar_p.modDom 0 a₁' := by
    have hmem : (conjAngular ps₁.1, star ps₁.2) ∈ opConjModDom (h1SymbolCone Vs1) := by
      change (conjAngular (conjAngular ps₁.1), star (star ps₁.2)) ∈ h1SymbolCone Vs1
      rw [s34a1m2b_conjAngular_invol, star_star]; exact ⟨by rw [s34a1m2b_vec2_eta]; exact hqs1_Vs1, one_ne_zero⟩
    have h1 := hLs1_pbar.2.2.2.2.2.1 hmem
    change (conjAngular ps₁.1, star ps₁.2) ∈ O_pbar.modDom (LorentzWavePair.sigma 0) a₁'
    rwa [hSig0]
  have hqs2_dom : ps₂ ∈ Obar_p.modDom 0 a₂' := by
    have hmem : (conjAngular ps₂.1, star ps₂.2) ∈ opConjModDom (h1SymbolCone Vs2) := by
      change (conjAngular (conjAngular ps₂.1), star (star ps₂.2)) ∈ h1SymbolCone Vs2
      rw [s34a1m2b_conjAngular_invol, star_star]; exact ⟨by rw [s34a1m2b_vec2_eta]; exact hqs2_Vs2, one_ne_zero⟩
    have h1 := hLs2_pbar.2.2.2.2.2.1 hmem
    change (conjAngular ps₂.1, star ps₂.2) ∈ O_pbar.modDom (LorentzWavePair.sigma 0) a₂'
    rwa [hSig0]
  have hq1_dom : pt₁ ∈ O_p.modDom 0 b₁' := hLt1_O.2.2.2.2.2.1 ⟨by rw [s34a1m2b_vec2_eta]; exact hq1_Vt1, one_ne_zero⟩
  have hq2_dom : pt₂ ∈ O_p.modDom 0 b₂' := hLt2_O.2.2.2.2.2.1 ⟨by rw [s34a1m2b_vec2_eta]; exact hq2_Vt2, one_ne_zero⟩
  obtain ⟨Vov_s, hVovs_o, hqs2_Vovs, hVovs_ov⟩ :=
    s34a1m2b_ov_nhds hObar hModObar a₂' a₁' qs₂ hCoord_s.1 hCoord_s.2.1 hqs2_dom (by rw [hCoord_s.2.2]; exact hqs1_dom)
  obtain ⟨Vov_s', hVovs'_o, hqs1_Vovs', hVovs'_ov⟩ :=
    s34a1m2b_ov_nhds hObar hModObar a₁' a₂' qs₁ (s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hJrevCoc_pt.2.2.2.1)).1
      (s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hJrevCoc_pt.2.2.2.1)).2.1 hqs1_dom
      (by rw [(s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hJrevCoc_pt.2.2.2.1)).2.2]; exact hqs2_dom)
  obtain ⟨Vov_t, hVovt_o, hq1_Vovt, hVovt_ov⟩ :=
    s34a1m2b_ov_nhds hOp hModOp b₁' b₂' q₁ hCoord_t.1 hCoord_t.2.1 hq1_dom (by rw [hCoord_t.2.2]; exact hq2_dom)
  obtain ⟨Vov_t', hVovt'_o, hq2_Vovt', hVovt'_ov⟩ :=
    s34a1m2b_ov_nhds hOp hModOp b₂' b₁' q₂ (s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hP12_O)).1
      (s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hP12_O)).2.1 hq2_dom
      (by rw [(s34a1m2b_p1p1Same_coord (s34a1m2b_p1p1Same_symm hP12_O)).2.2]; exact hq1_dom)
  let Vs1_ov : Set H3ModQ := Vs1 ∩ Vov_s'
  have hVs1ov_o : IsOpen Vs1_ov := hVs1_o.inter hVovs'_o
  have hqs1_Vs1ov : qs₁ ∈ Vs1_ov := ⟨hqs1_Vs1, hqs1_Vovs'⟩
  obtain ⟨Vs2_g, hVs2g_sub, hVs2g_o, hqs2_Vs2g⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((hVs2_o.inter hVovs_o).mem_nhds ⟨hqs2_Vs2, hqs2_Vovs⟩)
      (hφs_cont.preimage_mem_nhds (hVs1ov_o.mem_nhds (hφs_qs2.symm ▸ hqs1_Vs1ov))))
  have hAng2_c : ContinuousOn W₂.P.angle W₂.P.target := W₂.P.spec.2.2.2.2.2.1.continuousOn
  have hAng2Inv_c : ContinuousOn W₂.P.angleInv W₂.P.source := W₂.P.spec.2.2.2.2.2.2.1.continuousOn
  let Vt2' : Set H3ModQ := {w ∈ Vt2 ∩ Vov_t' | W₂.P.angle w ∈ Vs2_g}
  have hVt2'_o : IsOpen Vt2' :=
    (hAng2_c.mono fun _ h => W₂.in_parent (hVt2_sub h.1)).isOpen_inter_preimage (hVt2_o.inter hVovt'_o) hVs2g_o
  have hq2_Vt2' : q₂ ∈ Vt2' := ⟨⟨hq2_Vt2, hq2_Vovt'⟩, hqs2_Vs2g⟩
  have hVt2'_sub : Vt2' ⊆ Vt2 := fun _ h => h.1.1
  let Vs2' : Set H3ModQ := W₂.P.angle '' Vt2'
  have hVs2'_eq : Vs2' = {w ∈ W₂.P.source | W₂.P.angleInv w ∈ Vt2'} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hP := W₂.P.spec.2.2.2.2.2.2.2.1 z (W₂.in_parent (hVt2_sub hz.1.1))
      exact ⟨hP.1, by rwa [hP.2.1]⟩
    · rintro ⟨hwS, hwT⟩
      exact ⟨W₂.P.angleInv w, hwT, (W₂.P.spec.2.2.2.2.2.2.2.2.1 w hwS).2⟩
  have hVs2'_o : IsOpen Vs2' := hVs2'_eq ▸ hAng2Inv_c.isOpen_inter_preimage W₂.P.spec.2.1 hVt2'_o
  have hqs2_Vs2' : qs₂ ∈ Vs2' := ⟨q₂, hq2_Vt2', rfl⟩
  have hVs2'_sub_g : Vs2' ⊆ Vs2_g := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  have hVs2'_sub : Vs2' ⊆ Vs2 := hVs2'_sub_g.trans fun _ h => (hVs2g_sub h).1.1
  have hMap2' : Set.MapsTo W₂.P.angle Vt2' Vs2' := fun z hz => ⟨z, hz, rfl⟩
  have hMap2Inv' : Set.MapsTo W₂.P.angleInv Vs2' Vt2' := by
    rintro _ ⟨z, hz, rfl⟩; rwa [(W₂.P.spec.2.2.2.2.2.2.2.1 z (W₂.in_parent (hVt2_sub hz.1.1))).2.1]
  obtain ⟨Vt1', hVt1'_ev, hVt1'_o, hq1_Vt1'⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (((hVt1_o.inter hVt'_o).inter hVovt_o).mem_nhds ⟨⟨hq1_Vt1, hq1_Vt'⟩, hq1_Vovt⟩)
      (hφt_cont.preimage_mem_nhds (hVt2'_o.mem_nhds (hφt_q1.symm ▸ hq2_Vt2'))))
  have hVt1'_sub1 : Vt1' ⊆ Vt1 := fun _ h => (hVt1'_ev h).1.1.1
  have hVt1'_sub' : Vt1' ⊆ V_t' := fun _ h => (hVt1'_ev h).1.1.2
  have hAng1Inv_c : ContinuousOn W₁.P.angleInv W₁.P.source := W₁.P.spec.2.2.2.2.2.2.1.continuousOn
  let Vs1' : Set H3ModQ := W₁.P.angle '' Vt1'
  have hVs1'_eq : Vs1' = {w ∈ W₁.P.source | W₁.P.angleInv w ∈ Vt1'} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hP := W₁.P.spec.2.2.2.2.2.2.2.1 z (W₁.in_parent (hVt1_sub (hVt1'_sub1 hz)))
      exact ⟨hP.1, by rwa [hP.2.1]⟩
    · rintro ⟨hwS, hwT⟩
      exact ⟨W₁.P.angleInv w, hwT, (W₁.P.spec.2.2.2.2.2.2.2.2.1 w hwS).2⟩
  have hVs1'_o : IsOpen Vs1' := hVs1'_eq ▸ hAng1Inv_c.isOpen_inter_preimage W₁.P.spec.2.1 hVt1'_o
  have hqs1_Vs1' : qs₁ ∈ Vs1' := ⟨q₁, hq1_Vt1', rfl⟩
  have hVs1'_sub1 : Vs1' ⊆ Vs1 := by rintro _ ⟨z, hz, rfl⟩; exact hMap1 (hVt1'_sub1 hz)
  have hMap1' : Set.MapsTo W₁.P.angle Vt1' Vs1' := fun z hz => ⟨z, hz, rfl⟩
  have hMap1Inv' : Set.MapsTo W₁.P.angleInv Vs1' Vt1' := by
    rintro _ ⟨z, hz, rfl⟩; rwa [(W₁.P.spec.2.2.2.2.2.2.2.1 z (W₁.in_parent (hVt1_sub (hVt1'_sub1 hz)))).2.1]
  have hOv_s : OpModOvPair Obar_p 0 a₂' a₁' (h1SymbolCone Vs1_ov) (h1SymbolCone Vs2') :=
    ⟨s34a1m2b_h1SymbolCone_open hVs1ov_o, s34a1m2b_h1SymbolCone_conic,
     fun pt hpt => by
       have h1 := hVovs'_ov _ hpt.1.2 pt.2 hpt.2
       rwa [show (![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1) = pt.1 from rfl] at h1,
     s34a1m2b_h1SymbolCone_open hVs2'_o, s34a1m2b_h1SymbolCone_conic,
     fun pt hpt => by
       have h1 := hVovs_ov _ (hVs2g_sub (hVs2'_sub_g hpt.1)).1.2 pt.2 hpt.2
       rwa [show (![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1) = pt.1 from rfl] at h1,
     fun pt hpt => ⟨(hVs2g_sub (hVs2'_sub_g hpt.1)).2, hpt.2⟩⟩
  have hOv_t : OpModOvPair O_p 0 b₁' b₂' (h1SymbolCone Vt2') (h1SymbolCone Vt1') :=
    ⟨s34a1m2b_h1SymbolCone_open hVt2'_o, s34a1m2b_h1SymbolCone_conic,
     fun pt hpt => by
       have h1 := hVovt'_ov _ hpt.1.1.2 pt.2 hpt.2
       rwa [show (![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1) = pt.1 from rfl] at h1,
     s34a1m2b_h1SymbolCone_open hVt1'_o, s34a1m2b_h1SymbolCone_conic,
     fun pt hpt => by
       have h1 := hVovt_ov _ (hVt1'_ev hpt.1).1.2 pt.2 hpt.2
       rwa [show (![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1) = pt.1 from rfl] at h1,
     fun pt hpt => ⟨(hVt1'_ev hpt.1).2, hpt.2⟩⟩
  -- Define test section `u := W₁.P.iso1Inv opModGen0` and its images.
  let u : OpModSec := W₁.P.iso1Inv opModGen0
  have hu_src : opModIsAnalytic 0 (h1SymbolCone W₁.P.source) u :=
    W₁.P.spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hu_Vs1' : opModIsAnalytic 0 (h1SymbolCone Vs1') u :=
    s34a1m2b_opModIsAnalytic_mono (W := h1SymbolCone W₁.P.source)
      (s34a1m2b_h1SymbolCone_open hVs1'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨(hVs1_sub (hVs1'_sub1 h.1)).1, h.2⟩) hu_src
  have hu_Vs1ov : opModIsAnalytic 0 (h1SymbolCone Vs1_ov) u :=
    s34a1m2b_opModIsAnalytic_mono (W := h1SymbolCone W₁.P.source)
      (s34a1m2b_h1SymbolCone_open hVs1ov_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨(hVs1_sub h.1.1).1, h.2⟩) hu_src
  have hu_Vt' : opModIsAnalytic 0 (h1SymbolCone (W₁.P.angle '' V_t')) u :=
    s34a1m2b_opModIsAnalytic_mono (W := h1SymbolCone W₁.P.source)
      (s34a1m2b_h1SymbolCone_open hVs'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVs'_sub h.1, h.2⟩) hu_src
  let v2 : OpModSec := Obar_p.tauMod 0 a₂' a₁' u
  have hv2_an : opModIsAnalytic 0 (h1SymbolCone Vs2') v2 :=
    (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' a₁' _ _ hOv_s).2.2.2 0 u hu_Vs1ov
  -- Extract `T₁` and `T₂` angular equations from `hGlued1`, `hGlued2` via `hModRig.2.2.2.1`.
  have hLs1' : OpModDomLiftsInto Rbar₁ 0 i₁' Us1 (h1SymbolCone Vs1') :=
    s34a1m2b_lift_restrict_W hLs1 (s34a1m2b_h1SymbolCone_open hVs1'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVs1'_sub1 h.1, h.2⟩)
  have hLt1' : OpModDomLiftsInto R₁ (comp₁.affHom.base 0) j₁' Ut1 (h1SymbolCone Vt1') :=
    s34a1m2b_lift_restrict_W hLt1 (s34a1m2b_h1SymbolCone_open hVt1'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVt1'_sub1 h.1, h.2⟩)
  have hLs2' : OpModDomLiftsInto Rbar₂ 0 i₂' Us2 (h1SymbolCone Vs2') :=
    s34a1m2b_lift_restrict_W hLs2 (s34a1m2b_h1SymbolCone_open hVs2'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVs2'_sub h.1, h.2⟩)
  have hLt2' : OpModDomLiftsInto R₂ (comp₂.affHom.base 0) j₂' Ut2 (h1SymbolCone Vt2') :=
    s34a1m2b_lift_restrict_W hLt2 (s34a1m2b_h1SymbolCone_open hVt2'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVt2'_sub h.1, h.2⟩)
  obtain ⟨hw1_an, hEq_W1⟩ := hModRig.2.2.2.1 W₁ comp₁.FMod hGlued1 q₁ hq1_W Vs1' Vt1'
    hVs1'_o (hVs1'_sub1.trans hVs1_sub) hVt1'_o (hVt1'_sub1.trans hVt1_sub)
    hMap1' hMap1Inv' hq1_Vt1' Us1 Ut1 hLs1' hLt1' ⟨u, hu_Vs1'⟩
  obtain ⟨hw2_an, hEq_W2⟩ := hModRig.2.2.2.1 W₂ comp₂.FMod hGlued2 q₂ hq2_W Vs2' Vt2'
    hVs2'_o (hVs2'_sub.trans hVs2_sub) hVt2'_o (hVt2'_sub.trans hVt2_sub)
    hMap2' hMap2Inv' hq2_Vt2' Us2 Ut2 hLs2' hLt2' ⟨v2, hv2_an⟩
  let w1 : OpModSec := comp₁.FMod i₁' j₁' u
  let w2 : OpModSec := comp₂.FMod i₂' j₂' v2
  have hτw2_an : opModIsAnalytic 0 (h1SymbolCone Vt1') (O_p.tauMod 0 b₁' b₂' w2) :=
    (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' b₂' _ _ hOv_t).2.2.2 0 w2 hw2_an
  -- Build common `O_p` lift `Ut1_O := Ut1 ∩ U_t'` on `h1SymbolCone Vt1'`, carrying `U₁, U₂`.
  have hLt1_O' : OpModDomLiftsInto O_p 0 b₁' Ut1 (h1SymbolCone Vt1') :=
    s34a1m2b_lift_restrict_W hLt1_O (s34a1m2b_h1SymbolCone_open hVt1'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVt1'_sub1 h.1, h.2⟩)
  have hLift_Ut'_loc : OpModDomLiftsInto O_p 0 b₁' U_t' (h1SymbolCone Vt1') :=
    s34a1m2b_lift_restrict_W hLift_Ut' (s34a1m2b_h1SymbolCone_open hVt1'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVt1'_sub' h.1, h.2⟩)
  let Ut1_O : Set F1PhasePt := Ut1 ∩ U_t'
  have hLt1_com : OpModDomLiftsInto O_p 0 b₁' Ut1_O (h1SymbolCone Vt1') :=
    s34a1m2b_lift_inter_U hLt1_O' hLift_Ut'_loc
  have hLt2_O' : OpModDomLiftsInto O_p 0 b₂' Ut2 (h1SymbolCone Vt2') :=
    s34a1m2b_lift_restrict_W hLt2_O (s34a1m2b_h1SymbolCone_open hVt2'_o) s34a1m2b_h1SymbolCone_conic
      (fun _ h => ⟨hVt2'_sub h.1, h.2⟩)
  have hU1_com : f1ZIsAnalytic 0 Ut1_O U₁ :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U_t' Ut1_O U₁ hLt1_com.1 hLt1_com.2.1 (fun _ h => h.2) hU1_an
  have hU1_fu_com : f1FirstUnitClass Ut1_O U₁ :=
    ⟨fun d hd z hz => hU1_fu.1 d hd z hz.2, fun z hz => hU1_fu.2 z hz.2⟩
  have hU2_com : f1ZIsAnalytic 0 Ut1_O U₂ :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U_t' Ut1_O U₂ hLt1_com.1 hLt1_com.2.1 (fun _ h => h.2) hU2_an
  have hU2_fu_com : f1FirstUnitClass Ut1_O U₂ :=
    ⟨fun d hd z hz => hU2_fu.1 d hd z hz.2, fun z hz => hU2_fu.2 z hz.2⟩
  have hU1w1_an : opModIsAnalytic 0 (h1SymbolCone Vt1') (O_p.modAct 0 b₁' U₁ w1) := by
    simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' Ut1_O _ 0 0 U₁ w1 hLt1_com hU1_com hw1_an
  have hU2w2_an : opModIsAnalytic 0 (h1SymbolCone Vt1') (O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' w2)) := by
    simpa only [zero_add] using hModOp.2.2.2.2.2.1 b₁' Ut1_O _ 0 0 U₂ _ hLt1_com hU2_com hτw2_an
  -- Unpack B3 anchoring for `o₁ := old₁ W₁.t`, `o₂ := old₂ W₂.t`, `ob₁ := oldBar₁ W₁.s`, `ob₂ := oldBar₂ W₂.s`.
  rcases hKeep1 with ⟨_, _, hKV1, hKStd1, hKLine1, _, _, _, _⟩
  rcases hKeep2 with ⟨_, _, hKV2, hKStd2, hKLine2, _, _, _, _⟩
  rcases hKeepBar1 with ⟨_, _, hKVb1, hKStdb1, hKLineb1, _, _, _, _⟩
  rcases hKeepBar2 with ⟨_, _, hKVb2, hKStdb2, hKLineb2, _, _, _, _⟩
  let o₁ : α := old₁ W₁.t; let o₂ : α := old₂ W₂.t
  let ob₁ : α := oldBar₁ W₁.s; let ob₂ : α := oldBar₂ W₂.s
  have ho₁_idx : A_orig.index o₁ = b₁' := (hOld1 W₁.t).1.trans (congrArg ref₁ ((hRec1.1 W₁.t).1.symm.trans W₁.target_index))
  have ho₂_idx : A_orig.index o₂ = b₂' := (hOld2 W₂.t).1.trans (congrArg ref₂ ((hRec2.1 W₂.t).1.symm.trans W₂.target_index))
  have hob₁_idx : A_orig.index ob₁ = a₁' := (hOldBar1 W₁.s).1.trans (congrArg ref₁_bar W₁.source_index)
  have hob₂_idx : A_orig.index ob₂ = a₂' := (hOldBar2 W₂.s).1.trans (congrArg ref₂_bar W₂.source_index)
  have ho₁_X : (p, (0 : MPt)) ∈ A_orig.X o₁ := (hOld1 W₁.t).2
  have ho₂_X : (p, (0 : MPt)) ∈ A_orig.X o₂ := (hOld2 W₂.t).2
  have hob₁_X : (pbar, (0 : MPt)) ∈ A_orig.X ob₁ := (hOldBar1 W₁.s).2.1
  have hob₂_X : (pbar, (0 : MPt)) ∈ A_orig.X ob₂ := (hOldBar2 W₂.s).2.1
  have hVt1'_Ao1 : Vt1' ⊆ A_orig.V o₁ := fun q hq => by
    have h1 : q ∈ C₁.V W₁.t := (hRec1.1 W₁.t).2.1 ▸ W₁.in_target (hVt1_sub (hVt1'_sub1 hq))
    exact hKV1 o₁ ▸ (hSame1.1 W₁.t).2 h1
  have hVt2'_Ao2 : Vt2' ⊆ A_orig.V o₂ := fun q hq => by
    have h1 : q ∈ C₂.V W₂.t := (hRec2.1 W₂.t).2.1 ▸ W₂.in_target (hVt2_sub (hVt2'_sub hq))
    exact hKV2 o₂ ▸ (hSame2.1 W₂.t).2 h1
  have hpt1_Vt1' : pt₁ ∈ h1SymbolCone Vt1' := ⟨by rw [s34a1m2b_vec2_eta]; exact hq1_Vt1', one_ne_zero⟩
  have hpt2_Vt2' : pt₂ ∈ h1SymbolCone Vt2' := ⟨by rw [s34a1m2b_vec2_eta]; exact hq2_Vt2', one_ne_zero⟩
  have hps1_Vs1' : ps₁ ∈ h1SymbolCone Vs1' := ⟨by rw [s34a1m2b_vec2_eta]; exact hqs1_Vs1', one_ne_zero⟩
  have hps2_Vs2' : ps₂ ∈ h1SymbolCone Vs2' := ⟨by rw [s34a1m2b_vec2_eta]; exact hqs2_Vs2', one_ne_zero⟩
  -- Rewrite target reads `T₁`, `T₂` into `A_orig.line o₁`, `A_orig.line o₂` and apply `A_orig.angular`!
  have hRead_o1_eq : ∀ (sec : H1SymbolSection (h1SymbolCone Vt1')),
      (C_comp1.line W₁.t).frame.line (comp₁.affHom.base 0, h1ProjectiveAngleV1 pt₁) 1 *
        opModPrincipal 0 (C_comp1.standard W₁.t (comp₁.affHom.base 0) sec.val) pt₁.1 pt₁.2 =
      h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
        (Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1', sec⟩) := fun sec => by
    have hR := s34a1m2b_angularRead_lin (A_orig.line o₁) (p, 0) ho₁_X pt₁
      ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
      ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1', sec⟩
      (fun _ h => ⟨hVt1'_Ao1 h.1, h.2⟩)
    have hL : (C_comp1.line W₁.t).frame.line (comp₁.affHom.base 0, h1ProjectiveAngleV1 pt₁) 1 =
        (A_orig.line o₁).frame.line ((p, 0), h1ProjectiveAngleV1 pt₁) 1 := by
      rw [(hRec1.1 W₁.t).2.2.2.2, hLine1, hKLine1]
    have hS : C_comp1.standard W₁.t (comp₁.affHom.base 0) sec.val = A_orig.standard o₁ (p, 0) sec.val := by
      rw [(hRec1.1 W₁.t).2.2.2.1, hSame1.2.1, hKStd1]
    rw [hL, hS]; exact hR.symm
  have hRead_o2_eq : ∀ (sec : H1SymbolSection (h1SymbolCone Vt2')),
      (C_comp2.line W₂.t).frame.line (comp₂.affHom.base 0, h1ProjectiveAngleV1 pt₂) 1 *
        opModPrincipal 0 (C_comp2.standard W₂.t (comp₂.affHom.base 0) sec.val) pt₂.1 pt₂.2 =
      h1GermAngularReadV1 (A_orig.line o₂) (p, 0) ho₂_X pt₂ ⟨hVt2'_Ao2 hpt2_Vt2'.1, one_ne_zero⟩
        (Quot.mk _ ⟨Ut2, h1SymbolCone Vt2', ho₂_idx.symm ▸ hLt2_O', hpt2_Vt2', sec⟩) := fun sec => by
    have hR := s34a1m2b_angularRead_lin (A_orig.line o₂) (p, 0) ho₂_X pt₂
      ⟨hVt2'_Ao2 hpt2_Vt2'.1, one_ne_zero⟩
      ⟨Ut2, h1SymbolCone Vt2', ho₂_idx.symm ▸ hLt2_O', hpt2_Vt2', sec⟩
      (fun _ h => ⟨hVt2'_Ao2 h.1, h.2⟩)
    have hL : (C_comp2.line W₂.t).frame.line (comp₂.affHom.base 0, h1ProjectiveAngleV1 pt₂) 1 =
        (A_orig.line o₂).frame.line ((p, 0), h1ProjectiveAngleV1 pt₂) 1 := by
      rw [(hRec2.1 W₂.t).2.2.2.2, hLine2, hKLine2]
    have hS : C_comp2.standard W₂.t (comp₂.affHom.base 0) sec.val = A_orig.standard o₂ (p, 0) sec.val := by
      rw [(hRec2.1 W₂.t).2.2.2.1, hSame2.2.1, hKStd2]
    rw [hL, hS]; exact hR.symm
  let T₁ : ℂ := h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
    (Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1', ⟨w1, hw1_an⟩⟩)
  let T₂ : ℂ := h1GermAngularReadV1 (A_orig.line o₂) (p, 0) ho₂_X pt₂ ⟨hVt2'_Ao2 hpt2_Vt2'.1, one_ne_zero⟩
    (Quot.mk _ ⟨Ut2, h1SymbolCone Vt2', ho₂_idx.symm ▸ hLt2_O', hpt2_Vt2', ⟨w2, hw2_an⟩⟩)
  let S₁ : ℂ := h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cbar₁ W₁.source_base W₁.source_index)
    0 (Set.mem_singleton _) ps₁ ⟨(hVs1_sub (hVs1'_sub1 hps1_Vs1'.1)).2, one_ne_zero⟩
    (Quot.mk _ ⟨Us1, h1SymbolCone Vs1', hLs1', hps1_Vs1', ⟨u, hu_Vs1'⟩⟩)
  let S₂ : ℂ := h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cbar₂ W₂.source_base W₂.source_index)
    0 (Set.mem_singleton _) ps₂ ⟨(hVs2_sub (hVs2'_sub hps2_Vs2'.1)).2, one_ne_zero⟩
    (Quot.mk _ ⟨Us2, h1SymbolCone Vs2', hLs2', hps2_Vs2', ⟨v2, hv2_an⟩⟩)
  -- Eq (1)+(2)+(3): `O_p.rootTrans b₁' b₂' * T₂ = c * T₁`!
  have hT1_T2 : O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 * T₂ = c * T₁ := by
    have hτw2_o : opModIsAnalytic 0 (h1SymbolCone Vt1')
        (O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2) := by
      rw [ho₁_idx, ho₂_idx]; exact hτw2_an
    have hU2w2_o : opModIsAnalytic 0 (h1SymbolCone Vt1')
        (O_p.modAct 0 (A_orig.index o₁) U₂ (O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2)) := by
      rw [ho₁_idx, ho₂_idx]; exact hU2w2_an
    have hU1w1_o : opModIsAnalytic 0 (h1SymbolCone Vt1')
        (O_p.modAct 0 (A_orig.index o₁) U₁ w1) := by
      rw [ho₁_idx]; exact hU1w1_an
    have hAng_t : h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
          (Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2, hτw2_o⟩⟩) =
        O_p.rootTrans (A_orig.index o₁) (A_orig.index o₂) 0
          (O_p.modPatch (A_orig.index o₁)).1 (O_p.modPatch (A_orig.index o₁)).2 pt₁.1 * T₂ :=
      A_orig.angular o₁ o₂ (p, 0) ho₁_X ho₂_X Ut1_O Ut2 (h1SymbolCone Vt1') (h1SymbolCone Vt2')
        (by rw [ho₁_idx, ho₂_idx]; exact hOv_t) (ho₁_idx.symm ▸ hLt1_com) (ho₂_idx.symm ▸ hLt2_O')
        (fun _ h => ⟨hVt1'_Ao1 h.1, h.2⟩) (fun _ h => ⟨hVt2'_Ao2 h.1, h.2⟩)
        pt₁ pt₂ (by rw [ho₁_idx, ho₂_idx]; exact hCoord_t.2.2) hpt1_Vt1' hpt2_Vt2'
        ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩ ⟨hVt2'_Ao2 hpt2_Vt2'.1, one_ne_zero⟩ ⟨w2, hw2_an⟩ hτw2_o
    have hStripU2 :
        (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := A_orig.index o₁) (p := pt₁))
          ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨O_p.modAct 0 (A_orig.index o₁) U₂ (O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2),
              hU2w2_o⟩⟩ : H1RootGermV1 O_p 0 (A_orig.index o₁) pt₁) =
        Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
          ⟨O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2, hτw2_o⟩⟩ :=
      hModRig.2.1 O_p 0 (A_orig.index o₁) Ut1_O (h1SymbolCone Vt1') pt₁ (ho₁_idx.symm ▸ hLt1_com) hpt1_Vt1'
        U₂ ⟨O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2, hτw2_o⟩ hU2w2_o hU2_com hU2_fu_com
    have hStripU1 :
        (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := A_orig.index o₁) (p := pt₁))
          ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨O_p.modAct 0 (A_orig.index o₁) U₁ w1, hU1w1_o⟩⟩ :
          H1RootGermV1 O_p 0 (A_orig.index o₁) pt₁) =
        Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1', ⟨w1, hw1_an⟩⟩ :=
      hModRig.2.1 O_p 0 (A_orig.index o₁) Ut1_O (h1SymbolCone Vt1') pt₁ (ho₁_idx.symm ▸ hLt1_com) hpt1_Vt1'
        U₁ ⟨w1, hw1_an⟩ hU1w1_o hU1_com hU1_fu_com
    have hEq_germ :
        (Quot.mk (H1RootGermRelV1 (O := O_p) (x := 0) (i := A_orig.index o₁) (p := pt₁))
          ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨O_p.modAct 0 (A_orig.index o₁) U₂ (O_p.tauMod 0 (A_orig.index o₁) (A_orig.index o₂) w2),
              hU2w2_o⟩⟩ : H1RootGermV1 O_p 0 (A_orig.index o₁) pt₁) =
        Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
          ⟨opModSmul c (O_p.modAct 0 (A_orig.index o₁) U₁ w1),
            s34a1m2b_opModIsAnalytic_smul hU1w1_o⟩⟩ :=
      s34a1m2b_rootGerm_eq (ho₁_idx.symm ▸ hLt1_com) hpt1_Vt1' (fun d' pt hpt => by
        have h := hEq_c u hu_Vt' d' pt ⟨hVt1'_sub' hpt.1, hpt.2⟩
        simpa only [ho₁_idx, ho₂_idx] using h)
    have hSmul_read :
        h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
          (Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨opModSmul c (O_p.modAct 0 (A_orig.index o₁) U₁ w1),
              s34a1m2b_opModIsAnalytic_smul hU1w1_o⟩⟩) =
        c * h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
          (Quot.mk _ ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
            ⟨O_p.modAct 0 (A_orig.index o₁) U₁ w1, hU1w1_o⟩⟩) := by
      have hR1 := s34a1m2b_angularRead_lin (A_orig.line o₁) (p, 0) ho₁_X pt₁
        ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
        ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
          ⟨opModSmul c (O_p.modAct 0 (A_orig.index o₁) U₁ w1), s34a1m2b_opModIsAnalytic_smul hU1w1_o⟩⟩
        (fun _ h => ⟨hVt1'_Ao1 h.1, h.2⟩)
      have hR2 := s34a1m2b_angularRead_lin (A_orig.line o₁) (p, 0) ho₁_X pt₁
        ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩
        ⟨Ut1_O, h1SymbolCone Vt1', ho₁_idx.symm ▸ hLt1_com, hpt1_Vt1',
          ⟨O_p.modAct 0 (A_orig.index o₁) U₁ w1, hU1w1_o⟩⟩
        (fun _ h => ⟨hVt1'_Ao1 h.1, h.2⟩)
      have hStd_eq : A_orig.standard o₁ (p, 0) = C₁.standard W₁.t ((conjCalibratedAffineHom J_aff₁_bar).base 0) := by
        rw [← hKStd1, ← hSame1.2.1]
      have hVt1'_C1 : Vt1' ⊆ C₁.V W₁.t := fun q hq => (hRec1.1 W₁.t).2.1 ▸ W₁.in_target (hVt1_sub (hVt1'_sub1 hq))
      have hC1_X : (conjCalibratedAffineHom J_aff₁_bar).base 0 ∈ C₁.X W₁.t := by
        have h : comp₁.affHom.base 0 ∈ C₁.X W₁.t := (hRec1.1 W₁.t).2.2.1 ▸ W₁.target_base
        have hBase1_eq : comp₁.affHom.base 0 = (conjCalibratedAffineHom J_aff₁_bar).base 0 :=
          congrArg (·.base 0) hComp1_aff
        exact (congrArg (· ∈ C₁.X W₁.t) hBase1_eq).mp h
      have hSm := (hStd1 W₁.t hC1_X Vt1' hVt1'_o hVt1'_C1).2 c _ hU1w1_o
      have hP0 : opModPrincipal 0 (A_orig.standard o₁ (p, 0) (opModSmul c (O_p.modAct 0 (A_orig.index o₁) U₁ w1)))
            pt₁.1 pt₁.2 =
          c * opModPrincipal 0 (A_orig.standard o₁ (p, 0) (O_p.modAct 0 (A_orig.index o₁) U₁ w1)) pt₁.1 pt₁.2 := by
        rw [hStd_eq]; exact hSm 0 pt₁ hpt1_Vt1'
      rw [hR1, hR2, hP0]; ring
    have hChain := (congrArg (h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩)
      (hStripU2.symm.trans hEq_germ)).trans
      (hSmul_read.trans (congrArg (c * ·)
        (congrArg (h1GermAngularReadV1 (A_orig.line o₁) (p, 0) ho₁_X pt₁ ⟨hVt1'_Ao1 hpt1_Vt1'.1, one_ne_zero⟩) hStripU1)))
    have hRT : O_p.rootTrans (A_orig.index o₁) (A_orig.index o₂) 0
          (O_p.modPatch (A_orig.index o₁)).1 (O_p.modPatch (A_orig.index o₁)).2 pt₁.1 =
        O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 := by
      rw [ho₁_idx, ho₂_idx]
    rw [hRT] at hAng_t
    exact hAng_t.symm.trans hChain
  -- Eq (4): Rewrite `hEq_W1` and `hEq_W2` in terms of `T₁, T₂, S₁, S₂`.
  have hT1_S1 : T₁ = ((O_p.coneFrame 0 / Obar_p.coneFrame 0) * W₁.contactFactor q₁) * S₁ := by
    have hL1 := hModRig.2.2.2.2 C_comp1 W₁.target_base W₁.target_index pt₁
      ⟨W₁.in_target (hVt1_sub (hVt1'_sub1 hpt1_Vt1'.1)), one_ne_zero⟩
      ⟨Ut1, h1SymbolCone Vt1', hLt1', hpt1_Vt1', ⟨w1, hw1_an⟩⟩
      (fun _ h => ⟨W₁.in_target (hVt1_sub (hVt1'_sub1 h.1)), h.2⟩)
    rw [hL1, hRead_o1_eq ⟨w1, hw1_an⟩] at hEq_W1
    have hCone1 : R₁.coneFrame (comp₁.affHom.base 0) / Rbar₁.coneFrame 0 = O_p.coneFrame 0 / Obar_p.coneFrame 0 := by
      rw [hBase1', href1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [Rbar₁, Obar_p, conjOpTuple]
      rw [href1b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    rwa [hCone1] at hEq_W1
  have hT2_S2 : T₂ = ((O_p.coneFrame 0 / Obar_p.coneFrame 0) * W₂.contactFactor q₂) * S₂ := by
    have hL2 := hModRig.2.2.2.2 C_comp2 W₂.target_base W₂.target_index pt₂
      ⟨W₂.in_target (hVt2_sub (hVt2'_sub hpt2_Vt2'.1)), one_ne_zero⟩
      ⟨Ut2, h1SymbolCone Vt2', hLt2', hpt2_Vt2', ⟨w2, hw2_an⟩⟩
      (fun _ h => ⟨W₂.in_target (hVt2_sub (hVt2'_sub h.1)), h.2⟩)
    rw [hL2, hRead_o2_eq ⟨w2, hw2_an⟩] at hEq_W2
    have hCone2 : R₂.coneFrame (comp₂.affHom.base 0) / Rbar₂.coneFrame 0 = O_p.coneFrame 0 / Obar_p.coneFrame 0 := by
      rw [hBase2', href2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [Rbar₂, Obar_p, conjOpTuple]
      rw [href2b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    rwa [hCone2] at hEq_W2
  -- Eq (5): `S₂ = Obar_p.rootTrans a₂' a₁' * S₁` via B3 conjugated read + `A_orig.angular` at `(pbar, 0)`.
  have hS2_S1 : S₂ = Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 * S₁ := by
    have hConjW : ∀ (V : Set H3ModQ) (o : α) (sub : V ⊆ {q | (![star (q 1), star (q 0)] : H3ModQ) ∈ A_orig.V o}),
        opConjModDom (h1SymbolCone V) ⊆ h1SymbolCone (A_orig.V o) := fun V o sub pt hpt =>
      ⟨by have h : (![star ((![(conjAngular pt.1).1, (conjAngular pt.1).2] : H3ModQ) 1),
              star ((![(conjAngular pt.1).1, (conjAngular pt.1).2] : H3ModQ) 0)] : H3ModQ) ∈ A_orig.V o :=
            sub hpt.1
          have hEq : (![star ((![(conjAngular pt.1).1, (conjAngular pt.1).2] : H3ModQ) 1),
              star ((![(conjAngular pt.1).1, (conjAngular pt.1).2] : H3ModQ) 0)] : H3ModQ) =
              ![pt.1.1, pt.1.2] := funext fun l => by fin_cases l <;> simp [conjAngular]
          rwa [hEq] at h,
        star_ne_zero.mp hpt.2⟩
    have hSub_ob1 : Vs1_ov ⊆ {q | (![star (q 1), star (q 0)] : H3ModQ) ∈ A_orig.V ob₁} := fun q hq =>
      hKVb1 ob₁ ▸ (hOldBar1 W₁.s).2.2.2 (hVs1_sub hq.1).2
    have hSub_ob2 : Vs2' ⊆ {q | (![star (q 1), star (q 0)] : H3ModQ) ∈ A_orig.V ob₂} := fun q hq =>
      hKVb2 ob₂ ▸ (hOldBar2 W₂.s).2.2.2 (hVs2_sub (hVs2'_sub hq)).2
    have hLs1_ov_pbar : OpModDomLiftsInto O_pbar 0 (A_orig.index ob₁) (f1ConjPhaseSet Us1)
        (opConjModDom (h1SymbolCone Vs1_ov)) := by
      rw [hob₁_idx]
      exact s34a1m2b_lift_to_orig hOpb href1b (s34a1m2b_lift_conj
        (s34a1m2b_lift_restrict_W hLs1 (s34a1m2b_h1SymbolCone_open hVs1ov_o) s34a1m2b_h1SymbolCone_conic
          (fun _ h => ⟨h.1.1, h.2⟩)))
    have hLs2'_pbar : OpModDomLiftsInto O_pbar 0 (A_orig.index ob₂) (f1ConjPhaseSet Us2)
        (opConjModDom (h1SymbolCone Vs2')) := by
      rw [hob₂_idx]; exact s34a1m2b_lift_to_orig hOpb href2b (s34a1m2b_lift_conj hLs2')
    have hps1c : (conjAngular ps₁.1, (1 : ℂ)) ∈ opConjModDom (h1SymbolCone Vs1_ov) := by
      change (conjAngular (conjAngular ps₁.1), star (1 : ℂ)) ∈ h1SymbolCone Vs1_ov
      rw [s34a1m2b_conjAngular_invol, star_one]; exact ⟨by rw [s34a1m2b_vec2_eta]; exact hqs1_Vs1ov, one_ne_zero⟩
    have hps2c : (conjAngular ps₂.1, (1 : ℂ)) ∈ opConjModDom (h1SymbolCone Vs2') := by
      change (conjAngular (conjAngular ps₂.1), star (1 : ℂ)) ∈ h1SymbolCone Vs2'
      rw [s34a1m2b_conjAngular_invol, star_one]; exact ⟨by rw [s34a1m2b_vec2_eta]; exact hqs2_Vs2', one_ne_zero⟩
    have huc_an : opModIsAnalytic 0 (opConjModDom (h1SymbolCone Vs1_ov)) (opModSecConj u) :=
      s34a1m2b_opModIsAnalytic_conj hC2a (s34a1m2b_h1SymbolCone_open hVs1ov_o) s34a1m2b_h1SymbolCone_conic hu_Vs1ov
    have hv2c_eq : opModSecConj v2 = O_pbar.tauMod 0 a₂' a₁' (opModSecConj u) := by
      dsimp only [v2, Obar_p, conjOpTuple]; rw [hSig0, s34a1m2b_opModSecConj_invol]
    have hv2c_an : opModIsAnalytic 0 (opConjModDom (h1SymbolCone Vs2'))
        (O_pbar.tauMod 0 (A_orig.index ob₂) (A_orig.index ob₁) (opModSecConj u)) := by
      rw [hob₁_idx, hob₂_idx, ← hv2c_eq]
      exact s34a1m2b_opModIsAnalytic_conj hC2a (s34a1m2b_h1SymbolCone_open hVs2'_o) s34a1m2b_h1SymbolCone_conic hv2_an
    have hps1c_in : (conjAngular ps₁.1, (1 : ℂ)) ∈ h1SymbolCone (A_orig.V ob₁) := hConjW _ ob₁ hSub_ob1 hps1c
    have hps2c_in : (conjAngular ps₂.1, (1 : ℂ)) ∈ h1SymbolCone (A_orig.V ob₂) := hConjW _ ob₂ hSub_ob2 hps2c
    have hAng_pbar := A_orig.angular ob₂ ob₁ (pbar, 0) hob₂_X hob₁_X
      (f1ConjPhaseSet Us2) (f1ConjPhaseSet Us1)
      (opConjModDom (h1SymbolCone Vs2')) (opConjModDom (h1SymbolCone Vs1_ov))
      (by rw [hob₁_idx, hob₂_idx]; exact s34a1m2b_ovPair_conj hOv_s)
      hLs2'_pbar hLs1_ov_pbar (hConjW _ ob₂ hSub_ob2) (hConjW _ ob₁ hSub_ob1)
      (conjAngular ps₂.1, 1) (conjAngular ps₁.1, 1)
      (by
        rw [hob₁_idx, hob₂_idx, ← s34a1m2b_conjAngular_p1p1Coord]
        change conjAngular (p1p1Coord (Obar_p.modPatch a₂') (Obar_p.modPatch a₁') ps₂.1) = conjAngular ps₁.1
        rw [hCoord_s.2.2])
      hps2c hps1c hps2c_in hps1c_in
      ⟨opModSecConj u, huc_an⟩ hv2c_an
    have hS1_star : S₁ = star (h1GermAngularReadV1 (A_orig.line ob₁) (pbar, 0) hob₁_X
        (conjAngular ps₁.1, 1) hps1c_in
        (Quot.mk _ ⟨f1ConjPhaseSet Us1, opConjModDom (h1SymbolCone Vs1_ov), hLs1_ov_pbar, hps1c,
          ⟨opModSecConj u, huc_an⟩⟩)) := by
      have h1 := hModRig.2.2.2.2 Cbar₁ W₁.source_base W₁.source_index ps₁
        ⟨(hVs1_sub (hVs1'_sub1 hps1_Vs1'.1)).2, one_ne_zero⟩
        ⟨Us1, h1SymbolCone Vs1', hLs1', hps1_Vs1', ⟨u, hu_Vs1'⟩⟩
        (fun _ h => ⟨(hVs1_sub (hVs1'_sub1 h.1)).2, h.2⟩)
      have h2 := hReadBar1 W₁.s 0 W₁.source_base ps₁ ⟨(hVs1_sub (hVs1'_sub1 hps1_Vs1'.1)).2, one_ne_zero⟩
        ⟨Us1, h1SymbolCone Vs1', W₁.source_index.symm ▸ hLs1', hps1_Vs1', ⟨u, hu_Vs1'⟩⟩
        (fun _ h => ⟨(hVs1_sub (hVs1'_sub1 h.1)).2, h.2⟩)
      have h3 := s34a1m2b_angularRead_lin (Cbar₁.line W₁.s) 0 W₁.source_base ps₁
        ⟨(hVs1_sub (hVs1'_sub1 hps1_Vs1'.1)).2, one_ne_zero⟩
        ⟨Us1, h1SymbolCone Vs1', W₁.source_index.symm ▸ hLs1', hps1_Vs1', ⟨u, hu_Vs1'⟩⟩
        (fun _ h => ⟨(hVs1_sub (hVs1'_sub1 h.1)).2, h.2⟩)
      have h4 := s34a1m2b_angularRead_lin (A_orig.line ob₁) (pbar, 0) hob₁_X (conjAngular ps₁.1, 1)
        hps1c_in
        ⟨f1ConjPhaseSet Us1, opConjModDom (h1SymbolCone Vs1_ov), hLs1_ov_pbar, hps1c, ⟨opModSecConj u, huc_an⟩⟩
        (hConjW _ ob₁ hSub_ob1)
      dsimp only [S₁]; rw [h1, ← h3, h2, h4, hKLineb1, hKStdb1]
      dsimp only [ob₁, pbar, ps₁, h1ProjectiveAngleV1, conjAngular]
      rw [s34a1m2b_vec2_eta, star_one]
    have hS2_star : S₂ = star (h1GermAngularReadV1 (A_orig.line ob₂) (pbar, 0) hob₂_X
        (conjAngular ps₂.1, 1) hps2c_in
        (Quot.mk _ ⟨f1ConjPhaseSet Us2, opConjModDom (h1SymbolCone Vs2'), hLs2'_pbar, hps2c,
          ⟨O_pbar.tauMod 0 (A_orig.index ob₂) (A_orig.index ob₁) (opModSecConj u), hv2c_an⟩⟩)) := by
      have h1 := hModRig.2.2.2.2 Cbar₂ W₂.source_base W₂.source_index ps₂
        ⟨(hVs2_sub (hVs2'_sub hps2_Vs2'.1)).2, one_ne_zero⟩
        ⟨Us2, h1SymbolCone Vs2', hLs2', hps2_Vs2', ⟨v2, hv2_an⟩⟩
        (fun _ h => ⟨(hVs2_sub (hVs2'_sub h.1)).2, h.2⟩)
      have h2 := hReadBar2 W₂.s 0 W₂.source_base ps₂ ⟨(hVs2_sub (hVs2'_sub hps2_Vs2'.1)).2, one_ne_zero⟩
        ⟨Us2, h1SymbolCone Vs2', W₂.source_index.symm ▸ hLs2', hps2_Vs2', ⟨v2, hv2_an⟩⟩
        (fun _ h => ⟨(hVs2_sub (hVs2'_sub h.1)).2, h.2⟩)
      have h3 := s34a1m2b_angularRead_lin (Cbar₂.line W₂.s) 0 W₂.source_base ps₂
        ⟨(hVs2_sub (hVs2'_sub hps2_Vs2'.1)).2, one_ne_zero⟩
        ⟨Us2, h1SymbolCone Vs2', W₂.source_index.symm ▸ hLs2', hps2_Vs2', ⟨v2, hv2_an⟩⟩
        (fun _ h => ⟨(hVs2_sub (hVs2'_sub h.1)).2, h.2⟩)
      have h4 := s34a1m2b_angularRead_lin (A_orig.line ob₂) (pbar, 0) hob₂_X (conjAngular ps₂.1, 1)
        hps2c_in
        ⟨f1ConjPhaseSet Us2, opConjModDom (h1SymbolCone Vs2'), hLs2'_pbar, hps2c,
          ⟨O_pbar.tauMod 0 (A_orig.index ob₂) (A_orig.index ob₁) (opModSecConj u), hv2c_an⟩⟩
        (hConjW _ ob₂ hSub_ob2)
      dsimp only [S₂]; rw [h1, ← h3, h2, h4, hKLineb2, hKStdb2]
      dsimp only [ob₂, pbar, ps₂, h1ProjectiveAngleV1, conjAngular]
      have hv2c' : opModSecConj v2 =
          O_pbar.tauMod 0 (A_orig.index (oldBar₂ W₂.s)) (A_orig.index (oldBar₁ W₁.s)) (opModSecConj u) := by
        rw [hob₁_idx, hob₂_idx]; exact hv2c_eq
      rw [← hv2c', s34a1m2b_vec2_eta, star_one]
    rw [hS2_star, hS1_star, hAng_pbar, star_mul']
    have hRT : star (O_pbar.rootTrans (A_orig.index ob₂) (A_orig.index ob₁) 0
          (O_pbar.modPatch (A_orig.index ob₂)).1 (O_pbar.modPatch (A_orig.index ob₂)).2 (conjAngular ps₂.1)) =
        Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 := by
      rw [hob₁_idx, hob₂_idx]
      dsimp only [Obar_p, conjOpTuple]; rw [hSig0]
    rw [hRT]
  -- Nonvanishing of `S₁` from `W₁.P.spec` (`γ q₁ ≠ 0`).
  have hS1_ne : S₁ ≠ 0 := by
    have hSpec_γ := W₁.P.spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (h4SingleRootSliceLineV1 Cbar₁ W₁.source_base W₁.source_index)
      (h4SingleRootSliceLineV1 C_comp1 W₁.target_base W₁.target_index)
      (Set.mem_singleton _) (Set.mem_singleton _)
      (Cbar₁.open_angle W₁.s) (C_comp1.open_angle W₁.t)
      (fun W hWo hWsub => hStdBar1 W₁.s W₁.source_base W hWo hWsub)
      (fun W hWo hWsub => hRec1.2 hStd1 W₁.t W₁.target_base W hWo hWsub)
    have hq1_B : q₁ ∈ (W₁.P.target ∩ C_comp1.V W₁.t) ∩ W₁.P.angle ⁻¹' Cbar₁.V W₁.s :=
      ⟨⟨W₁.in_parent hq1_W, W₁.in_target hq1_W⟩, W₁.in_source hq1_W⟩
    have hγ_ne := (hSpec_γ.2 q₁ hq1_B).1
    have hS1_as : S₁ = (Cbar₁.line W₁.s).frame.line (0, qs₁) 1 *
        opModPrincipal 0 (Cbar₁.standard W₁.s 0 u) (qs₁ 0, qs₁ 1) 1 := by
      have h1 := hModRig.2.2.2.2 Cbar₁ W₁.source_base W₁.source_index ps₁
        ⟨(hVs1_sub (hVs1'_sub1 hps1_Vs1'.1)).2, one_ne_zero⟩
        ⟨Us1, h1SymbolCone Vs1', hLs1', hps1_Vs1', ⟨u, hu_Vs1'⟩⟩
        (fun _ h => ⟨(hVs1_sub (hVs1'_sub1 h.1)).2, h.2⟩)
      simpa only [ps₁, h1ProjectiveAngleV1, s34a1m2b_vec2_eta] using h1
    intro h0
    apply hγ_ne
    have h0' : (h4SingleRootSliceLineV1 Cbar₁ W₁.source_base W₁.source_index).frame.line (0, qs₁) 1 *
        opModPrincipal 0 (Cbar₁.standard W₁.s 0 u) (qs₁ 0, qs₁ 1) 1 = 0 := by
      have hEqF : ∀ {ι0 α0 : Type} [Fintype α0] {O0 : IndependentOperatorTuple ι0}
          {r0 : MPt → ι0 → H3ModQ → Prop} {x0 : MPt}
          (A0 : H1SlitProjectiveCalibrationAtlasV1 (α := α0) (fun _ => O0) (fun _ => x0) r0)
          {a0 : α0} (hx0 : x0 ∈ A0.X a0) {i0 : ι0} (hi0 : A0.index a0 = i0) (q0 : H3ModQ),
          (h4SingleRootSliceLineV1 A0 hx0 hi0).frame.line (x0, q0) 1 = (A0.line a0).frame.line (x0, q0) 1 := by
        intro _ _ _ _ _ _ _ _ _ _ hi0 _; subst hi0; rfl
      rw [hEqF Cbar₁ W₁.source_base W₁.source_index qs₁, ← hS1_as]; exact h0
    dsimp only; rw [h0', div_zero]
  -- Combine `hT1_T2`, `hT1_S1`, `hT2_S2`, `hS2_S1` with `skyFrame` transition laws and `hJrevCoc_pt`!
  let y₁' := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1) b₁'
  let y₁ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₁').1 (Obar_p.modPatch a₁').2 ps₁.1) a₁'
  let y₂ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1) a₂'
  have hSky_O : O_p.cY b₁' b₂' y₁' * O_p.skyFrame 0 b₁' pt₁.1 =
      O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 * O_p.skyFrame 0 b₂' pt₂.1 := by
    have h := hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b₁' b₂' pt₁ (hOv_t.2.2.2.2.2.1 hpt1_Vt1')
    dsimp only at h
    rwa [hCoord_t.2.2] at h
  have hSky_Ob : Obar_p.cY a₂' a₁' y₂ * Obar_p.skyFrame 0 a₂' ps₂.1 =
      Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 * Obar_p.skyFrame 0 a₁' ps₁.1 := by
    have h := hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a₂' a₁' ps₂ (hOv_s.2.2.2.2.2.1 hps2_Vs2')
    dsimp only at h
    rwa [hCoord_s.2.2] at h
  have hcOb_inv : Obar_p.cY a₂' a₁' y₂ = (Obar_p.cY a₁' a₂' y₁)⁻¹ := by
    dsimp only [y₂]; rw [← hJrevCoc_pt.2.2.1]; exact s34a1m2b_c_inv hAObar hLObar hJrevCoc_pt.2.1
  have hConeO_ne : O_p.coneFrame 0 ≠ 0 :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
      (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hConeOb_ne : Obar_p.coneFrame 0 ≠ 0 :=
    hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
      (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hSkO1_ne : O_p.skyFrame 0 b₁' pt₁.1 ≠ 0 :=
    (hModOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b₁' pt₁ hq1_dom).2
  have hSkOb1_ne : Obar_p.skyFrame 0 a₁' ps₁.1 ≠ 0 :=
    (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁' ps₁ hqs1_dom).2
  have hSkOb2_ne : Obar_p.skyFrame 0 a₂' ps₂.1 ≠ 0 :=
    (hModObar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂' ps₂ hqs2_dom).2
  have hcOb_ne : Obar_p.cY a₁' a₂' y₁ ≠ 0 := s34a1m2b_c_ne_zero hAObar hLObar hJrevCoc_pt.2.1
  have hJ1_ne : (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁ ≠ 0 := hJrevCoc_pt.2.2.2.2.2.1
  have hJ2_ne : (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ ≠ 0 := hJrevCoc_pt.2.2.2.2.2.2.1
  have hSkb1 : ∀ (c : Fin n₁) (q : ℂ × ℂ), Rbar₁.skyFrame 0 c q = Obar_p.skyFrame 0 (ref₁_bar c) q := fun c q => by
    dsimp only [Rbar₁, Obar_p, conjOpTuple]; rw [hSig0, href1b.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2]
  have hSkb2 : ∀ (c : Fin n₂) (q : ℂ × ℂ), Rbar₂.skyFrame 0 c q = Obar_p.skyFrame 0 (ref₂_bar c) q := fun c q => by
    dsimp only [Rbar₂, Obar_p, conjOpTuple]; rw [hSig0, href2b.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2]
  have hcf1 : W₁.contactFactor q₁ =
      ((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ * O_p.skyFrame 0 b₁' pt₁.1 / Obar_p.skyFrame 0 a₁' ps₁.1 := by
    dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor]
    have hU1_eq : comp₁.affHom.unit = (conjCalibratedAffineHom J_aff₁_bar).unit := congrArg (·.unit) hComp1_aff
    have hSk1 : R₁.skyFrame (comp₁.affHom.base 0) W₁.P.j (q₁ 0, q₁ 1) = R₁.skyFrame 0 W₁.P.j (q₁ 0, q₁ 1) :=
      congrArg (fun x => R₁.skyFrame x W₁.P.j (q₁ 0, q₁ 1)) hBase1'
    rw [hU1_eq, hSk1, href1.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2, hJrevCoc_pt.2.2.2.2.2.2.2.1, hSkb1]
  have hcf2 : W₂.contactFactor q₂ =
      ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ * O_p.skyFrame 0 b₂' pt₂.1 / Obar_p.skyFrame 0 a₂' ps₂.1 := by
    dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor]
    have hU2_eq : comp₂.affHom.unit = (conjCalibratedAffineHom J_aff₂_bar).unit := congrArg (·.unit) hComp2_aff
    have hSk2 : R₂.skyFrame (comp₂.affHom.base 0) W₂.P.j (q₂ 0, q₂ 1) = R₂.skyFrame 0 W₂.P.j (q₂ 0, q₂ 1) :=
      congrArg (fun x => R₂.skyFrame x W₂.P.j (q₂ 0, q₂ 1)) hBase2'
    rw [hU2_eq, hSk2, href2.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2, hJrevCoc_pt.2.2.2.2.2.2.2.2, hSkb2]
  have hRatio_eq : O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 *
      W₂.contactFactor q₂ * Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 =
      W₁.contactFactor q₁ := by
    rw [hcf1, hcf2]
    have h1 : Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 /
        Obar_p.skyFrame 0 a₂' ps₂.1 =
        (Obar_p.cY a₁' a₂' y₁)⁻¹ / Obar_p.skyFrame 0 a₁' ps₁.1 := by
      rw [← hcOb_inv, div_eq_div_iff hSkOb2_ne hSkOb1_ne, hSky_Ob]
    have h2 : O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 *
        O_p.skyFrame 0 b₂' pt₂.1 = O_p.cY b₁' b₂' y₁' * O_p.skyFrame 0 b₁' pt₁.1 := hSky_O.symm
    have h3 : ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ * O_p.cY b₁' b₂' y₁' *
        (Obar_p.cY a₁' a₂' y₁)⁻¹ = ((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ := by
      apply mul_left_cancel₀ hJ2_ne
      apply mul_right_cancel₀ hcOb_ne
      apply mul_right_cancel₀ hJ1_ne
      calc (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ *
            (((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ * O_p.cY b₁' b₂' y₁' *
              (Obar_p.cY a₁' a₂' y₁)⁻¹) * Obar_p.cY a₁' a₂' y₁ *
            (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁
          = ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ *
              ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹) *
            ((Obar_p.cY a₁' a₂' y₁)⁻¹ * Obar_p.cY a₁' a₂' y₁) *
            (O_p.cY b₁' b₂' y₁' * (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁) := by ring
        _ = O_p.cY b₁' b₂' y₁' * (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁ := by
            rw [mul_inv_cancel₀ hJ2_ne, inv_mul_cancel₀ hcOb_ne, one_mul, one_mul]
        _ = (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ * Obar_p.cY a₁' a₂' y₁ :=
            hJrevCoc_pt.2.2.2.2.1.symm
        _ = (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ *
              ((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ * Obar_p.cY a₁' a₂' y₁ *
              (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁ := by
            rw [show (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ *
              ((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ * Obar_p.cY a₁' a₂' y₁ *
              (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁ =
              (conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂ * Obar_p.cY a₁' a₂' y₁ *
              (((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ *
                (conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁) by ring,
              inv_mul_cancel₀ hJ1_ne, mul_one]
    calc O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 *
          (((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ * O_p.skyFrame 0 b₂' pt₂.1 /
            Obar_p.skyFrame 0 a₂' ps₂.1) *
          Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1
        = ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ *
          (O_p.rootTrans b₁' b₂' 0 (O_p.modPatch b₁').1 (O_p.modPatch b₁').2 pt₁.1 * O_p.skyFrame 0 b₂' pt₂.1) *
          (Obar_p.rootTrans a₂' a₁' 0 (Obar_p.modPatch a₂').1 (Obar_p.modPatch a₂').2 ps₂.1 /
            Obar_p.skyFrame 0 a₂' ps₂.1) := by ring
      _ = ((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ *
          (O_p.cY b₁' b₂' y₁' * O_p.skyFrame 0 b₁' pt₁.1) *
          ((Obar_p.cY a₁' a₂' y₁)⁻¹ / Obar_p.skyFrame 0 a₁' ps₁.1) := by rw [h2, h1]
      _ = (((conjCalibratedAffineHom J_aff₂_bar).unit i₂' j₂' y₂)⁻¹ * O_p.cY b₁' b₂' y₁' *
            (Obar_p.cY a₁' a₂' y₁)⁻¹) * O_p.skyFrame 0 b₁' pt₁.1 / Obar_p.skyFrame 0 a₁' ps₁.1 := by ring
      _ = ((conjCalibratedAffineHom J_aff₁_bar).unit i₁' j₁' y₁)⁻¹ * O_p.skyFrame 0 b₁' pt₁.1 /
            Obar_p.skyFrame 0 a₁' ps₁.1 := by rw [h3]
  have hT1_ne : T₁ ≠ 0 := by
    rw [hT1_S1, hcf1]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hConeO_ne hConeOb_ne)
      (div_ne_zero (mul_ne_zero (inv_ne_zero hJ1_ne) hSkO1_ne) hSkOb1_ne)) hS1_ne
  have hFinal : c * T₁ = 1 * T₁ := by
    rw [one_mul, ← hT1_T2, hT2_S2, hS2_S1, hT1_S1, ← hRatio_eq]; ring
  exact mul_right_cancel₀ hT1_ne hFinal

end ProjectiveTwistorEinsteinGerms.Cards

end
