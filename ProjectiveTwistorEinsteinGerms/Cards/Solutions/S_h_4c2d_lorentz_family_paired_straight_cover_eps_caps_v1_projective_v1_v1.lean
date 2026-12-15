module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_finite_read_cap_radius_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of `T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1`
Copy of the registered S3.3b2b1b proof (from `s3-2b0`, `s3-3b2b1b0`, `s3-3b2b1b1`) with
`ρ_op_min := min (min ρ_op ρ_op_bar) (min ε (min δ δ_bar))` and the extra `ε`-fineness Clause (6). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private abbrev S33b1bSky := ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})
private abbrev s33b1bSwapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
private abbrev s33b1bSwapConj (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])
private abbrev s33b1bConjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

/-! ### Section 1: Basic Helpers & Lean Modular Cell Records -/

private lemma s33b1b_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33b1b_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s33b1b_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s33b1b_conjVec_invol p.1) (star_star p.2)
private lemma s33b1b_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s33b1b_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s33b1b_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k)) (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k), IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s33b1b_conjParam_cont), ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩, fun _ hp => hp.1, fun _ => by ext p; simp [Set.mem_preimage, s33b1b_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩
private lemma s33b1b_h2ConicTube_mono {c : H2ContactPt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : h2ConicTube c r₁ ⊆ h2ConicTube c r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩
private lemma s33b1b_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33b1b_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have f : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := by
    rintro x y u v (⟨rfl, rfl⟩ | ⟨hxy, hu, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy.symm, inv_ne_zero hu, (inv_inv u).symm⟩
  exact ⟨f h.1, f h.2⟩
private lemma s33b1b_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) : P1P1Same a1 b1 z1 a3 b3 z3 := by
  have f : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t := by
    rintro x y w u v t (⟨rfl, rfl⟩ | ⟨hxy, hu, rfl⟩) (⟨rfl, rfl⟩ | ⟨hyw, hv, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hyw, hv, rfl⟩
    · exact Or.inr ⟨hxy, hu, rfl⟩
    · have hxw : x = w := by cases x <;> cases y <;> cases w <;> simp_all
      exact Or.inl ⟨hxw, (inv_inv u).symm⟩
  exact ⟨f h12.1 h23.1, f h12.2 h23.2⟩
private lemma s33b1b_p1p1Same_coord {a b : Bool} {τ : Bool × Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z τ.1 τ.2 w) :
    (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧ p1p1Coord (a, b) τ z = w := by
  have f : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v →
      (x ≠ y → u ≠ 0) ∧ (if x = y then u else u⁻¹) = v := by
    rintro x y u v (⟨rfl, rfl⟩ | ⟨hxy, hu, rfl⟩)
    · exact ⟨fun h => (h rfl).elim, by simp⟩
    · exact ⟨fun _ => hu, by simp only [hxy, ↓reduceIte]⟩
  obtain ⟨h1, e1⟩ := f h.1; obtain ⟨h2, e2⟩ := f h.2; exact ⟨h1, h2, Prod.ext e1 e2⟩
private lemma s33b1b_sky_same_coord {Lam : ℂ} {ι : Type} {Op : IndependentOperatorTuple ι}
    (hOp : IsIndependentOperatorObjectV2 Lam Op) {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} (hP : P1P1Same a1 b1 z1 a2 b2 z2)
    (i : ι) (hIn : AtlasInChart Op.OY (Op.Q 0 a2 b2 z2) i) :
    AtlasInChart Op.OY (Op.Q 0 a1 b1 z1) i ∧ atlasCoord Op.phiY (Op.Q 0 a1 b1 z1) i = atlasCoord Op.phiY (Op.Q 0 a2 b2 z2) i := by
  have hA := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hC := (hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds).1
  have hTr := s33b1b_atlasSame_trans hA (hC a1 b1 z1 a2 b2 z2 hP) (r := (i, atlasCoord Op.phiY (Op.Q 0 a2 b2 z2) i)) ⟨hIn, rfl⟩
  exact ⟨hTr.1, hTr.2⟩

private structure S33b1bDarboux (k : ℕ) where
  y_c : P9Pt
  r_0 : ℝ
  r_tgt : ℝ
  r_ov : ℝ
  Φ : H1PassiveParameterV1 k → P9Pt → P9Pt
  c : H1PassiveParameterV1 k → P9Pt → ℂ
  U_src : Set F1PhasePt
  U_tgt : Set F1PhasePt
  U_rev : Set F1PhasePt
  U_inv : Set F1PhasePt
  kQ : H1PassiveParameterV1 k → F1ZSym → F1ZSym
  kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym

private structure S33b1bStraight (k : ℕ) (α : Type) where
  c_st : α
  q_c : H3ModQ
  r_mod : ℝ
  r_mid : ℝ
  r_sq_ang : ℝ
  rZ_mod : ℝ
  rTh_mod : ℝ
  rZ_mid : ℝ
  rTh_mid : ℝ
  rZ_sq : ℝ
  rTh_sq : ℝ
  U_st_rev : Set F1PhasePt
  phi_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt
  phiInv_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt
  straight : H1PassiveParameterV1 k → F1ZSym → F1ZSym
  straightInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym
  iso : H1PassiveParameterV1 k → OpModSec → OpModSec
  isoInv : H1PassiveParameterV1 k → OpModSec → OpModSec

private structure S33b1bRaw (k : ℕ) where
  V_t1 : Set H3ModQ
  V_s1 : Set H3ModQ
  rZ_t1 : ℝ
  rTh_t1 : ℝ
  rZ_s1 : ℝ
  rTh_s1 : ℝ
  χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ
  χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ
  lam : H1PassiveParameterV1 k → H3ModQ → ℂ
  J : H1PassiveParameterV1 k → H3ModQ → ℂ
  A : H1PassiveParameterV1 k → OpModSec → OpModSec
  AInv : H1PassiveParameterV1 k → OpModSec → OpModSec

private structure S33b1bSide (k : ℕ) (ι α : Type) where
  ref : ι
  s_c : S33b1bSky
  D : S33b1bDarboux k
  St : S33b1bStraight k α
  Rw : S33b1bRaw k

private structure S33b1bCell (k : ℕ) (ι α : Type) where
  Ω_cell : Set (H1PassiveParameterV1 k)
  W_open : Set S33b1bSky
  fwd : S33b1bSide k ι α
  bar : S33b1bSide k ι α

private structure S33b1bCover (k : ℕ) (ι α : Type) where
  n : ℕ
  fwd : Fin n → S33b1bSide k ι α
  bar : Fin n → S33b1bSide k ι α
  chartSwap : Fin n → Fin n
  chartSwapBar : Fin n → Fin n

/-! ### Section 2: Compact Side / Straightening Predicates & Monotonicity -/

private def S33b1bSideProp {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (J_src J_opp : H1PassiveParameterV1 k → CalibratedAffineHom ι ι) (Ω_s : Set (H1PassiveParameterV1 k))
    (S1 S2 : S33b1bSide k ι α) : Prop :=
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
  let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
  let Φ_sym := fun p => f1ContactSymplect (S1.D.Φ p) (S1.D.c p)
  let ΦInv_sym := fun p => f1ContactSymplect (fun w => conjVec (S2.D.Φ (h4ConjParamV1 p) (conjVec w))) (fun w => (S1.D.c p (conjVec (S2.D.Φ (h4ConjParamV1 p) (conjVec w))))⁻¹)
  AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => S1.D.Φ q.1 q.2) (Ω_s ×ˢ Metric.ball S1.D.y_c S1.D.r_0) ∧
  (∀ p ∈ Ω_s, let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_opp pbar)
    Metric.ball S1.D.y_c S1.D.r_0 ⊆ (O p.1 p.2).UY S1.ref ∧ h2ConicTube (p9ToH2Pt S1.D.y_c) S1.D.r_0 ⊆ (O p.1 p.2).UOp S1.ref ∧
    (∀ y ∈ Metric.closedBall S1.D.y_c S1.D.r_tgt, conjVec (S1.D.Φ p y) ∈ Metric.ball S2.D.y_c S2.D.r_0) ∧
    (∀ y ∈ Metric.closedBall S1.D.y_c S1.D.r_ov, conjVec (S1.D.Φ p y) ∈ Metric.ball S2.D.y_c S2.D.r_tgt) ∧
    (∀ y ∈ Metric.ball S1.D.y_c S1.D.r_0,
      AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_src p).Vsrc (J_src p).f (S1.ref, y) (S2.ref, S1.D.Φ p y) ∧
      AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (S1.ref, y) (S2.ref, S1.D.Φ p y) ∧
      S1.D.c p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (S1.D.Φ p y) (fderiv ℂ (S1.D.Φ p) y v) = S1.D.c p y * p81ContactForm y v) ∧
      conjVec (S2.D.Φ pbar (conjVec (S1.D.Φ p y))) = y ∧ star (S2.D.c pbar (conjVec (S1.D.Φ p y))) * S1.D.c p y = 1)) ∧
  IsOpen S1.D.U_src ∧ f1IsConic S1.D.U_src ∧ S1.D.U_src ⊆ f1ConicSector ∧ IsOpen S1.D.U_tgt ∧ f1IsConic S1.D.U_tgt ∧ S1.D.U_tgt ⊆ f1ConicSector ∧
  IsOpen S1.D.U_rev ∧ f1IsConic S1.D.U_rev ∧ S1.D.U_rev ⊆ S1.D.U_src ∧ IsOpen S1.D.U_inv ∧ f1IsConic S1.D.U_inv ∧ S1.D.U_inv ⊆ S1.D.U_tgt ∧
  h2ConicTube (p9ToH2Pt S1.D.y_c) S1.D.r_0 ⊆ S1.D.U_inv ∧ h2ConicTube (p9ToH2Pt (conjVec S2.D.y_c)) S2.D.r_0 ⊆ S1.D.U_rev ∧
  (∀ p ∈ Ω_s, Set.MapsTo (Φ_sym p) S1.D.U_tgt S1.D.U_src ∧ Set.MapsTo (ΦInv_sym p) S1.D.U_rev S1.D.U_tgt ∧ Set.MapsTo (Φ_sym p) S1.D.U_inv S1.D.U_rev ∧
    (∀ q ∈ S1.D.U_tgt, ΦInv_sym p (Φ_sym p q) = q) ∧ (∀ w ∈ S1.D.U_rev, Φ_sym p (ΦInv_sym p w) = w) ∧
    f1IsSheafLocalOpMap S1.D.U_src S1.D.U_tgt (S1.D.kQ p) (Φ_sym p) ∧ f1IsSheafLocalOpMap S1.D.U_tgt S1.D.U_rev (S1.D.kInv p) (ΦInv_sym p) ∧
    (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ S1.D.U_src → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ S1.D.U_tgt →
      IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ S1.D.U_rev → V_rev ⊆ V_src → Set.MapsTo (Φ_sym p) V_tgt V_src → Set.MapsTo (ΦInv_sym p) V_rev V_tgt →
      ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (S1.D.kInv p (S1.D.kQ p P)) P) ∧
    (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ S1.D.U_tgt → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ S1.D.U_rev →
      IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ S1.D.U_inv → V_inv ⊆ V_tgt → Set.MapsTo (ΦInv_sym p) V_rev V_tgt → Set.MapsTo (Φ_sym p) V_inv V_rev →
      ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (S1.D.kQ p (S1.D.kInv p P)) P)) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → V_src ⊆ S1.D.U_src → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ S1.D.U_tgt →
    (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => S1.D.kQ p (P p))) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ S1.D.U_tgt → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ S1.D.U_rev →
    (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => S1.D.kInv p (P p))) ∧
  (∃ c_rt : α, F.base.rootAtlas.index c_rt = S1.ref ∧ ∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
    ∀ q : H3ModQ, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch S1.ref).1 ((O p.1 p.2).modPatch S1.ref).2 (q 0, q 1)) S1.ref →
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch S1.ref).1 ((O p.1 p.2).modPatch S1.ref).2 (q 0, q 1)) S1.ref ∈ Metric.ball S1.D.y_c S1.D.r_0 → q ∈ F.base.rootAtlas.V c_rt)

private lemma s33b1b_sideProp_mono {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {J_src J_opp : H1PassiveParameterV1 k → CalibratedAffineHom ι ι} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)}
    {S1 S2 : S33b1bSide k ι α} (hSub : Ω₁ ⊆ Ω₂)
    (h : S33b1bSideProp F J_src J_opp Ω₂ S1 S2) : S33b1bSideProp F J_src J_opp Ω₁ S1 S2 := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, c_rt, hci, hRt⟩
  exact ⟨a1.mono (Set.prod_mono hSub subset_rfl), fun p hp => a2 p (hSub hp), a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    fun p hp => a17 p (hSub hp), fun Ω'' V_src V_tgt m P h1 h2 => a18 Ω'' V_src V_tgt m P h1 (h2.trans hSub),
    fun Ω'' V_tgt V_rev m P h1 h2 => a19 Ω'' V_tgt V_rev m P h1 (h2.trans hSub), ⟨c_rt, hci, fun p hp => hRt p (hSub hp)⟩⟩

private def S33b1bStraightProp {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p_c : H1PassiveParameterV1 k) (Ω_s : Set (H1PassiveParameterV1 k)) (S1 S2 : S33b1bSide k ι α) : Prop :=
  let V_mod := Metric.ball S1.St.q_c S1.St.r_mod; let V_mid := Metric.ball S1.St.q_c S1.St.r_mid; let V_sq := Metric.ball S1.St.q_c S1.St.r_sq_ang
  let V_mod_bar := Metric.ball S2.St.q_c S2.St.r_mod; let V_mid_bar := Metric.ball S2.St.q_c S2.St.r_mid
  let Φ_sym := fun p => f1ContactSymplect (S1.D.Φ p) (S1.D.c p)
  let ΦInv_sym := fun p => f1ContactSymplect (fun w => conjVec (S2.D.Φ (h4ConjParamV1 p) (conjVec w))) (fun w => (S1.D.c p (conjVec (S2.D.Φ (h4ConjParamV1 p) (conjVec w))))⁻¹)
  let Φ_std := fun p pt => s33b1bSwapConj (S2.St.phiInv_st (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (S1.St.phi_st p pt))))
  let Φ_stdInv := fun p z => S1.St.phiInv_st p (ΦInv_sym p (g5ConjPhasePt (S2.St.phi_st (h4ConjParamV1 p) (s33b1bSwapConj z))))
  let ψ_std := fun p S => S1.St.straight p (S1.D.kQ p (f1ZConj (S2.St.straightInv (h4ConjParamV1 p) (h4LinearBaseOp s33b1bSwapM (f1ZConj S)))))
  let ψ_stdInv := fun p T => h4LinearBaseOp s33b1bSwapM (f1ZConj (S2.St.straight (h4ConjParamV1 p) (f1ZConj (S1.D.kInv p (S1.St.straightInv p T)))))
  F.base.rootAtlas.index S1.St.c_st = S1.ref ∧
  (∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X S1.St.c_st ∧ (O p.1 p.2).modPatch S1.ref = (O p_c.1 p_c.2).modPatch S1.ref) ∧
  (0 < S1.St.r_sq_ang ∧ S1.St.r_sq_ang < S1.St.r_mid ∧ S1.St.r_mid < S1.St.r_mod ∧ V_mod ⊆ F.base.rootAtlas.V S1.St.c_st) ∧
  (0 < S1.St.rZ_sq ∧ S1.St.rZ_sq ≤ S1.St.rZ_mid ∧ S1.St.rZ_mid ≤ S1.St.rZ_mod ∧ S1.St.rZ_mod ≤ S1.Rw.rZ_t1) ∧
  (0 < S1.St.rTh_sq ∧ S1.St.rTh_sq ≤ S1.St.rTh_mid ∧ S1.St.rTh_mid ≤ S1.St.rTh_mod ∧ S1.St.rTh_mod ≤ S1.Rw.rTh_t1) ∧
  (S2.St.rZ_mod ≤ S1.Rw.rZ_s1 ∧ S2.St.rTh_mod ≤ S1.Rw.rTh_s1) ∧
  IsOpen S1.St.U_st_rev ∧ f1IsConic S1.St.U_st_rev ∧ S1.St.U_st_rev ⊆ h2ConicTube (p9ToH2Pt S1.D.y_c) S1.D.r_tgt ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => S1.St.phi_st x.1 x.2) (Ω_s ×ˢ h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod) ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => S1.St.phiInv_st x.1 x.2) (Ω_s ×ˢ S1.St.U_st_rev) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp S1.ref) →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod → (∀ p ∈ Ω'', Set.MapsTo (S1.St.phi_st p) V_tgt V_src) →
    f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => S1.St.straight p (P p))) ∧
  (∀ p ∈ Ω_s,
    H1ChosenStraighteningV1 (O p.1 p.2) 0 S1.ref (S1.St.q_c 0, S1.St.q_c 1) V_mod S1.St.rZ_mod S1.St.rTh_mod (S1.St.phi_st p) (S1.St.straight p) (S1.St.iso p) (S1.St.isoInv p) ∧
    Set.MapsTo (S1.St.phi_st p) (h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod) S1.St.U_st_rev ∧
    Set.MapsTo (S1.St.phi_st p) (h3Tube V_sq S1.St.rZ_sq S1.St.rTh_sq) (h2ConicTube (p9ToH2Pt S1.D.y_c) (S1.D.r_ov / 2 / 2)) ∧
    (∀ pt ∈ h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod, S1.St.phiInv_st p (S1.St.phi_st p pt) = pt) ∧
    (∀ z ∈ S1.St.U_st_rev, S1.St.phi_st p (S1.St.phiInv_st p z) = z) ∧
    (∀ z ∈ S1.St.U_st_rev, ∀ c' : ℂ, c' ≠ 0 → S1.St.phiInv_st p (z.1, c' • z.2) = ((S1.St.phiInv_st p z).1, c' • (S1.St.phiInv_st p z).2)) ∧
    f1IsSheafLocalOpMap (h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod) (S1.St.U_st_rev ∩ S1.St.phiInv_st p ⁻¹' h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod) (S1.St.straightInv p) (S1.St.phiInv_st p) ∧
    (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod S1.St.rZ_mod S1.St.rTh_mod → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (S1.St.straight p (S1.St.straightInv p Q)) Q) ∧
    (∀ q ∈ V_mod, let σ := (O p.1 p.2).modPatch S1.ref; AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) S1.ref ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) S1.ref ∈ Metric.ball S1.D.y_c S1.D.r_tgt) ∧
    (∀ q ∈ V_sq, let σ := (O p.1 p.2).modPatch S1.ref
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) S1.ref ∈ Metric.ball S1.D.y_c (S1.D.r_ov / 2 / 2) ∧
      conjVec (S1.D.Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) S1.ref)) ∈ Metric.ball S2.D.y_c (S2.D.r_ov / 2 / 2)) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (S1.St.iso p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard S1.St.c_st (p, (0 : MPt)) v) pt.1 pt.2) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard S1.St.c_st (p, (0 : MPt)) (S1.St.isoInv p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) ∧
  IsOpen S1.Rw.V_t1 ∧ V_mod ⊆ S1.Rw.V_t1 ∧ IsOpen S1.Rw.V_s1 ∧ s33b1bConjAng ⁻¹' V_mod_bar ⊆ S1.Rw.V_s1 ∧
  0 < S1.Rw.rZ_t1 ∧ 0 < S1.Rw.rTh_t1 ∧ 0 < S1.Rw.rZ_s1 ∧ 0 < S1.Rw.rTh_s1 ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2) (Ω_s ×ˢ h3Tube S1.Rw.V_t1 S1.Rw.rZ_t1 S1.Rw.rTh_t1) ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2) (Ω_s ×ˢ h3Tube S1.Rw.V_s1 S1.Rw.rZ_s1 S1.Rw.rTh_s1) ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => S1.Rw.χ x.1 x.2) (Ω_s ×ˢ S1.Rw.V_t1) ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => S1.Rw.χInv x.1 x.2) (Ω_s ×ˢ S1.Rw.V_s1) ∧
  AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => S1.Rw.J x.1 x.2) (Ω_s ×ˢ S1.Rw.V_t1) ∧
  h4JointModuleFamilyV1 Ω_s S1.Rw.V_t1 0 (fun p => S1.Rw.A p opModGen0) ∧
  (∀ p ∈ Ω_s,
    Set.MapsTo (fun pt => Φ_sym p (S1.St.phi_st p pt)) (h3Tube V_mid S1.St.rZ_mid S1.St.rTh_mid) (f1ConjPhaseSet S2.St.U_st_rev) ∧
    Set.MapsTo (S1.Rw.χ p) V_mid (s33b1bConjAng ⁻¹' V_mod_bar) ∧
    Set.MapsTo (Φ_std p) (h3Tube V_mid S1.St.rZ_mid S1.St.rTh_mid) (h3Tube (s33b1bConjAng ⁻¹' V_mod_bar) S2.St.rZ_mod S2.St.rTh_mod) ∧
    Set.MapsTo (S1.Rw.χ p) V_sq (s33b1bConjAng ⁻¹' V_mid_bar) ∧
    Set.MapsTo (Φ_std p) (h3Tube V_sq S1.St.rZ_sq S1.St.rTh_sq) (h3Tube (s33b1bConjAng ⁻¹' V_mid_bar) S2.St.rZ_mid S2.St.rTh_mid) ∧
    (∀ q ∈ S1.Rw.V_t1, S1.Rw.χ p q ∈ S1.Rw.V_s1 ∧ S1.Rw.χInv p (S1.Rw.χ p q) = q ∧ S1.Rw.lam p q ≠ 0 ∧ S1.Rw.J p q ≠ 0 ∧
      (S1.Rw.J p q) ^ 2 = (fderiv ℂ (fun w => S1.Rw.χ p w 0) q ![1, 0] * fderiv ℂ (fun w => S1.Rw.χ p w 1) q ![0, 1] -
        fderiv ℂ (fun w => S1.Rw.χ p w 0) q ![0, 1] * fderiv ℂ (fun w => S1.Rw.χ p w 1) q ![1, 0]) ∧
      ∀ t : ℂ, t ≠ 0 → Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, S1.Rw.χ p q 0, S1.Rw.χ p q 1], ![S1.Rw.lam p q * t, 0, 0])) ∧
    Set.MapsTo (Φ_std p) (h3Tube S1.Rw.V_t1 S1.Rw.rZ_t1 S1.Rw.rTh_t1) (h3Tube S1.Rw.V_s1 S1.Rw.rZ_s1 S1.Rw.rTh_s1) ∧
    (∀ pt ∈ h3Tube S1.Rw.V_t1 S1.Rw.rZ_t1 S1.Rw.rTh_t1, Φ_stdInv p (Φ_std p pt) = pt) ∧
    (∀ pt ∈ h3Tube S1.Rw.V_t1 S1.Rw.rZ_t1 S1.Rw.rTh_t1, ∀ c' : ℂ, c' ≠ 0 → Φ_std p (pt.1, c' • pt.2) = ((Φ_std p pt).1, c' • (Φ_std p pt).2)) ∧
    (∀ z ∈ h3Tube S1.Rw.V_s1 S1.Rw.rZ_s1 S1.Rw.rTh_s1, Φ_std p (Φ_stdInv p z) = z) ∧
    (∀ pt ∈ h1SymbolCone S1.Rw.V_t1, opModPrincipal 0 (S1.Rw.A p opModGen0) pt.1 pt.2 = S1.Rw.J p ![pt.1.1, pt.1.2]) ∧
    (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ S1.Rw.V_s1 → IsOpen V2 → V2 ⊆ S1.Rw.V_t1 →
      0 < rZ1 → rZ1 ≤ S1.Rw.rZ_s1 → 0 < rTh1 → rTh1 ≤ S1.Rw.rTh_s1 → 0 < rZ2 → rZ2 ≤ S1.Rw.rZ_t1 → 0 < rTh2 → rTh2 ≤ S1.Rw.rTh_t1 →
      Set.MapsTo (S1.Rw.χ p) V2 V1 → Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_std p) (S1.Rw.A p)) ∧
    (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ S1.Rw.V_s1 → IsOpen V2 → V2 ⊆ S1.Rw.V_t1 →
      0 < rZ1 → rZ1 ≤ S1.Rw.rZ_s1 → 0 < rTh1 → rTh1 ≤ S1.Rw.rTh_s1 → 0 < rZ2 → rZ2 ≤ S1.Rw.rZ_t1 → 0 < rTh2 → rTh2 ≤ S1.Rw.rTh_t1 →
      Set.MapsTo (S1.Rw.χInv p) V1 V2 → Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
      h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (S1.Rw.AInv p)) ∧
    (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ S1.Rw.V_s1 → IsOpen V2 → V2 ⊆ S1.Rw.V_t1 → Set.MapsTo (S1.Rw.χ p) V2 V1 → Set.MapsTo (S1.Rw.χInv p) V1 V2 →
      (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (S1.Rw.AInv p (S1.Rw.A p v)) v) ∧
      (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (S1.Rw.A p (S1.Rw.AInv p w)) w))) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube S1.Rw.V_s1 S1.Rw.rZ_s1 S1.Rw.rTh_s1 →
    IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube S1.Rw.V_t1 S1.Rw.rZ_t1 S1.Rw.rTh_t1 → (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
    f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p)))

private lemma s33b1b_jointMod_mono {k : ℕ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} {V : Set H3ModQ} {d : ℤ}
    {w : H1PassiveParameterV1 k → OpModSec} (hSub : Ω₁ ⊆ Ω₂)
    (h : h4JointModuleFamilyV1 Ω₂ V d w) : h4JointModuleFamilyV1 Ω₁ V d w :=
  ⟨fun p hp => h.1 p (hSub hp), fun r => (h.2.1 r).mono (Set.prod_mono hSub subset_rfl),
    fun K_p K_q hKpc hKps hKqc hKqs => h.2.2 K_p K_q hKpc (hKps.trans hSub) hKqc hKqs⟩

private lemma s33b1b_straightProp_mono {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {p_c : H1PassiveParameterV1 k} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} (hSub : Ω₁ ⊆ Ω₂)
    {S1 S2 : S33b1bSide k ι α} (h : S33b1bStraightProp F p_c Ω₂ S1 S2) : S33b1bStraightProp F p_c Ω₁ S1 S2 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨h1, fun p hp => h2 p (hSub hp), h3, h4, h5, h6, h7, h8, h9, h10.mono (Set.prod_mono hSub subset_rfl),
    h11.mono (Set.prod_mono hSub subset_rfl), fun Ω'' V_src V_tgt m P a1 a2 => h12 Ω'' V_src V_tgt m P a1 (a2.trans hSub),
    fun p hp => h13 p (hSub hp), h14, h15, h16, h17, h18, h19, h20, h21,
    h22.mono (Set.prod_mono hSub subset_rfl), h23.mono (Set.prod_mono hSub subset_rfl),
    h24.mono (Set.prod_mono hSub subset_rfl), h25.mono (Set.prod_mono hSub subset_rfl), h26.mono (Set.prod_mono hSub subset_rfl),
    s33b1b_jointMod_mono hSub h27, fun p hp => h28 p (hSub hp),
    fun Ω'' V1 V2 m P a1 a2 => h29 Ω'' V1 V2 m P a1 (a2.trans hSub)⟩

private def S33b1bSkyCov {k : ℕ} {ι α : Type} {n : ℕ} (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω_s : Set (H1PassiveParameterV1 k)) (S1 S2 : Fin n → S33b1bSide k ι α) (sw : Fin n → Fin n) : Prop :=
  ∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
    let τ := (O p.1 p.2).modPatch (S1 j).ref
    (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
    AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (S1 j).ref ∧
    AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (S1 j).ref ∧
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (S1 j).ref =
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (S1 j).ref ∧
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (S1 j).ref ∈ Metric.ball (S1 j).D.y_c ((S1 j).D.r_ov / 2 / 2) ∧
    conjVec ((S1 j).D.Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (S1 j).ref)) ∈
      Metric.ball (S2 (sw j)).D.y_c ((S2 (sw j)).D.r_ov / 2 / 2) ∧
    ∃ q : H3ModQ, P1P1Same ab1 ab2 z τ.1 τ.2 (q 0, q 1) ∧ q ∈ Metric.ball (S1 j).St.q_c (S1 j).St.r_sq_ang

private structure S33b1bCellOk {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m : Set (H1PassiveParameterV1 k)) (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k) (skyRep : S33b1bSky → Bool × Bool × (ℂ × ℂ))
    (K_chart K_chart_bar : ι → Set S33b1bSky) (ψ_sky : S33b1bSky → S33b1bSky)
    (ρ_op_min r_sep_min ρ_sky : ℝ) (i j : ι) (s₀ : S33b1bSky) (C0 : S33b1bCell k ι α) : Prop where
  hΩco : IsOpen C0.Ω_cell
  hp₀_c : p₀ ∈ C0.Ω_cell
  hΩc_sub : C0.Ω_cell ⊆ Ω_m
  hWo : IsOpen C0.W_open
  hsW : s₀ ∈ C0.W_open
  hrefF : C0.fwd.ref = i
  hrefB : C0.bar.ref = j
  hsF : C0.fwd.s_c = s₀
  hsB : C0.bar.s_c = ψ_sky s₀
  hycF : C0.fwd.D.y_c = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i
  hycB : C0.bar.D.y_c = atlasCoord (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).phiY ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep (ψ_sky s₀)).1 (skyRep (ψ_sky s₀)).2.1 (skyRep (ψ_sky s₀)).2.2) j
  hRadF : 0 < C0.fwd.D.r_ov ∧ C0.fwd.D.r_ov < C0.fwd.D.r_tgt ∧ C0.fwd.D.r_tgt < C0.fwd.D.r_0 ∧ C0.fwd.D.r_0 ≤ ρ_op_min / 2 ∧ C0.fwd.D.r_0 ≤ r_sep_min
  hRadB : 0 < C0.bar.D.r_ov ∧ C0.bar.D.r_ov < C0.bar.D.r_tgt ∧ C0.bar.D.r_tgt < C0.bar.D.r_0 ∧ C0.bar.D.r_0 ≤ ρ_op_min / 2 ∧ C0.bar.D.r_0 ≤ r_sep_min
  hLocF : ∀ s', AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i →
    atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i ∈ Metric.closedBall C0.fwd.D.y_c (C0.fwd.D.r_ov / 2 / 2) → s' ∈ Metric.ball s₀ ρ_sky
  hLocB : ∀ s', AtlasInChart (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).OY ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j →
    atlasCoord (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).phiY ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.closedBall C0.bar.D.y_c (C0.bar.D.r_ov / 2 / 2) → s' ∈ Metric.ball (ψ_sky s₀) ρ_sky
  hSideF : S33b1bSideProp F J_aff_orig J_aff_orig_bar C0.Ω_cell C0.fwd C0.bar
  hSideB : S33b1bSideProp F J_aff_orig_bar J_aff_orig (h4ConjParamV1 ⁻¹' C0.Ω_cell) C0.bar C0.fwd
  hStF : S33b1bStraightProp F p₀ C0.Ω_cell C0.fwd C0.bar
  hStB : S33b1bStraightProp F (h4ConjParamV1 p₀) (h4ConjParamV1 ⁻¹' C0.Ω_cell) C0.bar C0.fwd
  hCovF : ∀ p ∈ C0.Ω_cell, ∀ s ∈ closure C0.W_open ∩ (K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j),
    AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball C0.fwd.D.y_c (C0.fwd.D.r_ov / 2 / 2) ∧
    conjVec (C0.fwd.D.Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball C0.bar.D.y_c (C0.bar.D.r_ov / 2 / 2) ∧
    ∃ q ∈ Metric.ball C0.fwd.St.q_c C0.fwd.St.r_sq_ang, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)
  hCovB : ∀ pbar ∈ h4ConjParamV1 ⁻¹' C0.Ω_cell, ∀ s' ∈ ψ_sky '' (closure C0.W_open ∩ (K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j)),
    AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∧
    atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.ball C0.bar.D.y_c (C0.bar.D.r_ov / 2 / 2) ∧
    conjVec (C0.bar.D.Φ pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j)) ∈ Metric.ball C0.fwd.D.y_c (C0.fwd.D.r_ov / 2 / 2) ∧
    ∃ q ∈ Metric.ball C0.bar.St.q_c C0.bar.St.r_sq_ang, P1P1Same (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2 ((O pbar.1 pbar.2).modPatch j).1 ((O pbar.1 pbar.2).modPatch j).2 (q 0, q 1)

private lemma s33b1b_pair_cov
    (hB1b1 : T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k)
    (hΩsub : Ω_m ⊆ F.param) (hΩbar_sub : h4ConjParamV1 ⁻¹' Ω_m ⊆ F.param)
    (hp₀ : p₀ ∈ Ω_m) (hp₀_core : (p₀, (0 : MPt)) ∈ F.base.pointCore) (hp₀bar_core : (h4ConjParamV1 p₀, (0 : MPt)) ∈ F.base.pointCore)
    (hPaired : IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar)
    (hPairedBar : IsPairedCalibratedAffineRealFamilyV1 O (h4ConjParamV1 ⁻¹' Ω_m) ρ_base J_aff_orig_bar J_aff_orig)
    (hHausRel : ∀ p : H1PassiveParameterV1 k, p = p₀ ∨ p = h4ConjParamV1 p₀ →
        ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₁, y₁) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₂, y₂) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧ Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i₁ i₂ ∧ (O p.1 p.2).phiY i₁ i₂ y₁ = y₂)
    (skyRep : S33b1bSky → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → S33b1bSky)
    (hSkyId : ∀ s, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s)
    (hSkySame : ∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2)
    (hCompY : IsCompact (Set.univ : Set S33b1bSky))
    (K_chart K_chart_bar : ι → Set S33b1bSky)
    (hKcl : ∀ i, IsClosed (K_chart i)) (hKcov : Set.univ ⊆ ⋃ i : ι, K_chart i)
    (hKbcl : ∀ j, IsClosed (K_chart_bar j)) (hKbcov : Set.univ ⊆ ⋃ j : ι, K_chart_bar j)
    (hKmem : ∀ i s, s ∈ K_chart i →
      AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p₀.1 p₀.2).modPatch i).1 ((O p₀.1 p₀.2).modPatch i).2 (v 0, v 1) ∧
        ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore i)
    (hKbmem : ∀ j s, s ∈ K_chart_bar j →
      AtlasInChart (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).OY ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) j ∧
      ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).modPatch j).1 ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).modPatch j).2 (v 0, v 1) ∧
        ((h4ConjParamV1 p₀, (0 : MPt)), v) ∈ F.base.labelledCore j)
    (hCont : ∀ p, (p, (0 : MPt)) ∈ F.base.pointCore → ∀ i s,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i →
      (∀ᶠ (q : H1PassiveParameterV1 k × S33b1bSky) in 𝓝 (p, s),
        AtlasInChart (O q.1.1 q.1.2).OY ((O q.1.1 q.1.2).Q 0 (skyRep q.2).1 (skyRep q.2).2.1 (skyRep q.2).2.2) i) ∧
      ContinuousAt (fun q : H1PassiveParameterV1 k × S33b1bSky =>
        atlasCoord (O q.1.1 q.1.2).phiY ((O q.1.1 q.1.2).Q 0 (skyRep q.2).1 (skyRep q.2).2.1 (skyRep q.2).2.2) i) (p, s))
    (ψ_sky ψ_sky_bar : S33b1bSky → S33b1bSky) (hψ_cont : Continuous ψ_sky)
    (hψ_inv : ∀ s, ψ_sky_bar (ψ_sky s) = s ∧ ψ_sky (ψ_sky_bar s) = s)
    (hψ_map : ∀ s, AtlasMapsTo (opToCalibratedAffine (O p₀.1 p₀.2)).O (opToCalibratedAffine (O p₀.1 p₀.2)).phi
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).O
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).phi
      (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
      ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2)
      (conjAtlasPt ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2)))
    (hψb_map : ∀ s, AtlasMapsTo (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2)).O
      (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2)).phi
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p₀.1 p₀.2))).O
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p₀.1 p₀.2))).phi
      (J_aff_orig_bar (h4ConjParamV1 p₀)).Vsrc (J_aff_orig_bar (h4ConjParamV1 p₀)).f
      ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2)
      (conjAtlasPt ((O p₀.1 p₀.2).Q 0 (skyRep (ψ_sky_bar s)).1 (skyRep (ψ_sky_bar s)).2.1 (skyRep (ψ_sky_bar s)).2.2)))
    (hRootBall : ∀ p ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m, (p, (0 : MPt)) ∈ F.base.pointCore → ∀ i s,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i →
      (∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (v 0, v 1) ∧
        ((p, (0 : MPt)), v) ∈ F.base.labelledCore i) →
      ∃ (c_rt : α) (Ω_rt : Set (H1PassiveParameterV1 k)) (r_rt : ℝ),
        F.base.rootAtlas.index c_rt = i ∧ IsOpen Ω_rt ∧ p ∈ Ω_rt ∧ Ω_rt ⊆ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ∧ 0 < r_rt ∧
        ∀ p' ∈ Ω_rt, (p', (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
          ∀ q : H3ModQ, AtlasInChart (O p'.1 p'.2).OY ((O p'.1 p'.2).Q 0 ((O p'.1 p'.2).modPatch i).1 ((O p'.1 p'.2).modPatch i).2 (q 0, q 1)) i →
            atlasCoord (O p'.1 p'.2).phiY ((O p'.1 p'.2).Q 0 ((O p'.1 p'.2).modPatch i).1 ((O p'.1 p'.2).modPatch i).2 (q 0, q 1)) i ∈
              Metric.ball (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) r_rt →
            q ∈ F.base.rootAtlas.V c_rt)
    (ρ_op_min r_sep_min ρ_sky : ℝ) (hρ_op_min : 0 < ρ_op_min) (hr_sep_min : 0 < r_sep_min) (hρ_sky : 0 < ρ_sky)
    (dummySide : S33b1bSide k ι α) (pq : ι × ι) :
    ∃ (t : Finset S33b1bSky) (cell : S33b1bSky → S33b1bCell k ι α),
      (↑t : Set S33b1bSky) ⊆ K_chart pq.1 ∩ ψ_sky ⁻¹' K_chart_bar pq.2 ∧
      (K_chart pq.1 ∩ ψ_sky ⁻¹' K_chart_bar pq.2 ⊆ ⋃ s ∈ t, (cell s).W_open) ∧
      ∀ s ∈ t, S33b1bCellOk F Ω_m J_aff_orig J_aff_orig_bar p₀ skyRep K_chart K_chart_bar ψ_sky ρ_op_min r_sep_min ρ_sky pq.1 pq.2 s (cell s) := by
  rcases pq with ⟨i, j⟩
  let p₀bar := h4ConjParamV1 p₀
  let K_p := K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j
  have hKp_comp : IsCompact K_p := hCompY.of_isClosed_subset ((hKcl i).inter ((hKbcl j).preimage hψ_cont)) (Set.subset_univ _)
  have hEx : ∀ s : S33b1bSky, ∃ C0 : S33b1bCell k ι α,
      s ∈ K_p → S33b1bCellOk F Ω_m J_aff_orig J_aff_orig_bar p₀ skyRep K_chart K_chart_bar ψ_sky ρ_op_min r_sep_min ρ_sky i j s C0 := fun s => by
    by_cases hs : s ∈ K_p
    · obtain ⟨W_1b1, hΩco, hp₀_c, hΩc_sub, hWo, hsW, hRad, hRadB, hLoc, hLocB, hSd, hSdB, hSt, hStB, hCv, hCvB⟩ :=
        hB1b1.2 F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar hHausRel
          skyRep skyPt hSkyId hSkySame hCompY K_chart K_chart_bar hKcl hKcov hKbcl hKbcov hKmem hKbmem hCont
          ψ_sky ψ_sky_bar hψ_cont hψ_inv hψ_map (fun s' => by have h := hψb_map s'; simpa only [s33b1b_conjParam_invol] using h) hRootBall ρ_op_min r_sep_min ρ_sky hρ_op_min hr_sep_min hρ_sky i j s hs.1 hs.2
      let G1 := W_1b1.1; let G2 := W_1b1.2.1; let G3 := W_1b1.2.2.1; let G4 := W_1b1.2.2.2.1; let G5 := W_1b1.2.2.2.2.1; let G6 := W_1b1.2.2.2.2.2
      let Ω_cell := G1.1; let W_open := G1.2.1; let r_0 := G1.2.2.1; let r_0_bar := G1.2.2.2.1; let r_tgt := G1.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.1
      let r_ov := G1.2.2.2.2.2.2.1; let r_ov_bar := G1.2.2.2.2.2.2.2
      let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
      let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
      let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let c_st := G3.1; let c_st_bar := G3.2.1; let q_c := G3.2.2.1; let q_c_bar := G3.2.2.2.1; let r_mod := G3.2.2.2.2.1; let r_mid := G3.2.2.2.2.2.1
      let r_sq_ang := G3.2.2.2.2.2.2.1; let r_mod_bar := G3.2.2.2.2.2.2.2.1; let r_mid_bar := G3.2.2.2.2.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.2.2.2.2.1; let rZ_mod := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.2.2.2.2.1
      let rZ_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st := G4.2.2.1; let phiInv_st := G4.2.2.2.1; let phi_st_bar := G4.2.2.2.2.1; let phiInv_st_bar := G4.2.2.2.2.2.1
      let straight := G4.2.2.2.2.2.2.1; let straightInv := G4.2.2.2.2.2.2.2.1; let straight_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv := G4.2.2.2.2.2.2.2.2.2.2.2.1
      let iso_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
      let V_t1 := G5.1; let V_s1 := G5.2.1; let V_t1_bar := G5.2.2.1; let V_s1_bar := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
      let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_t1_bar := G5.2.2.2.2.2.2.2.2.1; let rTh_t1_bar := G5.2.2.2.2.2.2.2.2.2.1; let rZ_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.2
      let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
      let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
      let y_c := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i
      let u_c := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2) j
      let S_fwd : S33b1bSide k ι α := ⟨i, s, ⟨y_c, r_0, r_tgt, r_ov, Φ, c, U_src_q, U_tgt_q, U_rev_q, U_inv_q, kQ, kInv⟩,
        ⟨c_st, q_c, r_mod, r_mid, r_sq_ang, rZ_mod, rTh_mod, rZ_mid, rTh_mid, rZ_sq, rTh_sq, U_st_rev, phi_st, phiInv_st, straight, straightInv, iso, isoInv⟩,
        ⟨V_t1, V_s1, rZ_t1, rTh_t1, rZ_s1, rTh_s1, χ, χInv, lam, J, A, AInv⟩⟩
      let S_bar : S33b1bSide k ι α := ⟨j, ψ_sky s, ⟨u_c, r_0_bar, r_tgt_bar, r_ov_bar, Φ_bar, c_bar, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar, kQ_bar, kInv_bar⟩,
        ⟨c_st_bar, q_c_bar, r_mod_bar, r_mid_bar, r_sq_ang_bar, rZ_mod_bar, rTh_mod_bar, rZ_mid_bar, rTh_mid_bar, rZ_sq_bar, rTh_sq_bar, U_st_rev_bar, phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar, iso_bar, isoInv_bar⟩,
        ⟨V_t1_bar, V_s1_bar, rZ_t1_bar, rTh_t1_bar, rZ_s1_bar, rTh_s1_bar, χ_bar, χInv_bar, lam_bar, J_bar, A_bar, AInv_bar⟩⟩
      exact ⟨⟨Ω_cell, W_open, S_fwd, S_bar⟩, fun _ =>
        ⟨hΩco, hp₀_c, hΩc_sub, hWo, hsW, rfl, rfl, rfl, rfl, rfl, rfl, hRad, hRadB, hLoc, hLocB, hSd, hSdB, hSt, hStB, hCv, hCvB⟩⟩
    · exact ⟨⟨∅, ∅, dummySide, dummySide⟩, fun h => (hs h).elim⟩
  choose cell hCell using hEx
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKp_comp.elim_finite_subcover_image (fun s hs => (hCell s hs).hWo) (fun s hs => Set.mem_biUnion hs (hCell s hs).hsW)
  exact ⟨ht_fin.toFinset, cell, by rw [Set.Finite.coe_toFinset]; exact ht_sub,
    by simpa only [Set.Finite.mem_toFinset] using ht_cov, fun s hs => hCell s (ht_sub (ht_fin.mem_toFinset.mp hs))⟩

/-! ### Section 3: Main Solution Theorem for S3.3b2b1b -/

private lemma s33b1b_miss_caps :
    ∀ {k : ℕ} {ι : Type} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {Ω_u : Set (H1PassiveParameterV1 k)} (p_c : H1PassiveParameterV1 k)
      (skyRep : S33b1bSky → Bool × Bool × (ℂ × ℂ)) (cap : ι → Set P9Pt),
      (∀ (i₁ i₂ : ι) (K₁ K₂ W_ov : Set P9Pt),
        IsCompact K₁ → K₁ ⊆ cap i₁ →
        IsCompact K₂ → K₂ ⊆ cap i₂ → IsOpen W_ov →
        (∀ s : S33b1bSky,
          AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ →
          AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₂ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈ K₁ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₂ ∈ K₂ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈ W_ov) →
        ∃ Ω_ov : Set (H1PassiveParameterV1 k), IsOpen Ω_ov ∧ p_c ∈ Ω_ov ∧ Ω_ov ⊆ Ω_u ∧
          ∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ K₁ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∈ K₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ W_ov) →
      ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt) (r₁ r₂ : ℝ),
      Metric.closedBall y₁ r₁ ⊆ cap i₁ →
      Metric.closedBall y₂ r₂ ⊆ cap i₂ →
      ∃ Ω_ms : Set (H1PassiveParameterV1 k), IsOpen Ω_ms ∧ p_c ∈ Ω_ms ∧
        ((¬ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∧
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∈ Metric.closedBall y₂ r₂) →
          ∀ p ∈ Ω_ms, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∉ Metric.closedBall y₂ r₂) := by
  intro k ι O Ω_u p_c skyRep cap hOvLim i₁ i₂ y₁ y₂ r₁ r₂ hK₁ hK₂
  by_cases hH : ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∧
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∧
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ ∧
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∈ Metric.closedBall y₂ r₂
  · exact ⟨Set.univ, isOpen_univ, trivial, fun hN => (hN hH).elim⟩
  · obtain ⟨Ω_ov, hΩo, hp_ov, _, hOv⟩ := hOvLim i₁ i₂ (Metric.closedBall y₁ r₁) (Metric.closedBall y₂ r₂) ∅
      (isCompact_closedBall _ _) hK₁ (isCompact_closedBall _ _) hK₂ isOpen_empty
      (fun s h1 h2 h3 h4 => (hH ⟨(skyRep s).1, (skyRep s).2.1, (skyRep s).2.2, h1, h2, h3, h4⟩).elim)
    exact ⟨Ω_ov, hΩo, hp_ov, fun _ p hp ab1 ab2 z h1 h2 h3 h4 => hOv p hp ab1 ab2 z h1 h2 h3 h4⟩


private lemma s33b1b_hide {P : Prop} (h : ∀ G : Prop, (P → G) → G) : P := h P id

set_option maxHeartbeats 400000 in
/-- Final solution theorem for S3 Helper S3.3b2b1b. -/
theorem S_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1_v1
    (hS2b0 : T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1)
    (hLeb : T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1)
    (hB1b1 : T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1)
    (hRadius : T_h_4c2d_h1_finite_read_cap_radius_v1) :
    T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ ε
    Ωbar_m p₀bar Cf CfBar hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar
    Ω_g r_g W_g hCapOpen
  dsimp only
  intro hCapKeep hCapB2 hε
  let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
    {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω_g r_g W_g i}
  apply s33b1b_hide; intro G hG
  have hp₀bar_mem : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_m := by simpa [p₀bar, Set.mem_preimage, s33b1b_conjParam_invol] using hp₀
  have hOp0 := F.base.fibre p₀ (F.param_subset (hΩsub hp₀)); have hOp0bar := F.base.fibre p₀bar (F.param_subset (hΩbar_sub hp₀bar_mem))
  obtain ⟨skyRep, skyPt, K_chart, K_chart_bar, ψ_sky, ψ_sky_bar, ⟨hCompY, _⟩, _, hP1Sky, hSkyId, hSkySame,
      hKcl, hKcov, hKbcl, hKbcov, hKsc, hKmem, hKbmem, hCont, hψ_cont, hψb_cont, hψ_inv, hψ_sc, hψ_map, hψb_map, hOvLim, hRootBall⟩ :=
    hS2b0.2 F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar Ω_g r_g W_g hCapKeep hCapB2
  have hCentral : ∀ p : H1PassiveParameterV1 k, p = p₀ ∨ p = h4ConjParamV1 p₀ →
      ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₁, y₁) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₂, y₂) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
          (∀ n, ps n ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i₁ i₂) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto ys Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i₁ i₂ (ys n)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i₁ i₂ ∧ (O p.1 p.2).phiY i₁ i₂ y₁ = y₂ := by
    intro p hPairPoint i₁ i₂ y₁ y₂ hy₁ hy₂ hSeq
    have hpU : p ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m := by
      rcases hPairPoint with hEq | hEq
      · exact hEq.symm ▸ Or.inl hp₀
      · exact hEq.symm ▸ Or.inr hp₀bar_mem
    have hpCore : (p, (0 : MPt)) ∈ F.base.pointCore := by
      rcases hPairPoint with hEq | hEq
      · exact hEq.symm ▸ hp₀_core
      · exact hEq.symm ▸ hp₀bar_core
    have hAt : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
      (F.base.fibre p (F.param_subset (Set.union_subset hΩsub hΩbar_sub hpU))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hReadCap (i : ι) (y : P9Pt)
        (hy : ∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i, y) ((O p.1 p.2).Q 0 b c w)) :
        y ∈ cap p i := by
      obtain ⟨b, c, w, hy⟩ := hy
      let q := (O p.1 p.2).Q 0 b c w
      have hyEq : (O p.1 p.2).phiY i q.1 y = q.2 := hy.2
      have hq : AtlasInChart (O p.1 p.2).OY q i := by
        change q.2 ∈ (O p.1 p.2).OY q.1 i
        rw [← hyEq]
        exact hAt.2.2.2.2.1 i q.1 hy.1
      have hqi : atlasCoord (O p.1 p.2).phiY q i = y := by
        change (O p.1 p.2).phiY q.1 i q.2 = y
        rw [← hyEq]
        exact hAt.2.2.2.2.2.1 i q.1 y hy.1
      rw [← hqi]
      exact hCapKeep p hpU hpCore i b c w hq
    exact hCapB2 i₁ i₂ p hpU y₁ (hReadCap i₁ y₁ hy₁) y₂ (hReadCap i₂ y₂ hy₂) hSeq
  -- 1. Lebesgue `opParent` covers + uniform Hausdorff separation at `p₀` and `p₀bar`
  obtain ⟨Ω_op, ρ_op, δ_op, hΩop_o, hp₀_op, hρ_op, hδ_op, hOpCov⟩ :=
    hLeb.2.1 F p₀ (hΩsub hp₀) skyRep K_chart hKcl hKcov hKmem (hCont p₀ hp₀_core) hCompY
  obtain ⟨Ω_op_bar, ρ_op_bar, δ_op_bar, hΩopb_o, hp₀bar_op, hρ_op_bar, hδ_op_bar, hOpCovBar⟩ :=
    hLeb.2.1 F p₀bar (hΩbar_sub hp₀bar_mem) skyRep K_chart_bar hKbcl hKbcov hKbmem (hCont p₀bar hp₀bar_core) hCompY
  obtain ⟨Ω_sep, r_sep, hΩsep_o, hp₀_sep, _, hr_sep, hSep⟩ :=
    hB1b1.1 (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m) p₀ (hPaired.1.union (hPaired.1.preimage s33b1b_conjParam_cont)) (Or.inl hp₀)
      hOp0 (hCentral p₀ (Or.inl rfl)) skyRep skyPt hSkyId hSkySame hCompY K_chart hKcl hKcov (fun i s hs => (hKmem i s hs).1) (hCont p₀ hp₀_core) δ_op hδ_op
  obtain ⟨Ω_sep_bar, r_sep_bar, hΩsepb_o, hp₀bar_sep, _, hr_sep_bar, hSepBar⟩ :=
    hB1b1.1 (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m) p₀bar (hPaired.1.union (hPaired.1.preimage s33b1b_conjParam_cont)) (Or.inr hp₀bar_mem)
      hOp0bar (hCentral p₀bar (Or.inr rfl)) skyRep skyPt hSkyId hSkySame hCompY K_chart_bar hKbcl hKbcov (fun j s hs => (hKbmem j s hs).1) (hCont p₀bar hp₀bar_core) δ_op_bar hδ_op_bar
  obtain ⟨δ₁, hδ₁, hUC_ψ⟩ := Metric.uniformContinuousOn_iff.mp (hCompY.uniformContinuousOn_of_continuous hψ_cont.continuousOn) (δ_op_bar / 2) (half_pos hδ_op_bar)
  obtain ⟨δ₂, hδ₂, hUC_ψb⟩ := Metric.uniformContinuousOn_iff.mp (hCompY.uniformContinuousOn_of_continuous hψb_cont.continuousOn) (δ_op / 2) (half_pos hδ_op)
  -- Reserve the original separated contact caps before making any cells.
  let read (p : H1PassiveParameterV1 k) (i : ι) (s : S33b1bSky) : P9Pt :=
    let r := skyRep s
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) i
  have hMargin (p : H1PassiveParameterV1 k)
      (hpU : p ∈ Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m)
      (hpCore : (p, (0 : MPt)) ∈ F.base.pointCore)
      (K : ι → Set S33b1bSky) (hClosed : ∀ i, IsClosed (K i))
      (hChart : ∀ i s, s ∈ K i →
        AtlasInChart (O p.1 p.2).OY
          ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) :
      ∃ δ > (0 : ℝ), ∀ i s, s ∈ K i → ∀ r ≤ δ, Metric.closedBall (read p i s) r ⊆ cap p i := by
    apply hRadius K (cap p) (read p)
    · exact fun i => hCompY.of_isClosed_subset (hClosed i) (Set.subset_univ _)
    · intro i
      exact (hCapOpen i).preimage (continuous_const.prodMk continuous_id)
    · intro i s hs
      exact ((hCont p hpCore i s (hChart i s hs)).2.comp
        (f := fun t : S33b1bSky => (p, t))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro i s hs
      exact hCapKeep p hpU hpCore i (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 (hChart i s hs)
  obtain ⟨δ, hδ, hMarginF⟩ := hMargin p₀ (Or.inl hp₀) hp₀_core K_chart hKcl
    (fun i s hs => (hKmem i s hs).1)
  obtain ⟨δ_bar, hδ_bar, hMarginBar⟩ := hMargin p₀bar (Or.inr hp₀bar_mem) hp₀bar_core K_chart_bar hKbcl
    (fun i s hs => (hKbmem i s hs).1)
  let ρ_op_min : ℝ := min (min ρ_op ρ_op_bar) (min ε (min δ δ_bar))
  have hρ_op_min : 0 < ρ_op_min :=
    lt_min (lt_min hρ_op hρ_op_bar) (lt_min hε (lt_min hδ hδ_bar))
  have hρle_δ : ρ_op_min ≤ δ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρle_δ_bar : ρ_op_min ≤ δ_bar := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hρle_op : ρ_op_min ≤ ρ_op := (min_le_left _ _).trans (min_le_left _ _)
  have hρle_opb : ρ_op_min ≤ ρ_op_bar := (min_le_left _ _).trans (min_le_right _ _)
  let r_sep_min : ℝ := min r_sep r_sep_bar; have hr_sep_min : 0 < r_sep_min := lt_min hr_sep hr_sep_bar
  let ρ_sky : ℝ := min (min δ₁ δ₂) (min δ_op δ_op_bar) / 4; have hρ_sky : 0 < ρ_sky := by positivity
  have h0Sky : S33b1bSky := (⟨(1, 0), by simp⟩, ⟨(1, 0), by simp⟩)
  obtain ⟨i_init, hi_init⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ h0Sky))
  obtain ⟨_, v_init, _, hLab_init⟩ := hKmem i_init h0Sky hi_init
  obtain ⟨α₀, _, _⟩ := F.base.rootCore_covers i_init ((p₀, (0 : MPt)), v_init) hLab_init
  -- 2. Finite straightened cell cover of each compact `K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j`
  let dummySide : S33b1bSide k ι α :=
    ⟨i_init, h0Sky, ⟨0, 0, 0, 0, fun _ _ => 0, fun _ _ => 0, ∅, ∅, ∅, ∅, fun _ P => P, fun _ P => P⟩,
      ⟨α₀, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ∅, fun _ x => x, fun _ x => x, fun _ P => P, fun _ P => P, fun _ v => v, fun _ v => v⟩,
      ⟨∅, ∅, 0, 0, 0, 0, fun _ q => q, fun _ q => q, fun _ _ => 1, fun _ _ => 1, fun _ v => v, fun _ v => v⟩⟩
  have hPairCov := fun pq : ι × ι => s33b1b_pair_cov hB1b1 F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀
    hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar hCentral skyRep skyPt hSkyId hSkySame hCompY
    K_chart K_chart_bar hKcl hKcov hKbcl hKbcov hKmem hKbmem hCont ψ_sky ψ_sky_bar hψ_cont hψ_inv hψ_map (fun s' => by have h := hψb_map s'; simpa only [s33b1b_conjParam_invol] using h)
    hRootBall ρ_op_min r_sep_min ρ_sky hρ_op_min hr_sep_min hρ_sky dummySide pq
  choose t_p cell_p ht_sub ht_cov hCell_p using hPairCov
  -- 3. Pack finite cells into `Fin N₀` and build `Ω_base`
  let Idx := Σ pq : ι × ι, {s : S33b1bSky // s ∈ t_p pq}
  let N₀ : ℕ := Fintype.card Idx; let eIdx : Fin N₀ ≃ Idx := (Fintype.equivFin Idx).symm
  have hN₀_pos : 0 < N₀ := by
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hKbcov (Set.mem_univ (ψ_sky h0Sky)))
    obtain ⟨s₁, hs₁, _⟩ := Set.mem_iUnion₂.mp (ht_cov (i_init, j₀) ⟨hi_init, hj₀⟩)
    have : Nonempty Idx := ⟨⟨(i_init, j₀), ⟨s₁, hs₁⟩⟩⟩; exact Fintype.card_pos
  let c0 : Fin N₀ → S33b1bCell k ι α := fun a => cell_p (eIdx a).1 (eIdx a).2.1
  let i0 : Fin N₀ → ι := fun a => (eIdx a).1.1; let j0 : Fin N₀ → ι := fun a => (eIdx a).1.2; let s0 : Fin N₀ → S33b1bSky := fun a => (eIdx a).2.1
  have hC0 : ∀ a : Fin N₀, S33b1bCellOk F Ω_m J_aff_orig J_aff_orig_bar p₀ skyRep K_chart K_chart_bar ψ_sky ρ_op_min r_sep_min ρ_sky (i0 a) (j0 a) (s0 a) (c0 a) :=
    fun a => hCell_p (eIdx a).1 (eIdx a).2.1 (eIdx a).2.2
  have hs0_K : ∀ a : Fin N₀, s0 a ∈ K_chart (i0 a) ∧ ψ_sky (s0 a) ∈ K_chart_bar (j0 a) := fun a => ht_sub (eIdx a).1 (eIdx a).2.2
  let Ω_base_raw : Set (H1PassiveParameterV1 k) :=
    Ω_m ∩ Ω_op ∩ h4ConjParamV1 ⁻¹' Ω_op_bar ∩ Ω_sep ∩ h4ConjParamV1 ⁻¹' Ω_sep_bar ∩ (⋂ a : Fin N₀, (c0 a).Ω_cell)
  have hΩbase_raw_o : IsOpen Ω_base_raw :=
    ((((hPaired.1.inter hΩop_o).inter (hΩopb_o.preimage s33b1b_conjParam_cont)).inter hΩsep_o).inter (hΩsepb_o.preimage s33b1b_conjParam_cont)).inter
      (isOpen_iInter_of_finite fun a => (hC0 a).hΩco)
  have hp₀_base_raw : p₀ ∈ Ω_base_raw :=
    ⟨⟨⟨⟨⟨hp₀, hp₀_op⟩, hp₀bar_op⟩, hp₀_sep⟩, hp₀bar_sep⟩, Set.mem_iInter.mpr fun a => (hC0 a).hp₀_c⟩
  obtain ⟨Ω_base, hΩbase_o, hp₀_base, hΩbase_sub_raw, hΩbase_sc⟩ := s33b1b_sym_open p₀ Ω_base_raw hΩbase_raw_o hp₀_base_raw
  have hCov0 : S33b1bSkyCov O Ω_base (fun a => (c0 a).fwd) (fun a => (c0 a).bar) id := by
    intro p hp ab1 ab2 z; let s := skyPt ab1 ab2 z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ s)); obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hKbcov (Set.mem_univ (ψ_sky s)))
    obtain ⟨s₁, hs₁, hsW⟩ := Set.mem_iUnion₂.mp (ht_cov (i, j) ⟨hi, hj⟩)
    let a := eIdx.symm ⟨(i, j), ⟨s₁, hs₁⟩⟩; have he : eIdx a = ⟨(i, j), ⟨s₁, hs₁⟩⟩ := eIdx.apply_symm_apply _
    have hri : (c0 a).fwd.ref = i0 a := (hC0 a).hrefF
    have hsK : s ∈ closure (c0 a).W_open ∩ (K_chart (i0 a) ∩ ψ_sky ⁻¹' K_chart_bar (j0 a)) :=
      ⟨subset_closure (by dsimp only [c0]; rw [he]; exact hsW), by dsimp only [i0]; rw [he]; exact hi, by dsimp only [j0]; rw [he]; exact hj⟩
    obtain ⟨hIn_rep, hB_rep, hPhi_rep, q, hqV, hqP1⟩ := (hC0 a).hCovF p (Set.mem_iInter.mp (hΩbase_sub_raw hp).2 a) s hsK
    have hOp := F.base.fibre p (F.param_subset (hΩsub (hΩbase_sub_raw hp).1.1.1.1.1))
    have hSame1 := s33b1b_sky_same_coord hOp (hP1Sky ab1 ab2 z) (i0 a) hIn_rep
    have hP1τ := s33b1b_p1p1Same_trans (hP1Sky ab1 ab2 z) hqP1
    obtain ⟨h1, h2, hCoord⟩ := s33b1b_p1p1Same_coord hP1τ; have hSame2 := s33b1b_sky_same_coord hOp (s33b1b_p1p1Same_symm (hCoord.symm ▸ hP1τ)) (i0 a) hSame1.1
    exact ⟨a, by rw [hri]; exact h1, by rw [hri]; exact h2, by rw [hri]; exact hSame2.1, by rw [hri]; exact hSame1.1,
      by rw [hri]; exact hSame2.2, by rw [hri]; exact hSame1.2.symm ▸ hB_rep, by rw [hri]; exact hSame1.2.symm ▸ hPhi_rep,
      ⟨q, by rw [hri]; exact hP1τ, hqV⟩⟩
  have hCov0Bar : S33b1bSkyCov O (h4ConjParamV1 ⁻¹' Ω_base) (fun a => (c0 a).bar) (fun a => (c0 a).fwd) id := by
    intro pbar hpbar ab1 ab2 z; let s' := skyPt ab1 ab2 z; let s := ψ_sky_bar s'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ s)); obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hKbcov (Set.mem_univ s'))
    have hj' : ψ_sky s ∈ K_chart_bar j := by simpa [s, (hψ_inv s').2] using hj
    obtain ⟨s₁, hs₁, hsW⟩ := Set.mem_iUnion₂.mp (ht_cov (i, j) ⟨hi, hj'⟩)
    let a := eIdx.symm ⟨(i, j), ⟨s₁, hs₁⟩⟩; have he : eIdx a = ⟨(i, j), ⟨s₁, hs₁⟩⟩ := eIdx.apply_symm_apply _
    have hrj : (c0 a).bar.ref = j0 a := (hC0 a).hrefB
    have hsK : s ∈ closure (c0 a).W_open ∩ (K_chart (i0 a) ∩ ψ_sky ⁻¹' K_chart_bar (j0 a)) :=
      ⟨subset_closure (by dsimp only [c0]; rw [he]; exact hsW), by dsimp only [i0]; rw [he]; exact hi, by dsimp only [j0]; rw [he]; exact hj'⟩
    have hpbar_raw : h4ConjParamV1 pbar ∈ Ω_base_raw := hΩbase_sub_raw hpbar
    obtain ⟨hIn_rep, hB_rep, hPhi_rep, q, hqV, hqP1⟩ := (hC0 a).hCovB pbar (Set.mem_iInter.mp hpbar_raw.2 a) s' ⟨s, hsK, (hψ_inv s').2⟩
    have hOpb := F.base.fibre pbar (F.param_subset (hΩbar_sub hpbar_raw.1.1.1.1.1))
    have hSame1 := s33b1b_sky_same_coord hOpb (hP1Sky ab1 ab2 z) (j0 a) hIn_rep
    have hP1τ := s33b1b_p1p1Same_trans (hP1Sky ab1 ab2 z) hqP1
    obtain ⟨h1, h2, hCoord⟩ := s33b1b_p1p1Same_coord hP1τ; have hSame2 := s33b1b_sky_same_coord hOpb (s33b1b_p1p1Same_symm (hCoord.symm ▸ hP1τ)) (j0 a) hSame1.1
    exact ⟨a, by rw [hrj]; exact h1, by rw [hrj]; exact h2, by rw [hrj]; exact hSame2.1, by rw [hrj]; exact hSame1.1,
      by rw [hrj]; exact hSame2.2, by rw [hrj]; exact hSame1.2.symm ▸ hB_rep, by rw [hrj]; exact hSame1.2.symm ▸ hPhi_rep,
      ⟨q, by rw [hrj]; exact hP1τ, hqV⟩⟩
  -- 4. Unify non-self-conjugate (`Fin N₀`) and self-conjugate (`Fin (N₀ + N₀)`) into one 5-field `S33b1bCover`
  have hPack : ∃ P : S33b1bCover k ι α,
      0 < P.n ∧ (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig → P.bar = P.fwd ∧ P.chartSwapBar = P.chartSwap) ∧
      (∀ i, P.chartSwap (P.chartSwapBar i) = i ∧ P.chartSwapBar (P.chartSwap i) = i) ∧
      (∀ j, 0 < (P.fwd j).D.r_ov ∧ (P.fwd j).D.r_ov < (P.fwd j).D.r_tgt ∧ (P.fwd j).D.r_tgt < (P.fwd j).D.r_0 ∧
        (P.fwd j).D.r_0 ≤ ρ_op_min / 2 ∧ (P.fwd j).D.r_0 ≤ r_sep_min) ∧
      (∀ i, 0 < (P.bar i).D.r_ov ∧ (P.bar i).D.r_ov < (P.bar i).D.r_tgt ∧ (P.bar i).D.r_tgt < (P.bar i).D.r_0 ∧
        (P.bar i).D.r_0 ≤ ρ_op_min / 2 ∧ (P.bar i).D.r_0 ≤ r_sep_min) ∧
      (∀ j, (P.fwd j).s_c ∈ K_chart (P.fwd j).ref ∧ (P.bar (P.chartSwapBar j)).s_c = ψ_sky (P.fwd j).s_c ∧
        (P.fwd j).D.y_c = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep (P.fwd j).s_c).1 (skyRep (P.fwd j).s_c).2.1 (skyRep (P.fwd j).s_c).2.2) (P.fwd j).ref ∧
        ∀ s', AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.fwd j).ref →
          atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.fwd j).ref ∈ Metric.closedBall (P.fwd j).D.y_c ((P.fwd j).D.r_ov / 2 / 2) → s' ∈ Metric.ball (P.fwd j).s_c ρ_sky) ∧
      (∀ i, (P.bar i).s_c ∈ K_chart_bar (P.bar i).ref ∧ (P.fwd (P.chartSwap i)).s_c = ψ_sky_bar (P.bar i).s_c ∧
        (P.bar i).D.y_c = atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (P.bar i).s_c).1 (skyRep (P.bar i).s_c).2.1 (skyRep (P.bar i).s_c).2.2) (P.bar i).ref ∧
        ∀ s', AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.bar i).ref →
          atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.bar i).ref ∈ Metric.closedBall (P.bar i).D.y_c ((P.bar i).D.r_ov / 2 / 2) → s' ∈ Metric.ball (P.bar i).s_c ρ_sky) ∧
      ∀ (Ω_c : Set (H1PassiveParameterV1 k)), IsOpen Ω_c → Ω_c ⊆ Ω_base → (p₀bar = p₀ → h4ConjParamV1 ⁻¹' Ω_c = Ω_c) →
        (∀ j, S33b1bSideProp F J_aff_orig J_aff_orig_bar Ω_c (P.fwd j) (P.bar (P.chartSwapBar j))) ∧
        (∀ i, S33b1bSideProp F J_aff_orig_bar J_aff_orig (h4ConjParamV1 ⁻¹' Ω_c) (P.bar i) (P.fwd (P.chartSwap i))) ∧
        S33b1bSkyCov O Ω_c P.fwd P.bar P.chartSwapBar ∧
        S33b1bSkyCov O (h4ConjParamV1 ⁻¹' Ω_c) P.bar P.fwd P.chartSwap ∧
        (∀ j, S33b1bStraightProp F p₀ Ω_c (P.fwd j) (P.bar (P.chartSwapBar j))) ∧
        (∀ i, S33b1bStraightProp F p₀bar (h4ConjParamV1 ⁻¹' Ω_c) (P.bar i) (P.fwd (P.chartSwap i))) := by
    by_cases hSC : p₀bar = p₀ ∧ J_aff_orig_bar = J_aff_orig
    · rcases hSC with ⟨hp₀_sc, hJ_sc⟩; have hK_eq : K_chart_bar = K_chart := hKsc hp₀_sc; have hψ_eq : ψ_sky_bar = ψ_sky := hψ_sc hp₀_sc hJ_sc
      let sw : Fin (N₀ + N₀) → Fin (N₀ + N₀) := fun l => finSumFinEquiv (finSumFinEquiv.symm l).swap
      let pick : Fin (N₀ + N₀) → S33b1bSide k ι α := fun l => Sum.elim (fun a => (c0 a).fwd) (fun a => (c0 a).bar) (finSumFinEquiv.symm l)
      have hsw_inv : ∀ l, sw (sw l) = l := fun l => by simp [sw]
      have hswL : ∀ a : Fin N₀, sw (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inr a) := fun a => by simp [sw]
      have hswR : ∀ a : Fin N₀, sw (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inl a) := fun a => by simp only [sw, Equiv.symm_apply_apply, Sum.swap_inr]
      have hpL : ∀ a : Fin N₀, pick (finSumFinEquiv (Sum.inl a)) = (c0 a).fwd := fun a => by simp [pick]
      have hpR : ∀ a : Fin N₀, pick (finSumFinEquiv (Sum.inr a)) = (c0 a).bar := fun a => by simp only [pick, Equiv.symm_apply_apply, Sum.elim_inr]
      let P : S33b1bCover k ι α := ⟨N₀ + N₀, pick, pick, sw, sw⟩
      have hRad : ∀ l, 0 < (P.fwd l).D.r_ov ∧ (P.fwd l).D.r_ov < (P.fwd l).D.r_tgt ∧ (P.fwd l).D.r_tgt < (P.fwd l).D.r_0 ∧
          (P.fwd l).D.r_0 ≤ ρ_op_min / 2 ∧ (P.fwd l).D.r_0 ≤ r_sep_min := fun l => by
        obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective l
        · dsimp only [P]; rw [hpL]; exact (hC0 a).hRadF
        · dsimp only [P]; rw [hpR]; exact (hC0 a).hRadB
      have hMeta : ∀ l, (P.fwd l).s_c ∈ K_chart (P.fwd l).ref ∧ (P.bar (P.chartSwapBar l)).s_c = ψ_sky (P.fwd l).s_c ∧
          (P.fwd l).D.y_c = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep (P.fwd l).s_c).1 (skyRep (P.fwd l).s_c).2.1 (skyRep (P.fwd l).s_c).2.2) (P.fwd l).ref ∧
          ∀ s', AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.fwd l).ref →
            atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) (P.fwd l).ref ∈ Metric.closedBall (P.fwd l).D.y_c ((P.fwd l).D.r_ov / 2 / 2) → s' ∈ Metric.ball (P.fwd l).s_c ρ_sky := fun l => by
        obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective l
        · dsimp only [P]; rw [hpL, hswL, hpR]
          have h := hC0 a; rw [h.hrefF, h.hsF, h.hsB]
          exact ⟨(hs0_K a).1, rfl, h.hycF, h.hLocF⟩
        · dsimp only [P]; rw [hpR, hswR, hpL]
          have h := hC0 a; rw [h.hrefB, h.hsF, h.hsB]
          have h2 := (hs0_K a).2; rw [hK_eq] at h2
          have hInv : s0 a = ψ_sky (ψ_sky (s0 a)) := by simpa only [hψ_eq] using ((hψ_inv (s0 a)).1).symm
          have hLocB := h.hLocB; have hYcB := h.hycB
          have hp₀_sc' : h4ConjParamV1 p₀ = p₀ := hp₀_sc
          rw [hp₀_sc'] at hLocB hYcB
          exact ⟨h2, hInv, hYcB, hLocB⟩
      refine ⟨P, Nat.add_pos_left hN₀_pos N₀, fun _ _ => ⟨rfl, rfl⟩, fun l => ⟨hsw_inv l, hsw_inv l⟩, hRad, hRad, hMeta,
        fun l => by
          have hm := hMeta l; dsimp only [P] at hm ⊢; rw [hp₀_sc, hK_eq, hψ_eq]; exact hm,
        fun Ω_c hΩco hSub hSym => ?_⟩
      have hΩ_eq : h4ConjParamV1 ⁻¹' Ω_c = Ω_c := hSym hp₀_sc
      have hSideSC : ∀ l, S33b1bSideProp F J_aff_orig J_aff_orig_bar Ω_c (P.fwd l) (P.bar (P.chartSwapBar l)) := fun l => by
        obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective l
        · change S33b1bSideProp F J_aff_orig J_aff_orig_bar Ω_c (pick _) (pick (sw _)); rw [hpL, hswL, hpR]
          exact s33b1b_sideProp_mono (fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a) (hC0 a).hSideF
        · change S33b1bSideProp F J_aff_orig J_aff_orig_bar Ω_c (pick _) (pick (sw _)); rw [hpR, hswR, hpL]
          have hSubB : Ω_c ⊆ h4ConjParamV1 ⁻¹' (c0 a).Ω_cell := by rw [← hΩ_eq]; exact fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a
          have hSB := s33b1b_sideProp_mono hSubB (hC0 a).hSideB
          rw [hJ_sc] at hSB ⊢; exact hSB
      have hStSC : ∀ l, S33b1bStraightProp F p₀ Ω_c (P.fwd l) (P.bar (P.chartSwapBar l)) := fun l => by
        obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective l
        · change S33b1bStraightProp F p₀ Ω_c (pick _) (pick (sw _)); rw [hpL, hswL, hpR]
          exact s33b1b_straightProp_mono (fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a) (hC0 a).hStF
        · change S33b1bStraightProp F p₀ Ω_c (pick _) (pick (sw _)); rw [hpR, hswR, hpL]
          have hSubB : Ω_c ⊆ h4ConjParamV1 ⁻¹' (c0 a).Ω_cell := by rw [← hΩ_eq]; exact fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a
          have hStB := s33b1b_straightProp_mono hSubB (hC0 a).hStB
          have hp₀_sc' : h4ConjParamV1 p₀ = p₀ := hp₀_sc
          rwa [hp₀_sc'] at hStB
      have hCovSC : S33b1bSkyCov O Ω_c P.fwd P.bar P.chartSwapBar := fun p hp ab1 ab2 z => by
        obtain ⟨a, ha⟩ := hCov0 p (hSub hp) ab1 ab2 z
        refine ⟨finSumFinEquiv (Sum.inl a), ?_⟩
        dsimp only [P]; rw [hpL, hswL, hpR]; exact ha
      exact ⟨hSideSC, by have hS := hSideSC; dsimp only [P] at hS ⊢; rw [hΩ_eq, hJ_sc]; rwa [hJ_sc] at hS, hCovSC,
        by dsimp only [P]; rw [hΩ_eq]; exact hCovSC, hStSC, by dsimp only [P]; rw [hΩ_eq, hp₀_sc]; exact hStSC⟩
    · let P : S33b1bCover k ι α := ⟨N₀, fun a => (c0 a).fwd, fun a => (c0 a).bar, id, id⟩
      refine ⟨P, hN₀_pos, fun h1 h2 => (hSC ⟨h1, h2⟩).elim, fun _ => ⟨rfl, rfl⟩,
        fun a => (hC0 a).hRadF, fun a => (hC0 a).hRadB,
        fun a => by
          have h := hC0 a; dsimp only [P, id]; rw [h.hrefF, h.hsF, h.hsB]
          exact ⟨(hs0_K a).1, rfl, h.hycF, h.hLocF⟩,
        fun a => by
          have h := hC0 a; dsimp only [P, id]; rw [h.hrefB, h.hsF, h.hsB]
          exact ⟨(hs0_K a).2, ((hψ_inv (s0 a)).1).symm, h.hycB, h.hLocB⟩,
        fun Ω_c hΩco hSub _ =>
          ⟨fun a => s33b1b_sideProp_mono (fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a) (hC0 a).hSideF,
           fun a => s33b1b_sideProp_mono (Set.preimage_mono (hSub.trans fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw hp).2 a)) (hC0 a).hSideB,
           fun p hp => hCov0 p (hSub hp), fun pbar hpbar => hCov0Bar pbar (Set.preimage_mono hSub hpbar),
           fun a => s33b1b_straightProp_mono (fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw (hSub hp)).2 a) (hC0 a).hStF,
           fun a => s33b1b_straightProp_mono (Set.preimage_mono (hSub.trans fun _ hp => Set.mem_iInter.mp (hΩbase_sub_raw hp).2 a)) (hC0 a).hStB⟩⟩
  obtain ⟨P, hn, hSC_P, hSwap, hRadP, hRadBarP, hMeta, hMetaBar, hBody⟩ := hPack
  -- 5. Shrink `Ω_base` by finite miss-openness for every pair `(i₁, i₂)` on both sides, then symmetrize
  have hMissCapF (j : Fin P.n) :
      Metric.closedBall (P.fwd j).D.y_c ((P.fwd j).D.r_ov / 2 / 2) ⊆ cap p₀ (P.fwd j).ref := by
    have hRad := hRadP j
    have hSmall : (P.fwd j).D.r_ov / 2 / 2 ≤ δ := by
      linarith [hRad.2.1, hRad.2.2.1, hRad.2.2.2.1, hρle_δ]
    rw [(hMeta j).2.2.1]
    exact hMarginF (P.fwd j).ref (P.fwd j).s_c (hMeta j).1 _ hSmall
  have hMissCapBar (j : Fin P.n) :
      Metric.closedBall (P.bar j).D.y_c ((P.bar j).D.r_ov / 2 / 2) ⊆ cap p₀bar (P.bar j).ref := by
    have hRad := hRadBarP j
    have hSmall : (P.bar j).D.r_ov / 2 / 2 ≤ δ_bar := by
      linarith [hRad.2.1, hRad.2.2.1, hRad.2.2.2.1, hρle_δ_bar]
    rw [(hMetaBar j).2.2.1]
    exact hMarginBar (P.bar j).ref (P.bar j).s_c (hMetaBar j).1 _ hSmall
  have hMs1_ex : ∀ pq : Fin P.n × Fin P.n, ∃ Ω_ms : Set (H1PassiveParameterV1 k), IsOpen Ω_ms ∧ p₀ ∈ Ω_ms ∧
      let j₁ := P.chartSwap pq.1; let j₂ := P.chartSwap pq.2
      (¬ (∃ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j₁).ref ∧
          AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j₂).ref ∧
          atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j₁).ref ∈ Metric.closedBall (P.fwd j₁).D.y_c ((P.fwd j₁).D.r_ov / 2 / 2) ∧
          atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j₂).ref ∈ Metric.closedBall (P.fwd j₂).D.y_c ((P.fwd j₂).D.r_ov / 2 / 2)) →
        ∀ p ∈ Ω_ms, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (P.fwd j₁).ref → AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (P.fwd j₂).ref →
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (P.fwd j₁).ref ∈ Metric.closedBall (P.fwd j₁).D.y_c ((P.fwd j₁).D.r_ov / 2 / 2) →
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (P.fwd j₂).ref ∉ Metric.closedBall (P.fwd j₂).D.y_c ((P.fwd j₂).D.r_ov / 2 / 2)) := by
    rintro ⟨i₁, i₂⟩
    exact s33b1b_miss_caps p₀ skyRep (cap p₀) (hOvLim p₀ (Or.inl hp₀) hp₀_core)
      (P.fwd (P.chartSwap i₁)).ref (P.fwd (P.chartSwap i₂)).ref
      (P.fwd (P.chartSwap i₁)).D.y_c (P.fwd (P.chartSwap i₂)).D.y_c
      ((P.fwd (P.chartSwap i₁)).D.r_ov / 2 / 2) ((P.fwd (P.chartSwap i₂)).D.r_ov / 2 / 2)
      (hMissCapF (P.chartSwap i₁)) (hMissCapF (P.chartSwap i₂))
  have hMs2_ex : ∀ pq : Fin P.n × Fin P.n, ∃ Ω_ms : Set (H1PassiveParameterV1 k), IsOpen Ω_ms ∧ p₀bar ∈ Ω_ms ∧
      let j₁ := P.chartSwapBar pq.1; let j₂ := P.chartSwapBar pq.2
      (¬ (∃ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar j₁).ref ∧
          AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar j₂).ref ∧
          atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar j₁).ref ∈ Metric.closedBall (P.bar j₁).D.y_c ((P.bar j₁).D.r_ov / 2 / 2) ∧
          atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar j₂).ref ∈ Metric.closedBall (P.bar j₂).D.y_c ((P.bar j₂).D.r_ov / 2 / 2)) →
        ∀ pbar ∈ Ω_ms, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (P.bar j₁).ref → AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (P.bar j₂).ref →
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (P.bar j₁).ref ∈ Metric.closedBall (P.bar j₁).D.y_c ((P.bar j₁).D.r_ov / 2 / 2) →
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (P.bar j₂).ref ∉ Metric.closedBall (P.bar j₂).D.y_c ((P.bar j₂).D.r_ov / 2 / 2)) := by
    rintro ⟨i₁, i₂⟩
    exact s33b1b_miss_caps p₀bar skyRep (cap p₀bar) (hOvLim p₀bar (Or.inr hp₀bar_mem) hp₀bar_core)
      (P.bar (P.chartSwapBar i₁)).ref (P.bar (P.chartSwapBar i₂)).ref
      (P.bar (P.chartSwapBar i₁)).D.y_c (P.bar (P.chartSwapBar i₂)).D.y_c
      ((P.bar (P.chartSwapBar i₁)).D.r_ov / 2 / 2) ((P.bar (P.chartSwapBar i₂)).D.r_ov / 2 / 2)
      (hMissCapBar (P.chartSwapBar i₁)) (hMissCapBar (P.chartSwapBar i₂))
  choose Ω_ms1 hΩms1_o hp₀_ms1 hMs1 using hMs1_ex; choose Ω_ms2 hΩms2_o hp₀bar_ms2 hMs2 using hMs2_ex
  obtain ⟨Ω_c, hΩco, hp₀_c, hΩc_sub_all, hΩc_sc⟩ := s33b1b_sym_open p₀
    (Ω_base ∩ (⋂ pq, Ω_ms1 pq) ∩ (⋂ pq, h4ConjParamV1 ⁻¹' Ω_ms2 pq))
    ((hΩbase_o.inter (isOpen_iInter_of_finite hΩms1_o)).inter (isOpen_iInter_of_finite fun pq => (hΩms2_o pq).preimage s33b1b_conjParam_cont))
    ⟨⟨hp₀_base, Set.mem_iInter.mpr hp₀_ms1⟩, Set.mem_iInter.mpr hp₀bar_ms2⟩
  have hΩc_sub_base : Ω_c ⊆ Ω_base := fun _ hp => (hΩc_sub_all hp).1.1
  have hΩc_sub_raw : Ω_c ⊆ Ω_base_raw := hΩc_sub_base.trans hΩbase_sub_raw
  have hΩc_sub_op : Ω_c ⊆ Ω_op := fun _ hp => (hΩc_sub_raw hp).1.1.1.1.2
  have hΩcbar_sub_opb : h4ConjParamV1 ⁻¹' Ω_c ⊆ Ω_op_bar := fun _ hp => by simpa [Set.mem_preimage, s33b1b_conjParam_invol] using (hΩc_sub_raw hp).1.1.1.2
  have hΩc_sub_sep : Ω_c ⊆ Ω_sep := fun _ hp => (hΩc_sub_raw hp).1.1.2
  have hΩcbar_sub_sepb : h4ConjParamV1 ⁻¹' Ω_c ⊆ Ω_sep_bar := fun _ hp => by simpa [Set.mem_preimage, s33b1b_conjParam_invol] using (hΩc_sub_raw hp).1.2
  obtain ⟨hSideF, hSideB, hSkyF, hSkyB, hStF, hStB⟩ := hBody Ω_c hΩco hΩc_sub_base hΩc_sc
  have hHitF := fun i₁ i₂ : Fin P.n =>
    And.intro (fun hH => hLeb.2.2.2 F p₀ hOp0 skyRep skyPt hP1Sky K_chart K_chart_bar ψ_sky Ω_c (h4ConjParamV1 ⁻¹' Ω_c) Ω_op Ω_op_bar
        hΩc_sub_op hΩcbar_sub_opb ρ_op ρ_op_bar δ_op δ_op_bar δ₁ ρ_sky hδ_op_bar
        (by dsimp only [ρ_sky]; linarith [min_le_right (min δ₁ δ₂) (min δ_op δ_op_bar), min_le_left δ_op δ_op_bar])
        (by dsimp only [ρ_sky]; linarith [min_le_left (min δ₁ δ₂) (min δ_op δ_op_bar), min_le_left δ₁ δ₂])
        hUC_ψ hOpCov hOpCovBar (P.fwd (P.chartSwap i₁)).ref (P.fwd (P.chartSwap i₂)).ref (P.bar i₁).ref (P.bar i₂).ref
        (P.fwd (P.chartSwap i₁)).s_c (P.fwd (P.chartSwap i₂)).s_c (P.bar i₁).s_c (P.bar i₂).s_c
        (P.fwd (P.chartSwap i₁)).D.y_c (P.fwd (P.chartSwap i₂)).D.y_c (P.bar i₁).D.y_c
        ((P.fwd (P.chartSwap i₁)).D.r_ov / 2 / 2) ((P.fwd (P.chartSwap i₂)).D.r_ov / 2 / 2) (P.fwd (P.chartSwap i₁)).D.r_0 (P.bar i₁).D.r_0
        (hMeta (P.chartSwap i₁)).1 (hMeta (P.chartSwap i₂)).1 (hMetaBar i₁).1 (hMetaBar i₂).1
        (by simpa [(hSwap i₁).2] using (hMeta (P.chartSwap i₁)).2.1) (by simpa [(hSwap i₂).2] using (hMeta (P.chartSwap i₂)).2.1)
        (hMeta (P.chartSwap i₁)).2.2.1 (hMetaBar i₁).2.2.1
        ((hRadP (P.chartSwap i₁)).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_op))
        ((hRadBarP i₁).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_opb))
        (hMeta (P.chartSwap i₁)).2.2.2 (hMeta (P.chartSwap i₂)).2.2.2 hH)
      (fun hN p hp => hMs1 (i₁, i₂) hN p (Set.mem_iInter.mp (hΩc_sub_all hp).1.2 (i₁, i₂)))
  have hHitB := fun i₁ i₂ : Fin P.n =>
    And.intro (fun hH => hLeb.2.2.2 F p₀bar hOp0bar skyRep skyPt hP1Sky K_chart_bar K_chart ψ_sky_bar (h4ConjParamV1 ⁻¹' Ω_c) Ω_c Ω_op_bar Ω_op
        hΩcbar_sub_opb hΩc_sub_op ρ_op_bar ρ_op δ_op_bar δ_op δ₂ ρ_sky hδ_op
        (by dsimp only [ρ_sky]; linarith [min_le_right (min δ₁ δ₂) (min δ_op δ_op_bar), min_le_right δ_op δ_op_bar])
        (by dsimp only [ρ_sky]; linarith [min_le_left (min δ₁ δ₂) (min δ_op δ_op_bar), min_le_right δ₁ δ₂])
        hUC_ψb hOpCovBar (by simpa [p₀bar, s33b1b_conjParam_invol] using hOpCov)
        (P.bar (P.chartSwapBar i₁)).ref (P.bar (P.chartSwapBar i₂)).ref (P.fwd i₁).ref (P.fwd i₂).ref
        (P.bar (P.chartSwapBar i₁)).s_c (P.bar (P.chartSwapBar i₂)).s_c (P.fwd i₁).s_c (P.fwd i₂).s_c
        (P.bar (P.chartSwapBar i₁)).D.y_c (P.bar (P.chartSwapBar i₂)).D.y_c (P.fwd i₁).D.y_c
        ((P.bar (P.chartSwapBar i₁)).D.r_ov / 2 / 2) ((P.bar (P.chartSwapBar i₂)).D.r_ov / 2 / 2) (P.bar (P.chartSwapBar i₁)).D.r_0 (P.fwd i₁).D.r_0
        (hMetaBar (P.chartSwapBar i₁)).1 (hMetaBar (P.chartSwapBar i₂)).1 (hMeta i₁).1 (hMeta i₂).1
        (by simpa [(hSwap i₁).1] using (hMetaBar (P.chartSwapBar i₁)).2.1) (by simpa [(hSwap i₂).1] using (hMetaBar (P.chartSwapBar i₂)).2.1)
        (hMetaBar (P.chartSwapBar i₁)).2.2.1 (by simpa [p₀bar, s33b1b_conjParam_invol] using (hMeta i₁).2.2.1)
        ((hRadBarP (P.chartSwapBar i₁)).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_opb))
        ((hRadP i₁).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_op))
        (hMetaBar (P.chartSwapBar i₁)).2.2.2 (hMetaBar (P.chartSwapBar i₂)).2.2.2 hH)
      (fun hN (pbar : H1PassiveParameterV1 k) (hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_c) => hMs2 (i₁, i₂) hN pbar (by simpa [Set.mem_preimage, s33b1b_conjParam_invol] using Set.mem_iInter.mp (hΩc_sub_all hpbar).2 (i₁, i₂)))
  have hOOpF : ∀ p ∈ Ω_c, ∀ j₁ j₂ : Fin P.n,
      (∃ y ∈ Metric.ball (P.fwd j₁).D.y_c (P.fwd j₁).D.r_0, y ∈ (O p.1 p.2).OY (P.fwd j₁).ref (P.fwd j₂).ref ∧
        (O p.1 p.2).phiY (P.fwd j₁).ref (P.fwd j₂).ref y ∈ Metric.ball (P.fwd j₂).D.y_c (P.fwd j₂).D.r_0) →
      h2ConicTube (p9ToH2Pt (P.fwd j₁).D.y_c) (P.fwd j₁).D.r_0 ⊆ (O p.1 p.2).OOp (P.fwd j₁).ref (P.fwd j₂).ref := by
    intro p hp j₁ j₂ ⟨y, hy1, hOY, hy2⟩
    have hDist : dist (P.fwd j₁).s_c (P.fwd j₂).s_c < δ_op := by
      by_contra hGe; push Not at hGe
      have h1 : y ∈ Metric.ball (atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep (P.fwd j₁).s_c).1 (skyRep (P.fwd j₁).s_c).2.1 (skyRep (P.fwd j₁).s_c).2.2) (P.fwd j₁).ref) r_sep := by
        rw [← (hMeta j₁).2.2.1]; exact Metric.ball_subset_ball ((hRadP j₁).2.2.2.2.trans (min_le_left _ _)) hy1
      have h2 : (O p.1 p.2).phiY (P.fwd j₁).ref (P.fwd j₂).ref y ∈ Metric.ball (atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep (P.fwd j₂).s_c).1 (skyRep (P.fwd j₂).s_c).2.1 (skyRep (P.fwd j₂).s_c).2.2) (P.fwd j₂).ref) r_sep := by
        rw [← (hMeta j₂).2.2.1]; exact Metric.ball_subset_ball ((hRadP j₂).2.2.2.2.trans (min_le_left _ _)) hy2
      exact hSep (P.fwd j₁).ref (P.fwd j₂).ref (P.fwd j₁).s_c (P.fwd j₂).s_c (hMeta j₁).1 (hMeta j₂).1 hGe p (hΩc_sub_sep hp) y h1 hOY h2
    obtain ⟨b, hbi, hbj, hbp, _, hbtube⟩ := hOpCov (P.fwd j₁).ref (P.fwd j₂).ref (P.fwd j₁).s_c (P.fwd j₂).s_c (hMeta j₁).1 (hMeta j₂).1 hDist
    intro q hq
    have hqU : q ∈ (F.base.opParent b).U_i := hbtube (by
      rw [← (hMeta j₁).2.2.1]; exact s33b1b_h2ConicTube_mono ((hRadP j₁).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_op)) hq)
    have hOOp := ((F.base.opParent b).actual p (hbp (hΩc_sub_op hp))).1 hqU; rwa [hbi, hbj] at hOOp
  have hOOpB : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_c, ∀ i₁ i₂ : Fin P.n,
      (∃ u ∈ Metric.ball (P.bar i₁).D.y_c (P.bar i₁).D.r_0, u ∈ (O pbar.1 pbar.2).OY (P.bar i₁).ref (P.bar i₂).ref ∧
        (O pbar.1 pbar.2).phiY (P.bar i₁).ref (P.bar i₂).ref u ∈ Metric.ball (P.bar i₂).D.y_c (P.bar i₂).D.r_0) →
      h2ConicTube (p9ToH2Pt (P.bar i₁).D.y_c) (P.bar i₁).D.r_0 ⊆ (O pbar.1 pbar.2).OOp (P.bar i₁).ref (P.bar i₂).ref := by
    intro pbar hpbar i₁ i₂ ⟨u, hu1, hOY, hu2⟩
    have hDist : dist (P.bar i₁).s_c (P.bar i₂).s_c < δ_op_bar := by
      by_contra hGe; push Not at hGe
      have h1 : u ∈ Metric.ball (atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (P.bar i₁).s_c).1 (skyRep (P.bar i₁).s_c).2.1 (skyRep (P.bar i₁).s_c).2.2) (P.bar i₁).ref) r_sep_bar := by
        rw [← (hMetaBar i₁).2.2.1]; exact Metric.ball_subset_ball ((hRadBarP i₁).2.2.2.2.trans (min_le_right _ _)) hu1
      have h2 : (O pbar.1 pbar.2).phiY (P.bar i₁).ref (P.bar i₂).ref u ∈ Metric.ball (atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (P.bar i₂).s_c).1 (skyRep (P.bar i₂).s_c).2.1 (skyRep (P.bar i₂).s_c).2.2) (P.bar i₂).ref) r_sep_bar := by
        rw [← (hMetaBar i₂).2.2.1]; exact Metric.ball_subset_ball ((hRadBarP i₂).2.2.2.2.trans (min_le_right _ _)) hu2
      exact hSepBar (P.bar i₁).ref (P.bar i₂).ref (P.bar i₁).s_c (P.bar i₂).s_c (hMetaBar i₁).1 (hMetaBar i₂).1 hGe pbar (hΩcbar_sub_sepb hpbar) u h1 hOY h2
    obtain ⟨b, hbi, hbj, hbp, _, hbtube⟩ := hOpCovBar (P.bar i₁).ref (P.bar i₂).ref (P.bar i₁).s_c (P.bar i₂).s_c (hMetaBar i₁).1 (hMetaBar i₂).1 hDist
    intro q hq
    have hqU : q ∈ (F.base.opParent b).U_i := hbtube (by
      rw [← (hMetaBar i₁).2.2.1]; exact s33b1b_h2ConicTube_mono ((hRadBarP i₁).2.2.2.1.trans (le_trans (half_le_self hρ_op_min.le) hρle_opb)) hq)
    have hOOp := ((F.base.opParent b).actual pbar (hbp (hΩcbar_sub_opb hpbar))).1 hqU; rwa [hbi, hbj] at hOOp
  have hρle_ε : ρ_op_min ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hEpsF : ∀ j : Fin P.n, (P.fwd j).D.r_0 < ε ∧ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ) (v : H3ModQ),
      AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j).ref ∧
      P1P1Same ab1 ab2 z ((O p₀.1 p₀.2).modPatch (P.fwd j).ref).1 ((O p₀.1 p₀.2).modPatch (P.fwd j).ref).2 (v 0, v 1) ∧
      ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore (P.fwd j).ref ∧
      (P.fwd j).D.y_c = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (P.fwd j).ref := fun j => by
    have hr := (hRadP j).2.2.2.1
    obtain ⟨hIn, v, hP1, hLab⟩ := hKmem (P.fwd j).ref (P.fwd j).s_c (hMeta j).1
    exact ⟨by linarith, (skyRep (P.fwd j).s_c).1, (skyRep (P.fwd j).s_c).2.1, (skyRep (P.fwd j).s_c).2.2, v, hIn, hP1, hLab, (hMeta j).2.2.1⟩
  have hEpsB : ∀ i : Fin P.n, (P.bar i).D.r_0 < ε ∧ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ) (v : H3ModQ),
      AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar i).ref ∧
      P1P1Same ab1 ab2 z ((O p₀bar.1 p₀bar.2).modPatch (P.bar i).ref).1 ((O p₀bar.1 p₀bar.2).modPatch (P.bar i).ref).2 (v 0, v 1) ∧
      ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore (P.bar i).ref ∧
      (P.bar i).D.y_c = atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (P.bar i).ref := fun i => by
    have hr := (hRadBarP i).2.2.2.1
    obtain ⟨hIn, v, hP1, hLab⟩ := hKbmem (P.bar i).ref (P.bar i).s_c (hMetaBar i).1
    exact ⟨by linarith, (skyRep (P.bar i).s_c).1, (skyRep (P.bar i).s_c).2.1, (skyRep (P.bar i).s_c).2.2, v, hIn, hP1, hLab, (hMetaBar i).2.2.1⟩
  exact hG ⟨Ω_c, P.n,
    (((fun j => (P.fwd j).ref), (fun i => (P.bar i).ref), P.chartSwap, P.chartSwapBar,
      (fun j => (P.fwd j).D.y_c), (fun i => (P.bar i).D.y_c),
      (fun j => (P.fwd j).D.r_0), (fun i => (P.bar i).D.r_0), (fun j => (P.fwd j).D.r_tgt), (fun i => (P.bar i).D.r_tgt),
      (fun j => (P.fwd j).D.r_ov), (fun i => (P.bar i).D.r_ov), (fun j => (P.fwd j).D.r_ov / 2), (fun i => (P.bar i).D.r_ov / 2),
      (fun j => (P.fwd j).D.r_ov / 2 / 2), (fun i => (P.bar i).D.r_ov / 2 / 2)),
     ((fun j => (P.fwd j).D.Φ), (fun i => (P.bar i).D.Φ), (fun j => (P.fwd j).D.c), (fun i => (P.bar i).D.c),
      (fun j => (P.fwd j).D.U_src), (fun j => (P.fwd j).D.U_tgt), (fun j => (P.fwd j).D.U_rev), (fun j => (P.fwd j).D.U_inv),
      (fun i => (P.bar i).D.U_src), (fun i => (P.bar i).D.U_tgt), (fun i => (P.bar i).D.U_rev), (fun i => (P.bar i).D.U_inv),
      (fun j => (P.fwd j).D.kQ), (fun j => (P.fwd j).D.kInv), (fun i => (P.bar i).D.kQ), (fun i => (P.bar i).D.kInv)),
     ((fun j => (P.fwd j).St.c_st), (fun i => (P.bar i).St.c_st), (fun j => (P.fwd j).St.q_c), (fun i => (P.bar i).St.q_c),
      (fun j => (P.fwd j).St.r_mod), (fun j => (P.fwd j).St.r_mid), (fun j => (P.fwd j).St.r_sq_ang),
      (fun i => (P.bar i).St.r_mod), (fun i => (P.bar i).St.r_mid), (fun i => (P.bar i).St.r_sq_ang),
      (fun j => (P.fwd j).St.rZ_mod), (fun j => (P.fwd j).St.rTh_mod), (fun j => (P.fwd j).St.rZ_mid), (fun j => (P.fwd j).St.rTh_mid),
      (fun j => (P.fwd j).St.rZ_sq), (fun j => (P.fwd j).St.rTh_sq),
      (fun i => (P.bar i).St.rZ_mod), (fun i => (P.bar i).St.rTh_mod), (fun i => (P.bar i).St.rZ_mid), (fun i => (P.bar i).St.rTh_mid),
      (fun i => (P.bar i).St.rZ_sq), (fun i => (P.bar i).St.rTh_sq)),
     ((fun j => (P.fwd j).St.U_st_rev), (fun i => (P.bar i).St.U_st_rev),
      (fun j => (P.fwd j).St.phi_st), (fun j => (P.fwd j).St.phiInv_st), (fun i => (P.bar i).St.phi_st), (fun i => (P.bar i).St.phiInv_st),
      (fun j => (P.fwd j).St.straight), (fun j => (P.fwd j).St.straightInv), (fun i => (P.bar i).St.straight), (fun i => (P.bar i).St.straightInv),
      (fun j => (P.fwd j).St.iso), (fun j => (P.fwd j).St.isoInv), (fun i => (P.bar i).St.iso), (fun i => (P.bar i).St.isoInv)),
     ((fun j => (P.fwd j).Rw.V_t1), (fun j => (P.fwd j).Rw.V_s1), (fun i => (P.bar i).Rw.V_t1), (fun i => (P.bar i).Rw.V_s1),
      (fun j => (P.fwd j).Rw.rZ_t1), (fun j => (P.fwd j).Rw.rTh_t1), (fun j => (P.fwd j).Rw.rZ_s1), (fun j => (P.fwd j).Rw.rTh_s1),
      (fun i => (P.bar i).Rw.rZ_t1), (fun i => (P.bar i).Rw.rTh_t1), (fun i => (P.bar i).Rw.rZ_s1), (fun i => (P.bar i).Rw.rTh_s1)),
     ((fun j => (P.fwd j).Rw.χ), (fun j => (P.fwd j).Rw.χInv), (fun i => (P.bar i).Rw.χ), (fun i => (P.bar i).Rw.χInv),
      (fun j => (P.fwd j).Rw.lam), (fun j => (P.fwd j).Rw.J), (fun i => (P.bar i).Rw.lam), (fun i => (P.bar i).Rw.J),
      (fun j => (P.fwd j).Rw.A), (fun j => (P.fwd j).Rw.AInv), (fun i => (P.bar i).Rw.A), (fun i => (P.bar i).Rw.AInv))),
    hΩco, hp₀_c, fun _ hp => (hΩc_sub_raw hp).1.1.1.1.1, hn, hΩc_sc,
    fun h1 h2 => by
      obtain ⟨hBF, hSW⟩ := hSC_P h1 h2; rw [hBF, hSW]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    hSwap,
    fun j => by obtain ⟨a1, a2, a3, _⟩ := hRadP j; exact ⟨by positivity, rfl, rfl, a2, a3⟩,
    fun i => by obtain ⟨a1, a2, a3, _⟩ := hRadBarP i; exact ⟨by positivity, rfl, rfl, a2, a3⟩,
    hSideF, hSideB, hSkyF, hSkyB, hHitF, hHitB, hOOpF, hOOpB, hStF, hStB, hEpsF, hEpsB⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
