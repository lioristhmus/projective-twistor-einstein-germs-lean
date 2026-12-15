module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1

/-!
# Proof of S3.4a1m2a1 (`S_h_4c2d_lorentz_family_mod_unitary_tools_v1_v1`)

Proves `T_h_4c2d_lorentz_family_mod_unitary_tools_v1`:
1. `g5IsNormalizedUnitary` closure under restriction, adjoint, product, sheaf-local map, plus
   `O.modAct` unitary left-cancellation and `g5Ad` conjugation;
2. `f1ContactSymplect` and `opCompPhaseMap` continuity, conic homogeneity, and open-conic domain;
3. Conjugated finite-refinement compatibility bridge (`IsOpFiniteRefinementV2 O R ref` to
   `conjOpTuple O` / `conjOpTuple R`);
4. Conic sky-lift shrinking, pairwise/triple overlap neighborhoods, and refinement lift pullback.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Basic Conjugation, Coordinate, and Atlas Helpers -/

private lemma s34t_conjAngular_invol (q : ℂ × ℂ) : conjAngular (conjAngular q) = q := by
  ext <;> simp [conjAngular]

private lemma s34t_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34t_p1Factor_star (a b : Bool) (z : ℂ) :
    p1FactorCoord a b (star z) = star (p1FactorCoord a b z) := by
  by_cases h : a = b
  · simp [p1FactorCoord, h]
  · simp [p1FactorCoord, h, star_inv₀]

private lemma s34t_conjAngular_p1p1Coord (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    conjAngular (p1p1Coord (σ.2, σ.1) (τ.2, τ.1) q) = p1p1Coord σ τ (conjAngular q) := by
  ext <;> simp [conjAngular, p1p1Coord, ← s34t_p1Factor_star]

private lemma s34t_p1p1Same_of_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma s34t_p1p1Vec_contAt (σ τ : P1P1Chart) (q : H3ModQ)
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

private lemma s34t_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34t_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34t_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) := by
    refine continuous_pi fun l => ?_
    fin_cases l
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
  exact (hVo.preimage h1).inter (isOpen_ne.preimage continuous_snd)

private lemma s34t_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s34t_f1ZEqOn_symm {U : Set F1PhasePt} {A B : F1ZSym}
    (h : f1ZEqOn U A B) : f1ZEqOn U B A := fun d q hq => (h d q hq).symm

private lemma s34t_f1ZEqOn_trans {U : Set F1PhasePt} {A B C : F1ZSym}
    (h1 : f1ZEqOn U A B) (h2 : f1ZEqOn U B C) : f1ZEqOn U A C :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34t_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (h : opModEqOn W u v) : opModEqOn W v u := fun d pt hpt => (h d pt hpt).symm

private lemma s34t_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)

/-! ### Section 2: Clause (1) — Normalized Unitary Closure & `O.modAct` Laws -/

private lemma s34t_unitary_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (U V : Set F1PhasePt) (A : F1ZSym)
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hA : g5IsNormalizedUnitary U A) :
    g5IsNormalizedUnitary V A :=
  ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V A hVo hVc hSub hA.1,
   ⟨fun d hd q hq => hA.2.1.1 d hd q (hSub hq), fun q hq => hA.2.1.2 q (hSub hq)⟩,
   fun d q hq => hA.2.2.1 d q (hSub hq),
   fun d q hq => hA.2.2.2 d q (hSub hq)⟩

private lemma s34t_unitary_adj (hF1 : T_f_1_local_model_v1)
    (U : Set F1PhasePt) (A : F1ZSym) (hA : g5IsNormalizedUnitary U A) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 A) := by
  have hAdj_an : f1ZIsAnalytic 0 U (f1ZAdjoint 0 A) :=
    hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 A hA.1
  have hAdj_inv : f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 A)) A := fun d q hq => by
    by_cases hd : 0 < d
    · have h1 := hA.1.1 d hd q hq
      have h2 := (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 _ hAdj_an).1 d hd q hq
      rw [h1, h2]
    · set k : ℕ := (0 - d).toNat
      have hk : (0 : ℤ) - k = d := by omega
      have hDrop := (hF1.2.2.1 U 0 0 (f1ToDrop 0 A) (f1ToDrop 0 A) hA.1.2 hA.1.2).2.2.1 k q hq
      have hToOf : f1ToDrop 0 (f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 A))) = f1DropAdjoint (f1ToDrop 0 A) :=
        funext fun r => funext fun y => funext fun p => by
          simp only [f1ToDrop, f1OfDrop, show (0 : ℤ) - r ≤ 0 by omega, ↓reduceIte, sub_sub_cancel, Int.toNat_natCast]
      have hEq1 : f1ZAdjoint 0 (f1ZAdjoint 0 A) d q.1 q.2 =
          f1DropAdjoint (f1DropAdjoint (f1ToDrop 0 A)) k q.1 q.2 := by
        simp only [f1ZAdjoint, f1OfDrop, show d ≤ 0 by omega, ↓reduceIte, hToOf]; rfl
      rw [hEq1, hDrop]; simp [f1ToDrop, hk]
  refine ⟨hAdj_an, ⟨hAdj_an.1, fun q hq => ?_⟩, ?_, ?_⟩
  · have hP := (hF1.2.2.1 U 0 0 (f1ToDrop 0 A) (f1ToDrop 0 A) hA.1.2 hA.1.2).2.2.2.2.1 q hq
    simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, hA.2.1.2 q hq] using hP
  · exact s34t_f1ZEqOn_trans
      (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hA.1.2.1 0 0 _ _ _ _ hAdj_inv (fun _ _ _ => rfl)) hA.2.2.2
  · exact s34t_f1ZEqOn_trans
      (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hA.1.2.1 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj_inv) hA.2.2.1

private lemma s34t_unitary_prod (hF1 : T_f_1_local_model_v1)
    (U : Set F1PhasePt) (A B : F1ZSym)
    (hA : g5IsNormalizedUnitary U A) (hB : g5IsNormalizedUnitary U B) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 A B) := by
  have hAB_an : f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) := by
    simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 A B hA.1 hB.1
  have hAadj := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 A hA.1
  have hBadj := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 B hB.1
  have hRev : f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) := by
    simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 0 A B hA.1 hB.1
  have hProdC := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hA.1.2.1
  have hAssoc := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U
  have hOneL := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U
  refine ⟨hAB_an, ⟨hAB_an.1, fun q hq => ?_⟩, ?_, ?_⟩
  · simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
      hA.2.1.2 q hq, hB.2.1.2 q hq]
  · have h1 := hProdC 0 0 _ _ (f1ZProd 0 0 A B) (f1ZProd 0 0 A B) hRev (fun _ _ _ => rfl)
    have h2 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) (f1ZProd 0 0 A B))
        (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B))) := by
      simpa only [add_zero] using hAssoc 0 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A) (f1ZProd 0 0 A B) hBadj hAadj hAB_an
    have h3 : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) B :=
      s34t_f1ZEqOn_trans
        (s34t_f1ZEqOn_symm (by simpa only [add_zero] using hAssoc 0 0 0 (f1ZAdjoint 0 A) A B hAadj hA.1 hB.1))
        (s34t_f1ZEqOn_trans (hProdC 0 0 _ _ _ _ hA.2.2.1 (fun _ _ _ => rfl)) (hOneL 0 B hB.1))
    exact s34t_f1ZEqOn_trans h1 (s34t_f1ZEqOn_trans h2
      (s34t_f1ZEqOn_trans (hProdC 0 0 _ _ _ _ (fun _ _ _ => rfl) h3) hB.2.2.1))
  · have h1 := hProdC 0 0 (f1ZProd 0 0 A B) (f1ZProd 0 0 A B) _ _ (fun _ _ _ => rfl) hRev
    have h2 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)))
        (f1ZProd 0 0 A (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)))) := by
      have hBA_an : f1ZIsAnalytic 0 U (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) := by
        simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 _ _ hBadj hAadj
      simpa only [add_zero] using hAssoc 0 0 0 A B _ hA.1 hB.1 hBA_an
    have h3 : f1ZEqOn U (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) (f1ZAdjoint 0 A) :=
      s34t_f1ZEqOn_trans
        (s34t_f1ZEqOn_symm (by simpa only [add_zero] using hAssoc 0 0 0 B (f1ZAdjoint 0 B) (f1ZAdjoint 0 A) hB.1 hBadj hAadj))
        (s34t_f1ZEqOn_trans (hProdC 0 0 _ _ _ _ hB.2.2.2 (fun _ _ _ => rfl)) (hOneL 0 _ hAadj))
    exact s34t_f1ZEqOn_trans h1 (s34t_f1ZEqOn_trans h2
      (s34t_f1ZEqOn_trans (hProdC 0 0 _ _ _ _ (fun _ _ _ => rfl) h3) hA.2.2.2))

private lemma s34t_unitary_map (hF1 : T_f_1_local_model_v1)
    (D_src D_tgt U_src U_tgt : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt) (A : F1ZSym)
    (hSl : f1IsSheafLocalOpMap D_src D_tgt φ Φ)
    (hUso : IsOpen U_src) (hUsc : f1IsConic U_src) (hUsSub : U_src ⊆ D_src)
    (hUto : IsOpen U_tgt) (hUtc : f1IsConic U_tgt) (hUtSub : U_tgt ⊆ D_tgt)
    (hMap : Set.MapsTo Φ U_tgt U_src) (hA : g5IsNormalizedUnitary U_src A) :
    g5IsNormalizedUnitary U_tgt (φ A) := by
  have hLoc := hSl U_src U_tgt hUso hUsc hUsSub hUto hUtc hUtSub hMap
  have hAn := hLoc.2.2.2.2.1 0 A hA.1
  have hAadj := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U_src 0 A hA.1
  have hProdC := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U_tgt hUto
  refine ⟨hAn.1, ⟨hAn.1.1, fun q hq => (hAn.2 q hq).trans (hA.2.1.2 (Φ q) (hMap hq))⟩, ?_, ?_⟩
  · exact s34t_f1ZEqOn_trans
      (hProdC 0 0 _ _ _ _ (s34t_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 A hA.1)) (fun _ _ _ => rfl))
      (s34t_f1ZEqOn_trans (s34t_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 _ A hAadj hA.1))
        (s34t_f1ZEqOn_trans (hLoc.1 _ _ hA.2.2.1) hLoc.2.1))
  · exact s34t_f1ZEqOn_trans
      (hProdC 0 0 _ _ _ _ (fun _ _ _ => rfl) (s34t_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 A hA.1)))
      (s34t_f1ZEqOn_trans (s34t_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 A _ hA.1 hAadj))
        (s34t_f1ZEqOn_trans (hLoc.1 _ _ hA.2.2.2) hLoc.2.1))

private lemma s34t_mod_cancel_unitary (hF1 : T_f_1_local_model_v1)
    {ι : Type} (O : IndependentOperatorTuple ι) (hMod : OpIsLocallyStandardModuleAtV2 O 0)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (d : ℤ) (A : F1ZSym) (w1 w2 : OpModSec)
    (hL : OpModDomLiftsInto O 0 i U W) (hA : g5IsNormalizedUnitary U A)
    (hw1 : opModIsAnalytic d W w1) (hw2 : opModIsAnalytic d W w2)
    (hEq : opModEqOn W (O.modAct 0 i A w1) w2) :
    opModEqOn W w1 (O.modAct 0 i (f1ZAdjoint 0 A) w2) := by
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 A hA.1
  have hAw1 : opModIsAnalytic d W (O.modAct 0 i A w1) := by
    simpa only [zero_add] using hMod.2.2.2.2.2.1 i U W 0 d A w1 hL hA.1 hw1
  have h1 : opModEqOn W (O.modAct 0 i (f1ZAdjoint 0 A) (O.modAct 0 i A w1)) (O.modAct 0 i (f1ZAdjoint 0 A) w2) :=
    hMod.2.2.2.2.1 i U W 0 d _ _ _ _ hL hAdj hAdj hAw1 hw2 (fun _ _ _ => rfl) hEq
  have h2 : opModEqOn W (O.modAct 0 i (f1ZProd 0 0 (f1ZAdjoint 0 A) A) w1)
      (O.modAct 0 i (f1ZAdjoint 0 A) (O.modAct 0 i A w1)) :=
    hMod.2.2.2.2.2.2.2.1 i U W 0 0 d _ _ _ hL hAdj hA.1 hw1
  have h3 : opModEqOn W (O.modAct 0 i (f1ZProd 0 0 (f1ZAdjoint 0 A) A) w1) (O.modAct 0 i f1ZOne w1) :=
    hMod.2.2.2.2.1 i U W 0 d _ _ _ _ hL
      (by simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 _ _ hAdj hA.1)
      (hF1.2.2.2.2.2.2.2.2.2.2.1.2.1 U hL.1 hL.2.1) hw1 hw1 hA.2.2.1 (fun _ _ _ => rfl)
  exact s34t_opModEqOn_trans (s34t_opModEqOn_symm (hMod.2.2.2.2.2.2.1 i U W d w1 hL hw1))
    (s34t_opModEqOn_trans (s34t_opModEqOn_symm h3) (s34t_opModEqOn_trans h2 h1))

private lemma s34t_mod_conj_unitary (hF1 : T_f_1_local_model_v1)
    {ι : Type} (O : IndependentOperatorTuple ι) (hMod : OpIsLocallyStandardModuleAtV2 O 0)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ) (P B : F1ZSym) (w : OpModSec)
    (hL : OpModDomLiftsInto O 0 i U W) (hP : g5IsNormalizedUnitary U P)
    (hB : f1ZIsAnalytic m U B) (hw : opModIsAnalytic d W w) :
    opModEqOn W (O.modAct 0 i P (O.modAct 0 i B w)) (O.modAct 0 i (g5Ad P m B) (O.modAct 0 i P w)) := by
  have hPadj := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hPB : f1ZIsAnalytic m U (f1ZProd 0 m P B) := by
    simpa only [zero_add] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 m P B hP.1 hB
  have hAd : f1ZIsAnalytic m U (g5Ad P m B) := by
    simpa only [g5Ad, add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U m 0 _ _ hPB hPadj
  have hProdEq : f1ZEqOn U (f1ZProd m 0 (g5Ad P m B) P) (f1ZProd 0 m P B) := by
    have h1 : f1ZEqOn U (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P)) P)
        (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZProd 0 0 (f1ZAdjoint 0 P) P)) := by
      simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m 0 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P) P hPB hPadj hP.1
    exact s34t_f1ZEqOn_trans h1
      (s34t_f1ZEqOn_trans (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hL.1 m 0 _ _ _ _ (fun _ _ _ => rfl) hP.2.2.1)
        (hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m _ hPB))
  have hAdP_an : f1ZIsAnalytic m U (f1ZProd m 0 (g5Ad P m B) P) := by
    simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U m 0 _ P hAd hP.1
  exact s34t_opModEqOn_trans (s34t_opModEqOn_symm (hMod.2.2.2.2.2.2.2.1 i U W 0 m d P B w hL hP.1 hB hw))
    (s34t_opModEqOn_trans
      (hMod.2.2.2.2.1 i U W m d _ _ _ _ hL hPB hAdP_an hw hw (s34t_f1ZEqOn_symm hProdEq) (fun _ _ _ => rfl))
      (hMod.2.2.2.2.2.2.2.1 i U W m 0 d (g5Ad P m B) P w hL hAd hP.1 hw))

/-! ### Section 3: Clause (2) — Phase-Map Continuity & Conic Homogeneity -/

private lemma s34t_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34t_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, mul_assoc]

private lemma s34t_contactToPhase_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine (continuous_pi fun l => ?_).prodMk (continuous_pi fun l => ?_)
  · fin_cases l
    · change Continuous fun p : P9Pt × ℂ => p.1 0; exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 1; exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 4; exact (continuous_apply 4).comp continuous_fst
  · fin_cases l
    · change Continuous fun p : P9Pt × ℂ => p.2; exact continuous_snd
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 2; exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 3; exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma s34t_phaseToContact_contOn : ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine continuousWithinAt_pi.mpr fun l => ?_
  fin_cases l
  · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
  · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
  · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
      ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
  · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
      ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
  · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private lemma s34t_contactSymplect_props {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) ∧
    ∀ q ∈ O.OOp i j, ∀ c : ℂ, c ≠ 0 →
      f1ContactSymplect (O.phiY i j) (O.cY i j) (q.1, c • q.2) =
        ((f1ContactSymplect (O.phiY i j) (O.cY i j) q).1, c • (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2) := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hL := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hSec : O.OOp i j ⊆ f1ConicSector := (hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1
  refine ⟨fun q hq => ?_, fun q _ c hc => ?_⟩
  · have hY : f1PhaseToContact q ∈ O.OY i j := (hO.2.2.2.2.2.1 i j).1 hq
    have hP : ContinuousAt f1PhaseToContact q :=
      (s34t_phaseToContact_contOn q (hSec hq)).continuousAt
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds (hSec hq))
    have hPhi : ContinuousAt (O.phiY i j) (f1PhaseToContact q) :=
      ((hA.2.2.2.1 i j).continuousOn _ hY).continuousAt ((hA.2.1 i j).1.mem_nhds hY)
    have hC_ne : O.cY i j (f1PhaseToContact q) ≠ 0 := by
      have h1 := hL.2.2 i j i _ hY (hA.2.2.2.2.1 i j hY)
      rw [hL.2.1 i _ ((hA.2.1 i j).2 hY)] at h1
      exact right_ne_zero_of_mul_eq_one h1
    have hC : ContinuousAt (O.cY i j) (f1PhaseToContact q) :=
      ((hL.1 i j).continuousOn _ hY).continuousAt ((hA.2.1 i j).1.mem_nhds hY)
    have hT : ContinuousAt (fun z : F1PhasePt => (O.cY i j (f1PhaseToContact z))⁻¹ * z.2 0) q :=
      ((hC.comp hP).inv₀ hC_ne).mul ((continuous_apply 0).comp continuous_snd).continuousAt
    exact (s34t_contactToPhase_cont.continuousAt.comp ((hPhi.comp hP).prodMk hT)).continuousWithinAt
  · dsimp only [f1ContactSymplect]
    rw [s34t_phaseToContact_conic hc]
    change f1ContactToPhase _ (_ * (c * q.2 0)) = _
    rw [show (O.cY i j (f1PhaseToContact q))⁻¹ * (c * q.2 0) =
      c * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) by ring]
    exact s34t_contactToPhase_scale _ _ c

private lemma s34t_compPhaseMap_props {Lam : ℂ} {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) (h : CalibratedAffineHom ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h) (i : ι) (j : κ) :
    let D := {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
    IsOpen D ∧ f1IsConic D ∧ ContinuousOn (opCompPhaseMap O1 h i j) D ∧
    ∀ q ∈ opCompDtgt O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  have hA1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hA2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSec2 : O2.UOp j ⊆ f1ConicSector := (hO2.2.2.2.2.1 j).1
  have hMap_cont : ∀ q ∈ opCompDtgt O1 O2 h i j,
      (∀ᶠ z in 𝓝 q, AtlasInChart O1.OY (h.fInv (j, f1PhaseToContact z)) i) ∧
      ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i) q := by
    intro q hq
    have hP : ContinuousAt f1PhaseToContact q :=
      (s34t_phaseToContact_contOn q (hSec2 hq.1)).continuousAt
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds (hSec2 hq.1))
    obtain ⟨k, hk_ev, hk_diff⟩ := hC.2.2.2.2.2.2.1.2 (j, f1PhaseToContact q) hq.2.1
    have hk_in : AtlasInChart O1.OY (h.fInv (j, f1PhaseToContact q)) k := hk_ev.self_of_nhds
    have hki : atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) k ∈ O1.OY k i :=
      (s34t_atlas_trans hA1
        (s34t_atlas_symm hA1 (show AtlasSame O1.OY O1.phiY (h.fInv (j, f1PhaseToContact q))
          (k, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) k) from ⟨hk_in, rfl⟩))
        (show AtlasSame O1.OY O1.phiY (h.fInv (j, f1PhaseToContact q))
          (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) from ⟨hq.2.2.1, rfl⟩)).1
    have hEv_ki : ∀ᶠ y' in 𝓝 (f1PhaseToContact q),
        AtlasInChart O1.OY (h.fInv (j, y')) k ∧ atlasCoord O1.phiY (h.fInv (j, y')) k ∈ O1.OY k i :=
      hk_ev.and (hk_diff.continuousAt.eventually ((hA1.2.1 k i).1.mem_nhds hki))
    refine ⟨(hP.eventually hEv_ki).mono fun z hz =>
      (s34t_atlas_trans hA1
        (show AtlasSame O1.OY O1.phiY (h.fInv (j, f1PhaseToContact z))
          (k, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k) from ⟨hz.1, rfl⟩)
        (show AtlasSame O1.OY O1.phiY (k, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k)
          (i, O1.phiY k i (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) k)) from ⟨hz.2, rfl⟩)).1, ?_⟩
    have hEq_ev : (fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i) =ᶠ[𝓝 (f1PhaseToContact q)]
        (fun y' => O1.phiY k i (atlasCoord O1.phiY (h.fInv (j, y')) k)) :=
      hEv_ki.mono fun y' hy' =>
        (s34t_atlas_trans hA1
          (show AtlasSame O1.OY O1.phiY (h.fInv (j, y')) (k, atlasCoord O1.phiY (h.fInv (j, y')) k) from ⟨hy'.1, rfl⟩)
          (show AtlasSame O1.OY O1.phiY (k, atlasCoord O1.phiY (h.fInv (j, y')) k)
            (i, O1.phiY k i (atlasCoord O1.phiY (h.fInv (j, y')) k)) from ⟨hy'.2, rfl⟩)).2
    have hC_phi : ContinuousAt (O1.phiY k i) (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) k) :=
      ((hA1.2.2.2.1 k i).continuousOn _ hki).continuousAt ((hA1.2.1 k i).1.mem_nhds hki)
    exact (ContinuousAt.congr
      (ContinuousAt.comp (g := O1.phiY k i) (f := fun y' : P9Pt => atlasCoord O1.phiY (h.fInv (j, y')) k)
        hC_phi hk_diff.continuousAt)
      (hEq_ev.mono fun _ h => h.symm)).comp hP
  have hConic : ∀ q ∈ opCompDtgt O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := fun q _ c hc => by
    dsimp only [opCompPhaseMap]
    rw [s34t_phaseToContact_conic hc]
    change f1ContactToPhase _ (_ * (c * q.2 0)) = _
    rw [show h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) * (c * q.2 0) =
      c * (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) * q.2 0) by ring]
    exact s34t_contactToPhase_scale _ _ c
  have hContD : ∀ q ∈ {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i},
      ContinuousAt (opCompPhaseMap O1 h i j) q := fun q ⟨hq, hyV⟩ => by
    have hY := (hMap_cont q hq).2
    have hF_in : AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)) j := by
      have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, f1PhaseToContact q)
          (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
        ⟨(j, f1PhaseToContact q), ⟨(hA2.2.2.1 j).1.symm ▸ (hO2.2.2.2.2.1 j).2 hq.1,
          (hA2.2.2.1 j).2 _ ((hO2.2.2.2.2.1 j).2 hq.1)⟩, hq.2.1, ⟨hq.2.2.1, rfl⟩⟩
      rcases hC.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨⟨k, u⟩, hk_s, hu_v, hk_f⟩
      exact (s34t_atlas_trans hA2
        (hC.2.2.2.2.2.1.1 (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) (k, u) hyV hu_v hk_s)
        hk_f).1
    have hOpenU : IsOpen {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := by
      rw [isOpen_iff_mem_nhds]; intro y ⟨hyv, hyf⟩
      obtain ⟨k, hk_ev, hk_d⟩ := hC.2.2.2.2.2.1.2 (i, y) hyv
      have hki : atlasCoord O2.phiY (h.f (i, y)) k ∈ O2.OY k j :=
        (s34t_atlas_trans hA2
          (s34t_atlas_symm hA2 (show AtlasSame O2.OY O2.phiY (h.f (i, y))
            (k, atlasCoord O2.phiY (h.f (i, y)) k) from ⟨hk_ev.self_of_nhds, rfl⟩))
          (show AtlasSame O2.OY O2.phiY (h.f (i, y))
            (j, atlasCoord O2.phiY (h.f (i, y)) j) from ⟨hyf, rfl⟩)).1
      filter_upwards [(hC.2.2.2.1.1 i).1.mem_nhds hyv, hk_ev,
        hk_d.continuousAt.eventually ((hA2.2.1 k j).1.mem_nhds hki)] with z hzv hzk hzki
      exact ⟨hzv, (s34t_atlas_trans hA2
        (show AtlasSame O2.OY O2.phiY (h.f (i, z)) (k, atlasCoord O2.phiY (h.f (i, z)) k) from ⟨hzk, rfl⟩)
        (show AtlasSame O2.OY O2.phiY (k, atlasCoord O2.phiY (h.f (i, z)) k)
          (j, O2.phiY k j (atlasCoord O2.phiY (h.f (i, z)) k)) from ⟨hzki, rfl⟩)).1⟩
    have hUnitC : ContinuousAt (h.unit i j) (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
      ((hC.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn _ ⟨hyV, hF_in⟩).continuousAt (hOpenU.mem_nhds ⟨hyV, hF_in⟩)
    exact s34t_contactToPhase_cont.continuousAt.comp
      (hY.prodMk ((ContinuousAt.comp (g := h.unit i j)
        (f := fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i) hUnitC hY).mul
        ((continuous_apply 0).comp continuous_snd).continuousAt))
  refine ⟨?_, ?_, fun q hq => (hContD q hq).continuousWithinAt, hConic⟩
  · rw [isOpen_iff_mem_nhds]; intro q ⟨hq, hyV⟩
    have hP : ContinuousAt f1PhaseToContact q :=
      (s34t_phaseToContact_contOn q (hSec2 hq.1)).continuousAt
        ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds (hSec2 hq.1))
    filter_upwards [(hO2.1.1 j).1.mem_nhds hq.1,
      hP.eventually ((hC.2.2.2.2.1.1 j).1.mem_nhds hq.2.1),
      (hMap_cont q hq).1, (hContD q ⟨hq, hyV⟩).eventually ((hO1.1.1 i).1.mem_nhds hq.2.2.2),
      (hMap_cont q hq).2.eventually ((hC.2.2.2.1.1 i).1.mem_nhds hyV)] with z hz1 hz2 hz3 hz4 hz5
    exact ⟨⟨hz1, hz2, hz3, hz4⟩, hz5⟩
  · intro q ⟨hq, hyV⟩ c hc
    have hPeq := s34t_phaseToContact_conic (q := q) hc
    refine ⟨⟨(hO2.1.1 j).2 q hq.1 c hc, hPeq.symm ▸ hq.2.1, hPeq.symm ▸ hq.2.2.1, ?_⟩, hPeq.symm ▸ hyV⟩
    rw [hConic q hq c hc]; exact (hO1.1.1 i).2 _ hq.2.2.2 c hc

/-! ### Section 4: Clause (3) — Conjugated Finite-Refinement Compatibility Bridge -/

private lemma s34t_opModIsAnalytic_conj (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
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

private lemma s34t_lift_conj {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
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
      rwa [s34t_conjVec_invol, s34t_conjVec_invol] at h1,
    hL.2.2.2.1.preimage hConjC, fun pt hpt => ⟨star_ne_zero.mp (hL.2.2.2.2.1 _ hpt).1, fun c hc => by
      change (conjAngular pt.1, star (c * pt.2)) ∈ W
      rw [star_mul']; exact (hL.2.2.2.2.1 _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩,
    fun pt hpt => by
      have h1 := hL.2.2.2.2.2.1 hpt
      change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ O.modDom (LorentzWavePair.sigma 0) i at h1
      rwa [s34t_conjAngular_invol, star_star, hSig0] at h1,
    fun pt hpt => ?_⟩
  · have hEq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) :=
      Prod.ext rfl (funext fun l => by
        change star (c * q.2 l) = star c * star (q.2 l); rw [star_mul', mul_comm])
    change (conjVec q.1, conjVec (c • q.2)) ∈ U; rw [hEq]
    exact hL.2.1 _ hq (star c) (star_ne_zero.mpr hc)
  · have hP := hL.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hpt
    have hIn : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i := by
      have h1 := hP.1
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h1
      rw [Set.mem_preimage, s34t_conjVec_invol, s34t_conjAngular_invol, hSig0] at h1; exact h1
    refine ⟨hIn, ?_⟩
    have hCoord : conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 pt.1) i) =
        atlasCoord (conjOpTuple O).phiY
          ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1)) i := by
      dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
      rw [s34t_conjVec_invol, s34t_conjAngular_invol, hSig0]; rfl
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
    change (conjVec _, conjVec _) ∈ U; rw [hEqPh]; exact hP.2

private lemma s34t_ovPair_conj {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι}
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
    rw [s34t_conjAngular_invol, star_star, hSig0] at h1
    have hIn_a : AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a := by
      have h := hpt.2.2.2.1; dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
      rw [Set.mem_preimage, s34t_conjVec_invol, s34t_conjAngular_invol, hSig0] at h; exact h
    have hIn_b : AtlasInChart O.OY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) b := by
      have h := hpt.2.2.2.2.1; dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
      rw [Set.mem_preimage, s34t_conjVec_invol, s34t_conjAngular_invol, hSig0] at h; exact h
    have hOOp : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a) pt.2 ∈
        O.OOp a b := by
      have h := hpt.2.2.2.2.2.1
      have hCoord : conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch a).1 (O.modPatch a).2 pt.1) a) =
          atlasCoord (conjOpTuple O).phiY
            ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 (conjAngular pt.1)) a := by
        dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
        rw [s34t_conjVec_invol, s34t_conjAngular_invol, hSig0]; rfl
      change (conjVec _, conjVec _) ∈ O.OOp a b at h
      convert h using 1; rw [← hCoord]
      exact Prod.ext (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec])
        (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul'])
    have hDom_b : (p1p1Coord (O.modPatch a) (O.modPatch b) pt.1, pt.2) ∈ O.modDom 0 b := by
      have h := hpt.2.2.2.2.2.2
      change (conjAngular (p1p1Coord ((O.modPatch a).2, (O.modPatch a).1) ((O.modPatch b).2, (O.modPatch b).1)
        (conjAngular pt.1)), star (star pt.2)) ∈ O.modDom (LorentzWavePair.sigma 0) b at h
      rwa [s34t_conjAngular_p1p1Coord, s34t_conjAngular_invol, star_star, hSig0] at h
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
        rw [← s34t_conjAngular_invol (p1p1Coord _ _ (conjAngular pt.1)), s34t_conjAngular_p1p1Coord,
          s34t_conjAngular_invol]
      rw [hEq]; exact h⟩

private lemma s34t_conj_refinement (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι)
    (_hO : IsIndependentOperatorObjectV2 Lam O) (_hR : IsIndependentOperatorObjectV2 Lam R)
    (href : IsOpFiniteRefinementV2 O R ref) :
    let Ob := conjOpTuple O
    let Rb := conjOpTuple R
    (∀ a, Rb.modPatch a = Ob.modPatch (ref a) ∧
      Rb.UOp a ⊆ Ob.UOp (ref a) ∧ Rb.modDom 0 a ⊆ Ob.modDom 0 (ref a)) ∧
    (∀ a b, Rb.OOp a b ⊆ Ob.OOp (ref a) (ref b)) ∧
    (∀ a b c, Rb.O3Op a b c ⊆ Ob.O3Op (ref a) (ref b) (ref c) ∧
      f1ZEqOn (Rb.O3Op a b c) (Rb.COp a b c) (Ob.COp (ref a) (ref b) (ref c))) ∧
    (∀ a b V_src V_tgt m P,
      IsOpen V_src → f1IsConic V_src → V_src ⊆ Rb.UOp b →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Rb.OOp a b →
      Set.MapsTo (f1ContactSymplect (Rb.phiY a b) (Rb.cY a b)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (Rb.phiOp a b P) (Ob.phiOp (ref a) (ref b) P)) ∧
    (∀ a U W m d A w,
      OpModDomLiftsInto Rb 0 a U W → f1ZIsAnalytic m U A → opModIsAnalytic d W w →
      opModEqOn W (Rb.modAct 0 a A w) (Ob.modAct 0 (ref a) A w)) ∧
    (∀ a b Ws Wt d w,
      OpModOvPair Rb 0 a b Ws Wt → opModIsAnalytic d Ws w →
      opModEqOn Wt (Rb.tauMod 0 a b w) (Ob.tauMod 0 (ref a) (ref b) w)) ∧
    (∀ ab1 ab2 z a, AtlasInChart Rb.OY (Rb.Q 0 ab1 ab2 z) a →
      AtlasSame Ob.OY Ob.phiY (ref a, atlasCoord Rb.phiY (Rb.Q 0 ab1 ab2 z) a) (Ob.Q 0 ab1 ab2 z)) := by
  have hSig0 : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun _ => by simp [LorentzWavePair.sigma]
  have hM0 := href.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have hQ0 := href.2.2.2.2.1.self_of_nhds
  have hPhC : Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
    (continuous_pi fun l => continuous_star.comp ((continuous_apply l).comp continuous_fst)).prodMk
      (continuous_pi fun l => continuous_star.comp ((continuous_apply l).comp continuous_snd))
  have hConjConic : ∀ {U0 : Set F1PhasePt}, f1IsConic U0 → f1IsConic (f1ConjPhaseSet U0) := fun {U0} hUc q hq c hc => by
    have hEq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) :=
      Prod.ext rfl (funext fun l => by
        change star (c * q.2 l) = star c * star (q.2 l); rw [star_mul', mul_comm])
    change (conjVec q.1, conjVec (c • q.2)) ∈ U0; rw [hEq]
    exact hUc _ hq (star c) (star_ne_zero.mpr hc)
  refine ⟨fun a => ⟨by dsimp only [conjOpTuple]; rw [(href.1 a).1],
      fun q hq => (href.1 a).2.2 hq, fun pt hpt => by
        change (conjAngular pt.1, star pt.2) ∈ O.modDom (LorentzWavePair.sigma 0) (ref a)
        rw [hSig0]; exact hM0.1 a (by
          change (conjAngular pt.1, star pt.2) ∈ R.modDom (LorentzWavePair.sigma 0) a at hpt
          rwa [hSig0] at hpt)⟩,
    fun a b q hq => (href.2.1 a b).2 hq,
    fun a b c => ⟨fun q hq => href.2.2.1 a b c hq, fun d q hq => by
      change star (R.COp a b c d (conjVec q.1) (conjVec q.2)) =
        star (O.COp (ref a) (ref b) (ref c) d (conjVec q.1) (conjVec q.2))
      exact congrArg star (href.2.2.2.2.2.2.2.2.2.2.1 a b c d (conjVec q.1, conjVec q.2) hq)⟩,
    fun a b V_src V_tgt m P hVso hVsc hVsSub hVto hVtc hVtSub hMap hP d q hq => ?_,
    fun a U W m d A w hL hA hw k pt hpt => ?_,
    fun a b Ws Wt d w hOv hw k pt hpt => ?_,
    fun ab1 ab2 z a hIn => ?_⟩
  · have hMapC : Set.MapsTo (f1ContactSymplect (R.phiY a b) (R.cY a b))
        (f1ConjPhaseSet V_tgt) (f1ConjPhaseSet V_src) := fun z hz => by
      have h1 := hMap hz
      have hPhEq : (conjVec (f1ContactSymplect (R.phiY a b) (R.cY a b) z).1,
            conjVec (f1ContactSymplect (R.phiY a b) (R.cY a b) z).2) =
          f1ContactSymplect ((conjOpTuple R).phiY a b) ((conjOpTuple R).cY a b) (conjVec z.1, conjVec z.2) := by
        have hY : f1PhaseToContact (conjVec z.1, conjVec z.2) = conjVec (f1PhaseToContact z) := by
          ext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]
        have hPhi : (conjOpTuple R).phiY a b (f1PhaseToContact (conjVec z.1, conjVec z.2)) =
            conjVec (R.phiY a b (f1PhaseToContact z)) := by
          dsimp only [conjOpTuple, conjCalibratedAffineTuple]; rw [hY, s34t_conjVec_invol]; rfl
        have hC : (conjOpTuple R).cY a b (f1PhaseToContact (conjVec z.1, conjVec z.2)) =
            star (R.cY a b (f1PhaseToContact z)) := by
          dsimp only [conjOpTuple, conjCalibratedAffineTuple]; rw [hY, s34t_conjVec_invol]; rfl
        dsimp only [f1ContactSymplect]; rw [hPhi, hC]
        refine Prod.ext (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec])
          (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul', star_inv₀])
      change (conjVec _, conjVec _) ∈ V_src; rw [hPhEq]; exact h1
    have hEq := href.2.2.2.2.2.2.2.2.2.1 a b (f1ConjPhaseSet V_src) (f1ConjPhaseSet V_tgt) m (f1ZConj P)
      (hVso.preimage hPhC) (hConjConic hVsc)
      (fun z hz => by have h := hVsSub hz; change (conjVec (conjVec z.1), conjVec (conjVec z.2)) ∈ R.UOp b at h; rwa [s34t_conjVec_invol, s34t_conjVec_invol] at h)
      (hVto.preimage hPhC) (hConjConic hVtc)
      (fun z hz => by have h := hVtSub hz; change (conjVec (conjVec z.1), conjVec (conjVec z.2)) ∈ R.OOp a b at h; rwa [s34t_conjVec_invol, s34t_conjVec_invol] at h)
      hMapC (hC2a.2.1.1 m V_src P hP) d (conjVec q.1, conjVec q.2)
      (by change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ V_tgt; rwa [s34t_conjVec_invol, s34t_conjVec_invol])
    change star (R.phiOp a b (f1ZConj P) d (conjVec q.1) (conjVec q.2)) =
      star (O.phiOp (ref a) (ref b) (f1ZConj P) d (conjVec q.1) (conjVec q.2))
    exact congrArg star hEq
  · have hLc := s34t_lift_conj hL
    have hAc := hC2a.2.1.1 m U A hA
    have hwc := s34t_opModIsAnalytic_conj hC2a hL.2.2.2.1 hL.2.2.2.2.1 hw
    have hEq := hM0.2.1 a (f1ConjPhaseSet U) (opConjModDom W) m d (f1ZConj A) (opModSecConj w) hLc hAc hwc k
      (conjAngular pt.1, star pt.2)
      (by change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ W; rwa [s34t_conjAngular_invol, star_star])
    change star (R.modAct (LorentzWavePair.sigma 0) a (f1ZConj A) (opModSecConj w) k (conjAngular pt.1) (star pt.2)) =
      star (O.modAct (LorentzWavePair.sigma 0) (ref a) (f1ZConj A) (opModSecConj w) k (conjAngular pt.1) (star pt.2))
    rw [hSig0]; exact congrArg star hEq
  · have hOvc := s34t_ovPair_conj hOv
    have hwc := s34t_opModIsAnalytic_conj hC2a hOv.1 hOv.2.1 hw
    have hEq := hM0.2.2.1 a b (opConjModDom Ws) (opConjModDom Wt) d (opModSecConj w) hOvc hwc k
      (conjAngular pt.1, star pt.2)
      (by change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ Wt; rwa [s34t_conjAngular_invol, star_star])
    change star (R.tauMod (LorentzWavePair.sigma 0) a b (opModSecConj w) k (conjAngular pt.1) (star pt.2)) =
      star (O.tauMod (LorentzWavePair.sigma 0) (ref a) (ref b) (opModSecConj w) k (conjAngular pt.1) (star pt.2))
    rw [hSig0]; exact congrArg star hEq
  · have hIn' : AtlasInChart R.OY (R.Q 0 ab2 ab1 (conjAngular z)) a := by
      have h := hIn; dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, AtlasInChart] at h
      rw [Set.mem_preimage, s34t_conjVec_invol, hSig0] at h; exact h
    have hS := ((hQ0 ab2 ab1 (conjAngular z)).2 a hIn').1
    refine ⟨?_, ?_⟩
    · dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
      rw [Set.mem_preimage, hSig0, s34t_conjVec_invol, s34t_conjVec_invol]; exact hS.1
    · dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
      rw [hSig0, s34t_conjVec_invol, s34t_conjVec_invol]; exact congrArg conjVec hS.2

/-! ### Section 5: Clause (4) — Conic Sky-Lift Shrinking & Overlap Neighborhoods -/

private lemma s34t_sky_contAt {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (ab1 ab2 : Bool) (q0 : ℂ × ℂ) (i : ι)
    (hIn : AtlasInChart O.OY (O.Q 0 ab1 ab2 q0) i) :
    ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 q) i) q0 := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨W, hW0, hHol⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  obtain ⟨k, hk_ev, hk_diff⟩ := hHol ab1 ab2 (0, q0) ⟨mem_of_mem_nhds hW0, trivial⟩
  have hEmbed : ContinuousAt (fun q : ℂ × ℂ => ((0 : MPt), q)) q0 := continuousAt_const.prodMk continuousAt_id
  have hk_ev_q : ∀ᶠ q in 𝓝 q0, AtlasInChart O.OY (O.Q 0 ab1 ab2 q) k := hEmbed.eventually hk_ev
  have hk_c : ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k) q0 :=
    hk_diff.continuousAt.comp hEmbed
  have hki : atlasCoord O.phiY (O.Q 0 ab1 ab2 q0) k ∈ O.OY k i :=
    (s34t_atlas_trans hA
      (s34t_atlas_symm hA (show AtlasSame O.OY O.phiY (O.Q 0 ab1 ab2 q0)
        (k, atlasCoord O.phiY (O.Q 0 ab1 ab2 q0) k) from ⟨hk_ev_q.self_of_nhds, rfl⟩))
      (show AtlasSame O.OY O.phiY (O.Q 0 ab1 ab2 q0)
        (i, atlasCoord O.phiY (O.Q 0 ab1 ab2 q0) i) from ⟨hIn, rfl⟩)).1
  have hEq : (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 q) i) =ᶠ[𝓝 q0]
      (fun q : ℂ × ℂ => O.phiY k i (atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k)) :=
    (hk_ev_q.and (hk_c.eventually ((hA.2.1 k i).1.mem_nhds hki))).mono fun q hq =>
      (s34t_atlas_trans hA
        (show AtlasSame O.OY O.phiY (O.Q 0 ab1 ab2 q) (k, atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k) from ⟨hq.1, rfl⟩)
        (show AtlasSame O.OY O.phiY (k, atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k)
          (i, O.phiY k i (atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k)) from ⟨hq.2, rfl⟩)).2
  have hPhiC : ContinuousAt (O.phiY k i) (atlasCoord O.phiY (O.Q 0 ab1 ab2 q0) k) :=
    ((hA.2.2.2.1 k i).continuousOn _ hki).continuousAt ((hA.2.1 k i).1.mem_nhds hki)
  exact ContinuousAt.congr
    (ContinuousAt.comp (g := O.phiY k i) (f := fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 q) k) hPhiC hk_c)
    (hEq.mono fun _ h => h.symm)

private lemma s34t_shrink_open_conic {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O 0)
    (i : ι) (q0 : H3ModQ) (G : Set F1PhasePt)
    (hGo : IsOpen G) (hGc : f1IsConic G) (hGsub : G ⊆ O.UOp i)
    (hDom0 : ((q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 i)
    (hz0 : f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (q0 0, q0 1)) i) 1 ∈ G) :
    ∃ V : Set H3ModQ, IsOpen V ∧ q0 ∈ V ∧ OpModDomLiftsInto O 0 i G (h1SymbolCone V) := by
  have hIn0 : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (q0 0, q0 1)) i :=
    ((hM.2.1 i _ _).mp hDom0).2
  have hPairC : ContinuousAt (fun w : H3ModQ => (w 0, w 1)) q0 :=
    (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
  have hLiftC : ContinuousAt (fun w : H3ModQ =>
      f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (w 0, w 1)) i) 1) q0 :=
    s34t_contactToPhase_cont.continuousAt.comp
      ((ContinuousAt.comp (f := fun w : H3ModQ => (w 0, w 1))
        (g := fun z : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 z) i)
        (s34t_sky_contAt O hO _ _ (q0 0, q0 1) i hIn0) hPairC).prodMk continuousAt_const)
  have hDomC : ContinuousAt (fun w : H3ModQ => ((w 0, w 1), (1 : ℂ))) q0 :=
    hPairC.prodMk continuousAt_const
  obtain ⟨V, hVsub, hVo, hq0V⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hDomC.preimage_mem_nhds ((hM.1 i).1.mem_nhds hDom0))
      (hLiftC.preimage_mem_nhds (hGo.mem_nhds hz0)))
  refine ⟨V, hVo, hq0V, hGo, hGc, hGsub, s34t_h1SymbolCone_open hVo, s34t_h1SymbolCone_conic,
    fun pt hpt => by
      have h1 := ((hM.1 i).2 _ (hVsub hpt.1).1).2 pt.2 hpt.2
      simpa [mul_one] using h1,
    fun pt hpt => ⟨((hM.2.1 i _ _).mp (hVsub hpt.1).1).2, ?_⟩⟩
  have h2 := hGc _ (hVsub hpt.1).2 pt.2 hpt.2
  rw [← s34t_contactToPhase_scale, mul_one] at h2; exact h2

private lemma s34t_ov_nhds {Lam : ℂ} {ι : Type} (O0 : IndependentOperatorTuple ι)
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
    have hvc := s34t_p1p1Vec_contAt σ τ q0 h1 h2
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
  have hSameQ := hSkyAt.1 σ.1 σ.2 (w 0, w 1) τ.1 τ.2 (p1p1Coord σ τ (w 0, w 1))
    (s34t_p1p1Same_of_coord hwn1 hwn2)
  have hIn_b : AtlasInChart O0.OY (O0.Q 0 σ.1 σ.2 (w 0, w 1)) b :=
    (hAO0.2.2.2.2.2.2.1 _ _ b _ hSameQ.1 (hSameQ.2.symm ▸ hIn_b_tau)).1
  exact ⟨hwa_t, hwn1, hwn2, hIn_a, hIn_b, (hSkyO0 σ.1 σ.2 (w 0, w 1) t ht).2.1 a b hIn_a hIn_b, hwb_t⟩

private lemma s34t_modDom3_of_ov {Lam : ℂ} {ι : Type} (O0 : IndependentOperatorTuple ι)
    (hO0 : IsIndependentOperatorObjectV2 Lam O0) (a b c : ι) (pt : (ℂ × ℂ) × ℂ)
    (hab : pt ∈ opModDomOv O0 0 a b) (hac : pt ∈ opModDomOv O0 0 a c)
    (hbc : (p1p1Coord (O0.modPatch a) (O0.modPatch b) pt.1, pt.2) ∈ opModDomOv O0 0 b c) :
    pt ∈ opModDom3 O0 0 a b c := by
  have hSky := hO0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO0.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have ht : pt.2 ≠ 0 := ((hO0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hO0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)).2.1 a pt.1 pt.2).mp hab.1 |>.1
  exact ⟨⟨hab, hac⟩, hac.2.1, hac.2.2.1, hbc.2.1, hbc.2.2.1, hac.2.2.2.2.1,
    (hSky _ _ _ _ ht).2.2.1 a b c hab.2.2.2.1 hab.2.2.2.2.1 hac.2.2.2.2.1, hbc⟩

private lemma s34t_lift_from_orig {Lam : ℂ} {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hMR : OpIsLocallyStandardModuleAtV2 R 0)
    (href : IsOpFiniteRefinementV2 O R ref) (a : κ) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
    (hLO : OpModDomLiftsInto O 0 (ref a) U W) (hUsub : U ⊆ R.UOp a) (hWsub : W ⊆ R.modDom 0 a) :
    OpModDomLiftsInto R 0 a U W := by
  have hAO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hQ0 := href.2.2.2.2.1.self_of_nhds
  have hMP : R.modPatch a = O.modPatch (ref a) := (href.1 a).1
  refine ⟨hLO.1, hLO.2.1, hUsub, hLO.2.2.2.1, hLO.2.2.2.2.1, hWsub, fun pt hpt => ?_⟩
  have hIn : AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) a :=
    ((hMR.2.1 a pt.1 pt.2).mp (hWsub hpt)).2
  have hSame := (hQ0 (R.modPatch a).1 (R.modPatch a).2 pt.1).2 a hIn
  have hSym := s34t_atlas_symm hAO hSame.1
  refine ⟨hIn, ?_⟩
  have hP := (hLO.2.2.2.2.2.2 pt hpt).2
  rw [← hMP] at hP
  have hEq : atlasCoord O.phiY (O.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) (ref a) =
      atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) a := hSym.2
  rwa [hEq] at hP

/-! ### Section 6: Top-Level Theorem Assembly -/

theorem S_h_4c2d_lorentz_family_mod_unitary_tools_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_mod_unitary_tools_v1 :=
  ⟨⟨s34t_unitary_mono hB2a, s34t_unitary_adj hF1, s34t_unitary_prod hF1, s34t_unitary_map hF1,
    fun O hMod => s34t_mod_cancel_unitary hF1 O hMod,
    fun O hMod => s34t_mod_conj_unitary hF1 O hMod⟩,
   ⟨fun O hO => s34t_contactSymplect_props O hO,
    fun O1 O2 h hO1 hO2 hC => s34t_compPhaseMap_props O1 O2 h hO1 hO2 hC⟩,
   fun O R ref hO hR href => s34t_conj_refinement hC2a O R ref hO hR href,
   ⟨fun O hO hM => s34t_shrink_open_conic O hO hM,
    fun O hO hM => s34t_ov_nhds O hO hM,
    fun O hO => s34t_modDom3_of_ov O hO,
    fun O R ref hO hMR href => s34t_lift_from_orig O R ref hO hMR href⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
