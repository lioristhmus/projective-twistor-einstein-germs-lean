module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_prescribed_cover_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_supported_module_gluing_on_refined_atlas_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_root_germ_coordinate_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1600000
open Metric

private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩

private lemma qaBound {r : ℝ} (hr : 1 < r) {a b : Bool} {x y : ℂ}
    (h : P1Same a x b y) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    let t : ℂ := if a = b then 1 else h4P1Phase a / h4P1Phase b * x⁻¹
    r⁻¹ ≤ ‖t‖ ∧ ‖t‖ ≤ r := by
  have hp (i : Bool) : ‖h4P1Phase i‖ = 1 := by cases i <;> simp [h4P1Phase]
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,nz,rfl⟩
  · simp only [↓reduceIte,norm_one]
    exact ⟨inv_le_one_of_one_le₀ hr.le,hr.le⟩
  · simp only [hne,↓reduceIte,norm_mul,norm_div,hp,div_one,one_mul]
    exact ⟨by rw [norm_inv]; simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr nz) hx,hy⟩

theorem S_h_1_prescribed_cover_admission_v1_v1
    (hGlue : T_9_7_supported_module_gluing_on_refined_atlas_v2)
    (hGerm : T_h_1_generated_root_germ_coordinate_v1) :
    T_h_1_prescribed_cover_admission_v1 := by
  intro Lam n C τ W frame op unit ha hfr U O O3 A O4 hstr hloc hid ht hi
    r Y hc hd hw ho hr hhol hsky hq hst
  choose V rz rt φ ψ st stI good using hst
  have vis (x) (hx : x ∈ W) (a b z) (j : Fin n)
      (h : AtlasInChart C.O (C.Q x a b z) j) :
      ∃ w ∈ ball (0 : ℂ × ℂ) r, P1P1Same a b z (τ j).1 (τ j).2 w ∧
        (a ≠ (τ j).1 → z.1 ≠ 0) ∧ (b ≠ (τ j).2 → z.2 ≠ 0) ∧ w = p1p1Coord (a,b) (τ j) z := by
    obtain ⟨w,hw,h',_⟩ := (hq x hx a b z j).1.mp h
    exact ⟨w,hw,h',h4c1_p1p1Same_eq_coord (σ := (a,b)) (τ := τ j) h'⟩
  have cover (x) (hx : x ∈ W) (a b z) :
      ∃ j, (a ≠ (τ j).1 → z.1 ≠ 0) ∧ (b ≠ (τ j).2 → z.2 ≠ 0) ∧
        AtlasInChart C.O (C.Q x (τ j).1 (τ j).2 (p1p1Coord (a,b) (τ j) z)) j := by
    let j := (C.Q x a b z).1
    have hj : AtlasInChart C.O (C.Q x a b z) j :=
      ((hsky x hx).1 a b z a b z ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩).1
    obtain ⟨w,hW,h,H₁,H₂,he⟩ := vis x hx _ _ _ j hj
    refine ⟨j,H₁,H₂,?_⟩
    rw [← he]
    exact (hq x hx _ _ _ j).1.mpr
      ⟨w,hW,⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,((hq x hx a b z j).2 _ h hj).2.1⟩
  have hsmall (z : ℂ × ℂ) (hz : z ∈ ball (0 : ℂ × ℂ) r) :
      ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hz
    exact ⟨hz.1.le,hz.2.le⟩
  have hr0 : 0 < r := one_pos.trans hr
  have hr' : r⁻¹ ≤ r := (inv_le_one_of_one_le₀ hr.le).trans hr.le
  have hmargin : ∀ a b l m x, x ∈ W → ∀ p,
      AtlasInChart C.O (C.Q x l m p) a → AtlasInChart C.O (C.Q x l m p) b →
      let R := h4P1RootTrans (τ a) (τ b) (p1p1Coord (l,m) (τ a) p)
      r⁻¹ * r⁻¹ ≤ ‖R‖ ∧ ‖R‖ ≤ r * r := by
    intro a b l m x hx p h₁ h₂
    obtain ⟨w,hw,e,_,_,eq⟩ := vis x hx _ _ _ _ h₁
    obtain ⟨w',hw',e',_⟩ := vis x hx _ _ _ _ h₂
    have h := h4c1_p1p1Same_trans (h4c1_p1p1Same_symm e) e'
    have h1 := qaBound hr h.1 (hsmall _ hw).1 (hsmall _ hw').1
    have h2 := qaBound hr h.2 (hsmall _ hw).2 (hsmall _ hw').2
    dsimp only [h4P1RootTrans]
    rw [← eq,norm_mul]
    exact ⟨mul_le_mul h1.1 h2.1 (inv_pos.mpr hr0).le (norm_nonneg _),
      mul_le_mul h1.2 h2.2 (norm_nonneg _) hr0.le⟩
  have hSt : ∀ x ∈ W, ∀ a : Fin n,
      IsOpen (V a) ∧ IsPreconnected (V a) ∧
      0 < rz a ∧ 0 < rt a ∧
      (∀ q, AtlasInChart C.O (C.Q x (τ a).1 (τ a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V a) ∧
      AnalyticOnNhd ℂ (φ a x) (h3Tube (V a) (rz a) (rt a)) ∧
      AnalyticOnNhd ℂ (ψ a x) (U a) ∧
      Set.MapsTo (ψ a x) (U a) (h3Tube (V a) (rz a) (rt a)) ∧
      (∀ q ∈ h3Tube (V a) (rz a) (rt a),
        φ a x q ∈ f1ConicSector ∧ ψ a x (φ a x q) = q) ∧
      (∀ w ∈ U a, φ a x (ψ a x w) = w) ∧
      (∀ q ∈ h3Tube (V a) (rz a) (rt a), ∀ c : ℂ, c ≠ 0 →
        φ a x (q.1, c • q.2) = ((φ a x q).1, c • (φ a x q).2)) ∧
      (∀ w ∈ U a, ∀ c : ℂ, c ≠ 0 →
        ψ a x (w.1, c • w.2) = ((ψ a x w).1, c • (ψ a x w).2)) ∧
      (∀ q ∈ h3Tube (V a) (rz a) (rt a), ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ a x q).2 m * (fderiv ℂ (φ a x) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ h3Tube (V a) (rz a) (rt a) ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        AtlasInChart C.O (C.Q x (τ a).1 (τ a).2 q2) a →
        ∃ t' : ℂ, t' ≠ 0 ∧ φ a x q = f1ContactToPhase (atlasCoord C.phi (C.Q x (τ a).1 (τ a).2 q2) a) t') ∧
      f1IsSheafLocalOpMap (U a) (h3Tube (V a) (rz a) (rt a))
        (st a x) (φ a x) ∧
      f1IsSheafLocalOpMap (h3Tube (V a) (rz a) (rt a)) (U a)
        (stI a x) (ψ a x) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ U a →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V a) (rz a) (rt a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ a x) V_t V_s → Set.MapsTo (ψ a x) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (stI a x (st a x P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V a) (rz a) (rt a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ U a →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (ψ a x) V_r V_t → Set.MapsTo (φ a x) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (st a x (stI a x P)) P) := by
    intro x hx j
    obtain ⟨hv,hp,hz,hθ,h'⟩ := good j
    obtain ⟨hV,ha₁,ha₂,hm,hL,hR,hF,hI,hω,hΛ,ht'⟩ := h' x hx
    refine ⟨hv,hp,hz,hθ,?_,ha₁,ha₂,hm,hL,hR,hF,hI,hω,?_,ht'⟩
    · intro q hv'
      obtain ⟨h₁,h₂,_⟩ := (hq x hx _ _ q j).2 q
        ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hv'
      exact hV q (ball_subset_closedBall h₁) h₂
    intro q hq' q2 hvis
    have e := ((hq x hx _ _ q2 j).2 q2 ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩ hvis).2.2
    rw [e]
    exact hΛ q hq'
  obtain ⟨Q, hQ, hOps, hUnits, hUQ, hOQ, hO3Q, hO4Q, hPatch, hFQ, hAct, hRootTrans, hTor, hAdmitted, hSym,
    hLS, hCone, hBase, hSq, hTot, hDom, hAll⟩ :=
    hGlue Lam n C τ W frame V rz rt φ ψ st stI op unit hc hd hw ho hhol hsky cover
      (by
        intro x hx j a b z hv
        obtain ⟨_,_,_,h₁,h₂,_⟩ := vis x hx a b z j hv
        exact ⟨h₁,h₂⟩) ha hfr
      ⟨W,hw,r⁻¹ * r⁻¹,r*r,mul_pos (inv_pos.mpr hr0) (inv_pos.mpr hr0),
        mul_le_mul hr' hr' (inv_pos.mpr hr0).le hr0.le,
        fun i j a b x hx p _ _ => hmargin i j a b x hx p⟩
      hstr hloc hid hstr.2.2.2.2.2.2.2.1 ht hi hSt
  have hUData := hstr.1
  have hOverlap (a b : Fin n) :
      Q.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY a b} := by
    have he : Q.OY = C.O := congrArg CalibratedAffineTuple.O hQ
    rw [he, hOQ]
  have hTor' (a b : Fin n) :
      Q.u1Torsor a b = f1UnitOfNeg1 (fun q =>
        Q.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * Q.u1Shift a b (f1PhaseToContact q)) := by
    have hc : Q.cY = C.c := congrArg CalibratedAffineTuple.c hQ
    have ha : Q.u1Shift = C.a := congrArg CalibratedAffineTuple.a hQ
    rw [hc, ha]
    exact hTor a b
  refine ⟨Q,φ,st,hQ,?_,?_,?_,?_,?_,hAct, fun a b => congrFun (congrFun hOps a) b,
    fun a b c => congrFun (congrFun (congrFun hUnits a) b) c,
    fun a => congrFun hPatch a, fun x a q => congrFun (congrFun (congrFun hFQ x) a) q,
    hRootTrans, hOverlap, hTor', hAdmitted, hSym, hUQ, hLS, hCone, hBase, hSq, hTot, hDom, ?_⟩
  · rw [hOQ]
    exact fun _ _ => Subset.rfl
  · rw [hO3Q]
    exact fun _ _ _ => Subset.rfl
  · rw [hO4Q]
    exact fun _ _ _ _ => Subset.rfl
  · rw [hO3Q]
    exact fun _ _ _ => rfl
  · rw [hO4Q,hO3Q]
    exact fun _ _ _ _ => rfl
  · intro x hx
    obtain ⟨hStd,hLaw,hWin⟩ := hAll x hx
    refine ⟨hStd,hLaw,hWin,?_⟩
    intro i
    let angle := fun w : F1PhasePt => ((ψ i x w).1 1,(ψ i x w).1 2)
    obtain ⟨_,_,hrz,hrt,hV,_hForwardAn,hInverseAn,_,hInvLeft,_,_,hInvScale,_,hAxis,_⟩ :=
      hSt x hx i
    have hU_eq : Q.UOp i = U i := congrFun hUQ i
    have hAngle : AnalyticOnNhd ℂ angle (Q.UOp i) := by
      rw [hU_eq]
      intro w hw
      have h := analyticAt_fst.comp (hInverseAn w hw)
      exact (((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h).prod
        (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h)
    have hScale (w : F1PhasePt) (hw : w ∈ Q.UOp i) (c : ℂ) (hc : c ≠ 0) :
        angle (w.1, c • w.2) = angle w := by
      rw [hU_eq] at hw
      unfold angle
      rw [hInvScale w hw c hc]
    have hRepr (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Q.modDom x i) :
        angle (h1SymbolSkyLift Q x i p) = p.1 := by
      obtain ⟨ht,hQchart⟩ := (hStd.2.1 i p.1 p.2).mp hp
      let w := h1SymbolAxis ![p.1.1,p.1.2]
      have hB : h3BaseQ w = ![p.1.1,p.1.2] := by
        funext j
        fin_cases j <;> rfl
      have hPatch_i : Q.modPatch i = τ i := congrFun hPatch i
      have hO_eq : Q.OY = C.O := congrArg CalibratedAffineTuple.O hQ
      have hΦ_eq : Q.phiY = C.phi := congrArg CalibratedAffineTuple.phi hQ
      have hQ_eq : Q.Q = C.Q := congrArg CalibratedAffineTuple.Q hQ
      rw [hPatch_i,hO_eq,hQ_eq] at hQchart
      have hw : w ∈ h3Tube (V i) (rz i) (rt i) := by
        refine ⟨one_ne_zero,by rw [hB]; exact hV p.1 hQchart,?_,?_,?_⟩
        · simpa [w,h1SymbolAxis] using hrz
        · simpa [w,h1SymbolAxis] using hrt
        · simpa [w,h1SymbolAxis] using hrt
      have hw0 : w ∈ h3Lambda0Set := ⟨rfl,rfl,rfl,one_ne_zero⟩
      have hQchart' : AtlasInChart C.O
          (C.Q x (τ i).1 (τ i).2 (h3BaseQ w 0,h3BaseQ w 1)) i := by
        rw [hB]
        simpa using hQchart
      obtain ⟨t,ht',he⟩ := hAxis w ⟨hw,hw0⟩ hQchart'
      simp only [hB,Matrix.cons_val_zero,Matrix.cons_val_one] at he
      let y := atlasCoord C.phi (C.Q x (τ i).1 (τ i).2 p.1) i
      change φ i x w = f1ContactToPhase y t at he
      have hyU : f1ContactToPhase y t ∈ U i := by
        have hy := (hStd.2.2.1 i p hp)
        rw [hU_eq,hPatch_i,hQ_eq,hΦ_eq] at hy
        have hyc := (hUData i).2 _ hy (t / p.2) (div_ne_zero ht' ht)
        have heq : ((f1ContactToPhase y p.2).1,(t / p.2) • (f1ContactToPhase y p.2).2) =
            f1ContactToPhase y t := by
          refine Prod.ext rfl ?_
          funext k
          fin_cases k <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ ht]
        rw [heq] at hyc
        exact hyc
      have hl : angle (f1ContactToPhase y t) = p.1 := by
        unfold angle
        rw [← he,(hInvLeft w hw).2]
        rfl
      have hScale_eq : ((f1ContactToPhase y t).1,(p.2 / t) • (f1ContactToPhase y t).2) =
          f1ContactToPhase y p.2 := by
        refine Prod.ext rfl ?_
        funext k
        fin_cases k <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ ht']
      have hs := hScale (f1ContactToPhase y t) (hU_eq.symm ▸ hyU) (p.2 / t) (div_ne_zero ht ht')
      rw [hScale_eq] at hs
      simpa only [h1SymbolSkyLift,hPatch_i,hQ_eq,hΦ_eq,y] using hs.trans hl
    have hOpen : IsOpen (Q.UOp i) := hU_eq.symm ▸ (hUData i).1
    have hConic : f1IsConic (Q.UOp i) := hU_eq.symm ▸ (hUData i).2
    exact hGerm Q x i angle hOpen hConic hAngle hScale hRepr hStd hLaw



end ProjectiveTwistorEinsteinGerms.Cards
end
