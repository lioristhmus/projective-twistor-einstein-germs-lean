module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_global_gluing_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_fixed_cone_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_tile_hit_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_original_symbol_product_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_fibre_scaling_v6
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma gainCancellation {x y z a b c : ℂ}
    (h : a * b = c) (u : y * a / x ≠ 0) :
    (y * a / x) * (z * b / y) = z * c / x := by
  have hy : y ≠ 0 := by
    intro ey
    apply u
    rw [ey,zero_mul,zero_div]
  rw [← h,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = y * y⁻¹ * (z * (a * b) * x⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hy,one_mul]

theorem S_h_4_native_global_gluing_v6_v1
    (cover : T_h_4_fixed_cone_return_v6)
    (tileHit : T_h_4_native_tile_hit_v6)
    (symbol : T_h_4_original_symbol_product_v6)
    (scaling : T_h_4_mixed_fibre_scaling_v6) :
    T_h_4_native_global_gluing_v6 := by
  intro D ι κ β E _ _ _ O Z f h p A R G n r L V μ B s η t Y W
    val alive tri shaft ls onμ total pair ha hc he hd h₂ pj std sheaf sector quant h₃
  obtain ⟨_,hη,ht,_,vtx,cores,stars,together,edges,_⟩ := val
  obtain ⟨α,inst,d,F,Z₀,win,cov,overlap⟩ := cover O Z f h p A n r L V μ η
    (fun i => (ls i).2.2) onμ (fun i => (cores i).1) total hη (stars μ shaft) sector std
  let l := L ∘ d
  let u := r ∘ d
  let σ := A.angle ∘ u
  let U := fun i => f1SkyConeSet ∩ Z₀ i
  let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
  let w := fun i z => (l i).χ μ (q i z)
  let a := A.slot ∘ u
  let label := fun i => (l i).j
  let mv := fun i j => h3FibreMoveV5 (O μ.1) (l i).i (l j).i
  let J := fun i j y =>
    let x := (l i).χInv μ y
    (l j).gain μ (mv i j x) * A.symbol O (a i) (a j) μ x * ((l i).gain μ x)⁻¹
  let old := fun i j z e => A.left e = a i ∧ A.right e = a j ∧
    μ ∈ (A.tile e).W ∧ q i z ∈ (A.tile e).X
  let mixed := fun i j z T => ∃ Δ P M N S,
    μ.1 ∈ Δ ∧ (l i).a.f μ (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P ∧
      (l i).square (l j) O Z Δ P M N S T
  let transported := fun i j e (T : D → F1ZSym) v =>
    (l i).G μ (h3OriginActionV6 (l i).a μ (T μ.1) ((A.tile e).send μ ((l j).F μ v)))
  have mem (i) (z) (hz : z ∈ U i) := (win i).2.2.2.2.2.2 _ hz
  have li (i) : (l i).i = A.lab (a i) := (ls (d i)).1
  have la (i) : (l i).a = A.N (a i) := (ls (d i)).2.1
  have ang (i) (z) (hz : z ∈ U i) : (O μ.1).modPatch (l i).i = σ i := by
    rw [li]
    exact ((cores _).2 _ (mem i z hz).2.1).2
  have move (i j) (z) (hz : z ∈ U i ∩ U j) :
      mv i j (q i z) = q j z := by
    unfold mv h3FibreMoveV5
    rw [ang i z hz.1,ang j z hz.2]
    exact (overlap _ _ _ hz).2
  have hpair :
      (∀ i j, ∀ z ∈ U i ∩ U j,
        mv i j (q i z) = q j z ∧ h3FibreMoveV5 W (label i) (label j) (w i z) = w j z ∧
        J i j (w i z) = (l j).gain μ (q j z) * A.symbol O (a i) (a j) μ (q i z) /
          (l i).gain μ (q i z) ∧
        (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
        ∀ e T, old i j z e → mixed i j z T →
          H3FibreGermRatioV5 W μ.2 (label i) (label j) (F i) (F j) (w i z)
            (transported i j e T) (J i j) ∧
          ∀ R, IsOpen R → w j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
            opModPrincipal 0 (transported i j e T v) (w i z 0,w i z 1) 1 =
              opModPrincipal 0 v (w j z 0,w j z 1) 1 * J i j (w i z)) := by
    intro i j z hz
    have qi := mem i z hz.1
    have qj := mem j z hz.2
    have inc := (overlap i j z hz).1
    have m := move i j z hz
    obtain ⟨e,ei,ej,tile⟩ := together (u i) (u j) _ qi.2.1 _ qj.2.1 inc
    have inE : old i j z e := by
      have g := tile (Metric.mem_closedBall_self ht.le)
      exact ⟨ei,ej,g.1,g.2⟩
    obtain ⟨Δ,P,M,N,S,T,mΔ,mP,sq⟩ :=
      pair (d i) (d j) _ qi.2.2.1 _ qj.2.2.1 inc
    have inT : mixed i j z T := ⟨Δ,P,M,N,S,mΔ,mP,sq⟩
    have through (e T) (el : old i j z e) (tl : mixed i j z T) :
        h3FibreMoveV5 W (label i) (label j) (w i z) = w j z ∧
        J i j (w i z) = (l j).gain μ (q j z) * A.symbol O (a i) (a j) μ (q i z) /
          (l i).gain μ (q i z) ∧
        H3FibreGermRatioV5 W μ.2 (label i) (label j) (F i) (F j) (w i z)
            (transported i j e T) (J i j) ∧
          ∀ R, IsOpen R → w j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
            opModPrincipal 0 (transported i j e T v) (w i z 0,w i z 1) 1 =
              opModPrincipal 0 v (w j z 0,w j z 1) 1 * J i j (w i z) := by
      obtain ⟨Δ',P',M',N',S',mΔ',mP',sq'⟩ := tl
      have inSt (j) (hz : z ∈ U j) : q j z ∈ (l j).St :=
        (ls _).2.2.2.2 (mem j z hz).2.2.1
      change h3FibreMoveV5 (O μ.1) (l i).i (l j).i (q i z) = q j z at m
      have run := tileHit O Z f h p A R G μ ha hc he hd h₂ pj std sheaf
        (l i) (l j) (a i) (a j) e (q i z) (F i) (F j) Δ' P' M' N' S' T
        (ls _).2.2.1 (ls _).2.2.1 (onμ _) (onμ _) (li i) (li j) (la i) (la j)
        el.1 el.2.1 (edges e) (alive e) el.2.2.1 el.2.2.2 (inSt i hz.1)
        (m.symm ▸ inSt j hz.2) sq' mΔ' mP' (win i).1 (win j).1 qi.2.2.2
        (by rw [m];exact qj.2.2.2)
      dsimp only at run
      rw [m] at run
      exact run
    have passed := through e T inE inT
    exact ⟨m,passed.1,passed.2.1,⟨e,inE⟩,⟨T,inT⟩,fun e T u v => (through e T u v).2.2⟩
  have mult : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, J i j (w i z) * J j k (w j z) = J i k (w i z) := by
    intro i j k z hz
    have ij := hpair i j z hz.1
    have jk := hpair j k z ⟨hz.1.2,hz.2⟩
    have ik := hpair i k z ⟨hz.1.1,hz.2⟩
    obtain ⟨e,ee⟩ := ik.2.2.2.1
    obtain ⟨b,bb⟩ := ij.2.2.2.1
    obtain ⟨g,gg⟩ := jk.2.2.2.1
    obtain ⟨T,hT⟩ := ij.2.2.2.2.1
    have nz := (ij.2.2.2.2.2 b T bb hT).1.2.2.2.1
    have mij : h3FibreMoveV5 (O μ.1) (A.lab (a i)) (A.lab (a j)) (q i z) = q j z := by
      rw [← li i,← li j]; exact ij.1
    have prod := symbol O R G A (fun i => (vtx i).1) edges alive tri μ (a i) (a j) (a k)
      (q i z) e b g ee.1 ee.2.1 bb.1 bb.2.1 gg.1 gg.2.1 ee.2.2.1 bb.2.2.1 gg.2.2.1
      ee.2.2.2 bb.2.2.2 (by dsimp only; rw [mij]; exact gg.2.2.2)
    dsimp only at prod
    rw [mij] at prod
    rw [ij.2.2.1] at nz
    rw [ij.2.2.1,jk.2.2.1,ik.2.2.1]
    exact gainCancellation prod nz
  refine ⟨α,inst,d,F,Z₀,win,cov,overlap,hpair,mult,?_⟩
  refine scaling Y μ Z₀ label (fun i => (l i).b) F w J quant std h₃
    (fun i => ⟨(win i).1,(win i).2.1,(win i).2.2.1,(win i).2.2.2.1⟩)
    cov (fun i => (win i).2.2.2.2.2.1) (fun i j z h => (hpair i j z h).2.1) ?_ mult
  intro i j z hz
  obtain ⟨_,_,_,⟨e,el⟩,⟨T,tl⟩,pass⟩ := hpair i j z hz
  exact ⟨_,pass e T el tl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
