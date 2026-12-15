module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_returned_ratio_on_open_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_module_coordinate_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_tile_hit_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_original_symbol_product_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_chosen_principal_coefficient_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_physical_symbol_ratio_v6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem fixedWindow
    (coord : T_h_3_realized_module_coordinate_v5)
    {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {Z : D → IndependentOperatorTuple κ}
    {f : D × MPt → MPt} {h : D → CalibratedAffineHom ι κ}
    {p : D} {l : H4NativeLinkV6 D ι κ} {μ : D × MPt}
    (hl : l.valid O Z f h p) (m : μ ∈ l.Ω) :
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    (∀ j, W.UOp j ⊆ f1ConicSector) → OpIsLocallyStandardModuleAtV2 W μ.2 →
    ∀ q ∈ l.St, ContinuousAt (l.χ μ) q ∧
      ∃ F : H3FibreWindowV5, H3FibreWindowFitsV5 Y μ l.j l.b F ∧ (l.χ μ) ⁻¹' F.V ∈ 𝓝 q := by
  intro Y W hu hs q hq
  obtain ⟨_,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_,sub,_,_,ach,_,_,_,_,_,_,_,atμ⟩ := hl
  have cont := (ach (μ,q) ⟨m,hq⟩).continuousAt.comp (f := fun v : H3ModQ => (μ,v))
    (continuousAt_const.prodMk continuousAt_id)
  have head := atμ μ m
  obtain ⟨_,pw,_,_,_,_,_,_,_,inc,_⟩ := head
  have hv : l.χ μ q ∈ l.b.V := by
    have hR := inc (mem_image_of_mem (l.χ μ) hq)
    have hU := (sub (chosen_axis_mem hR hr hr one_ne_zero).1).2.1
    change (![l.χ μ q 0,l.χ μ q 1] : H3ModQ) ∈ l.b.V at hU
    rwa [vecEta] at hU
  obtain ⟨V,r,F,G,ho,_,hz,ss,_,h1,h2,h3,_⟩ := coord Y _ _ hb μ pw hu hs _ hv
  exact ⟨cont,⟨l.χ μ q,V,r,F,G⟩,⟨hb,pw,ss,h1,h2,h3⟩,cont (ho.mem_nhds hz)⟩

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


theorem S_h_4_returned_ratio_on_open_parent_v6_v1
    (coord : T_h_3_realized_module_coordinate_v5)
    (tileHit : T_h_4_native_tile_hit_v6)
    (symbol : T_h_4_original_symbol_product_v6)
    (coeff : T_h_4_chosen_principal_coefficient_v6)
    (readQ : T_h_4_physical_symbol_ratio_v6) :
    T_h_4_returned_ratio_on_open_parent_v6 := by
  intro D ι κ β E _ _ _ O Z f h p A R G n r L V μ B s η t Y W val alive tri ls onμ pair
    ha hc he hd h₂ pj std sheaf sector root ident α d Z₀ l u σ U q w a label mv J old mixed
    transported ρ Λ tilt c window win overlap
  obtain ⟨_,_,ht,_,vtx,cores,_,together,edges,_⟩ := val
  have mem (i) (z) (hz : z ∈ U i) := (win i).2 _ hz
  have inSt (i) (z) (hz : z ∈ U i) : q i z ∈ (l i).St :=
    (ls _).2.2.2.2 (mem i z hz).2
  have coordAn (i) (z) (hz : z ∈ U i) :
      AnalyticAt ℂ (fun ν => (l i).χ ν (q i z)) μ ∧
        AnalyticAt ℂ (fun ν => (l i).gain ν (q i z)) μ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ach,_,_,_,ag,_,_,_,_⟩ := (ls (d i)).2.2.1
    have e : (μ,q i z) ∈ (l i).Ω ×ˢ (l i).St := ⟨onμ _,inSt _ _ hz⟩
    have v : AnalyticAt ℂ (fun ν : D × MPt => (ν,q i z)) μ := analyticAt_id.prod analyticAt_const
    exact ⟨(ach (μ,q i z) e).comp (f := fun ν : D × MPt => (ν,q i z)) v,(ag (μ,q i z) e).comp (f := fun ν : D × MPt => (ν,q i z)) v⟩
  have windows (i) (z) (hz : z ∈ U i) : ∃ I g, window i I g ∧ w i z ∈ I.V := by
    obtain ⟨I,fit,m⟩ := (fixedWindow coord (ls (d i)).2.2.1 (onμ _) sector std _ (inSt i z hz)).2
    obtain ⟨g,ng,pr⟩ := coeff sector std (label i) (ident _) _ _ _ _ _ _ _ _ fit.2.2.2.2.2
    exact ⟨I,g,⟨fit,ng,fun X ox hx v hv pt hp => (pr X ox hx v hv pt hp).1⟩,by have h' := mem_of_mem_nhds m; exact h'⟩
  have cont (i) : ContinuousOn (w i) (U i) := by
    intro z hz
    have ca := (fixedWindow coord (ls (d i)).2.2.1 (onμ _) sector std _ (inSt i z hz)).1
    exact Tendsto.comp ca ((win i).1 z hz)
  have li (i) : (l i).i = A.lab (a i) := (ls (d i)).1
  have la (i) : (l i).a = A.N (a i) := (ls (d i)).2.1
  have ang (i) (z) (hz : z ∈ U i) : (O μ.1).modPatch (l i).i = σ i := by
    rw [li]
    exact ((cores _).2 _ (mem i z hz).1).2
  have move (i j) (z) (hz : z ∈ U i ∩ U j) :
      mv i j (q i z) = q j z := by
    unfold mv h3FibreMoveV5
    rw [ang i z hz.1,ang j z hz.2]
    exact (overlap _ _ _ hz).2
  have hpair (i j) (z) (hz : z ∈ U i ∩ U j) :
        mv i j (q i z) = q j z ∧ h3FibreMoveV5 W (label i) (label j) (w i z) = w j z ∧
        J i j (w i z) = tilt μ i j z ∧
        (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
        ∀ I B g h, window i I g → window j B h → w i z ∈ I.V → w j z ∈ B.V →
        ∀ e T, old i j z e → mixed i j z T →
          H3FibreGermRatioV5 W μ.2 (label i) (label j) I B (w i z)
            (transported i j e T) (J i j) ∧
          ∀ P, IsOpen P → w j z ∈ P → ∀ v, opModIsAnalytic 0 (h1SymbolCone P) v →
            opModPrincipal 0 (transported i j e T v) (w i z 0,w i z 1) 1 =
              opModPrincipal 0 v (w j z 0,w j z 1) 1 * J i j (w i z) := by
    have qi := mem i z hz.1
    have qj := mem j z hz.2
    have inc := (overlap i j z hz).1
    have m := move i j z hz
    obtain ⟨e,ei,ej,tile⟩ := together (u i) (u j) _ qi.1 _ qj.1 inc
    have inE : old i j z e := by
      have g := tile (Metric.mem_closedBall_self ht.le)
      exact ⟨ei,ej,g.1,g.2⟩
    obtain ⟨Δ,P,M,N,S,T,mΔ,mP,sq⟩ :=
      pair (d i) (d j) _ qi.2 _ qj.2 inc
    have inT : mixed i j z T := ⟨Δ,P,M,N,S,mΔ,mP,sq⟩
    have through (I B : H3FibreWindowV5) (g h' : ℂ) (fi : window i I g) (fj : window j B h')
        (wi : w i z ∈ I.V) (wj : w j z ∈ B.V) (e T) (el : old i j z e) (tl : mixed i j z T) :
        h3FibreMoveV5 W (label i) (label j) (w i z) = w j z ∧
        J i j (w i z) = (l j).gain μ (q j z) * A.symbol O (a i) (a j) μ (q i z) /
          (l i).gain μ (q i z) ∧
        H3FibreGermRatioV5 W μ.2 (label i) (label j) I B (w i z)
            (transported i j e T) (J i j) ∧
          ∀ R, IsOpen R → w j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
            opModPrincipal 0 (transported i j e T v) (w i z 0,w i z 1) 1 =
              opModPrincipal 0 v (w j z 0,w j z 1) 1 * J i j (w i z) := by
      obtain ⟨Δ',P',M',N',S',mΔ',mP',sq'⟩ := tl
      change h3FibreMoveV5 (O μ.1) (l i).i (l j).i (q i z) = q j z at m
      have run := tileHit O Z f h p A R G μ ha hc he hd h₂ pj std sheaf
        (l i) (l j) (a i) (a j) e (q i z) I B Δ' P' M' N' S' T
        (ls _).2.2.1 (ls _).2.2.1 (onμ _) (onμ _) (li i) (li j) (la i) (la j)
        el.1 el.2.1 (edges e) (alive e) el.2.2.1 el.2.2.2 (inSt i z hz.1)
        (m.symm ▸ inSt j z hz.2) sq' mΔ' mP' fi.1 fj.1 wi
        (by rw [m];exact wj)
      dsimp only at run
      rw [m] at run
      exact run
    obtain ⟨I,g,fi,wi⟩ := windows i z hz.1
    obtain ⟨B',h',fj,wj⟩ := windows j z hz.2
    have passed := through I B' g h' fi fj wi wj e T inE inT
    exact ⟨m,passed.1,passed.2.1,⟨e,inE⟩,⟨T,inT⟩,fun _ _ _ _ fi' fj' wi' wj' e T he hT =>
      (through _ _ _ _ fi' fj' wi' wj' e T he hT).2.2⟩
  have calcRatio (i j) (z) (hz : z ∈ U i ∩ U j)
      (I B' : H3FibreWindowV5) (g h' : ℂ) (fi : window i I g) (fj : window j B' h')
      (wi : w i z ∈ I.V) (wj : w j z ∈ B'.V) :
      Λ i j z ≠ 0 ∧ tilt μ i j z ≠ 0 ∧
        c i j z = h3FibreRatioV5 W μ.2 (label i) (label j) I B' (J i j) (w i z) * h' / g ∧
        ∀ e T, old i j z e → mixed i j z T →
          let Q := transported i j e T
          H3FibreGermRatioV5 W μ.2 (label i) (label j) I B' (w i z) Q (J i j) ∧
          ∀ m n : ℂ, m * c i j z = n →
          ∀ X V : Set H3ModQ, IsOpen X → w i z ∈ X → IsOpen V → w j z ∈ V →
            ∃ P N : Set H3ModQ, IsOpen P ∧ w i z ∈ P ∧ P ⊆ X ∩ I.V ∧
              IsOpen N ∧ w j z ∈ N ∧ N ⊆ V ∩ B'.V ∧
              let Wi := h1SymbolCone P
              let Wj := h1SymbolCone N
              OpModOvPair W μ.2 (label i) (label j) Wj Wi ∧
              OpModOvPair W μ.2 (label j) (label i) Wi Wj ∧
              (∀ k v, opModIsAnalytic k Wj v → opModIsAnalytic k Wi (Q v)) ∧
              ∀ k v, opModIsAnalytic k Wj v →
                opModEqOn Wi (opModSmul (m / g) (I.read (W.tauMod μ.2 (label i) (label j) (B'.back v))))
                  (Q (opModSmul (n / h') v)) := by
    obtain ⟨_,mvw,eqj,⟨e,me⟩,⟨T,mt⟩,all⟩ := hpair i j z hz
    have any (b T) (ob : old i j z b) (mo : mixed i j z T) :=
      readQ Y μ (label i) (label j) _ _ I B' g h' (w i z)
        (transported i j b T) (J i j) std fi.1 fj.1 fi.2 fj.2 wi (by rw [mvw];exact wj)
        (all I B' g h' fi fj wi wj b T ob mo).1 (by rw [mvw];exact (all I B' g h' fi fj wi wj b T ob mo).2)
    dsimp only at any
    rw [mvw,root] at any
    have self : p1p1Coord (ρ i) (ρ i) (w i z 0,w i z 1) = (w i z 0,w i z 1) := by
      simp [p1p1Coord,p1FactorCoord]
    change p1p1Coord (W.modPatch (label i)) (W.modPatch (label i)) _ = _ at self
    rw [self] at any
    have det := any e T me mt
    have near := all I B' g h' fi fj wi wj e T me mt
    have nz := near.1.2.2.2.1
    change J i j (w i z) ≠ 0 at nz
    rw [eqj] at nz
    have ev : c i j z = Λ i j z / J i j (w i z) := by rw [eqj]
    refine ⟨det.1,nz,ev.trans det.2.1,?_⟩
    intro b T ob mo Q
    exact ⟨(all _ _ _ _ fi fj wi wj b T ob mo).1,fun m n se =>
      (any b T ob mo).2.2 m n (by rw [ev] at se;exact se)⟩
  have good (i j) (z) (hz : z ∈ U i ∩ U j) :
      Λ i j z ≠ 0 ∧ tilt μ i j z ≠ 0 ∧
      (∀ᶠ y in 𝓝[U i ∩ U j] z, c i j y = c i j z) := by
    obtain ⟨I,g,fi,wi⟩ := windows i z hz.1
    obtain ⟨B',h',fj,wj⟩ := windows j z hz.2
    obtain ⟨nz,nt,cz,all⟩ := calcRatio i j z hz _ _ _ _ fi fj wi wj
    obtain ⟨_,_,_,⟨e,ee⟩,⟨T,et⟩,_⟩ := hpair i j z hz
    have gr := (all e T ee et).1
    have ct : ContinuousWithinAt (w i) (U i ∩ U j) z := (cont i z hz.1).mono inter_subset_left
    have dt : ContinuousWithinAt (w j) (U i ∩ U j) z := (cont j z hz.2).mono inter_subset_right
    have oi : IsOpen I.V := fi.1.2.2.2.2.2.1
    have oj : IsOpen B'.V := fj.1.2.2.2.2.2.1
    refine ⟨nz,nt,?_⟩
    filter_upwards [self_mem_nhdsWithin,ct (oi.mem_nhds wi),dt (oj.mem_nhds wj),
      ct.eventually gr.2.1] with y hy yi yj eq
    rw [(calcRatio i j y hy _ _ _ _ fi fj yi yj).2.2.1,cz,eq]
  refine ⟨fun i z hz => ⟨(coordAn i z hz).1,windows i z hz⟩,?_,?_,?_⟩
  · intro i j z hz
    obtain ⟨nz,nt,ct⟩ := good i j z hz
    obtain ⟨_,mvw,_,⟨e,ee⟩,_⟩ := hpair i j z hz
    have eq : p1p1Coord (ρ i) (ρ j) (w i z 0,w i z 1) = (w j z 0,w j z 1) := by
      have h0 := congrFun mvw 0
      have h1 := congrFun mvw 1
      exact Prod.ext h0 h1
    refine ⟨?_,nz,nt,eq,ct⟩
    have nd : (l i).gain μ (q i z) ≠ 0 := by
      intro nh
      exact nt (by dsimp only [tilt]; rw [nh,div_zero])
    have sym : AnalyticAt ℂ (fun ν => A.symbol O (a i) (a j) ν (q i z)) μ := by
      rw [← ee.1,← ee.2.1]
      have edge := edges e
      have inc := edge.2.2.2.2.2.1 ee.2.2.2
      have comp : AnalyticAt ℂ (fun ν : D × MPt => (ν,q i z)) μ := analyticAt_id.prod analyticAt_const
      exact (edge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (μ,q i z) ⟨ee.2.2.1,inc⟩).comp (f := fun ν : D × MPt => (ν,q i z)) comp
    exact ((coordAn j z hz.2).2.mul sym).div (coordAn i z hz.1).2 nd
  · intro i j k z hz
    have ij := hpair i j z hz.1
    have jk := hpair j k z ⟨hz.1.2,hz.2⟩
    have ik := hpair i k z ⟨hz.1.1,hz.2⟩
    obtain ⟨e,ee⟩ := ik.2.2.2.1
    obtain ⟨b,bb⟩ := ij.2.2.2.1
    obtain ⟨g,gg⟩ := jk.2.2.2.1
    have mij : h3FibreMoveV5 (O μ.1) (A.lab (a i)) (A.lab (a j)) (q i z) = q j z := by
      rw [← li i,← li j]; exact ij.1
    have prod := symbol O R G A (fun i => (vtx i).1) edges alive tri μ (a i) (a j) (a k)
      (q i z) e b g ee.1 ee.2.1 bb.1 bb.2.1 gg.1 gg.2.1 ee.2.2.1 bb.2.2.1 gg.2.2.1
      ee.2.2.2 bb.2.2.2 (by dsimp only; rw [mij]; exact gg.2.2.2)
    dsimp only at prod
    rw [mij] at prod
    exact gainCancellation prod (good i j z hz.1).2.1
  · intro i j z hz
    have pair' := hpair i j z hz
    refine ⟨pair'.2.2.2.1,pair'.2.2.2.2.1,?_⟩
    intro I B' g h' fi fj wi wj e T ee et Q
    have det := calcRatio i j z hz _ _ _ _ fi fj wi wj
    have step := det.2.2.2 e T ee et
    exact ⟨step.1,pair'.2.2.1,det.2.2.1,step.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
