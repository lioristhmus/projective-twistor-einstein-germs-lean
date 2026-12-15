module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_original_symbol_product_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_action_principal_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩


private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private lemma coneCoord {q : H3ModQ} {A : Set H3ModQ} {u : ℂ} (hq : q ∈ A) (hu : u ≠ 0) :
    ((q 0,q 1),u) ∈ h1SymbolCone A :=
  ⟨show (![q 0,q 1] : H3ModQ) ∈ A from (vecEta q).symm ▸ hq,hu⟩


private theorem tileFacts {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E)
    (i j : β) (e : E) (hi : H.left e = i) (hj : H.right e = j)
    (ee : H.edge O R G e) (le : H.liveEdge O e) (p : D × MPt) (mp : p ∈ (H.tile e).W) :
    let T := H.tile e
    let A := H.N i
    let B := H.N j
    let χ := h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j)
    let Ξ := f1ContactSymplect ((O p.1).phiY (H.lab i) (H.lab j)) ((O p.1).cY (H.lab i) (H.lab j))
    let Φ := fun w => B.r p (Ξ (A.f p w))
    p ∈ A.W ∧ p ∈ B.W ∧
    h3Tube T.T T.z T.t ⊆ h3Tube A.V A.z A.θ ∧ h3Tube T.S T.u T.v ⊆ h3Tube B.V B.z B.θ ∧
    (∀ q ∈ T.T, opModPrincipal 0 (T.send p opModGen0) (q 0,q 1) 1 = H.symbol O i j p q) ∧
    (∀ q ∈ T.T, ∃ c : ℂ, Φ (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 (χ q) c) ∧
    ∀ X Y r s, IsOpen X → X ⊆ T.T → IsOpen Y → Y ⊆ T.S → 0 < r → r ≤ T.z → r ≤ T.t →
      0 < s → s ≤ T.u → s ≤ T.v → MapsTo χ X Y → MapsTo Φ (h3Tube X r r) (h3Tube Y s s) →
      H3OriginSemilinearV6 A p B p X Y r r s s Ξ ((O p.1).phiOp (H.lab i) (H.lab j)) (T.send p) ∧
      ∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w → opModIsAnalytic 0 (h1SymbolCone X) (T.send p w) := by
  subst i
  subst j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,onp,_⟩ := ee
  obtain ⟨ma,mb,_,lg,_,_,_,_,small⟩ := onp _ mp
  refine ⟨ma,mb,le.1,le.2.1,?_,?_,?_⟩
  · intro q hq
    have eq := lg _ (coneCoord hq one_ne_zero)
    dsimp only at eq
    rw [vecEta] at eq
    exact eq
  · intro q hq
    obtain ⟨c,_,ce⟩ := (le.2.2 p mp).2 _ hq
    exact ⟨c * 1,ce _ one_ne_zero⟩
  · intro X Y r s ox sx oy sy hr ar br hs cs ds mc mf
    have g := small X Y r r s s ox sx oy sy hr ar hr br hs cs hs ds mc mf
    exact ⟨g.1,g.2.2.2.2.1 0⟩

theorem S_h_4_original_symbol_product_v6_v1
    (principal : T_h_4_action_principal_v6)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_original_symbol_product_v6 := by
  intro D ι β E _ _ O R G H move vert edge live triangles p i j k q e f g ei ek fi fj gj gk pe pf pg qe qf qg
  have baseTri := triangles e f g (fi.trans ei.symm) (gj.trans fj.symm) (gk.trans ek.symm)
  dsimp only at baseTri
  rw [ei,ek,fj] at baseTri
  obtain ⟨N,r,s,t,u,_,pn,_,pr,_,ps,pt,pu,_,xt,yt,_,ys,zs,_,_,_,_,_,sz,st,tz,tt,tu,tv,_,_,uu,uv,tri⟩ :=
    (baseTri p pe pf pg q qe qf qg).2 1 one_pos
  obtain ⟨xy,yz,_,xy',yz',_,_,eq,_⟩ := tri _ pn
  obtain ⟨ma,mb,vx,vy,mf,axis,sxy⟩ := tileFacts O R G H i j f fi fj (edge f) (live f) p pf
  obtain ⟨_,_,_,_,mg,_,syz⟩ := tileFacts O R G H j k g gj gk (edge g) (live g) p pg
  have ax := sxy _ _ _ _ isOpen_ball xt isOpen_ball ys ps sz st pt tu tv xy xy'
  have ay := syz _ _ _ _ isOpen_ball yt isOpen_ball zs pt tz tt pu uu uv yz yz'
  have ana := ay.2 _ (moduleGen base isOpen_ball)
  have prod := principal O O p _ _ _ _ _ _ s s t t _ _ _ (move i j p)
    (vert i) (vert j) ma mb isOpen_ball isOpen_ball ps ps pt pt
    ((monoTube xt sz st).trans vx) ((monoTube ys tu tv).trans vy)
    ax.1 xy (fun z hz => axis z (xt hz)) _ ana _ (mem_ball_self ps) 1 one_ne_zero
  have e₁ := eq q (mem_ball_self pr)
  have e₂ := mf q (xt (mem_ball_self ps))
  have e₃ := mg _ (yt (mem_ball_self pt))
  exact (mul_comm _ _).trans ((congrArg₂ (· * ·) e₃.symm e₂.symm).trans
    (prod.symm.trans e₁))

end ProjectiveTwistorEinsteinGerms.Cards
end
