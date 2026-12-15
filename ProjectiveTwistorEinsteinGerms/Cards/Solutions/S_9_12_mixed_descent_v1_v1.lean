module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- The restriction and symbol-product congruences from the H.4c2c composition proof.
private lemma h4c2c_f1ZEqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hUV : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hUV hq)

private lemma h4c2c_f1DY_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DY i f q = f1DY i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2c_f1DP_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DP i f q = f1DP i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2c_f1DY_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2c_f1DY_iter_congr hUo i k (h4c2c_f1DY_congr hUo hfg i) q hq

private lemma h4c2c_f1DP_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2c_f1DP_iter_congr hUo i k (h4c2c_f1DP_congr hUo hfg i) q hq

private lemma h4c2c_f1IterY_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q :=
  h4c2c_f1DY_iter_congr hUo 2 (α 2)
    (h4c2c_f1DY_iter_congr hUo 1 (α 1)
      (h4c2c_f1DY_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2c_f1IterP_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q :=
  h4c2c_f1DP_iter_congr hUo 2 (α 2)
    (h4c2c_f1DP_iter_congr hUo 1 (α 1)
      (h4c2c_f1DP_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2c_f1ZProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hp := h4c2c_f1IterP_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hP (m - r) x hx) q hq
    have hq' := h4c2c_f1IterY_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hQ (n - s) x hx) q hq
    exact congrArg₂ (· * ·) (congrArg _ hp) hq'
  · rfl

private lemma h4c2c_f1ZProd_congr_left {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (Q : F1ZSym) :
    f1ZEqOn U (f1ZProd m n P1 Q) (f1ZProd m n P2 Q) :=
  h4c2c_f1ZProd_congr hUo m n hP (h4c2c_f1ZEqOn_refl Q)

private theorem shrunkOp {Y N U V : Set F1PhasePt} {f : F1ZSym → F1ZSym}
    {G : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap U V f G)
    (s : Y ⊆ U) (t : N ⊆ V) : f1IsSheafLocalOpMap Y N f G :=
  fun _ _ o₁ c₁ s₁ o₂ c₂ s₂ m => h _ _ o₁ c₁ (s₁.trans s) o₂ c₂ (s₂.trans t) m

private theorem mtChain {Z : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn Z a b) (g : opModEqOn Z b c) : opModEqOn Z a c :=
  fun i x hx => (h i x hx).trans (g i x hx)

private theorem mtSymm {Z : Set ((ℂ × ℂ) × ℂ)} {a b : OpModSec}
    (h : opModEqOn Z a b) : opModEqOn Z b a :=
  fun i x hx => (h i x hx).symm

-- Local sky data at the fixed mark, as in the old-label change.
private lemma h4hb_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_localSky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4hb_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4hb_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases h4hb_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o)
      (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma modAtZero {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,hn,_,h,_⟩ := h4hb_mod hO
  exact h 0 (mem_of_mem_nhds hn)

private lemma assocOn {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j k : ι)
    {Y : Set F1PhasePt} (yo : IsOpen Y) (yc : f1IsConic Y) (ys : Y ⊆ O.O3Op i j k) :
    g5IsNormalizedUnitary Y (O.COp i j k) :=
  tools.1.1 _ _ _ yo yc ys (hO.1.2.2.2.2.2.2.2.1 i j k)

-- Apply the target comparison to the old transition restricted along r.
-- Locality requires first cutting the *intermediate* cone by the inverse
-- image of the test domain of the section.
private lemma changeIntermediate {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ} {r : κ → ι}
    (ref : IsOpFiniteRefinementV2 O J r) (a b : κ)
    {M H V T : Set F1PhasePt} {Φ θ : F1PhasePt → F1PhasePt} {f : F1ZSym → F1ZSym}
    (mo : IsOpen M) (mc : f1IsConic M) (ms : M ⊆ J.OOp a b) (hs : H ⊆ J.UOp b)
    (ct : ContinuousOn θ M)
    (hom : ∀ q ∈ M, ∀ d : ℂ, d ≠ 0 → θ (q.1,d • q.2) = ((θ q).1,d • (θ q).2))
    (eq : EqOn (f1ContactSymplect (J.phiY a b) (J.cY a b)) θ M)
    (fsh : f1IsSheafLocalOpMap M T f Φ) (tm : MapsTo Φ T M)
    (vo : IsOpen V) (vc : f1IsConic V) (vs : V ⊆ H)
    {T' : Set F1PhasePt} (ot : IsOpen T') (ct' : f1IsConic T') (ts : T' ⊆ T)
    (route : MapsTo (θ ∘ Φ) T' V)
    (h : ℤ) (z : F1ZSym) (hz : f1ZIsAnalytic h V z) :
    f1ZEqOn T' (f (O.phiOp (r a) (r b) z)) (f (J.phiOp a b z)) := by
  let M' := M ∩ θ ⁻¹' V
  have op : IsOpen M' := ct.isOpen_inter_preimage mo vo
  have co : f1IsConic M' := by
    intro q hq d hd
    refine ⟨mc q hq.1 d hd,?_⟩
    change θ (q.1,d • q.2) ∈ V
    rw [hom q hq.1 d hd]
    exact vc _ hq.2 d hd
  have fine := ref.2.2.2.2.2.2.2.2.2.1 a b V M' h z vo vc (vs.trans hs)
    op co (inter_subset_left.trans ms)
    (fun q hq => by rw [eq hq.1]; exact hq.2) hz
  exact (fsh M' T' op co inter_subset_left ot ct' ts
    (fun q hq => ⟨tm (ts hq),route hq⟩)).1 _ _ (fun d q hq => (fine d q hq).symm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- Restrict along the given refinement, compose in the original symbol
coordinates, and cancel the transverse pair only on its inner window.
The same normalized product acts on the target module. -/
theorem S_9_12_mixed_descent_v1_v1
    (anchor : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (comp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_9_12_mixed_descent_v1 := by
  intro E ι κ δ α β _ _ _ _ _ Λ O J I r L rs rt Cs Ct ρ e u v hO hJ hI ref rooted
    i j k a b c l m n p Ω S U V W Gi Hi Ai ki Gj Aj edge hp A B C Θ Φ Ψ χ x R
    D₁₂ D₂₃ D₁₃ K₁ K₂ G₁ G₂ φ' C' τ' act₁ act₂
    Y Z N P M H T F yo yc ys yw zo zc zs yz no nc nv yn ny po pc zp aj
    mo mc mj mf ho hc hs ht my hz mh ot tc td fo fc fd t12 f23 t13 t3 tm fh tf
    cont hom commute
  obtain ⟨_,modI,_,_,op,over,tri,leg,legpair,_⟩ := rooted
  have mu : M ⊆ J.OOp a b := mj.trans (hJ.1.2.2.1 a b c).2.2.1
  have ma := mu.trans (hJ.1.2.1 a b).2.2
  have mab : M ⊆ O.OOp A B := mu.trans (ref.2.1 a b).2
  have same : EqOn (f1ContactSymplect (J.phiY a b) (J.cY a b)) (Θ A B) M := by
    intro q hq
    have eq := ref.2.2.2.2.2.2.1 a b _ ((hJ.2.2.2.2.2.1 a b).1 (mu hq))
    simp only [Θ,f1ContactSymplect,eq.1,eq.2.1,A,B]
  have mr : M ⊆ O.O3Op A i j ∩ O.O3Op A B j := fun _ q =>
    ⟨(hO.1.2.2.2.1 A i j k).2.2.1 (mf q).1.1,
     (hO.1.2.2.2.1 A B j k).2.2.1 (mf q).1.2⟩
  have mt : M ⊆ O.O3Op A i k ∩ O.O3Op A C k := fun _ q =>
    ⟨(hO.1.2.2.2.1 A i j k).2.2.2.2 (mf q).1.1,
     (hO.1.2.2.2.1 A B C k).2.2.2.1 (mf q).2⟩
  have mai : M ⊆ O.OOp A i := fun _ h => (hO.1.2.2.1 A i j).2.2.1 (mr h).1
  have hbj : H ⊆ O.OOp B j := fun _ h => (hO.1.2.2.1 B j k).2.2.1 (ht h).1
  have yij := ys.trans (hO.1.2.2.1 i j k).2.2.1
  have yi := yij.trans (hO.1.2.1 i j).2.2
  have tfine : T ⊆ I.O3Op l m n := fun _ h => (t3 h).1
  have tedge : T ⊆ I.OOp l m := fun _ h => (t12 h).1
  have fdom : F ⊆ I.UOp m := fun _ h => (fd h).1
  have old := anchor.1 hO A B C i j k
  have nr : g5IsNormalizedUnitary M (R A B i j) := tools.1.1 _ _ _ mo mc mr old.1
  have ns : g5IsNormalizedUnitary H (R B C j k) :=
    tools.1.1 _ _ _ ho hc ht (anchor.1 hO B C C j k k).1
  have nt : g5IsNormalizedUnitary M (R A C i k) :=
    tools.1.1 _ _ _ mo mc mt (anchor.1 hO A C C i k k).1
  have unit (a' b' : κ) (l' m' : δ) :
      g5IsNormalizedUnitary (opCompDov J I L.affHom a' b' l' m') (L.TOp a' b' l' m') := by
    have h := over a' b' l' m'
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have tu := tools.1.1 _ _ _ ot tc t12 (unit a b l m)
  have fu := tools.1.1 _ _ _ fo fc f23 (unit b c m n)
  have tv := tools.1.1 _ _ _ ot tc t13 (unit a c l n)
  have cs := assocOn tools hO i j k yo yc ys
  have cm := assocOn tools hO A B C mo mc (mj.trans (ref.2.2.1 a b c))
  have ct := assocOn tools hI l m n ot tc tfine
  have ea := shrunkOp (hO.2.1 A i) yi mai
  have eb := shrunkOp (hO.2.1 B j) zs hbj
  have fa := shrunkOp (op a l) ma td
  have fb := shrunkOp (op b m) hs fd
  have ab := shrunkOp (hO.2.1 A B) (hs.trans (ref.1 b).2.2) mab
  have ij := shrunkOp (hO.2.1 i j) zs yij
  have lm := shrunkOp (hI.2.1 l m) fdom tedge
  have ca := tools.2.1.1 O hO A i
  have cb := tools.2.1.1 O hO B j
  have cab := tools.2.1.1 O hO A B
  have loc := fa M T mo mc Subset.rfl ot tc Subset.rfl tm
  have mC : f1ZEqOn M (J.COp a b c) (O.COp A B C) :=
    h4c2c_f1ZEqOn_mono mj (ref.2.2.2.2.2.2.2.2.2.2.1 a b c)
  have descT : g5SatisfiesBothAssocDescent T (L.kOp a l) (I.phiOp l m)
      (L.TOp a b l m) (L.TOp b c m n) (L.TOp a c l n) (I.COp l m n) (O.COp A B C) :=
    h4c2c_f1ZEqOn_trans (h4c2c_f1ZEqOn_mono t3 (tri a b c l m n))
      (h4c2c_f1ZProd_congr_left ot 0 0 (loc.1 _ _ mC) _)
  have composed := comp.1 Y Z M H T F Y M T Y M T
    (Θ A i) (Θ B j) Φ Ψ (Θ i j) (Θ A B) χ
    (O.phiOp A i) (O.phiOp B j) (L.kOp a l) (L.kOp b m)
    (O.phiOp i j) (O.phiOp A B) (I.phiOp l m)
    (R A B i j) (R B C j k) (R A C i k) (L.TOp a b l m) (L.TOp b c m n) (L.TOp a c l n)
    (O.COp i j k) (O.COp A B C) (I.COp l m n)
    yo yc zo zc mo mc ho hc ot tc fo fc
    yo yc Subset.rfl mo mc Subset.rfl ot tc Subset.rfl
    yo yc Subset.rfl mo mc Subset.rfl ot tc Subset.rfl
    my hz tm fh yz mh tf my tm my tm tf (fh.comp tf)
    (ca.1.mono mai) (fun q h => ca.2 q (mai h))
    (cb.1.mono hbj) (fun q h => cb.2 q (hbj h))
    cont hom (cab.1.mono mab) (fun q h => cab.2 q (mab h))
    ea eb fa fb ij ab lm nr ns nt tu fu tv cs.1 cm.1 ct.1
    (fun V₀ M₀ vo vc vs oo co ms =>
      old.2.1 V₀ M₀ vo vc (vs.trans zs) oo co (ms.trans mr))
    (by
      intro V₀ T₀ vo vc vs oo co ts route d z az
      have route' : MapsTo (Θ A B ∘ Φ) T₀ V₀ := by
        intro q hq
        change Θ A B (Φ q) ∈ V₀
        rw [← commute q (ts hq)]
        exact route hq
      exact h4c2c_f1ZEqOn_trans
        (changeIntermediate ref a b mo mc mu hs (cab.1.mono mab)
          (fun q h => cab.2 q (mab h)) same fa tm vo vc vs oo co ts route' d z az)
        ((over a b l m).2.2.2.2 V₀ T₀ vo vc (vs.trans hs) oo co (ts.trans t12) route d z az))
    (fun d q hq => old.2.2 d q (mf hq)) descT
  have copyUnit := tools.1.2.2.2.1
  have d23 : g5IsNormalizedUnitary F D₂₃ :=
    tools.1.2.2.1 _ _ _ (copyUnit _ _ _ _ _ _ _ fb ho hc Subset.rfl fo fc Subset.rfl fh ns) fu
  have d13 : g5IsNormalizedUnitary T D₁₃ :=
    tools.1.2.2.1 _ _ _ (copyUnit _ _ _ _ _ _ _ fa mo mc Subset.rfl ot tc Subset.rfl tm nt) tv
  have yu := yw.trans edge.innerSub
  have nc' : g5IsNormalizedUnitary N C' :=
    copyUnit _ _ _ _ _ _ _ (edge.rev.sheaf p hp) yo yc yu no nc nv ny cs
  have rev := edge.rev.sheaf p hp Y N yo yc yu no nc nv ny
  have ai := edge.fwd.sheaf p hp N Y no nc (nv.trans edge.revSub) yo yc yu yn
  have aj' := aj P Z po pc Subset.rfl zo zc Subset.rfl zp
  have ij' := ij Z Y zo zc Subset.rfl yo yc Subset.rfl yz
  have ea' := ea Y M yo yc Subset.rfl mo mc Subset.rfl my
  have cancel := edge.cancelTgt p hp Y N Y yo yc yu no nc nv yo yc yw Subset.rfl ny yn
  have cancelK (d : ℤ) (z : F1ZSym) (az : f1ZIsAnalytic d Y z) :
      f1ZEqOn T (K₁ (ki p z)) (L.kOp a l (O.phiOp A i z)) :=
    loc.1 _ _ (ea'.1 _ _ (cancel d z az))
  refine ⟨composed.2.1,d23,d13,nc',cancelK,?_,?_,?_⟩
  · intro d z az
    have ajz := (aj'.2.2.2.2.1 d z az).1
    have ijz := (ij'.2.2.2.2.1 d _ ajz).1
    exact ⟨(rev.2.2.2.2.1 d _ ijz).1,h4c2c_f1ZEqOn_trans (cancelK d _ ijz)
      (composed.2.2.1 Z T zo zc Subset.rfl ot tc Subset.rfl
        (hz.comp (fh.comp tf)) (fh.comp tf) commute d _ ajz)⟩
  · have h := cancelK 0 _ cs.1
    exact h4c2c_f1ZEqOn_trans composed.2.2.2
      (h4c2c_f1ZProd_congr_left ot 0 0 (fun d q hq => (h d q hq).symm) D₁₃)
  intro X₁ X₂ Z₁ Z₂ W₁ W₂ li lj la la' ll pij pai pbj paj pab pab' za zb pair₁ pair₂ plm ov route
  have modO := modAtZero hO
  have modJ := modAtZero hJ
  have do' := modO.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have dj := modJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have di := modI.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have active := ref.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have ta := do'.1 A i X₁ Z₁ pai
  have tfwd := (leg a l).1 Z₁ W₁ pair₁
  have sa : h4IsOpModSemiOn Y X₁ Z₁ (O.modAct 0 i) (J.modAct 0 a)
      (O.phiOp A i) (O.tauMod 0 A i) := by
    refine ⟨ta.1,ta.2.1,ta.2.2.1,ta.2.2.2,?_⟩
    intro h d z w az aw
    have an := (ea'.2.2.2.2.1 h _ az).1
    have tw := ta.2.2.2 d _ aw
    exact mtChain (do'.2.2.1 A i Y M X₁ Z₁ pai li la mai my h d z w az aw)
      (mtSymm (active.2.1 a M Z₁ h d _ _ la' an tw))
  have sb : h4IsOpModSemiOn M Z₁ W₁ (J.modAct 0 a) (I.modAct x l)
      (L.kOp a l) (L.FMod a l) :=
    ⟨tfwd.1,tfwd.2.1,tfwd.2.2.1,tfwd.2.2.2,
      (leg a l).2.2 M T Z₁ W₁ pair₁ la' ll td tm⟩
  -- For the auxiliary equivalence clause use the twists by R and T
  -- themselves. Only the composition and overlap clauses are needed.
  let ta' := J.modAct 0 a (R A B i j) ∘ O.tauMod 0 A i
  let tb' := I.modAct x l (L.TOp a b l m) ∘ L.FMod a l
  have modComp := comp.2.2.1 O J I 0 0 x i j a b l m Y M T X₁ X₂ Z₁ Z₂ W₁
    (O.phiOp A i) (L.kOp a l)
    (O.tauMod 0 A i) (O.tauMod 0 B j) ta' (L.FMod a l) (L.FMod b m) tb'
    (R A B i j) (L.TOp a b l m) (R A B i j) (L.TOp a b l m)
    modJ modI la' ll nr.1 tu.1 nr.1 tu.1
    (fun h z az => (ea'.2.2.2.2.1 h z az).1)
    (fun h z az => (loc.2.2.2.2.1 h z az).1) sa sb
    (by
      intro d z w az aw eq
      exact modI.2.2.2.2.1 l T W₁ 0 d _ _ _ _ ll tu.1 tu.1
        (tfwd.2.2.2 d z az) (tfwd.2.2.2 d w aw) (fun _ _ _ => rfl) (tfwd.1 d z w az aw eq))
    (by
      intro d w aw
      have tw := (do'.1 B j X₂ Z₂ pbj).2.2.2 d w aw
      have jw := (dj.1 a b Z₂ Z₁ pab').2.2.2 d _ tw
      have ow := (do'.1 A B Z₂ Z₁ pab).2.2.2 d _ tw
      have oldEq := anchor.2.1 hO (h4hb_localSky0 hO) A B i j
        lj.2.2.2.1 lj.2.2.2.2.1 la.2.2.2.1 la.2.2.2.2.1 la mr za zb
        (fun _ h => ⟨⟨pij.2.2.1 h,pbj.2.2.1 h⟩,paj.2.2.1 h⟩) paj.2.2.2.2.2.2 aw
      have step := modO.2.2.2.2.1 A M Z₁ 0 d _ _ _ _ la nr.1 nr.1 jw ow
        (fun _ _ _ => rfl) (active.2.2.1 a b Z₂ Z₁ d _ pab' tw)
      have act := active.2.1 a M Z₁ 0 d _ _ la' nr.1 jw
      exact ⟨(do'.1 i j X₂ X₁ pij).2.2.2 d w aw,tw,jw,
        mtChain oldEq (mtSymm (mtChain act step))⟩)
    (by
      intro d w aw
      have tw := ((leg b m).1 Z₂ W₂ pair₂).2.2.2 d w aw
      exact ⟨(di.1 l m W₂ W₁ plm).2.2.2 d _ tw,legpair a b l m Z₂ W₁
        ⟨pair₂.1,pair₂.2.1⟩ (fun _ h => ⟨pair₂.2.2.1 h,pab'.2.2.1 h⟩)
        ⟨ll.2.2.2.1,ll.2.2.2.2.1⟩ ov route d w aw⟩)
    (by
      intro d w aw
      refine ⟨?_,fun _ _ _ => rfl⟩
      simpa only [ta',Function.comp_apply,zero_add] using modJ.2.2.2.2.2.1 a M Z₁ 0 d _ _ la' nr.1 (ta.2.2.2 d w aw))
    (fun _ _ _ _ _ _ => rfl)
  have sem := modComp.1
  have actCancel (h d : ℤ) (z : F1ZSym) (w : OpModSec) (az : f1ZIsAnalytic h Y z)
      (aw : opModIsAnalytic d X₁ w) :
      opModEqOn X₁ (act₁ (ki p z) w) (O.modAct 0 i z w) :=
    modO.2.2.2.2.1 i Y X₁ h d _ _ _ _ li
      (ai.2.2.2.2.1 h _ (rev.2.2.2.2.1 h z az).1).1 az aw aw
      (cancel h z az) (fun _ _ _ => rfl)
  refine ⟨⟨sem.1,sem.2.1,sem.2.2.1,sem.2.2.2.1,?_⟩,modComp.2.1,
    fun d w aw => actCancel 0 d _ w cs.1 aw,?_⟩
  · intro h d z w az aw
    exact sem.2.2.2.2 h d _ w (ai.2.2.2.2.1 h z az).1 aw
  · intro h d z w az aw
    have ajz := (aj'.2.2.2.2.1 h z az).1
    have ijz := (ij'.2.2.2.2.1 h _ ajz).1
    have tw := (do'.1 i j X₂ X₁ pij).2.2.2 d w aw
    exact mtChain (do'.2.2.1 i j Z Y X₂ X₁ pij lj li yij yz h d _ w ajz aw)
      (mtSymm (actCancel h d _ _ ijz tw))

end ProjectiveTwistorEinsteinGerms.Cards
end
