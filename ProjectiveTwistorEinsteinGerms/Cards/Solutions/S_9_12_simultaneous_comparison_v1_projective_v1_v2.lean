module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_simultaneous_comparison_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_module_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_pairs_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_triangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private lemma commonRuling {a b c : Bool} {t u v : ℂ}
    (h : P1Same a t b u) (k : P1Same a t c v) : P1Same b u c v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · exact k
  rcases k with ⟨rfl,rfl⟩ | ⟨ac,_,rfl⟩
  · exact Or.inr ⟨ab.symm,inv_ne_zero nz,(inv_inv _).symm⟩
  · exact Or.inl ⟨by cases a <;> cases b <;> cases c <;> simp_all,rfl⟩

private lemma qgt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma qgt912_rect (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {A B : Set P} {S U D I : Set F1PhasePt}
    {f : P → F1PhasePt → F1PhasePt} {a : P → F1ZSym → F1ZSym}
    (edge : h912ForwardEdgeV1 A S U f a)
    (ob : IsOpen B) (ba : B ⊆ A) (od : IsOpen D) (cd : f1IsConic D) (du : D ⊆ U)
    (oi : IsOpen I) (ci : f1IsConic I) {p : P} (hp : p ∈ B)
    {z : F1PhasePt} (hz : z ∈ D) (hi : f p z ∈ I) :
    ∃ (Γ : Set P) (Y : Set F1PhasePt),
      IsOpen Γ ∧ p ∈ Γ ∧ Γ ⊆ B ∧ IsOpen Y ∧ f1IsConic Y ∧ z ∈ Y ∧ Y ⊆ D ∧
      ∀ μ ∈ Γ, MapsTo (f μ) Y I :=
  rect B D I f ob od cd oi ci (edge.cont.mono (Set.prod_mono ba du))
    (fun μ hμ y hy => edge.homog μ (ba hμ) y (du hy)) p hp z hz hi

-- Transport at exactly the two chart readings. The inverse is chosen
-- before shrinking any of their angular domains.
set_option maxHeartbeats 1600000 in
private theorem pairTransport (pairs : T_9_12_quantized_module_pairs_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    (cover : Thm912QuantizedBetaCoverV1Projective Can β F N W)
    {c d : α} (u : Fin (N c)) (v : Fin (N d))
    {si sj : H1PassivePointV1 k} {qi rj : H3ModQ} {Bi Bj : Set (H1PassivePointV1 k)}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi (W c u).tgt)
    (J : Thm912MovingModuleChartV1Projective F d sj rj Bj (W d v).tgt)
    (s : H1PassivePointV1 k) (q r : H3ModQ)
    (hc : (s,q) ∈ F.base.rootCore c) (hd : (s,r) ∈ F.base.rootCore d)
    (hu : (s,q) ∈ thm912WindowDomainV1 (W c u) ∩ (I.Ω ×ˢ Metric.ball qi I.rV))
    (hv : (s,r) ∈ thm912WindowDomainV1 (W d v) ∩ (J.Ω ×ˢ Metric.ball rj J.rV))
    (same :
      let o := O s.1.1 s.1.2
      let σ := o.modPatch (F.base.rootAtlas.index c)
      let τ := o.modPatch (F.base.rootAtlas.index d)
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)) :
    ∃ Ω St Ss Rv, Thm912SkyModuleTransportV1Projective F (W c u) (W d v) I J s q r Ω St Ss Rv := by
  obtain ⟨hi,hσ,hy,_,_,pair⟩ := pairs cover s c u q hc hu.1
  obtain ⟨hr,hj,hτ,_,b,Ω₀,W₀,Z₀,B,P,Uo,V',R₀,ψ,old,hs₀,hq₀,hr₀,hw₀,hz₀,
    hBo,hBs,both,hx,hxj,regions,edge,readPair⟩ := pair d v r ⟨hd,hv.1,same⟩
  obtain ⟨⟨Rv,hRv⟩,useRv⟩ := readPair I J hu.2.1 hv.2.1 hu.2.2 hv.2.2
  obtain ⟨Ω,Ω',Vt,Vs,St,Ss,zt,ht,zs,hs,hΩ,hsΩ,sub₀,subB,subI,subJ,openT,
    subW,subT,openS,subZ,subS,rest⟩ :=
    useRv Rv hRv univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  have products : Ω' ×ˢ St ∈ 𝓝 (s,q) ∧ Ω' ×ˢ Ss ∈ 𝓝 (s,r) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ho,hm,_,ot,_,mt,_,os,_,ms,_⟩ := rest
    exact ⟨(ho.prod ot).mem_nhds ⟨hm,mt⟩,(ho.prod os).mem_nhds ⟨hm,ms⟩⟩
  exact ⟨Ω',St,Ss,Rv,products.1,products.2,hi,hσ,hy,hr,hj,hτ,b,Ω₀,W₀,Z₀,B,P,Uo,V',
    R₀,ψ,old,hs₀,hq₀,hr₀,hw₀,hz₀,hBo,hBs,both,hx,hxj,regions,edge,hRv,
    Ω,Vt,Vs,zt,ht,zs,hs,hΩ,hsΩ,sub₀,subB,subI,subJ,openT,subW.trans inter_subset_left,
    subT,openS,subZ.trans inter_subset_left,subS,rest⟩

-- Package just the part of a pointed double needed by the three
-- computations. The transition and all its jets use this same U.
set_option maxHeartbeats 1600000 in
private theorem readDouble (pairs : T_9_12_quantized_module_pairs_v1_projective_v1)
    (double : T_9_12_quantized_gauged_module_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    (cover : Thm912QuantizedBetaCoverV1Projective Can β F N W)
    {c d : α} (u : Fin (N c)) (v : Fin (N d))
    {si sj : H1PassivePointV1 k} {qi rj : H3ModQ} {Bi Bj : Set (H1PassivePointV1 k)}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi (W c u).tgt)
    (J : Thm912MovingModuleChartV1Projective F d sj rj Bj (W d v).tgt)
    (s : H1PassivePointV1 k) (q r : H3ModQ)
    (hc : (s,q) ∈ F.base.rootCore c) (hd : (s,r) ∈ F.base.rootCore d)
    (hu : (s,q) ∈ thm912WindowDomainV1 (W c u) ∩ (I.Ω ×ˢ Metric.ball qi I.rV))
    (hv : (s,r) ∈ thm912WindowDomainV1 (W d v) ∩ (J.Ω ×ˢ Metric.ball rj J.rV))
    (t : ℂ) (ht : t ≠ 0) :
    let P := H1PassiveParameterV1 (k+4)
    let pack := @thm912PackPointV1 k
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let Q₀ := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let w := W c u
    let wj := W d v
    let σ := (Q₀ s).modPatch i
    let τ := (Q₀ s).modPatch j
    let χ := h912OldAngleV1 σ τ
    let Φ := h912OldPhaseV1 Q i j
    let φ := h912OldOpV1 Q i j
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let η := h912RechartPhaseV1 (Ψ w) Φ (G wj)
    let third := fun (Δ : Set (H1PassivePointV1 k)) (V : Set H3ModQ)
        (ρ : H3ModQ → H3ModQ) (i j : ι)
        (w wj : Thm912QuantizedWindowV1 k ι)
        (I J : H1PassivePointV1 k → OpModSec → OpModSec)
        (a : P → F1ZSym → F1ZSym) (U : P → F1ZSym) (S : Set F1PhasePt) =>
      let act := fun z => h912RechartActV1 (Q₀ z) z.2 i (w.kQ (pack z))
      let actJ := fun z => h912RechartActV1 (Q₀ z) z.2 j (wj.kQ (pack z))
      let tr := fun z => (Q₀ z).tauMod z.2 i j
      let tr' := fun z b => act z (f1ZAdjoint 0 (U (pack z))) (tr z b)
      let F₀ : OpModSec → OpModSec := id
      ∀ Λ Y, IsOpen Λ → Λ ⊆ Δ → IsOpen Y → Y ⊆ V →
        let Zi := h1SymbolCone Y
        let Zj := h1SymbolCone (ρ '' Y)
        (∀ z ∈ Λ, OpModOvPair (Q₀ z) z.2 i j Zj Zi ∧
          h4IsOpModSemiOn S Zj Zi (actJ z) (act z) (a (pack z)) (tr' z) ∧
          ∀ d b, opModIsAnalytic d Zj b →
            opModEqOn Zi (F₀ (tr z b)) (act z (U (pack z)) (tr' z (F₀ b)))) ∧
        ∀ d (b : H1PassivePointV1 k → OpModSec),
          (∀ z ∈ Λ, opModIsAnalytic d Zj (b z)) →
          h4JointModuleFamilyV1 Λ (ρ '' Y) d (fun z => J z (b z)) →
          h4JointModuleFamilyV1 Λ Y d (fun z => I z (tr' z (b z))) ∧
          h4JointModuleFamilyV1 Λ Y d (fun z => I z (tr z (b z))) ∧
          h4JointModuleFamilyV1 Λ Y d (fun z => I z (act z (U (pack z)) (tr' z (b z)))) ∧
          ∀ (δ : ℤ) (n : ℕ) (y : H1PassivePointV1 k × H3ModPt), y ∈ Λ ×ˢ h3ConeDom Y →
            h5JetEq n y
              (fun x => I x.1 (tr x.1 (b x.1)) δ (x.2.1 0,x.2.1 1) x.2.2)
              (fun x => I x.1 (act x.1 (U (pack x.1)) (tr' x.1 (b x.1)))
                δ (x.2.1 0,x.2.1 1) x.2.2)
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    ∀ {Bt St Ut Vt Wt} {f g : P → F1PhasePt → F1PhasePt} {A R' : P → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bt St Ut Vt Wt f g A R' →
    ∀ z : F1PhasePt, G w (pack s) (f1ContactToPhase (thm912WindowRayV1 w s q) t) = z →
    pack s ∈ Bt → z ∈ Wt →
    (∀ᶠ y : P × F1PhasePt in 𝓝 (pack s,z), η y.1 y.2 = f y.1 y.2) →
    ∃ (Ω : Set P) (X J₀ S H N₀ : Set F1PhasePt) (U : P → F1ZSym)
      (Δ : Set (H1PassivePointV1 k)) (Y : Set H3ModQ),
      h912GaugedEdgeV1 Ω X J₀ S H N₀ (Ψ w) Φ (G wj) (Ψ wj) f
        w.kInv φ wj.kQ wj.kInv A U ∧
      pack s ∈ Ω ∧ z ∈ H ∧ IsOpen S ∧ f1IsConic S ∧ (∀ p ∈ Ω, MapsTo (f p) H S) ∧
      IsOpen Δ ∧ s ∈ Δ ∧ IsOpen Y ∧ q ∈ Y ∧ third Δ Y χ i j w wj I.iso J.iso A U S := by
  intro P pack π Q Q₀ i j w wj σ τ χ Φ φ G Ψ η third same Bt St Ut Vt Wt f g A R' h z ez pb zh ef
  obtain ⟨Λ,Wi,Wj,Rv,sky⟩ := pairTransport pairs cover u v I J s q r hc hd hu hv same
  subst z
  obtain ⟨H,sub,oh,mem⟩ := mem_nhds_iff.mp ef
  obtain ⟨Ω,X,J₀,N₀,D₀,T,Δ,Y,M,Z,hs⟩ :=
    double cover s c u q d v r hc hu.1 hd hv.1 same I J sky h t ht pb zh H oh mem
      (fun _ hy => sub hy)
  have dom := hs.2.2.2.2.2.2.2.2
  have sets := dom.2.2.2.2
  refine ⟨Ω,X,J₀,N₀ ∩ St,D₀,N₀,T,Δ,Y,dom.2.2.1,hs.2.2.1,hs.2.2.2.2.2.2.1,
    dom.1,dom.2.1,fun p hp => (dom.2.2.2.1 p hp).2,sets.1,sets.2.1,
    sets.2.2.2.2.1,sets.2.2.2.2.2.1,?_⟩
  intro Λ' V' oΛ ld ov vy Zi Zj
  have sm := sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Λ' V' oΛ ld ov vy
  refine ⟨?_,sm.2.1⟩
  intro p hp
  have fibre := sm.1 p hp
  have action := fibre.2.2.2.2.2.2.2.2.2
  exact ⟨fibre.1,action.1,fun l v hv => (action.2.1 l v hv).1⟩

-- On matched subcones the image under the old j quantizer is a
-- genuine input for the inner comparison. This also gives the first
-- equation on the whole pointed source, without assuming an extra
-- old-side projection for the gauges of the doubles.
private lemma firstLaw (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {B Ω Γ : Set P} {X J M Z N X' J' S H N' D I : Set F1PhasePt}
    {Ψi Φ Gj Ψj f : P → F1PhasePt → F1PhasePt}
    {ki φ Aj kj a : P → F1ZSym → F1ZSym} {U : P → F1ZSym}
    (edge : h912RechartedEdgeV1 Ω X J M Z N Ψi Φ Gj Ψj ki φ Aj kj)
    (gauge : h912GaugedEdgeV1 Γ X' J' S H N' Ψi Φ Gj Ψj f ki φ Aj kj a U)
    (bo : B ⊆ Ω) (bg : B ⊆ Γ) (od : IsOpen D) (cd : f1IsConic D)
    (dz : D ⊆ Z) (dh : D ⊆ H) (inn : I ⊆ N) (ins : I ⊆ S)
    (eq : ∀ p ∈ B, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (f p) D) :
    ∃ W : Set F1PhasePt, IsOpen W ∧ f1IsConic W ∧
      (∀ p ∈ B, MapsTo (fun z => Φ p (Ψi p z)) D W ∧ MapsTo (Ψj p) I W) ∧
      (∀ p ∈ B, g5IsNormalizedUnitary D (U p)) ∧
      ∀ Δ T V Y, IsOpen Δ → Δ ⊆ B → IsOpen T → f1IsConic T → T ⊆ D →
        IsOpen V → f1IsConic V → V ⊆ I → IsOpen Y → f1IsConic Y → Y ⊆ W →
        (∀ p ∈ Δ, MapsTo (f p) T V) → (∀ p ∈ Δ, MapsTo (Ψj p) V Y) →
        ∀ d R, f4FamilyIsAnalytic d Δ Y R →
          h912SymbolEquationV1 d Δ T (fun p => ki p (φ p (R p)))
            (fun p => g5Ad (U p) d (a p (kj p (R p)))) := by
  refine ⟨X,edge.left.srcOpen,edge.left.srcConic,fun p hp =>
    ⟨(edge.left.maps p (bo hp)).mono_left dz,(edge.outJ.maps p (bo hp)).mono_left inn⟩,
    fun p hp => tools.1.1 H D _ od cd dh (gauge.normalized p (bg hp)),?_⟩
  intro Δ T V Y oΔ db ot ct td ov cv vi oy cy yx send back d R hr
  have forward : ∀ p ∈ Δ, MapsTo (fun z => Φ p (Ψi p z)) T Y := by
    intro p hp z hz
    have e := (congrArg (Ψj p) (eq p (db hp) (td hz))).symm.trans
      (edge.phaseEq p (bo (db hp)) z (dz (td hz)))
    exact (congrArg (fun v => v ∈ Y) e).mp (back p hp (send p hp hz))
  have h₁ := edge.families Δ Y T oΔ (db.trans bo) oy cy yx ot ct (td.trans dz) forward d R hr
  have hR := edge.outJ.transport Δ Y V oΔ (db.trans bo) oy cy yx ov cv (vi.trans inn) back d R hr
  have h₂ := gauge.inner.families Δ V T oΔ (db.trans bg) ov cv (vi.trans ins)
    ot ct (td.trans dh) send d _ hR
  refine ⟨fun p hp c q hq => (h₁.1 p hp c q hq).trans (h₂.1 p hp c q hq),
    h₁.2.1,h₂.2.2.1,?_⟩
  intro c n y hy
  have a₁ := h₁.2.2.2 c n y hy
  have a₂ := h₂.2.2.2 c n y hy
  exact ⟨a₁.1,a₂.2.1,fun j hj => (a₁.2.2 j hj).trans (a₂.2.2 j hj)⟩

private lemma angleMap {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {Y V : Set H3ModQ}
    (pair : OpModOvPair O x i j (h1SymbolCone V) (h1SymbolCone Y)) :
    MapsTo (h912OldAngleV1 (O.modPatch i) (O.modPatch j)) Y V := by
  intro y hy
  have ey : (![y 0, y 1] : H3ModQ) = y := by
    funext n
    match n with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => rfl
  exact (pair.2.2.2.2.2.2 ((y 0,y 1),1) ⟨ey.symm ▸ hy,one_ne_zero⟩).1

set_option maxHeartbeats 4200000 in
/-- The three double readings fix the units and the actual transitions.
Use the quantized triangle to retain the old source, its two images and
the composition of the independent phases. Apply normalized descent on
the intersection with the doubles, with the double units themselves.
Use precisely those units in both slots of the module triangle. -/
theorem S_9_12_simultaneous_comparison_v1_projective_v1_v2
    (coarse : T_9_12_quantized_gauged_triangle_v1_projective_v1)
    (double : T_9_12_quantized_gauged_module_v1_projective_v1)
    (moduleTri : T_9_12_quantized_gauged_module_triangle_v1_projective_v1)
    (pairs : T_9_12_quantized_module_pairs_v1_projective_v1)
    (overlap : T_9_12_quantized_module_overlap_v1_projective_v1)
    (triangle : T_9_12_gauged_triangle_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_9_12_simultaneous_comparison_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F n W cover
    s c u q P π Q p₀ A idx i w σ y Φ φ G Ψ root hc hu
    d v r hd j wj t ht x xj parent e v' r' he l wl xl ξ χ η z₀ zj zl Cs pack Q₀ χij χjl χil
    si sj sl qi qj ql Bi Bj Bl I J K sI qi' sJ qj' sK ql'
    A₁ A₂ A₃ S₁ D₁ V₁ W₁ S₂ D₂ V₂ W₂ S₃ D₃ V₃ W₃
    f h m f' h' m' a' b' g' R₁ R₂ R₃ t₁ t₂ t₃ pa₁ pa₂ pa₃ zw₁ zw₂ zw₃ ef eh em third gauge
  have base := coarse cover s c u q hc hu d v r hd t ht parent e v' r' he
  have eqy := base.2.2.1
  have xi : x ∈ w.inv := base.2.2.2.1
  have center := base.2.2.2.2.2.2.2
  have fj : f p₀ z₀ = zj := ef.self_of_nhds.symm.trans center.1
  have hl' : h p₀ zj = zl := eh.self_of_nhds.symm.trans center.2.1
  have ml : m p₀ z₀ = zl := em.self_of_nhds.symm.trans center.2.2.1
  have same : P1P1Same (A.modPatch j).1 (A.modPatch j).2 (r 0,r 1)
      (A.modPatch l).1 (A.modPatch l).2 (r' 0,r' 1) :=
    ⟨commonRuling hd.2.2.1 he.2.2.1,commonRuling hd.2.2.2 he.2.2.2⟩
  -- Read the j scale from the original ij transition, without resetting
  -- its momentum to one. This is the actual j input, including the sign.
  obtain ⟨er,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ :=
    overlap cover s c u q d v r hc hu hd.1 hd.2.1 hd.2.2 t ht
  have fib := ov.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have phase := (fib s ov.2.1).2.2.2.2.2.1
  obtain ⟨_,tj,exj,_⟩ := phase q ov.2.2.1 t ht
  rw [er] at exj
  have ei : G w (pack s) (f1ContactToPhase (thm912WindowRayV1 w s q) t) = z₀ := by
    rw [eqy]
  have ej : G wj (pack s) (f1ContactToPhase (thm912WindowRayV1 wj s r)
      ((A.cY i j (thm912WindowRayV1 w s q))⁻¹ * t)) = zj := by
    rw [← exj,eqy]
  obtain ⟨B₁,X₁',J₁',S₁',H₁,N₁',U₁,Δ₁,Y₁,g₁,pb₁,zh₁,os₁,cs₁,ms₁,od₁,sd₁,oy₁,qy₁,third₁⟩ :=
    readDouble pairs double cover u v I J s q r hc hd.1 ⟨hu,sI,qi'⟩
      ⟨hd.2.1,sJ,qj'⟩ t ht hd.2.2 t₁ z₀ ei pa₁ zw₁ ef
  obtain ⟨B₂,X₂',J₂',S₂',H₂,N₂',U₂,Δ₂,Y₂,g₂,pb₂,zh₂,os₂,cs₂,ms₂,od₂,sd₂,oy₂,ry₂,third₂⟩ :=
    readDouble pairs double cover v v' J K s r r' hd.1 he.1 ⟨hd.2.1,sJ,qj'⟩
      ⟨he.2.1,sK,ql'⟩ _ tj same t₂ zj ej pa₂ zw₂ eh
  obtain ⟨B₃,X₃',J₃',S₃',H₃,N₃',U₃,Δ₃,Y₃,g₃,pb₃,zh₃,os₃,cs₃,ms₃,od₃,sd₃,oy₃,qy₃,third₃⟩ :=
    readDouble pairs double cover u v' I K s q r' hc he.1 ⟨hu,sI,qi'⟩
      ⟨he.2.1,sK,ql'⟩ t ht he.2.2 t₃ z₀ ei pa₃ zw₃ em
  refine ⟨U₁,U₂,U₃,S₁',S₂',S₃',⟨_,_,_,_,_,g₁,pb₁,zh₁⟩,
    ⟨_,_,_,_,_,g₂,pb₂,zh₂⟩,⟨_,_,_,_,_,g₃,pb₃,zh₃⟩,?_⟩
  intro B₀ D₀ L₀ Ct ob₀ pb₀ od₀ cd₀ zd₀ ol₀ cl₀ zl₀ unit law
  -- Keep only the pointed geometry of the coarse comparison. Its units
  -- need not have the same totalizations as the three double units.
  obtain ⟨Ω,Ω₂,Ω₃,X,J₀,M,Z,N,T,X₂,J₂,M₂,Z₂,N₂,X₃,J₃,M₃,Z₃,N₃,orig,tri,ij,jl,il,go⟩ :=
    center.2.2.2
  obtain ⟨C₁,C₂,C₃,G₁,G₂,G₃,_,_,_,ready⟩ :=
    go t₁ t₂ t₃ pa₁ pa₂ pa₃ zw₁ zw₂ zw₃ ef eh em
  have subs := ready.2.2.2.2.2.2.2.2.2
  have doTri := subs.2.2.2.2.2.2
  obtain ⟨A₀,D₄,I₄,L₄,Y₄,co⟩ :=
    doTri B₀ D₀ L₀ Ct ob₀ pb₀ od₀ cd₀ zd₀ ol₀ cl₀ zl₀ unit law
  have cB := co.2.2.2
  have cD := cB.2.2.2.2.2.2
  have cI := cD.2.2.2.2.2.2.2.2
  have cL := cI.2.2.2.2.2.2
  have cMaps := cL.2.2.2.2.2.2.2.1
  have cY := cL.2.2.2.2.2.2.2.2
  let A₄ := ((A₀ ∩ B₁) ∩ B₂) ∩ B₃
  let U₄ := (D₄ ∩ H₁) ∩ H₃
  let V₄ := (I₄ ∩ S₁') ∩ H₂
  let L' := (L₄ ∩ S₂') ∩ S₃'
  have oa : IsOpen A₄ :=
    ((co.1.inter g₁.symbol.1.1).inter g₂.symbol.1.1).inter g₃.symbol.1.1
  have pa : p₀ ∈ A₄ := ⟨⟨⟨co.2.1,pb₁⟩,pb₂⟩,pb₃⟩
  have ou : IsOpen U₄ := (cD.1.inter g₁.symbol.1.2.1).inter g₃.symbol.1.2.1
  have cu : f1IsConic U₄ := qgt912_inter
    (qgt912_inter cD.2.1 g₁.symbol.1.2.2.1) g₃.symbol.1.2.2.1
  have zu : z₀ ∈ U₄ := ⟨⟨cD.2.2.1,zh₁⟩,zh₃⟩
  have ov₄ : IsOpen V₄ := (cI.1.inter os₁).inter g₂.symbol.1.2.1
  have cv : f1IsConic V₄ := qgt912_inter (qgt912_inter cI.2.1 cs₁) g₂.symbol.1.2.2.1
  have zv : zj ∈ V₄ := ⟨⟨cI.2.2.1,fj ▸ ms₁ _ pb₁ zh₁⟩,zh₂⟩
  have ol : IsOpen L' := (cL.1.inter os₂).inter os₃
  have cl : f1IsConic L' := qgt912_inter (qgt912_inter cL.2.1 cs₂) cs₃
  have zl' : zl ∈ L' := ⟨⟨cL.2.2.1,hl' ▸ ms₂ _ pb₂ zh₂⟩,ml ▸ ms₃ _ pb₃ zh₃⟩
  have aa : A₄ ⊆ A₀ := fun _ hp => hp.1.1.1
  have ud : U₄ ⊆ D₄ := fun _ hp => hp.1.1
  have vi : V₄ ⊆ I₄ := fun _ hp => hp.1.1
  have ll : L' ⊆ L₄ := fun _ hp => hp.1.1
  have ab₀ := aa.trans co.2.2.1
  have ab₁ : A₄ ⊆ B₁ := fun _ hp => hp.1.1.2
  have ab₂ : A₄ ⊆ B₂ := fun _ hp => hp.1.2
  have ab₃ : A₄ ⊆ B₃ := fun _ hp => hp.2
  have aΩ := aa.trans (cB.1.trans subs.1)
  have aΩ₂ := aa.trans (cB.2.1.trans subs.2.1)
  have aΩ₃ := aa.trans (cB.2.2.1.trans subs.2.2.1)
  have aa₁ := aa.trans cB.2.2.2.1
  have aa₂ := aa.trans cB.2.2.2.2.1
  have aa₃ := aa.trans cB.2.2.2.2.2.1
  have ud₀ := ud.trans cD.2.2.2.1
  have uz := ud.trans (cD.2.2.2.2.1.trans subs.2.2.2.1)
  have uz₃ := ud.trans (cD.2.2.2.2.2.1.trans subs.2.2.2.2.2.1)
  have ud₁ := ud.trans cD.2.2.2.2.2.2.1
  have ud₃ := ud.trans cD.2.2.2.2.2.2.2.1
  have vn := vi.trans cI.2.2.2.1
  have vz := vi.trans (cI.2.2.2.2.1.trans subs.2.2.2.2.1)
  have vd := vi.trans cI.2.2.2.2.2.1
  have ll₀ := ll.trans cL.2.2.2.1
  have ln₂ := ll.trans cL.2.2.2.2.2.1
  have ln₃ := ll.trans cL.2.2.2.2.2.2.1
  have compare := triangle (Ct := Ct) tri g₁ g₂ g₃ t₁.fwd t₂.fwd t₃.fwd
    A₄ U₄ V₄ L' oa ou cu ov₄ cv ol cl aΩ ab₁ ab₂ ab₃ aa₁ aa₂ aa₃
    uz (fun _ hq => hq.1.2) inter_subset_right ud₁ ud₃
    (fun _ hq => hq.1.2) inter_subset_right (vn.trans inter_subset_right) vd
    (ll.trans cL.2.2.2.2.1) (fun _ hq => hq.1.2) inter_subset_right
    (ln₂.trans inter_subset_right) (ln₃.trans inter_subset_right)
    (fun p hp z hz =>
      ⟨(cMaps p (aa hp)).2.2.2.2.2.2 z (ud hz),(cMaps p (aa hp)).2.2.2.2.2.1 (ud hz)⟩)
    (fun p hp => tools.1.1 D₀ U₄ (Ct p) ou cu ud₀ (unit p (ab₀ hp)))
    (fun p hp V Y ov cv vl oy cy yd =>
      law p (ab₀ hp) V Y ov cv (vl.trans ll₀) oy cy (yd.trans ud₀))
    p₀ pa z₀ zu (fj.symm ▸ zv) (ml.symm ▸ zl')
  obtain ⟨⟨Γ,D',N',pΓ,zd,fn,oΓ,ga,od,cd,du,on',cn,nv,maps⟩,all⟩ := compare
  -- Pull the common output cone back into an old product through x.
  have hi := cover.valid c u
  have inner := (hi.atPoint s q hu).inner
  obtain ⟨B,Y,ob,pb,bg,oy,cy,xy,yu,send⟩ := qgt912_rect rect hi.edge.fwd
    (oΓ.inter hi.edge.fwd.paramOpen) inter_subset_right
    (cY.1.inter hi.edge.innerOpen) (qgt912_inter cY.2.1 hi.edge.innerConic)
    (inter_subset_right.trans hi.edge.innerSub) od cd
    (p := p₀) ⟨pΓ,inner⟩ (z := x) ⟨cY.2.2.1,xi⟩ zd
  have bΓ := bg.trans inter_subset_left
  have ba := bΓ.trans ga
  have bd := ba.trans aa
  have xy₄ := yu.trans inter_subset_left
  have dh₁ : D' ⊆ H₁ := fun _ hq => (du hq).1.2
  have dh₃ : D' ⊆ H₃ := du.trans inter_subset_right
  have nh₂ : N' ⊆ H₂ := nv.trans inter_subset_right
  have ns₁ : N' ⊆ S₁' := fun _ hq => (nv hq).1.2
  have ns := nv.trans (vn.trans inter_subset_right)
  have dn := du.trans ud₀
  have zn : zj ∈ N' := fj ▸ fn
  have ech (p) (hp : p ∈ B) : EqOn (χ p) (f p) D' :=
    ((cMaps _ (bd hp)).2.2.2.1).mono (du.trans ud)
  have eη (p) (hp : p ∈ B) : EqOn (η p) (h p) N' :=
    ((cMaps _ (bd hp)).2.2.2.2.1).mono (nv.trans vi)
  have eξ (p) (hp : p ∈ B) : EqOn (ξ p) (m p) D' :=
    ((cMaps _ (bd hp)).2.2.2.2.2.1).mono (du.trans ud)
  refine ⟨B,D',N',L',Y,?_⟩
  intro first R' X' Y'
  have second (Δ H) (oΔ : IsOpen Δ) (db : Δ ⊆ B) (oh : IsOpen H) (ch : f1IsConic H)
      (hd' : H ⊆ D') :=
    (all Δ H N' ⟨oΔ,db.trans ba,oh,ch,hd'.trans du,on',cn,nv,fun p hp =>
      ⟨(maps p (bΓ (db hp))).1.mono_left hd',(maps p (bΓ (db hp))).2.1,
       (maps p (bΓ (db hp))).2.2.mono_left hd'⟩⟩).2
  refine ⟨ob,pb,ba.trans ab₀,ba.trans aa₁,ba.trans aa₂,ba.trans aa₃,
    od,cd,zd,dn,du.trans ud₁,du.trans ud₃,on',cn,zn,ns₁,ns,nv.trans vd,
    ol,cl,zl',ll₀,fun _ hz => hz.1.2,inter_subset_right,ln₂.trans inter_subset_right,
    ln₃.trans inter_subset_right,?_,oy,cy,xy,?_,?_,?_,?_,second,?_⟩
  · intro p hp
    have e₀ := maps p (bΓ hp)
    exact ⟨e₀.1,e₀.2.1,e₀.2.2,ech p hp,eη p hp,eξ p hp,
      fun z hz => (cMaps p (bd hp)).2.2.2.2.2.2 z (ud (du hz))⟩
  · intro p hp
    refine ⟨xy₄.trans (cY.2.2.2.1.trans (orig.triple p (aΩ (ba hp)))),?_⟩
    intro z hz
    have old := cY.2.2.2.2.1 p (bd hp) z (xy₄ hz)
    have fwd := maps p (bΓ hp)
    have zD := send p hp hz
    have e₁ := old.2.2.2.1
    have e₂ := old.2.2.2.2.1
    exact ⟨zD,(congrArg (fun v => v ∈ N') e₁).mp (fwd.1 zD),
      (congrArg (fun v => v ∈ L') e₂).mp (fwd.2.2 zD),old.2.2.2⟩
  · exact firstLaw tools ij g₁ (ba.trans aΩ) (ba.trans ab₁) od cd (du.trans uz) dh₁
      (nv.trans (vn.trans inter_subset_left)) ns₁ ech
  · exact firstLaw tools jl g₂ (ba.trans aΩ₂) (ba.trans ab₂) on' cn (nv.trans vz) nh₂
      (ln₂.trans inter_subset_left) (fun _ hz => hz.1.2) eη
  · exact firstLaw tools il g₃ (ba.trans aΩ₃) (ba.trans ab₃) od cd (du.trans uz₃) dh₃
      (ln₃.trans inter_subset_left) inter_subset_right eξ
  intro act actJ tr tij tjl til Vi vi' Vj vj' Vl vl'
  have finalTri := moduleTri cover s c u q hc hu d v r hd t ht parent e v' r' he
    I J K sI qi' sJ qj' sK ql' f h m a' b' g' U₁ U₂ U₃ U₁ U₂ U₃ Ct B D' N'
    t₁.fwd ob pb (ba.trans aa₁) od cd zd (du.trans ud₁) on' cn zn ns
    (fun p hp => ⟨ech p hp,tools.1.1 D₀ D' _ od cd dn (unit p (ab₀ (ba hp))),
      (second B D' ob Subset.rfl od cd Subset.rfl).1.1 p hp⟩)
    ⟨⟨_,_,_,_,_,_,g₁,ba.trans ab₁,dh₁⟩,⟨_,_,_,_,_,_,g₁,pb₁,zh₁,os₁,cs₁,ms₁⟩⟩
    ⟨⟨_,_,_,_,_,_,g₂,ba.trans ab₂,nh₂⟩,⟨_,_,_,_,_,_,g₂,pb₂,zh₂,os₂,cs₂,ms₂⟩⟩
    ⟨⟨_,_,_,_,_,_,g₃,ba.trans ab₃,dh₃⟩,⟨_,_,_,_,_,_,g₃,pb₃,zh₃,os₃,cs₃,ms₃⟩⟩
    ⟨Δ₁,Y₁,od₁,sd₁,oy₁,qy₁,fun Λ X oΛ ld ox xy =>
      let h₁ := third₁ Λ X oΛ ld ox xy
      ⟨fun z hz => (h₁.1 z hz).1.1,fun d v hv hj => (h₁.2 d v hv hj).1⟩⟩
    ⟨Δ₂,Y₂,od₂,sd₂,oy₂,ry₂,fun Λ X oΛ ld ox xy =>
      let h₂ := third₂ Λ X oΛ ld ox xy
      ⟨fun z hz => (h₂.1 z hz).1.1,fun d v hv hj => (h₂.2 d v hv hj).1⟩⟩
  obtain ⟨Δ₀,Yi,Yj,Yl,D'',N'',face⟩ :=
    finalTri _ (inter_mem vi' (inter_mem (oy₁.mem_nhds qy₁) (oy₃.mem_nhds qy₃)))
      _ (inter_mem vj' (oy₂.mem_nhds ry₂)) Vl vl'
  have fi := face.2.2.2.2.2.2.2
  have fj' := fi.2.2.2.2.2
  have fl := fj'.2.2.2.2.2
  have images := fl.2.2.2.2.2
  have cones := images.2.2
  have laws := cones.2.2.2.2.2.2.2.2
  let Δ := ((Δ₀ ∩ Δ₁) ∩ Δ₂) ∩ Δ₃
  have oΔ : IsOpen Δ := ((face.1.inter od₁).inter od₂).inter od₃
  have sd : s ∈ Δ := ⟨⟨⟨face.2.1,sd₁⟩,sd₂⟩,sd₃⟩
  have d₀ : Δ ⊆ Δ₀ := fun _ hp => hp.1.1.1
  have d₁ : Δ ⊆ Δ₁ := fun _ hp => hp.1.1.2
  have d₂ : Δ ⊆ Δ₂ := fun _ hp => hp.1.2
  have d₃ : Δ ⊆ Δ₃ := inter_subset_right
  have i₁ : Yi ⊆ Y₁ := fun _ hy => (fi.2.2.1 hy).2.1
  have i₃ : Yi ⊆ Y₃ := fun _ hy => (fi.2.2.1 hy).2.2
  have j₂ : Yj ⊆ Y₂ := fun _ hy => (fj'.2.2.1 hy).2
  have direct : MapsTo χil Yi Yl := angleMap (laws.1 s face.2.1).2.2.2.2.2.2.1
  refine ⟨Δ,Yi,Yj,Yl,D'',N'',?_⟩
  intro Zi Zj Zl
  refine ⟨oΔ,sd,d₀.trans face.2.2.1,face.2.2.2.1.mono_left d₀,
    d₀.trans face.2.2.2.2.1,d₀.trans face.2.2.2.2.2.1,d₀.trans face.2.2.2.2.2.2.1,
    fi.1,fi.2.1,fi.2.2.1.trans inter_subset_left,fi.2.2.2.1,
    (prod_mono d₀ Subset.rfl).trans fi.2.2.2.2.1,
    fj'.1,fj'.2.1,fj'.2.2.1.trans inter_subset_left,fj'.2.2.2.1,
    (prod_mono d₀ Subset.rfl).trans fj'.2.2.2.2.1,
    fl.1,fl.2.1,fl.2.2.1,fl.2.2.2.1,(prod_mono d₀ Subset.rfl).trans fl.2.2.2.2.1,
    images.1,images.2.1,direct,
    fun Λ Y oΛ ld oy yi => third₁ Λ Y oΛ (ld.trans d₁) oy (yi.trans i₁),
    fun Λ Y oΛ ld oy yj => third₂ Λ Y oΛ (ld.trans d₂) oy (yj.trans j₂),
    fun Λ Y oΛ ld oy yi => third₃ Λ Y oΛ (ld.trans d₃) oy (yi.trans i₃),
    cones.1,cones.2.1,cones.2.2.1,cones.2.2.2.1,
    cones.2.2.2.2.1,cones.2.2.2.2.2.1,cones.2.2.2.2.2.2.1,cones.2.2.2.2.2.2.2.1,
    ?_,fun Λ oΛ ld => laws.2 Λ oΛ (ld.trans d₀)⟩
  intro z hz p
  have h₀ := laws.1 z (d₀ hz)
  have h₁ := h₀.2.2.2.2
  exact ⟨h₀.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2.1,h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,
    h₁.2.2.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
