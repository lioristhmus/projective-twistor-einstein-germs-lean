module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_source_sectors_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_vertex_germs_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_native_chart_selection_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_native_contact_quantization_v6
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards


open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private def given7 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    (
      Q 0 = s.sky ∧
      (∀ᶠ ρ in 𝓝 (0 : D), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
        (s.c ρ) (fun x => Q (ρ,x))) ∧
      (∀ᶠ t in 𝓝 (0 : D × MPt), t.1 ∈ s.V ∧
        IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
        (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
            (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
              (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
          (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
          (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
            ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
          ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
          ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
            (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
            (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
              ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
            ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
              (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
              (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
                ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
              Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
              ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
          s.HolAt Q a b t z i ∧
          let f := fun p : (D × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
          let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
          let derivFamily := fderiv ℂ (fun p : (D × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
          Function.Surjective d ∧ Function.Surjective derivFamily ∧
          Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
          Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
      let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
      (∀ᶠ t in 𝓝 (0 : (D × MPt) × MPt),
        (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
          (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set D) (L : D → ℂ) (S : D → RawCentralContactSeed ι)
      (A : ∀ b, H3InitialSimpleV4 (S b))
      (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O₀ := fun b => { J b with tau := lift b }
    let O := fun b => O₀ (Ω.indicator id b)
    ∀ (P : Set (D × MPt)), IsOpen P → 0 ∈ P → (∀ p ∈ P, p.1 ∈ Ω) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ b, (b,(0 : MPt)) ∈ P → IsH3PointAlgebroidV4 (L b) (O b)) →
      let Native := fun (i : ι) (dom : Set ((D × MPt) × H3ModQ))
          (straight straightInv : (D × MPt) → F1ZSym → F1ZSym) =>
        ∃ (b : D) (q₀ : H3ModQ) (Ω_in : Set (D × MPt)) (U_parent : Set F1PhasePt)
          (Ω' : Set ((D × MPt))) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
          (phi_st phiInv_st : (D × MPt) → F1PhasePt → F1PhasePt),
        let p₀ := (b,(0 : MPt))
        let σ₀ := (O b).modPatch i
        IsOpen Ω_in ∧ Ω_in ⊆ P ∧ IsOpen U_parent ∧ f1IsConic U_parent ∧
        (∀ p ∈ Ω_in, U_parent ⊆ (O p.1).UOp i) ∧
        let V_mod := Metric.ball q₀ rV
        let T_mod := h3Tube V_mod rZ rTh
        dom = Ω' ×ˢ V_mod ∧ IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
        (∀ p ∈ Ω', (O p.1).modPatch i = σ₀) ∧
        0 < rV ∧ (∀ p ∈ Ω', ∀ q ∈ V_mod,
          AtlasInChart (O p.1).OY ((O p.1).Q p.2 σ₀.1 σ₀.2 (q 0,q 1)) i) ∧
        0 < rZ ∧ 0 < rTh ∧
        (∀ p ∈ Ω', U_src ⊆ (O p.1).UOp i) ∧
        IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
        IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
        AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
        AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
        (∀ p ∈ Ω',
          let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T_mod
          Set.MapsTo (phi_st p) T_mod U_rev ∧
          (∀ pt ∈ T_mod, phiInv_st p (phi_st p pt) = pt) ∧
          (∀ z ∈ U_rev, phi_st p (phiInv_st p z) = z) ∧
          (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 →
            phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
          (∀ z ∈ U_rev, ∀ c' : ℂ, c' ≠ 0 →
            phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
          (∀ pt ∈ T_mod, ∀ v : F1PhasePt,
            ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a =
              ∑ a : Fin 3, pt.2 a * v.1 a) ∧
          (∀ pt ∈ T_mod ∩ h3Lambda0Set,
            let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
            ∃ t' : ℂ, t' ≠ 0 ∧
              phi_st p pt = f1ContactToPhase
                (atlasCoord (O p.1).phiY
                  ((O p.1).Q p.2 ((O p.1).modPatch i).1 ((O p.1).modPatch i).2 q2) i) t') ∧
          f1IsSheafLocalOpMap ((O p.1).UOp i) T_mod (straight p) (phi_st p) ∧
          f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
          (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
            ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
            ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
        (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : (D × MPt) → F1ZSym),
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ B, V_src ⊆ (O p.1).UOp i) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
          (∀ p ∈ B, Set.MapsTo (phi_st p) V_tgt V_src) →
          f4FamilyIsAnalytic m B V_src P →
          f4FamilyIsAnalytic m B V_tgt (fun p => straight p (P p))) ∧
        (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : (D × MPt) → F1ZSym),
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          (∀ p ∈ B, Set.MapsTo (phiInv_st p) V_rev V_tgt) →
          f4FamilyIsAnalytic m B V_tgt Q →
          f4FamilyIsAnalytic m B V_rev (fun p => straightInv p (Q p)))
        ∧ ∃ (F G : (D × MPt) → P9Pt → P9Pt) (c d : (D × MPt) → P9Pt → ℂ),
          let contact := fun (A H : (D × MPt) → P9Pt → P9Pt) (m : (D × MPt) → P9Pt → ℂ)
              (p : D × MPt) (y : P9Pt) =>
            (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,y),
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => A z.1 z.2) t ∧
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => m z.1 z.2) t ∧
              m t.1 t.2 ≠ 0 ∧ H t.1 (A t.1 t.2) = t.2 ∧
              ∀ v, p81ContactForm (A t.1 t.2) (fderiv ℂ (A t.1) t.2 v) =
                m t.1 t.2 * p81ContactForm t.2 v) ∧
            (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,A p y),
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => H z.1 z.2) t ∧ A t.1 (H t.1 t.2) = t.2)
          (∀ p, phi_st p = f1ContactSymplect (F p) (c p) ∧
            phiInv_st p = f1ContactSymplect (G p) (d p) ∧ ∀ y, d p y = (c p (G p y))⁻¹) ∧
          ∀ p ∈ Ω',
            (∀ z ∈ T_mod, contact F G c p (f1PhaseToContact z)) ∧
            (∀ z ∈ U_rev, contact G F d p (f1PhaseToContact z))
      ∃ V : Set D, IsOpen V ∧ 0 ∈ V ∧
        ∃ (γ : Type) (lab : γ → ι) (dom : γ → Set ((D × MPt) × H3ModQ))
          (up down : γ → (D × MPt) → F1ZSym → F1ZSym),
          (∀ j, Native (lab j) (dom j) (up j) (down j)) ∧ (∀ j, IsOpen (dom j)) ∧
          ∀ b ∈ V, ∀ i, ∀ u : H3ModQ, ((u 0,u 1), (1 : ℂ)) ∈ (O b).modDom 0 i →
            ∃ j, lab j = i ∧ ((b,0),u) ∈ dom j



open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


private theorem part7
    (native : T_h_3_prescribed_native_contact_quantization_v6)
    (sectors : T_h_3_joint_source_sectors_v5) :
    given7 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift oΩ zΩ sub eq val J O₀ O P op zp pin loc pt Native
  have same : ∀ b ∈ Ω, O b = O₀ b := by
    intro b hb
    exact congrArg O₀ (Set.indicator_of_mem hb id)
  have zero : ∀ᶠ b in 𝓝 (0 : D), (b,(0 : MPt)) ∈ P :=
    (show ContinuousAt (fun b : D => (b,(0 : MPt))) 0 by fun_prop).eventually (op.mem_nhds zp)
  have straightening := native s Q L O geom (by
    filter_upwards [zero] with b hb
    have h := pin _ hb
    refine ⟨pt b hb,?_,?_,?_,?_,?_,fun i => loc i b h⟩
    · rw [same b h]; exact (eq b h).2.1
    · rw [same b h]; exact (eq b h).2.2.1
    · rw [same b h]; exact (eq b h).2.2.2.1
    · rw [same b h]; exact (eq b h).2.2.2.2.1
    · rw [same b h]; rfl)
  obtain ⟨V,subV,oV,zV⟩ := mem_nhds_iff.mp (zero.and straightening)
  let γ := {a : D × ι × H3ModQ // a.1 ∈ V ∧
    ((a.2.2 0,a.2.2 1),(1 : ℂ)) ∈ (O a.1).modDom 0 a.2.1}
  let lab : γ → ι := fun a => a.val.2.1
  have obtainParent : ∀ a : γ,
      ∃ (dom : Set ((D × MPt) × H3ModQ)) (up down : (D × MPt) → F1ZSym → F1ZSym),
        Native (lab a) dom up down ∧ IsOpen dom ∧
        ((a.val.1,(0 : MPt)),a.val.2.2) ∈ dom := by
    intro a
    let b := a.val.1
    let i := lab a
    let u := a.val.2.2
    let σ := (O b).modPatch i
    let y := (O b).Q 0 σ.1 σ.2 (u 0,u 1)
    have h := subV a.property.1
    have hb : b ∈ Ω := pin _ h.1
    have mem : ((u 0,u 1),(1 : ℂ)) ∈ (O b).modDom 0 i := a.property.2
    have hy : AtlasInChart (O b).OY y i := mem.2
    have hy' : AtlasInChart (s.O b) y i := by
      have hh : (O b).OY = s.O b := by rw [same b hb]; exact (eq b hb).2.1
      rwa [← hh]
    obtain ⟨Δ,X,od,hd,sd,ox,cx,_,q,all⟩ := sectors s Ω S A oΩ sub
      (fun v hv => ⟨(eq v hv).2.1,(eq v hv).2.2.1,(val v hv).1⟩)
      b hb y i i i i hy' hy' hy' hy'
    let W := P ∩ Prod.fst ⁻¹' Δ
    have ow : IsOpen W := op.inter (od.preimage continuous_fst)
    have ok : ∀ p ∈ W, X ⊆ (O p.1).UOp i := by
      intro p hp
      rw [same _ (sd hp.2)]
      exact (all _ hp.2).1
    have hφ : (O b).phiY = s.phi b := by rw [same _ hb]; exact (eq b hb).2.2.1
    have hq : f1ContactToPhase (atlasCoord (O b).phiY y i) 1 ∈ X := by
      rw [hφ]
      exact q 1 one_ne_zero
    obtain ⟨Δ',r,z,t,U,Z,F,G,up,down,hdata⟩ :=
      h.2 i u W X hy ow ⟨h.1,hd⟩ ox cx ok hq
    refine ⟨Δ' ×ˢ Metric.ball u r,up,down,?_,hdata.1.prod Metric.isOpen_ball,
      hdata.2.1,Metric.mem_ball_self hdata.2.2.2.2.1⟩
    exact ⟨b,u,W,X,Δ',r,z,t,U,Z,F,G,ow,inter_subset_left,ox,cx,ok,rfl,hdata⟩
  choose dom up down data using obtainParent
  refine ⟨V,oV,zV,γ,lab,dom,up,down,fun a => (data a).1,fun a => (data a).2.1,?_⟩
  intro b hb i u hu
  let a : γ := ⟨(b,i,u),hb,hu⟩
  exact ⟨a,rfl,(data a).2.2⟩



open Set Metric Filter
open scoped Matrix Topology BigOperators

private lemma foldPair {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y,g y)) x := by
  have heq : (fun y => (f y,g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma frozen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {X : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    (h : AnalyticOnNhd ℂ (fun t : E × F1PhasePt => f t.1 t.2) (W ×ˢ X))
    (p : E) (hp : p ∈ W) : AnalyticOnNhd ℂ (f p) X := by
  intro z hz
  exact AnalyticAt.comp (f := fun t : F1PhasePt => (p,t))
    (g := fun t : E × F1PhasePt => f t.1 t.2)
    (h _ ⟨hp,hz⟩) (foldPair analyticAt_const analyticAt_id)

private lemma h3edge_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3edge_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3edge_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma inverseForm {f g : F1PhasePt → F1PhasePt} {q : F1PhasePt}
    (af : AnalyticAt ℂ f (g q)) (ag : AnalyticAt ℂ g q)
    (h : ∀ᶠ z in 𝓝 q, f (g z) = z)
    (e : ∀ v : F1PhasePt, ∑ k : Fin 3, (f (g q)).2 k * (fderiv ℂ f (g q) v).1 k =
      ∑ k : Fin 3, (g q).2 k * v.1 k) :
    ∀ v : F1PhasePt, ∑ k : Fin 3, (g q).2 k * (fderiv ℂ g q v).1 k =
      ∑ k : Fin 3, q.2 k * v.1 k := by
  intro v
  have hi : f ∘ g =ᶠ[𝓝 q] id := h
  have d := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp q af.differentiableAt ag.differentiableAt, fderiv_id] at d
  have D : fderiv ℂ f (g q) (fderiv ℂ g q v) = v :=
    DFunLike.congr_fun d v
  have ht := e (fderiv ℂ g q v)
  rw [D,h.self_of_nhds] at ht
  exact ht.symm

theorem S_h_3_prescribed_native_chart_selection_v6_v1
    (hyp0 : T_h_3_prescribed_native_contact_quantization_v6)
    (hyp1 : T_h_3_joint_source_sectors_v5)
    (hyp2 : T_h_3_native_vertex_germs_v5) :
    T_h_3_prescribed_native_chart_selection_v6 := by
  have cover : given7 := (part7 hyp0 hyp1)
  have germs : T_h_3_native_vertex_germs_v5 := hyp2
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift oΩ zΩ sub eq val J O₀ O P op zp pin loc pt Native
  obtain ⟨V,oV,zV,γ,lab,dom,up,down,real,_,cov⟩ :=
    cover s Q geom Ω L S A τ c lift oΩ zΩ sub eq val P op zp pin loc pt
  have selectN : ∀ j : γ, ∃ x : H3JointVertexV5 (D × MPt), x.W ×ˢ x.V = dom j ∧
      H3VertexRealizesV5 O (lab j) x ∧ Native (lab j) (x.W ×ˢ x.V) x.up x.down := by
    intro j
    obtain ⟨b,q,W,U,N,r,z,t,X,Y,f,g,_,_,_,_,_,hd,h⟩ := real j
    have gg := germs O b (lab j) q W U N r z t X Y f g (up j) (down j) h
    obtain ⟨on',_,_,patch,_,charts,hz,ht,subY,_,_,_,oy,cy,ys,af,ag,rel,_⟩ := h
    let V' := Metric.ball q r
    let R := h3Tube V' z t
    let x : H3JointVertexV5 (D × MPt) := ⟨N,V',z,t,Y,f,g,up j,down j⟩
    have ox : IsOpen R := h3edge_isOpen_h3Tube Metric.isOpen_ball _ _
    have cx : f1IsConic R := h3edge_isConic_h3Tube _ _ _
    refine ⟨x,hd.symm,⟨Metric.isOpen_ball,hz,ht,?_,fun p hp => ys.trans (subY p hp),
      fun p hp => (rel p hp).1,?_⟩,?_⟩
    · refine ⟨on',ox,oy,cx,cy,af,ag,fun p hp => (rel p hp).2.2.2.1,
        fun p hp => (rel p hp).2.2.2.2.1,?_,?_,?_,?_,?_⟩
      · intro p hp u hu _
        have m := rel p hp
        exact ⟨m.2.1 u hu,gg.1 p hp u hu,m.2.2.2.2.2.1 u hu⟩
      · intro p hp u hu m
        have r0 := rel p hp
        refine ⟨r0.2.2.1 u hu,gg.2 p hp u hu m,?_⟩
        exact inverseForm (frozen af _ hp _ m) (frozen ag _ hp _ hu)
          (Filter.eventually_of_mem (oy.mem_nhds hu) fun t h => r0.2.2.1 t h)
          (r0.2.2.2.2.2.1 _ m)
      · intro p hp S' T' os cs ss ot ct st m
        exact (rel p hp).2.2.2.2.2.2.2.1 S' T' os cs
          (ss.trans (ys.trans (subY p hp))) ot ct st m
      · intro p hp S' T' os cs ss ot ct st m
        exact (rel p hp).2.2.2.2.2.2.2.2.1 S' T' os cs ss ot ct
          (fun a ha => ⟨st ha,ss (m ha)⟩) m
      · intro p hp S' T' os cs ss ot ct st _ m
        have r0 := (rel p hp).2.2.2.2.2.2.2.2.2
        exact ⟨r0.1 S' os cs (fun a ha => ⟨ss ha,st (m ha)⟩),r0.2 T' ot ct st⟩
    · intro p hp u hu t' hn
      have σ := patch p hp
      have m : ((![0,u 0,u 1], ![t',0,0]) : F1PhasePt) ∈ R ∩ h3Lambda0Set :=
        ⟨h3edge_axis_mem hu hz ht hn,rfl,rfl,rfl,hn⟩
      refine ⟨?_,(rel p hp).2.2.2.2.2.2.1 _ m⟩
      have hq := charts p hp u hu
      rw [← σ] at hq
      exact hq
    · change Native (lab j) (N ×ˢ Metric.ball q r) (up j) (down j)
      rw [← hd]
      exact real j
  choose N ok using selectN
  refine ⟨V,oV,zV,γ,lab,N,fun j => (ok j).2,?_⟩
  intro b hb i u h
  obtain ⟨j,hj,h'⟩ := cov b hb i u h
  rw [← (ok j).1] at h'
  exact ⟨j,hj,h'⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
