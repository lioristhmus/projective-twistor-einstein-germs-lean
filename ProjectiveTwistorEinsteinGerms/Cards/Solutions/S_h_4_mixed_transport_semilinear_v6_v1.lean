module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_transport_semilinear_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

-- Fibrewise analytic closure as in the old standard module charts.
private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]

private structure Action (act : F1ZSym → OpModSec → OpModSec) (N : Set F1PhasePt)
    (Z : Set ((ℂ × ℂ) × ℂ)) : Prop where
  newOpen : IsOpen N
  newConic : f1IsConic N
  congr : ∀ m d P Q v w, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q →
    opModIsAnalytic d Z v → opModIsAnalytic d Z w → f1ZEqOn N P Q → opModEqOn Z v w →
    opModEqOn Z (act P v) (act Q w)
  filtered : ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModIsAnalytic (m + d) Z (act P v)
  one : ∀ d v, opModIsAnalytic d Z v → opModEqOn Z (act f1ZOne v) v
  mul : ∀ m n d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic n N Q → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZProd m n P Q) v)
      (act P (act Q v))
  addOp : ∀ m d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZAdd P Q) v)
      (opModAdd (act P v) (act Q v))
  smulOp : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (act (f1ZSmul c P) v)
      (opModSmul c (act P v))
  addSec : ∀ m d P v w, f1ZIsAnalytic m N P → opModIsAnalytic d Z v → opModIsAnalytic d Z w →
    opModEqOn Z (act P (opModAdd v w))
      (opModAdd (act P v) (act P w))
  smulSec : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (act P (opModSmul c v))
      (opModSmul c (act P v))

  principal : ∀ P v, f1ZIsAnalytic 0 N P → f1FirstUnitClass N P → opModIsAnalytic 0 Z v →
    ∀ y ∈ Z, opModPrincipal 0 (act P v) y.1 y.2 = opModPrincipal 0 v y.1 y.2

private lemma getAction {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : H3JointVertexV5 E} {p : E} {V : Set H3ModQ} {z t : ℝ} {Z : Set F1PhasePt}
    (h : H3OriginActionLawsV6 a) (hp : p ∈ a.W)
    (hv : IsOpen V) (hz : 0 < z) (ht : 0 < t) (sub : h3Tube V z t ⊆ h3Tube a.V a.z a.θ)
    (o : IsOpen Z) (c : f1IsConic Z) (s : Z ⊆ a.old) (im : MapsTo (a.f p) (h3Tube V z t) Z) :
    Action (h3OriginActionV6 a p) Z (h1SymbolCone V) := by
  obtain ⟨eq,m,un,pr,ad,sm,as',ss,sym⟩ := (h V z t Z hv hz ht sub o c s).1 p hp im
  refine ⟨o,c,eq,m,un,pr,ad,sm,as',ss,?_⟩
  intro P v hP hu hb y hy
  have h' := sym P v hP hb y hy
  have h₁ : f1Principal 0 P (a.f p (![0,y.1.1,y.1.2], ![y.2,0,0])) = 1 :=
    hu.2 _ (im (coneLift hz ht y hy))
  exact h'.trans (by rw [h₁, one_mul])

section
variable {Ac Bc : F1ZSym → OpModSec → OpModSec} {A : F1ZSym → F1ZSym}
    {Z S : Set F1PhasePt} {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {U : F1ZSym}
private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

private lemma orderZero (mi : Action Ac Z Zi)
    {d : ℤ} {b : OpModSec} (hU : f1ZIsAnalytic 0 Z U) (hb : opModIsAnalytic d Zi b) :
    opModIsAnalytic d Zi (Ac U b) := by
  simpa only [zero_add] using mi.filtered 0 d _ _ hU hb

private lemma cancelAct (alg : T_f_1_local_model_v1)
    (mi : Action Ac Z Zi)
    {V : F1ZSym} (hU : f1ZIsAnalytic 0 Z U) (hV : f1ZIsAnalytic 0 Z V)
    (e : f1ZEqOn Z (f1ZProd 0 0 U V) f1ZOne) {d : ℤ} {b : OpModSec}
    (hb : opModIsAnalytic d Zi b) :
    let act := Ac
    opModEqOn Zi (act U (act V b)) b := by
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have one := cl.2.1 Z mi.newOpen mi.newConic
  have prod := cl.2.2.2.2.2.2.2.1 Z 0 0 U V hU hV
  exact chainSec (revSec (mi.mul 0 0 d _ _ _ hU hV hb))
    (chainSec (mi.congr 0 d _ _ _ _ prod one hb hb e (fun _ _ _ => rfl)) (mi.one d _ hb))

private lemma forwardAct (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : Action Ac Z Zi) (hU : g5IsNormalizedUnitary Z U)
    {m d : ℤ} {B : F1ZSym} {v : OpModSec} (hB : f1ZIsAnalytic m Z B)
    (hv : opModIsAnalytic d Zi v) :
    opModEqOn Zi (Ac U (Ac B v)) (Ac (g5Ad U m B) (Ac U v)) := by
  have ha := (tools.1.2.1 Z _ hU).1
  have a := orderZero mi hU.1 hv
  have b := orderZero mi ha a
  have prod := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have ub : f1ZIsAnalytic m Z (f1ZProd 0 m U B) := by
    simpa only [zero_add] using prod Z 0 m _ _ hU.1 hB
  exact chainSec (revSec (mi.mul 0 m d _ _ _ hU.1 hB hv))
    (chainSec (mi.congr m d _ _ _ _ ub ub hv b (fun _ _ _ => rfl)
      (revSec (cancelAct alg mi ha hU.1 hU.2.2.1 hv)))
      (revSec (mi.mul m 0 d _ _ _ ub ha a)))
end

theorem S_h_4_mixed_transport_semilinear_v6_v1
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_h_4_mixed_transport_semilinear_v6 := by
  intro E _ _ p a b c d A B C D r s t u v w x y f g h α β γ δ κ G L F U
    W X Y I J K M ca cb cd Q ha hb hc hd pa pb pc pd oa ob oc oD
    hr hs ht hu hv hw hx hy sa sb sc sd H₁ H₂ H₃ hU sq
  obtain ⟨oY,cY,sY,oX,cX,sX,_,k₁,g₁⟩ := H₁
  obtain ⟨_,_,_,oZ,cZ,sZ,_,k₂,g₂⟩ := H₂
  obtain ⟨_,_,_,oW,cW,sW,_,k₃,g₃⟩ := H₃
  have ma := getAction ha pa oa hr hs sa oY cY sY (mapsTo_image _ _)
  have mb := getAction hb pb ob ht hu sb oX cX sX (mapsTo_image _ _)
  have mc := getAction hc pc oc hv hw sc oZ cZ sZ (mapsTo_image _ _)
  have md := getAction hd pd oD hx hy sd oW cW sW (mapsTo_image _ _)
  have an (e z) (hz : opModIsAnalytic e M z) : opModIsAnalytic e K (F z) :=
    g₃.2.2.2.1 e z hz
  have ln (e z) (hz : opModIsAnalytic e M z) : opModIsAnalytic e J (L (F z)) :=
    g₂.2.2.2.1 e _ (an e z hz)
  have un (e z) (hz : opModIsAnalytic e M z) : opModIsAnalytic e J (cb U (L (F z))) :=
    orderZero mb hU.1 (ln e z hz)
  have cn (e i j) (hi : opModIsAnalytic e M i) (hj : opModIsAnalytic e J j)
      (eq : opModEqOn J (L (F i)) j) : opModEqOn I (Q i) (G (cb U j)) :=
    g₁.1 e _ _ (un e i hi) (orderZero mb hU.1 hj)
      (mb.congr 0 e _ _ _ _ hU.1 hU.1 (ln e i hi) hj (fun _ _ _ => rfl) eq)
  refine ⟨⟨?_,?_,?_,fun e z hz => g₁.2.2.2.1 e _ (un e z hz),?_⟩,
    fun e z hz => ⟨an e z hz,ln e z hz,un e z hz⟩,
    fun z hz => mb.principal _ _ hU.1 hU.2.1 (ln _ z hz)⟩
  · intro e i j hi hj eq
    exact cn e i _ hi (ln e j hj) (g₂.1 e _ _ (an e i hi) (an e j hj) (g₃.1 e _ _ hi hj eq))
  · intro e i j hi hj
    have ar := opModAdd_analytic hi hj
    have fr := opModAdd_analytic (an e i hi) (an e j hj)
    have lr := opModAdd_analytic (ln e i hi) (ln e j hj)
    have ur := opModAdd_analytic (un e i hi) (un e j hj)
    have z := chainSec (g₂.1 e _ _ (an e _ ar) fr (g₃.2.1 e i j hi hj))
      (g₂.2.1 e _ _ (an e i hi) (an e j hj))
    exact chainSec (cn e _ _ ar lr z) (chainSec
      (g₁.1 e _ _ (orderZero mb hU.1 lr) ur (mb.addSec 0 e _ _ _ hU.1 (ln e i hi) (ln e j hj)))
      (g₁.2.1 e _ _ (un e i hi) (un e j hj)))
  · intro e k i hi
    have ar := opModSmul_analytic k hi
    have fr := opModSmul_analytic k (an e i hi)
    have lr := opModSmul_analytic k (ln e i hi)
    have ur := opModSmul_analytic k (un e i hi)
    have z := chainSec (g₂.1 e _ _ (an e _ ar) fr (g₃.2.2.1 e k i hi))
      (g₂.2.2.1 e k _ (an e i hi))
    exact chainSec (cn e _ _ ar lr z) (chainSec
      (g₁.1 e _ _ (orderZero mb hU.1 lr) ur (mb.smulSec 0 e k _ _ hU.1 (ln e i hi)))
      (g₁.2.2.1 e k _ (un e i hi)))
  · intro m e P i hP hi
    have p₁ := (k₃.2.2.2.2.1 m P hP).1
    have p₂ := (k₂.2.2.2.2.1 m _ p₁).1
    have ar := md.filtered m e P i hP hi
    have fr := mc.filtered m e _ _ p₁ (an e i hi)
    have lr := mb.filtered m e _ _ p₂ (ln e i hi)
    have z := chainSec (g₂.1 _ _ _ (an _ _ ar) fr (g₃.2.2.2.2 m e P i hP hi))
      (g₂.2.2.2.2 m e _ _ p₁ (an e i hi))
    obtain ⟨py,px,gauge,cancel⟩ := sq m P hP
    have ub : f1ZIsAnalytic m X (f1ZProd 0 m U (β (γ P))) := by
      simpa only [zero_add] using alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 X 0 m _ _ hU.1 p₂
    have ag : f1ZIsAnalytic m X (g5Ad U m (β (γ P))) := by
      simpa only [g5Ad,add_zero] using alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 X m 0 _ _ ub
        (tools.1.2.1 X U hU).1
    have aU := un e i hi
    have re := chainSec (forwardAct alg tools mb hU p₂ (ln e i hi)) (revSec
      (mb.congr m e _ _ _ _ px ag aU aU gauge (fun _ _ _ => rfl)))
    have act := g₁.1 (m+e) _ _ (orderZero mb hU.1 lr) (mb.filtered m e _ _ px aU) re
    have co := g₁.2.2.2.2 m e _ _ px aU
    have ga := g₁.2.2.2.1 e _ aU
    exact chainSec (cn (m+e) _ _ ar lr z) (chainSec act (chainSec co
      (ma.congr m e _ _ _ _ (k₁.2.2.2.2.1 m _ px).1 py ga ga cancel (fun _ _ _ => rfl))))

end ProjectiveTwistorEinsteinGerms.Cards
end
