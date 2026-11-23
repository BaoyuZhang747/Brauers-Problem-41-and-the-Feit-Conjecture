import Feit.HomogeneousLangSemidirectActionR8
import Feit.HomogeneousLangTranslationActionR8
import Feit.SkewLeviFiberEquiv
import Feit.OddDualityFiberGeometryR2

/-! The actual Lang action on the original fibre product. Its restriction
to N times (N intersect B) is the two-sided translation action, proved
through both quotient universal properties and both pullback projections.
The diagonal full-centralizer action is proved trivial from the literal
ambient scheme action, not from geometric points or a trace identity.
The source scheme conjugation and scalar-recognition equalities remain
explicit structural hypotheses for the concrete source application. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.HomogeneousLangFiberProductActionR8
open AlgebraicSchemeActionR8 AlgebraicSchemeOrbitMapR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
open HomogeneousQuotientTranslationsR8 HomogeneousLangFiberR8

section Quotient
variable (k : Type) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}
variable (Q : QuotientData k G H i)
variable {N B : Type} [Group N] [Group B]
variable (a : N →* (base k ⟶ G.X)) (c : B →* Aut G)
variable (s : B → Aut H) (hs : ∀b,i ≫ (c b).hom=(s b).hom ≫ i)
variable (phi : B →* MulAut N)
variable (hcov : ∀b n,a n ≫ (c b).hom.hom.hom=a (phi b n))

include hs in
theorem normalizes_of_inner (m : N) (b : B)
    (hi : (c b).hom.hom.hom=SchemeGroupTranslationsR8.translate k G (a m) (a m)) :
    Normalizes k (i:=i) (a m) (s b).hom := by
  have hh := congrArg (fun f : H ⟶ G=>f.hom.hom) (hs b)
  change i.hom.hom ≫ (c b).hom.hom.hom=(s b).hom.hom.hom ≫ i.hom.hom at hh
  change (s b).hom.hom.hom ≫ i.hom.hom=_
  rw [←hh,hi,SchemeGroupTranslationsR8.translate_point]

theorem quotient_normal_pair (n m : N) (b : B)
    (hi : (c b).hom.hom.hom=SchemeGroupTranslationsR8.translate k G (a m) (a m))
    (v : Aut H) (hv : Normalizes k (i:=i) (a m) v.hom) :
    (HomogeneousQuotientSemidirectActionR8.action k Q a c s hs phi hcov
      (⟨n*m⁻¹,b⟩ : N ⋊[phi] B)).hom=
      HomogeneousQuotientTranslationsR8.translate k Q (a n) (a m) v.hom hv := by
  apply hom_ext k Q Q.quotient
  have hp := HomogeneousQuotientSemidirectActionR8.action_point k Q a c s hs phi hcov
    (⟨n*m⁻¹,b⟩ : N ⋊[phi] B) G.X (𝟙 G.X)
  simp only [Category.id_comp] at hp
  rw [hp,translate_fac]
  congr 1
  simp only [hi,SchemeGroupTranslationsR8.translate,map_mul,map_inv,
    MonObj.comp_mul,GrpObj.comp_inv,Category.id_comp]
  group

theorem quotient_identity (x : N ⋊[phi] B) (hn : x.left=1) (hc : c x.right=1) :
    (HomogeneousQuotientSemidirectActionR8.action k Q a c s hs phi hcov x).hom=𝟙 Q.quotient := by
  apply hom_ext k Q Q.quotient
  have hp := HomogeneousQuotientSemidirectActionR8.action_point k Q a c s hs phi hcov x G.X (𝟙 G.X)
  simp only [Category.id_comp,hn,hc,map_one,MonObj.comp_one,one_mul] at hp
  change Q.quotientMap ≫ _ = (𝟙 G.X) ≫ Q.quotientMap at hp
  simpa only [Category.comp_id,Category.id_comp] using hp
end Quotient

section Fiber
variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap)
variable (F : G ⟶ G) (u : H ⟶ J) (hu : i ≫ F=u ≫ j)
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
variable (a : N →* (base k ⟶ G.X)) (c : B →* Aut G)
variable (s : B → Aut H) (t : B → Aut J)
variable (hs : ∀b,i ≫ (c b).hom=(s b).hom ≫ i)
variable (ht : ∀b,j ≫ (c b).hom=(t b).hom ≫ j)
variable (hcov : ∀b n,a n ≫ (c b).hom.hom.hom=a (SkewLeviFiberProduct.action N B b n))
variable (haF : ∀n,a n ≫ F.hom.hom=a n)
variable (hcF : ∀b,(c b).hom ≫ F=F ≫ (c b).hom)

def action : OddDualityFiberGeometryR2.Ambient N B →* Aut (locus k Q R F u hu orbit) :=
  (HomogeneousLangSemidirectActionR8.action k i j Q R W orbit ho F u hu a c s t hs ht
    (SkewLeviFiberProduct.action N B) hcov haF hcF).comp
      (SkewLeviFiberProduct.equivalence N B).symm.toMonoidHom

def normalToN : (N ⊓ B : Subgroup A) →* N := Subgroup.inclusion inf_le_left
def normalToB : (N ⊓ B : Subgroup A) →* B := Subgroup.inclusion inf_le_right

theorem normal_coordinates (x : N × (N ⊓ B : Subgroup A)) :
    (SkewLeviFiberProduct.equivalence N B).symm (OddDualityFiberGeometryR2.normalInclusion N B x)=
      (⟨x.1*(normalToN N B x.2)⁻¹,normalToB N B x.2⟩ : N ⋊[SkewLeviFiberProduct.action N B] B) := by
  apply SemidirectProduct.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

local notation "phi" => SkewLeviFiberProduct.action N B
local notation "AA" => HomogeneousLangSemidirectActionR8.action k i j Q R W orbit ho F u hu a c s t hs ht phi hcov haF hcF
local notation "AQ" => HomogeneousLangSemidirectActionR8.quotientAction k i Q a c s hs phi hcov
local notation "AW" => HomogeneousLangSemidirectActionR8.intersectionAction k i j W a c s t hs ht phi hcov
local notation "AP" => HomogeneousLangSemidirectActionR8.productAction k i j Q R a c s t hs ht phi hcov

theorem action_toQuotient (x : OddDualityFiberGeometryR2.Ambient N B) :
    (action k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF x).hom ≫
      toQuotient k Q R F u hu orbit = toQuotient k Q R F u hu orbit ≫
        (AQ ((SkewLeviFiberProduct.equivalence N B).symm x)).hom :=
  HomogeneousLangDiagramActionR8.action_toQuotient k Q R F u hu orbit AQ AW AP
    (HomogeneousLangSemidirectActionR8.graph_square k i j Q R F u hu a c s t hs ht phi hcov haF hcF)
    (HomogeneousLangSemidirectActionR8.orbit_square k i j Q R W orbit ho a c s t hs ht phi hcov) _

theorem action_toOrbit (x : OddDualityFiberGeometryR2.Ambient N B) :
    (action k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF x).hom ≫
      toOrbit k Q R F u hu orbit = toOrbit k Q R F u hu orbit ≫
        (AW ((SkewLeviFiberProduct.equivalence N B).symm x)).hom :=
  HomogeneousLangDiagramActionR8.action_toOrbit k Q R F u hu orbit AQ AW AP
    (HomogeneousLangSemidirectActionR8.graph_square k i j Q R F u hu a c s t hs ht phi hcov haF hcF)
    (HomogeneousLangSemidirectActionR8.orbit_square k i j Q R W orbit ho a c s t hs ht phi hcov) _

variable (hinner : ∀m : (N ⊓ B : Subgroup A),
  (c (normalToB N B m)).hom.hom.hom=
    SchemeGroupTranslationsR8.translate k G (a (normalToN N B m)) (a (normalToN N B m)))

def normalAction : (N × (N ⊓ B : Subgroup A)) →* Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
    a (a.comp (normalToN N B)) (fun m=>s (normalToB N B m)) (fun m=>t (normalToB N B m))
    (fun m=>normalizes_of_inner k a c s hs (normalToN N B m) (normalToB N B m) (hinner m))
    (fun m=>normalizes_of_inner k a c t ht (normalToN N B m) (normalToB N B m) (hinner m))
    haF (fun m=>haF (normalToN N B m))

theorem normal_restriction (x : N × (N ⊓ B : Subgroup A)) :
    action k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF
      (OddDualityFiberGeometryR2.normalInclusion N B x)=
      normalAction k i j Q R W orbit ho F u hu N B a c s t hs ht haF hinner x := by
  apply Aut.ext
  apply HomogeneousLangDiagramActionR8.hom_ext k Q R F u hu orbit
  · rw [action_toOrbit,normal_coordinates]
    let b := a.comp (normalToN N B)
    let ss := fun m : (N ⊓ B : Subgroup A)=>s (normalToB N B m)
    let tt := fun m : (N ⊓ B : Subgroup A)=>t (normalToB N B m)
    let hss := fun m : (N ⊓ B : Subgroup A)=>
      normalizes_of_inner k a c s hs (normalToN N B m) (normalToB N B m) (hinner m)
    let htt := fun m : (N ⊓ B : Subgroup A)=>
      normalizes_of_inner k a c t ht (normalToN N B m) (normalToB N B m) (hinner m)
    have hT := HomogeneousLangDiagramActionR8.action_toOrbit k Q R F u hu orbit
      (HomogeneousLangTranslationActionR8.quotientAction k i Q a b ss hss)
      (HomogeneousLangTranslationActionR8.intersectionAction k i j W a b ss tt hss htt)
      (HomogeneousLangTranslationActionR8.productAction k i j Q R a b ss tt hss htt)
      (HomogeneousLangTranslationActionR8.graph_square k i j Q R F u hu a b ss tt hss htt haF
        (fun m=>haF (normalToN N B m)))
      (HomogeneousLangTranslationActionR8.orbit_square k i j Q R W orbit ho a b ss tt hss htt) x
    apply Eq.trans ?_ hT.symm
    apply congrArg (fun f=>toOrbit k Q R F u hu orbit ≫ f)
    exact quotient_normal_pair k W a c _ _ phi hcov x.1 (normalToN N B x.2)
      (normalToB N B x.2) (hinner x.2)
      (GroupSchemeIntersectionNormalizerR8.automorphism k i j (b x.2) (ss x.2) (tt x.2) (hss x.2) (htt x.2))
      (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j (b x.2) (ss x.2) (tt x.2) (hss x.2) (htt x.2))
  · rw [action_toQuotient,normal_coordinates]
    change _ = (HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a (a.comp (normalToN N B)) (fun m=>s (normalToB N B m)) (fun m=>t (normalToB N B m))
      (fun m=>normalizes_of_inner k a c s hs (normalToN N B m) (normalToB N B m) (hinner m))
      (fun m=>normalizes_of_inner k a c t ht (normalToN N B m) (normalToB N B m) (hinner m))
      haF (fun m=>haF (normalToN N B m)) x).hom ≫ _
    rw [HomogeneousLangTranslationActionR8.action_toQuotient]
    congr 1
    exact quotient_normal_pair k Q a c s hs phi hcov x.1 (normalToN N B x.2)
      (normalToB N B x.2) (hinner x.2) (s (normalToB N B x.2))
      (normalizes_of_inner k a c s hs (normalToN N B x.2) (normalToB N B x.2) (hinner x.2))

include hinner in
theorem normal_on_lift (n : N) (m : (N ⊓ B : Subgroup A))
    (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF
      (OddDualityFiberGeometryR2.normalInclusion N B (n,m))).hom) ≫ toQuotient k Q R F u hu orbit=
      ((baseMap k T ≫ a n)*g*(baseMap k T ≫ a (normalToN N B m))⁻¹) ≫ Q.quotientMap := by
  rw [normal_restriction k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF hinner]
  exact HomogeneousLangTranslationActionR8.action_on_lift k i j Q R W orbit ho F u hu
    a (a.comp (normalToN N B)) (fun m=>s (normalToB N B m)) (fun m=>t (normalToB N B m))
    (fun m=>normalizes_of_inner k a c s hs (normalToN N B m) (normalToB N B m) (hinner m))
    (fun m=>normalizes_of_inner k a c t ht (normalToN N B m) (normalToB N B m) (hinner m))
    haF (fun m=>haF (normalToN N B m)) n m T y g hy

theorem diagonal_identity (hC : VirtualDiagonalCentralizer.centralizer N≤B)
    (hc : ∀d : VirtualDiagonalCentralizer.centralizer N,c ⟨d.val,hC d.property⟩=1)
    (d : VirtualDiagonalCentralizer.centralizer N) :
    action k i j Q R W orbit ho F u hu N B a c s t hs ht hcov haF hcF
      (VirtualDiagonalCentralizer.diagonalInclusion N B hC d)=1 := by
  let x := (SkewLeviFiberProduct.equivalence N B).symm
    (VirtualDiagonalCentralizer.diagonalInclusion N B hC d)
  have hx : x.left=1 := by
    apply Subtype.ext
    exact mul_inv_cancel d.val
  have hcx : c x.right=1 := hc d
  apply Aut.ext
  apply HomogeneousLangDiagramActionR8.hom_ext k Q R F u hu orbit
  · rw [action_toOrbit]
    change toOrbit k Q R F u hu orbit ≫ (AW x).hom=(𝟙 _) ≫ toOrbit k Q R F u hu orbit
    have hw : (AW x).hom=𝟙 W.quotient := quotient_identity k W a c
      (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism k i j (c b) (s b) (t b) (hs b) (ht b))
      (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism_square k i j (c b) (s b) (t b) (hs b) (ht b))
      phi hcov x hx hcx
    exact (congrArg (fun f=>toOrbit k Q R F u hu orbit ≫ f) hw).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rw [action_toQuotient]
    change toQuotient k Q R F u hu orbit ≫ (AQ x).hom=(𝟙 _) ≫ toQuotient k Q R F u hu orbit
    have hq : (AQ x).hom=𝟙 Q.quotient := quotient_identity k Q a c s hs phi hcov x hx hcx
    exact (congrArg (fun f=>toQuotient k Q R F u hu orbit ≫ f) hq).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end Fiber
end Feit.HomogeneousLangFiberProductActionR8
