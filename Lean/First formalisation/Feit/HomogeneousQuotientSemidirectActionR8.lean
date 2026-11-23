import Feit.HomogeneousQuotientAutomorphismsR8
import Feit.HomogeneousQuotientTranslationActionR8
import Feit.HomogeneousQuotientTranslationNaturalityR8
import Mathlib.GroupTheory.SemidirectProduct

/-! Actual affine semidirect actions on homogeneous quotients. Left
translations and genuine ambient automorphisms are combined using the
literal rational-point covariance. The conjugation law is derived from
quotient naturality rather than supplied as a final action premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSemidirectActionR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
variable (k : Type) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}
variable (Q : QuotientData k G H i)
variable {N B : Type} [Group N] [Group B]
variable (a : N →* (base k ⟶ G.X)) (c : B →* Aut G)
variable (s : B → Aut H) (hs : ∀b,i ≫ (c b).hom=(s b).hom ≫ i)

def leftAction : N →* Aut Q.quotient where
  toFun n := HomogeneousQuotientTranslationActionR8.automorphism k Q (a n) 1 1 (normalizes_one k)
  map_one' := by
    apply Aut.ext
    change translate k Q (a 1) 1 (𝟙 H) (normalizes_one k)=𝟙 _
    rw [map_one]
    exact translate_one k Q (𝟙 H) (normalizes_one k)
  map_mul' n m := by
    apply Aut.ext
    change translate k Q (a (n*m)) 1 (𝟙 H) (normalizes_one k)=
      translate k Q (a m) 1 (𝟙 H) (normalizes_one k) ≫
        translate k Q (a n) 1 (𝟙 H) (normalizes_one k)
    have hv : Normalizes k (i:=i) ((1 : base k ⟶ G.X)*1) (𝟙 H) := by
      rw [one_mul]
      exact normalizes_one k
    rw [translate_comp k Q (a m) 1 (a n) 1 (𝟙 H) (𝟙 H) (𝟙 H)
      (normalizes_one k) (normalizes_one k) hv]
    simp only [map_mul,one_mul]

theorem left_point (n : N) (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ (leftAction k Q a n).hom =
      ((baseMap k T ≫ a n)*g) ≫ Q.quotientMap := by
  change (g ≫ Q.quotientMap) ≫ translate k Q (a n) 1 (𝟙 H) (normalizes_one k)=_
  rw [translate_point]
  simp only [MonObj.comp_one,inv_one,mul_one]

variable (phi : B →* MulAut N)
variable (hcov : ∀b n,a n ≫ (c b).hom.hom.hom=a (phi b n))

include hcov in
theorem covariance (b : B) (n : N) :
    (leftAction k Q a n).hom ≫ (HomogeneousQuotientAutomorphismsR8.action k Q c s hs b).hom =
      (HomogeneousQuotientAutomorphismsR8.action k Q c s hs b).hom ≫
        (leftAction k Q a (phi b n)).hom := by
  have ht : Normalizes k (i:=i) ((1 : base k ⟶ G.X) ≫ (c b).hom.hom.hom) (𝟙 H) := by
    rw [MonObj.one_comp]
    exact normalizes_one k
  have hn := HomogeneousQuotientTranslationNaturalityR8.natural k Q Q
    (c b).hom (s b).hom (hs b) (a n) 1 (𝟙 H) (𝟙 H) (normalizes_one k) ht
  change translate k Q (a n) 1 (𝟙 H) (normalizes_one k) ≫
      inducedMap k Q Q (c b).hom (s b).hom (hs b) =
    inducedMap k Q Q (c b).hom (s b).hom (hs b) ≫
      translate k Q (a (phi b n)) 1 (𝟙 H) (normalizes_one k)
  simpa only [hcov b n,MonObj.one_comp] using hn

include hcov in
theorem conjugation (b : B) :
    (leftAction k Q a).comp (phi b).toMonoidHom =
      (MulAut.conj (HomogeneousQuotientAutomorphismsR8.action k Q c s hs b)).toMonoidHom.comp
        (leftAction k Q a) := by
  apply MonoidHom.ext
  intro n
  apply Aut.ext
  let A := HomogeneousQuotientAutomorphismsR8.action k Q c s hs b
  change (leftAction k Q a (phi b n)).hom=A.inv ≫ ((leftAction k Q a n).hom ≫ A.hom)
  have hc := covariance k Q a c s hs phi hcov b n
  change (leftAction k Q a n).hom ≫ A.hom=A.hom ≫ (leftAction k Q a (phi b n)).hom at hc
  rw [hc,←Category.assoc]
  exact ((congrArg (fun f : End Q.quotient=>f ≫ (leftAction k Q a (phi b n)).hom) A.inv_hom_id).trans
    (Category.id_comp _)).symm

def action : N ⋊[phi] B →* Aut Q.quotient :=
  SemidirectProduct.lift (leftAction k Q a) (HomogeneousQuotientAutomorphismsR8.action k Q c s hs)
    (conjugation k Q a c s hs phi hcov)

theorem action_point (x : N ⋊[phi] B) (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ (action k Q a c s hs phi hcov x).hom =
      ((baseMap k T ≫ a x.left)*(g ≫ (c x.right).hom.hom.hom)) ≫ Q.quotientMap := by
  change (g ≫ Q.quotientMap) ≫
    ((HomogeneousQuotientAutomorphismsR8.action k Q c s hs x.right).hom ≫
      (leftAction k Q a x.left).hom)=_
  rw [←Category.assoc,HomogeneousQuotientAutomorphismsR8.action_point,left_point]

end Feit.HomogeneousQuotientSemidirectActionR8
