import Feit.HomogeneousQuotientTranslationsR8

/-! Genuine group actions on a specified homogeneous quotient by
two-sided translations. The auxiliary subgroup automorphisms are actual
scheme maps with a literal conjugation square. Their choices do not need
an additional coherence hypothesis: the quotient universal property
proves the action laws from the original group translations.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientTranslationActionR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientDescentR8 HomogeneousQuotientTranslationsR8
universe u
variable (k : Type u) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}
variable (Q : QuotientData k G H i)

def automorphism (a b : base k ⟶ G.X) (s : CategoryTheory.Aut H)
    (hs : Normalizes k (i:=i) b s.hom) : CategoryTheory.Aut Q.quotient where
  hom := translate k Q a b s.hom hs
  inv := translate k Q a⁻¹ b⁻¹ s.inv (normalizes_inv k b s hs)
  hom_inv_id := by
    apply hom_ext k Q Q.quotient
    rw [← Category.assoc,translate_fac,Category.assoc,translate_fac,
      ← Category.assoc,SchemeGroupTranslationsR8.translate_comp,
      inv_mul_cancel,inv_mul_cancel,SchemeGroupTranslationsR8.translate_one,
      Category.id_comp,Category.comp_id]
  inv_hom_id := by
    apply hom_ext k Q Q.quotient
    rw [← Category.assoc,translate_fac,Category.assoc,translate_fac,
      ← Category.assoc,SchemeGroupTranslationsR8.translate_comp,
      mul_inv_cancel,mul_inv_cancel,SchemeGroupTranslationsR8.translate_one,
      Category.id_comp,Category.comp_id]

variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
variable (s : M → CategoryTheory.Aut H)
variable (hs : ∀ m, Normalizes k (i:=i) (b m) (s m).hom)

def action : (N × M) →* CategoryTheory.Aut Q.quotient where
  toFun x := automorphism k Q (a x.1) (b x.2) (s x.2) (hs x.2)
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q Q.quotient
    change Q.quotientMap ≫ translate k Q (a 1) (b 1) (s 1).hom (hs 1) = Q.quotientMap ≫ 𝟙 Q.quotient
    rw [translate_fac,map_one,map_one,SchemeGroupTranslationsR8.translate_one,
      Category.id_comp,Category.comp_id]
  map_mul' x y := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q Q.quotient
    change Q.quotientMap ≫ translate k Q (a (x.1*y.1)) (b (x.2*y.2))
      (s (x.2*y.2)).hom (hs (x.2*y.2)) =
      Q.quotientMap ≫ (translate k Q (a y.1) (b y.2) (s y.2).hom (hs y.2) ≫
        translate k Q (a x.1) (b x.2) (s x.2).hom (hs x.2))
    rw [translate_fac,← Category.assoc,translate_fac,Category.assoc,translate_fac,
      ← Category.assoc,SchemeGroupTranslationsR8.translate_comp,map_mul,map_mul]

theorem action_point (n : N) (m : M)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ (action k Q a b s hs (n,m)).hom =
      ((baseMap k T ≫ a n) * g * (baseMap k T ≫ b m)⁻¹) ≫ Q.quotientMap :=
  translate_point k Q (a n) (b m) (s m).hom (hs m) T g

end Feit.HomogeneousQuotientTranslationActionR8
