import Feit.HomogeneousQuotientTranslationsR8
import Feit.GroupSchemeTranslationNaturalityR8

/-! Genuine quotient-translation naturality through a specified subgroup
square. Fixedness under the actual group-scheme map supplies the graph
commutation used in the Lang diagram. No Frobenius inverse is assumed.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientTranslationNaturalityR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientDescentR8 HomogeneousQuotientTranslationsR8
universe u
variable (k : Type u) [Field k]
variable {G H G' J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G'}
variable (Q : QuotientData k G H i) (R : QuotientData k G' J j)
variable (F : G ⟶ G') (u : H ⟶ J) (hu : i ≫ F = u ≫ j)

theorem natural (a b : base k ⟶ G.X) (s : H ⟶ H) (t : J ⟶ J)
    (hs : Normalizes k (i:=i) b s)
    (ht : Normalizes k (i:=j) (b ≫ F.hom.hom) t) :
    translate k Q a b s hs ≫ inducedMap k Q R F u hu =
      inducedMap k Q R F u hu ≫
        translate k R (a ≫ F.hom.hom) (b ≫ F.hom.hom) t ht := by
  apply hom_ext k Q R.quotient
  rw [← Category.assoc,translate_fac,Category.assoc,inducedMap_fac,
    ← Category.assoc,GroupSchemeTranslationNaturalityR8.natural,
    Category.assoc,← translate_fac k R (a ≫ F.hom.hom) (b ≫ F.hom.hom) t ht]
  rw [← Category.assoc,← Category.assoc,inducedMap_fac]

end Feit.HomogeneousQuotientTranslationNaturalityR8
