import Feit.HomogeneousQuotientDescentR8

/-! Changing the presentation of a subgroup by an actual isomorphism
preserves its specified homogeneous quotient. The ambient group is the
same, and the comparison is characterized by its actual quotient map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSubgroupIsoR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))}
variable {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (e : H ≅ J) (he : e.hom ≫ j=i)

def comparison : Q.quotient ⟶ R.quotient :=
  inducedMap k Q R (𝟙 G) e.hom (by simpa only [Category.comp_id] using he.symm)

theorem comparison_square : Q.quotientMap ≫ comparison k Q R e he=R.quotientMap := by
  rw [comparison,inducedMap_fac]
  change (𝟙 G.X) ≫ R.quotientMap=R.quotientMap
  exact Category.id_comp _

include he in
theorem inverse_inclusion : e.inv ≫ i=j := by
  rw [←he,Iso.inv_hom_id_assoc]

def quotientIso : Q.quotient ≅ R.quotient where
  hom := comparison k Q R e he
  inv := comparison k R Q e.symm (inverse_inclusion k e he)
  hom_inv_id := by
    apply HomogeneousQuotientDescentR8.hom_ext k Q
    rw [←Category.assoc,comparison_square,comparison_square,Category.comp_id]
  inv_hom_id := by
    apply HomogeneousQuotientDescentR8.hom_ext k R
    rw [←Category.assoc,comparison_square,comparison_square,Category.comp_id]

theorem quotientIso_square : Q.quotientMap ≫ (quotientIso k Q R e he).hom=R.quotientMap :=
  comparison_square k Q R e he

end Feit.HomogeneousQuotientSubgroupIsoR8
