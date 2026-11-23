import Feit.HomogeneousLangExplicitComparisonR9

/-! The explicitly named intersection comparison reduces to the original
comparison at the literal composite inclusions. This is a definitional
identity over abstract groups; no comparison premise is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.HomogeneousLangExplicitComparisonIdentityR9

theorem intersectionIso_comp (k : Type) [Field k]
    {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j))
    (Wc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G'
      (GroupSchemeIntersectionR8.group k (i ≫ a.hom) (j ≫ a.hom))
      (GroupSchemeIntersectionR8.inclusion k (i ≫ a.hom) (j ≫ a.hom))) :
    HomogeneousLangExplicitComparisonR9.intersectionIso k i j a
      (i ≫ a.hom) (j ≫ a.hom) rfl rfl W Wc =
      HomogeneousConjugateLangR8.intersectionIso k i j a W Wc := rfl

end Feit.HomogeneousLangExplicitComparisonIdentityR9
