import Feit.HomogeneousLangPackagedComparisonR8

/-! A comparison with explicitly named conjugate inclusions. All equality
inputs identify the actual inclusions; the comparison is constructed from
the checked generic theorem, not assumed. This avoids inferring concrete
matrix scheme types through the conjugated inclusion expression. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.HomogeneousLangExplicitComparisonR9

def intersectionIso (k : Type) [Field k]
    {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')
    (ic : H ⟶ G') (jc : J ⟶ G')
    (hic : ic=i ≫ a.hom) (hjc : jc=j ≫ a.hom)
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j))
    (Wc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G'
      (GroupSchemeIntersectionR8.group k ic jc) (GroupSchemeIntersectionR8.inclusion k ic jc)) :
    W.quotient ≅ Wc.quotient := by
  subst ic
  subst jc
  exact HomogeneousConjugateLangR8.intersectionIso k i j a W Wc

opaque comparison (k : Type) [Field k]
    {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')
    (ic : H ⟶ G') (jc : J ⟶ G')
    (hic : ic=i ≫ a.hom) (hjc : jc=j ≫ a.hom)
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G H i)
    (R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G J j)
    (Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' H ic)
    (Rc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' J jc)
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j))
    (Wc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G'
      (GroupSchemeIntersectionR8.group k ic jc) (GroupSchemeIntersectionR8.inclusion k ic jc))
    (O : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (Oc : Wc.quotient ⟶ Qc.quotient ⨯ Rc.quotient)
    (hO : W.quotientMap ≫ O=prod.lift Q.quotientMap R.quotientMap)
    (hOc : Wc.quotientMap ≫ Oc=prod.lift Qc.quotientMap Rc.quotientMap)
    (phi : G ⟶ G) (phic : G' ⟶ G') (u : H ⟶ J)
    (hu : i ≫ phi=u ≫ j) (huc : ic ≫ phic=u ≫ jc)
    (hF : a.hom ≫ phic=phi ≫ a.hom)
    (qiso : { E : Q.quotient ≅ Qc.quotient //
      Q.quotientMap ≫ E.hom=a.hom.hom.hom ≫ Qc.quotientMap }) :
    { E : HomogeneousLangFiberR8.locus k Q R phi u hu O ≅
        HomogeneousLangFiberR8.locus k Qc Rc phic u huc Oc //
      E.hom ≫ HomogeneousLangFiberR8.toQuotient k Qc Rc phic u huc Oc=
        HomogeneousLangFiberR8.toQuotient k Q R phi u hu O ≫ qiso.val.hom ∧
      E.hom ≫ HomogeneousLangFiberR8.toOrbit k Qc Rc phic u huc Oc=
        HomogeneousLangFiberR8.toOrbit k Q R phi u hu O ≫
          (intersectionIso k i j a ic jc hic hjc W Wc).hom } := by
  subst ic
  subst jc
  exact HomogeneousLangPackagedComparisonR8.packagedComparison k i j a
    Q R Qc Rc W Wc O Oc hO hOc phi phic u hu hF qiso

end Feit.HomogeneousLangExplicitComparisonR9
