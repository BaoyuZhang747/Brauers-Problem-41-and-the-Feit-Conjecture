import Feit.HomogeneousConjugateLangR8

/-! Exact generic Lang comparison package, isolated from its concrete matrix specialization.
The quotient square is proved by quotient uniqueness; no comparison premise is added. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.HomogeneousLangPackagedComparisonR8
private theorem quotient_unique (k : Type) [Field k]
    {G G' H : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (a : G ≅ G')
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G H i)
    (Q' : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' H (i ≫ a.hom))
    (f : Q.quotient ⟶ Q'.quotient)
    (hf : Q.quotientMap ≫ f=a.hom.hom.hom ≫ Q'.quotientMap) :
    (HomogeneousConjugateLangR8.sourceIso k i a Q Q').hom=f := by
  apply HomogeneousQuotientDescentR8.hom_ext k Q Q'.quotient
  change Q.quotientMap ≫
    (HomogeneousQuotientAutomorphismsR8.quotientIso k Q Q' a (Iso.refl _) _).hom=_
  exact (HomogeneousQuotientAutomorphismsR8.quotientIso_square k Q Q' a (Iso.refl _) _).trans hf.symm

def packagedComparison (k : Type) [Field k]
    {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G H i)
    (R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G J j)
    (Q' : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' H (i ≫ a.hom))
    (R' : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' J (j ≫ a.hom))
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j))
    (W' : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G'
      (GroupSchemeIntersectionR8.group k (i ≫ a.hom) (j ≫ a.hom))
      (GroupSchemeIntersectionR8.inclusion k (i ≫ a.hom) (j ≫ a.hom)))
    (O : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (O' : W'.quotient ⟶ Q'.quotient ⨯ R'.quotient)
    (hO : W.quotientMap ≫ O=prod.lift Q.quotientMap R.quotientMap)
    (hO' : W'.quotientMap ≫ O'=prod.lift Q'.quotientMap R'.quotientMap)
    (phi : G ⟶ G) (phi' : G' ⟶ G') (u : H ⟶ J)
    (hu : i ≫ phi=u ≫ j) (hF : a.hom ≫ phi'=phi ≫ a.hom)
    (qiso : { E : Q.quotient ≅ Q'.quotient //
      Q.quotientMap ≫ E.hom=a.hom.hom.hom ≫ Q'.quotientMap }) :
    { E : HomogeneousLangFiberR8.locus k Q R phi u hu O ≅
        HomogeneousLangFiberR8.locus k Q' R' phi' u
          (HomogeneousConjugateLangR8.conjugate_square k i j a phi phi' u hu hF) O' //
      E.hom ≫ HomogeneousLangFiberR8.toQuotient k Q' R' phi' u
          (HomogeneousConjugateLangR8.conjugate_square k i j a phi phi' u hu hF) O'=
        HomogeneousLangFiberR8.toQuotient k Q R phi u hu O ≫ qiso.val.hom ∧
      E.hom ≫ HomogeneousLangFiberR8.toOrbit k Q' R' phi' u
          (HomogeneousConjugateLangR8.conjugate_square k i j a phi phi' u hu hF) O'=
        HomogeneousLangFiberR8.toOrbit k Q R phi u hu O ≫
          (HomogeneousConjugateLangR8.intersectionIso k i j a W W').hom } := by
  refine ⟨HomogeneousConjugateLangR8.iso k i j a Q R Q' R' W W' O O' hO hO' phi phi' u hu hF,?_,?_⟩
  · have he := quotient_unique k i a Q Q' qiso.val.hom qiso.property
    exact (HomogeneousConjugateLangR8.iso_toQuotient k i j a Q R Q' R' W W' O O' hO hO'
      phi phi' u hu hF).trans
      (congrArg (fun f => HomogeneousLangFiberR8.toQuotient k Q R phi u hu O ≫ f) he)
  · exact HomogeneousConjugateLangR8.iso_toOrbit k i j a Q R Q' R' W W' O O' hO hO' phi phi' u hu hF


end Feit.HomogeneousLangPackagedComparisonR8
