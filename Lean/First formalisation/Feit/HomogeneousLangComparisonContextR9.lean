import Feit.HomogeneousLangExplicitComparisonR9

/-! A small carrier for the existing comparison inputs. Its fields contain no
Lang-locus comparison. The comparison is derived generically from the checked
explicit-inclusion helper, before any concrete matrix groups are substituted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.HomogeneousLangComparisonContextR9

structure Input (k : Type) [Field k] where
  G : Grp (Over (Spec (CommRingCat.of k)))
  G' : Grp (Over (Spec (CommRingCat.of k)))
  H : Grp (Over (Spec (CommRingCat.of k)))
  J : Grp (Over (Spec (CommRingCat.of k)))
  i : H ⟶ G
  j : J ⟶ G
  a : G ≅ G'
  ic : H ⟶ G'
  jc : J ⟶ G'
  hic : ic = i ≫ a.hom
  hjc : jc = j ≫ a.hom
  Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G H i
  R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G J j
  Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' H ic
  Rc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G' J jc
  W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
    (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j)
  Wc : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G'
    (GroupSchemeIntersectionR8.group k ic jc) (GroupSchemeIntersectionR8.inclusion k ic jc)
  O : W.quotient ⟶ Q.quotient ⨯ R.quotient
  Oc : Wc.quotient ⟶ Qc.quotient ⨯ Rc.quotient
  hO : W.quotientMap ≫ O = prod.lift Q.quotientMap R.quotientMap
  hOc : Wc.quotientMap ≫ Oc = prod.lift Qc.quotientMap Rc.quotientMap
  phi : G ⟶ G
  phic : G' ⟶ G'
  u : H ⟶ J
  hu : i ≫ phi = u ≫ j
  huc : ic ≫ phic = u ≫ jc
  hF : a.hom ≫ phic = phi ≫ a.hom
  qiso : { E : Q.quotient ≅ Qc.quotient //
    Q.quotientMap ≫ E.hom = a.hom.hom.hom ≫ Qc.quotientMap }

def Result (k : Type) [Field k] (D : Input k) :=
  { E : HomogeneousLangFiberR8.locus k D.Q D.R D.phi D.u D.hu D.O ≅
      HomogeneousLangFiberR8.locus k D.Qc D.Rc D.phic D.u D.huc D.Oc //
    E.hom ≫ HomogeneousLangFiberR8.toQuotient k D.Qc D.Rc D.phic D.u D.huc D.Oc =
      HomogeneousLangFiberR8.toQuotient k D.Q D.R D.phi D.u D.hu D.O ≫ D.qiso.val.hom ∧
    E.hom ≫ HomogeneousLangFiberR8.toOrbit k D.Qc D.Rc D.phic D.u D.huc D.Oc =
      HomogeneousLangFiberR8.toOrbit k D.Q D.R D.phi D.u D.hu D.O ≫
        (HomogeneousLangExplicitComparisonR9.intersectionIso k D.i D.j D.a
          D.ic D.jc D.hic D.hjc D.W D.Wc).hom }

opaque comparison (k : Type) [Field k] (D : Input k) : Result k D :=
  HomogeneousLangExplicitComparisonR9.comparison k
    D.i D.j D.a D.ic D.jc D.hic D.hjc D.Q D.R D.Qc D.Rc D.W D.Wc
    D.O D.Oc D.hO D.hOc D.phi D.phic D.u D.hu D.huc D.hF D.qiso

end Feit.HomogeneousLangComparisonContextR9
