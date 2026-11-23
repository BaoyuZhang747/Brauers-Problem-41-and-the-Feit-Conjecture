import Feit.HomogeneousLangComparisonContextR9
import Feit.TwoProjectionTransportR9

/-! Identify the two exact comparison result types while the context remains
abstract. Concrete callers use this equality without reducing the full input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.HomogeneousLangTwoProjectionResultR10

theorem result_eq (k : Type) [Field k]
    (D : HomogeneousLangComparisonContextR9.Input k) :
    HomogeneousLangComparisonContextR9.Result k D =
  TwoProjectionTransportR9.Result
    (HomogeneousLangFiberR8.locus k D.Q D.R D.phi D.u D.hu D.O)
    (HomogeneousLangFiberR8.locus k D.Qc D.Rc D.phic D.u D.huc D.Oc)
    D.Q.quotient D.Qc.quotient D.W.quotient D.Wc.quotient
    (HomogeneousLangFiberR8.toQuotient k D.Q D.R D.phi D.u D.hu D.O)
    (HomogeneousLangFiberR8.toQuotient k D.Qc D.Rc D.phic D.u D.huc D.Oc)
    (HomogeneousLangFiberR8.toOrbit k D.Q D.R D.phi D.u D.hu D.O)
    (HomogeneousLangFiberR8.toOrbit k D.Qc D.Rc D.phic D.u D.huc D.Oc)
    (D.qiso.val)
    (HomogeneousLangExplicitComparisonR9.intersectionIso k D.i D.j D.a D.ic D.jc D.hic D.hjc D.W D.Wc) := rfl

end Feit.HomogeneousLangTwoProjectionResultR10
