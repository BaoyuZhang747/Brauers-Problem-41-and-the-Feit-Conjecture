import Feit.E7A1D6OriginalAdjointProjectionR56
import Feit.E8RealOddOriginalLangFixedR50

/-! Apply the retained standard Lang theorem to the SAME connected centre
model in the original D4 adjoint quotient. Its point-group equivalence lands
in the literal kernel of q and intertwines the same positive Frobenius.
No kernel Lang solution or finite-point quotient surjectivity is supplied. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E7A1D6OriginalAdjointLangR56
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

variable (Fbase K : Type) [Field Fbase] [Fintype Fbase] [Field K] [Algebra Fbase K]
  [IsAlgClosed K]
  {Lbar Hbar L H : Type} [Group Lbar] [Group Hbar] [Group L] [Group H]
  (q : Lbar →* Hbar) (F : Lbar →* Lbar) (FH : Hbar →* Hbar)
  (hcov : ∀ x, q (F x) = FH (q x))
  (eL : L ≃* E8RealOddOriginalFixedQuotientR50.fixed F)
  (eH : E8RealOddOriginalFixedQuotientR50.fixed FH ≃* H)
  (Z : Grp (Over (Spec (CommRingCat.of K)))) (FZ : End Z)
  (eZ : (base K ⟶ Z.X) ≃* q.ker)
  (hforward : ∀ z, (eZ (pointEnd K FZ z) : Lbar) = F (eZ z))
  (hLang : LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain Fbase K Z FZ)

include hforward hLang hDomain in
/-- The exact connected-centre model supplies the missing kernel Lang law. -/
theorem originalProjection_surjective (hq : Function.Surjective q) :
    Function.Surjective
      (E7A1D6OriginalAdjointProjectionR56.originalProjection q F FH hcov eL eH) := by
  exact E7A1D6OriginalAdjointProjectionR56.originalProjection_surjective
    q F FH hcov eL eH hq
    (E8RealOddOriginalLangFixedR50.original_kernel_lang
      Fbase K Z FZ q.ker eZ F hforward hLang hDomain)

end Feit.E7A1D6OriginalAdjointLangR56
