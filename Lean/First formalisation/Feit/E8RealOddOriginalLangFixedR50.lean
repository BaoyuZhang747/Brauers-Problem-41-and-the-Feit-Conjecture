import Feit.E8RealOddOriginalFixedQuotientR50
import Feit.E7MixedOriginalLangWitnessR50

/-! Apply the retained general same-subgroup Lang witness to the original
connected centralizer X, then to its fixed-normalizer quotient. The E7-named
parent's general subgroup theorem contains no E7-specific hypothesis. The
registered Lang statement, actual finite model, point-group equivalence and
positive Frobenius square are the precise structural inputs; no Lang
solution, fixed-normalizer lift, section or splitting is an input. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8RealOddOriginalLangFixedR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11 E8RealOddOriginalFixedQuotientR50

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigmaX : End G)
  {N A : Type} [Group N] [Group A]
  (X : Subgroup N) (eX : (base L ⟶ G.X) ≃* X) (sigma : N →* N)
  (hforward : ∀ x, (eX (pointEnd L sigmaX x) : N) = sigma (eX x))
  (hLang : LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigmaX)

include eX hforward hLang hDomain

/-- The same connected-X Lang map, obtained from the already checked
positive-iterate witness at r=1 and the inverse of the requested target. -/
theorem original_kernel_lang (t : N) (ht : t ∈ X) :
    ∃ b : N, b ∈ X ∧ b⁻¹ * sigma b = t := by
  obtain ⟨b, hb, heq⟩ := E7MixedOriginalLangWitnessR50.exists_in_original_subgroup
    F L G sigmaX X eX sigma hforward hLang hDomain 1 (by decide)
      ⟨t⁻¹, X.inv_mem ht⟩ 1 1
  exact ⟨b, hb, by
    simpa only [Function.iterate_one, Nat.one_mul, pow_one, inv_inv] using heq⟩

theorem original_fixed_normalizer_quotient
    (q : N →* A) (hkernel : q.ker = X)
    (hq : Function.Surjective q) (hF : ∀ x, q (sigma x) = q x) :
    Function.Surjective (fixedProjection q sigma) ∧
      (fixedProjection q sigma).ker = X.subgroupOf (fixed sigma) := by
  exact ⟨original_fixed_projection_surjective q sigma X hkernel hq hF
      (original_kernel_lang F L G sigmaX X eX sigma hforward hLang hDomain),
    fixedProjection_kernel q sigma X hkernel⟩

/-- For each original F+ or F-, derive quotient fixedness from the split
Frobenius and its inner twist, while retaining the SAME X-model square. -/
theorem original_twisted_fixed_normalizer_quotient [IsMulCommutative A]
    (q : N →* A) (hkernel : q.ker = X) (hq : Function.Surjective q)
    (Fq : N →* N) (hFq : ∀ x, q (Fq x) = q x) (n : N)
    (htwist : sigma = (MulAut.conj n).toMonoidHom.comp Fq) :
    Function.Surjective (fixedProjection q sigma) ∧
      (fixedProjection q sigma).ker = X.subgroupOf (fixed sigma) := by
  apply original_fixed_normalizer_quotient F L G sigmaX X eX sigma
    hforward hLang hDomain q hkernel hq
  intro x
  rw [htwist]
  exact original_twisted_quotient_identity q Fq hFq n x

set_option pp.maxSteps 20000 in
#check original_kernel_lang
set_option pp.maxSteps 20000 in
#check original_fixed_normalizer_quotient
set_option pp.maxSteps 20000 in
#check original_twisted_fixed_normalizer_quotient

end Feit.E8RealOddOriginalLangFixedR50
