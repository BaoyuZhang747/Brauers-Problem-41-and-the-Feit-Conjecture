import Feit.E6ProperLeviNonsplitPowerR43

/-! E6 O4/O8 on the original regular embedding. The regular finite group
acts by conjugation on the derived group scheme through a monic inclusion.
Its naturality with Frobenius is derived from the actual ambient scheme
square and the actual regular-point inclusion. In particular no section
from regular finite points to derived finite points is required.
The resulting power is the literal nonsplit kernel power, including the
graph factor; the two excluded odd twisted anti-line routes are unchanged. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviRegularSchemePowerR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

variable (k : Type) [Field k]
  (G T : Grp (Over (Spec (CommRingCat.of k))))
  (i : G ⟶ T) [Mono i.hom.hom]
  {N E : Type*} [Group N] [Group E]
  (rho : E →* MulAut N) (eta : N →* (base k ⟶ T.X))
  (inner : N →* End G) (phi : E) (F0 : End G) (FT : End T)
  (hinner : ∀ n : N, inner n ≫ i = i ≫ innerEnd k T (eta n))
  (hF : F0 ≫ i = i ≫ FT)
  (hpoint : ∀ n : N, pointEnd k FT (eta n) = eta (rho phi n))

include hinner hF hpoint

/-- Restriction of actual ambient conjugation gives naturality on the
derived group scheme, by monomorphism cancellation rather than point density. -/
theorem regular_conjugation_natural (n : N) :
    F0 * inner n = inner (rho phi n) * F0 := by
  have hs : (inner n ≫ F0) ≫ i = (F0 ≫ inner (rho phi n)) ≫ i := by
    calc
      (inner n ≫ F0) ≫ i = inner n ≫ (i ≫ FT) := by
        rw [Category.assoc, hF]
      _ = (i ≫ innerEnd k T (eta n)) ≫ FT := by
        rw [← Category.assoc, hinner]
      _ = i ≫ (FT ≫ innerEnd k T (eta (rho phi n))) := by
        rw [Category.assoc]
        apply congrArg (fun f : End T => i ≫ f)
        change FT * innerEnd k T (eta n) = innerEnd k T (eta (rho phi n)) * FT
        rw [innerEnd_natural, hpoint]
      _ = (F0 ≫ i) ≫ innerEnd k T (eta (rho phi n)) := by
        rw [← Category.assoc, ← hF]
      _ = (F0 ≫ inner (rho phi n)) ≫ i := by
        rw [Category.assoc, ← hinner, ← Category.assoc]
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  exact congrArg (fun f : G ⟶ T => f.hom.hom) hs

/-- Original regular-scheme data supplies the skew-action hpower, retaining
the actual element in the kernel and the original graph-twisted root. -/
theorem cyclic_kernel_skew_power
    (F : End G) (H1 : Subgroup (N ⋊[rho] E)) [H1.Normal]
    (K : H1 →* Aut G) (graphPart : E → End G)
    (hK : ∀ b : H1, (K b).hom = inner b.val.left * graphPart b.val.right)
    (y : N) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' H1 (⟨y, phi⟩ : N ⋊[rho] E)) = r + 1)
    (hroot : F0 ^ (r + 1) = graphPart (phi ^ (r + 1)) * F) :
    (inner y * F0) ^ (r + 1) =
      F ≫ (K (CyclicQuotientActionExtension.powerElement H1
        (⟨y, phi⟩ : N ⋊[rho] E))).hom := by
  exact E6ProperLeviNonsplitPowerR43.cyclic_kernel_skew_power
    k G rho inner phi F0 F
    (regular_conjugation_natural k G T i rho eta inner phi F0 FT hinner hF hpoint)
    H1 K graphPart hK y r horder hroot

end Feit.E6ProperLeviRegularSchemePowerR43
