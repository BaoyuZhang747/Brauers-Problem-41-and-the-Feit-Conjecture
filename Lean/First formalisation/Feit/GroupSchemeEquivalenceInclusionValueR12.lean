import Feit.EquivalenceInclusionValueR12
import Feit.GroupSchemeNormTransportR12

/-! The value of the SAME transported inclusion, with its hypothesis and
conclusion stated directly as composition of scheme points. The conversion
from a point homomorphism is confined to abstract group schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeEquivalenceInclusionValueR12
open AlgebraicSchemeActionR8

variable (k : Type) [Field k]
  {H G : Grp (Over (Spec (CommRingCat.of k)))}
  {M N : Type*} [Group M] [Group N]
  (A : Subgroup (base k ⟶ H.X)) (B : Subgroup (base k ⟶ G.X))

theorem inclusion_value (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N)
    (i : H ⟶ G)
    (h : ∀ g : M, (eM g).val ≫ i.hom.hom = (eG (incl g)).val) (q : A) :
    (EquivalenceInclusionValueR12.inclusion A B eM eG incl q).val =
      q.val ≫ i.hom.hom := by
  have he := h (eM.symm q)
  rw [eM.apply_symm_apply] at he
  exact he.symm

end Feit.GroupSchemeEquivalenceInclusionValueR12
