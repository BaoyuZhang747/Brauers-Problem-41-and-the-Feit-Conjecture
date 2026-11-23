import Feit.SpectralMultiplicityCommonLevelR8
import Feit.WeightCentralizerLangR7

/-! Integer coordinates for the actual finite eigenvalue fibers. Their
universal weight centralizer is proved equal to the genuine ordinary GL
centralizer of the diagonal matrix. This supplies the concrete carrier for
block-cycle Lang; the weight coding asserts no eigenvalue ordering. -/
noncomputable section
open scoped Classical
namespace Feit.SpectralCentralizerWeightsR8
open Matrix ProjectiveDiagonalCentralizerR6
variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I] (lam : I→Lˣ)

local instance supportFinite : Finite (Set.range lam) := (Set.finite_range lam).to_subtype
local instance supportFintype : Fintype (Set.range lam) := Fintype.ofFinite _

def weights (i : I) : ℤ := ((Fintype.equivFin (Set.range lam) ⟨lam i,⟨i,rfl⟩⟩).val:ℤ)

theorem weights_eq (i j : I) : weights L I lam i=weights L I lam j ↔ lam i=lam j := by
  change ((Fintype.equivFin (Set.range lam) ⟨lam i,⟨i,rfl⟩⟩).val:ℤ)=
    ((Fintype.equivFin (Set.range lam) ⟨lam j,⟨j,rfl⟩⟩).val:ℤ) ↔ _
  rw [Int.natCast_inj,Fin.val_inj,(Fintype.equivFin (Set.range lam)).injective.eq_iff]
  exact Subtype.ext_iff

theorem centralizer_eq : GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L=
    Subgroup.centralizer {diagonalUnit L I lam} := by
  ext g
  rw [GeneralLinearWeightCentralizerR6.mem_centralizer,
    mem_ordinaryCentralizer_iff_entries]
  simp only [ne_eq,weights_eq]

theorem matching_preserves (phi : MulAut Lˣ) (p : Equiv.Perm I)
    (hp : ∀i,lam (p i)=phi (lam i)) (i j : I) :
    weights L I lam (p i)=weights L I lam (p j) ↔ weights L I lam i=weights L I lam j := by
  rw [weights_eq,weights_eq,hp,hp,phi.injective.eq_iff]

end Feit.SpectralCentralizerWeightsR8
