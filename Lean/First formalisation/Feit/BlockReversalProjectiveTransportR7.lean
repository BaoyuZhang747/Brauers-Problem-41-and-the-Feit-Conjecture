import Feit.BlockReversalMatrixTransportR7
import Feit.FullProjectiveCentralizerR6

/-! The SAME actual permutation matrix transports the projective block
subgroup, full algebraic centralizers and rational fixed points. Projective
Frobenius actions are pinned on every GL lift; no selected parameter or
centralizer containment is supplied by an opaque record. -/

noncomputable section
namespace Feit.BlockReversalProjectiveTransportR7
open Matrix MatrixPermutationConjugationR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerSemilinearR6 WeightCentralizerFrobeniusPowerR6
open BlockReversalMatrixTransportR7

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def projective (r : Equiv.Perm I) : MulAut (ProjGenLinGroup I L) :=
  MulAut.conj (ProjGenLinGroup.mk (permutationUnit L r))

theorem projective_mk (r : Equiv.Perm I) (g : GeneralLinearGroup I L) :
    projective I L r (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (reindex I L r g) := by
  change ProjGenLinGroup.mk (permutationUnit L r)*ProjGenLinGroup.mk g*
    (ProjGenLinGroup.mk (permutationUnit L r))⁻¹=_
  rw [reindex_conjugation,map_mul,map_mul,map_inv]

theorem projective_block_mem (w : I → ℤ) (r : Equiv.Perm I)
    (hw : ∀ i j,w (r i)=w (r j) ↔ w i=w j) (x : ProjGenLinGroup I L) :
    projective I L r x∈(centralizer I w L).map ProjGenLinGroup.mk ↔
      x∈(centralizer I w L).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨(reindex I L r).symm g,?_,?_⟩
    · apply (reindex_mem I w L r hw _).mp
      simpa only [MulEquiv.apply_symm_apply,SetLike.mem_coe] using hg
    · apply (projective I L r).injective
      rw [projective_mk,MulEquiv.apply_symm_apply]
      exact he
  · rintro ⟨g,hg,rfl⟩
    exact ⟨reindex I L r g,(reindex_mem I w L r hw g).mpr hg,(projective_mk I L r g).symm⟩

theorem projective_commute_iff (r : Equiv.Perm I) (x s : ProjGenLinGroup I L) :
    Commute (projective I L r x) (projective I L r s) ↔ Commute x s := by
  change projective I L r x*projective I L r s=
    projective I L r s*projective I L r x ↔ x*s=s*x
  rw [←map_mul,←map_mul]
  exact (projective I L r).injective.eq_iff

theorem full_centralizer_contained_iff (w : I → ℤ) (r : Equiv.Perm I)
    (hw : ∀ i j,w (r i)=w (r j) ↔ w i=w j) (s : ProjGenLinGroup I L) :
    (∀ x : ProjGenLinGroup I L, Commute x (projective I L r s) →
      x∈(centralizer I w L).map ProjGenLinGroup.mk) ↔
    (∀ x : ProjGenLinGroup I L, Commute x s →
      x∈(centralizer I w L).map ProjGenLinGroup.mk) := by
  constructor
  · intro h x hx
    exact (projective_block_mem I L w r hw x).mp
      (h _ ((projective_commute_iff I L r x s).mpr hx))
  · intro h y hy
    obtain ⟨x,rfl⟩ := (projective I L r).surjective y
    exact (projective_block_mem I L w r hw x).mpr
      (h x ((projective_commute_iff I L r x s).mp hy))

variable (e r : Equiv.Perm I) (hr : r*e*r⁻¹=e⁻¹)
  (b : Bool) (f : L ≃+* L)
  (Qplus Qminus : MulAut (ProjGenLinGroup I L))
  (hplus : ∀ g : GeneralLinearGroup I L,
    Qplus (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (ambient I L e b f g))
  (hminus : ∀ g : GeneralLinearGroup I L,
    Qminus (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (ambient I L e⁻¹ b f g))

include hr hplus hminus in
theorem projective_square (x : ProjGenLinGroup I L) :
    projective I L r (Qplus x)=Qminus (projective I L r x) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [hplus,projective_mk,projective_mk,hminus,ambient_square I L e r hr b f]

include hr hplus hminus in
theorem projective_fixed_iff (x : ProjGenLinGroup I L) :
    Qminus (projective I L r x)=projective I L r x ↔ Qplus x=x := by
  rw [←projective_square I L e r hr b f Qplus Qminus hplus hminus]
  exact (projective I L r).injective.eq_iff

include hr hplus hminus in
theorem rational_full_centralizer_contained_iff (w : I → ℤ)
    (hw : ∀ i j,w (r i)=w (r j) ↔ w i=w j) (s : ProjGenLinGroup I L) :
    (∀ x : ProjGenLinGroup I L, Qminus x=x → Commute x (projective I L r s) →
      x∈(centralizer I w L).map ProjGenLinGroup.mk) ↔
    (∀ x : ProjGenLinGroup I L, Qplus x=x → Commute x s →
      x∈(centralizer I w L).map ProjGenLinGroup.mk) := by
  constructor
  · intro h x hx hc
    exact (projective_block_mem I L w r hw x).mp (h _
      ((projective_fixed_iff I L e r hr b f Qplus Qminus hplus hminus x).mpr hx)
      ((projective_commute_iff I L r x s).mpr hc))
  · intro h y hy hc
    obtain ⟨x,rfl⟩ := (projective I L r).surjective y
    exact (projective_block_mem I L w r hw x).mpr (h x
      ((projective_fixed_iff I L e r hr b f Qplus Qminus hplus hminus x).mp hy)
      ((projective_commute_iff I L r x s).mp hc))

end Feit.BlockReversalProjectiveTransportR7
