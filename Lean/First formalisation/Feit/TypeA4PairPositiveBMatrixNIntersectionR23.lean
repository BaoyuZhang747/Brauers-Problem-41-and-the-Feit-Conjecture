import Feit.TypeA4PairTorusWeylCartanSupportR23
import Feit.TypeA4PairTorusWeylRootActionR23
import Feit.TypeA4PairQuarterSquareBIntersectionR23

/-! The intersection of the original positive B and torus-Weyl subgroup is
the original matrix torus. Unit-scaled root columns and their actual inverses
force fixed labels; the separately derived Cartan support completes the
entry argument. No Weyl identification or Bruhat axiom is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveBMatrixNIntersectionR23
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairTorusMatricesR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveRootHeightR23
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairPositiveBNontrivialR23 TypeA4PairQuarterSquareBIntersectionR23
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairTorusWeylRootActionR23
open TypeA4PairTorusWeylCartanSupportR23 UnitScaledCoordinatePermutationsR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem positiveB_entry_eq_zero_of_le_of_ne (u : (Matrix Index Index k)ˣ)
    (hu : u ∈ positiveB k) (a b : Index) (hab : height a ≤ height b)
    (hne : a ≠ b) : u.val a b = 0 := by
  obtain ⟨t, ⟨c, rfl⟩, v, hv, rfl⟩ := (mem_positiveB_iff k u).mp hu
  change (Matrix.diagonal (fun z => (weight k c.toAdd z).val) * v.val) a b = 0
  rw [Matrix.diagonal_mul, hasPositiveHeight_of_mem k v hv a b hab,
    Matrix.one_apply_ne hne, mul_zero]

section Nontrivial
variable [Nontrivial k]

theorem root_height_le_of_hasPermutation (u : (Matrix Index Index k)ˣ)
    (hu : u ∈ positiveB k) (f : Equiv.Perm Root)
    (hp : HasPermutation (Sum.inr : Root → Index) u f) (r : Root) :
    height (.inr r) ≤ height (.inr (f r)) := by
  obtain ⟨c, hc⟩ := hp
  have he : u.val (.inr (f r)) (.inr r) = (c r).val := by
    have h := congrFun (hc r) (.inr (f r))
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Pi.single_apply] using h
  by_contra hle
  have hz := positiveB_entry_eq_zero k u hu (.inr (f r)) (.inr r) (lt_of_not_ge hle)
  exact (Units.ne_zero (c r)) (he.symm.trans hz)

theorem positiveB_hasPermutation_eq_one (u : (Matrix Index Index k)ˣ)
    (hu : u ∈ positiveB k) (f : Equiv.Perm Root)
    (hp : HasPermutation (Sum.inr : Root → Index) u f) : f = 1 := by
  have hi := hasPermutation_inv (Sum.inr : Root → Index) hp
  obtain ⟨c, hc⟩ := hp
  apply Equiv.ext
  intro r
  change f r = r
  by_contra hne
  have hback := root_height_le_of_hasPermutation k u⁻¹ ((positiveB k).inv_mem hu)
    f⁻¹ hi (f r)
  change height (.inr (f r)) ≤ height (.inr (f.symm (f r))) at hback
  rw [Equiv.symm_apply_apply] at hback
  have hz := positiveB_entry_eq_zero_of_le_of_ne k u hu (.inr (f r)) (.inr r)
    hback (fun h => hne (Sum.inr_injective h))
  have he : u.val (.inr (f r)) (.inr r) = (c r).val := by
    have h := congrFun (hc r) (.inr (f r))
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Pi.single_apply] using h
  exact (Units.ne_zero (c r)) (he.symm.trans hz)

theorem mem_matrixTorus_of_mem_positiveB_of_mem_matrixN (u : (Matrix Index Index k)ˣ)
    (hb : u ∈ positiveB k) (hn : u ∈ matrixN k) : u ∈ matrixTorus k := by
  let n : matrixN k := ⟨u, hn⟩
  have hp := rootLabelAction_hasPermutation k n
  have hf := positiveB_hasPermutation_eq_one k u hb (rootLabelAction k n) hp
  obtain ⟨c, hc⟩ := hp
  have hfixed (r : Root) : u.val.mulVecLin (rootVector k r) =
      (c r).val • rootVector k r := by
    have h := hc r
    rw [hf] at h
    exact h
  apply mem_matrixTorus_of_opposite_support k u hb
  intro a b hab
  rcases b with i | r
  · rcases a with j | s
    · change (0 : ℤ) < 0 at hab
      omega
    · exact matrixN_cartan_entry k u hn s i
  · have hne : a ≠ (.inr r : Index) := by
      intro h
      subst a
      exact (lt_irrefl _ hab)
    have h := congrFun (hfixed r) a
    simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
      Pi.single_apply, hne] using h

end Nontrivial

theorem positiveB_inf_matrixN : positiveB k ⊓ matrixN k = matrixTorus k := by
  apply le_antisymm
  · intro u hu
    rcases subsingleton_or_nontrivial k with h | h
    · letI := h
      have he : u = 1 := by
        apply Units.ext
        ext a b
        exact Subsingleton.elim _ _
      rw [he]
      exact (matrixTorus k).one_mem
    · letI := h
      exact mem_matrixTorus_of_mem_positiveB_of_mem_matrixN k u hu.1 hu.2
  · exact le_inf (show matrixTorus k ≤ positiveB k from le_sup_left)
      (matrixTorus_le_matrixN k)

end Feit.TypeA4PairPositiveBMatrixNIntersectionR23
