import Feit.CyclicComplementPowerR4

/-!
# Centralizer slices from the reviewed complement theorem

For a normal finite subgroup with a cyclic coprime complement, every element
of the generator coset is conjugate under that normal subgroup to an element
of the centralizer slice. The quotient is proved abelian, so the published
solvability alternative is discharged rather than added as a new premise.
-/

noncomputable section
open scoped IsMulCommutative
namespace Feit.CyclicComplementSliceR4
open CyclicComplementPowerR4

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
  (z : G) (hcomp : N.IsComplement' (Subgroup.zpowers z))

include hcomp in
theorem quotient_solvable : Group.IsSolvable (G ⧸ N) := by
  let f := (QuotientGroup.mk' N).comp (Subgroup.zpowers z).subtype
  have hf : Function.Surjective f :=
    (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcomp.symm).2
  exact Group.isSolvable_of_surjective hf

include hcomp in
/-- The existence premise of the R3 average is now derived from general
complement conjugacy and actual finite coprime group data. -/
theorem centralizer_slice (input : ComplementConjugacyInputR3.PublishedInput)
    (hcop : (Nat.card N).Coprime (orderOf z)) (u : N) :
    ∃ a v : N, Commute z v.val ∧ a.val * (z * v.val) * a.val⁻¹ = z * u.val := by
  obtain ⟨b, hbcomm, hbq, hborder, hbcomp⟩ := exists_power_complement N z hcomp hcop u
  have hcindex : (Nat.card N).Coprime N.index := by
    have he : Nat.card (Subgroup.zpowers z) = N.index := hcomp.card_right
    rw [cyclic_card] at he
    rwa [← he]
  obtain ⟨a, ha⟩ := ComplementNormalConjugatorR4.from_published_input input N hcindex
    (Or.inr (quotient_solvable N z hcomp)) (Subgroup.zpowers b) (Subgroup.zpowers z)
    hbcomp hcomp
  let c := MulAut.conj a.val
  have hab : c b ∈ Subgroup.zpowers z := by
    rw [← ha]
    exact Subgroup.mem_map.mpr ⟨b, Subgroup.mem_zpowers b, rfl⟩
  have haq : QuotientGroup.mk' N a.val = 1 :=
    (QuotientGroup.eq_one_iff _).mpr a.property
  have hcb : c b = z := by
    have hf := (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcomp.symm).1
    have he : QuotientGroup.mk' N (c b) = QuotientGroup.mk' N z := by
      change QuotientGroup.mk' N (a.val * b * a.val⁻¹) = _
      simp only [map_mul, map_inv, haq, one_mul, inv_one, mul_one, hbq]
    exact congrArg Subtype.val (hf (show (QuotientGroup.mk' N) ((⟨c b, hab⟩ : Subgroup.zpowers z) : G) =
      (QuotientGroup.mk' N) ((⟨z, Subgroup.mem_zpowers z⟩ : Subgroup.zpowers z) : G) from he))
  have hcv : Commute z (c (z * u.val)) := by
    have hh : Commute (c b) (c (z * u.val)) := hbcomm.map c.toMonoidHom
    rwa [hcb] at hh
  have hvN : z⁻¹ * c (z * u.val) ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (z⁻¹ * (a.val * (z * u.val) * a.val⁻¹)) = 1
    simp only [map_mul, map_inv, haq, one_mul, inv_one, mul_one,
      show QuotientGroup.mk' N u.val = 1 from (QuotientGroup.eq_one_iff _).mpr u.property,
      mul_one, inv_mul_cancel]
  let v : N := ⟨z⁻¹ * c (z * u.val), hvN⟩
  refine ⟨a⁻¹, v, ?_, ?_⟩
  · exact (Commute.refl z).inv_right.mul_right hcv
  · change a.val⁻¹ * (z * (z⁻¹ * (a.val * (z * u.val) * a.val⁻¹))) *
      (a.val⁻¹)⁻¹ = z * u.val
    group

end Feit.CyclicComplementSliceR4
