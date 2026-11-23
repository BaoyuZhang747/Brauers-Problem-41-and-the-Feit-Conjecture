import Feit.DeterminantRestrictionCountsR4
import Mathlib.GroupTheory.Index

/-! A finite determinant-index sandwich constructs actual kernel corrections.
The supplied subgroup is contained in actual character inertia; its determinant
image index is the actual number of restriction constituents. The old Clifford
orbit count then forces the two determinant images to agree. Existing mathlib
index-map and strict-antitonicity theorems do the index step.

The final endpoint constructs g=n*s with n in the literal determinant kernel
and s in the given subgroup. No factorization, image equality, or transporter
is assumed. In source applications the subgroup is the actual graded-datum
stabilizer; its inclusion in inertia is separately proved from pair invariance
and the explicitly OPEN total eta multiplicity-one obligation. -/

noncomputable section
namespace Feit.OrdinaryInertiaKernelCorrectionR6

section Groups
variable {G A : Type*} [Group G] [Group A] [Finite A]
  (δ : G →* A) (hδ : Function.Surjective δ) (S I : Subgroup G)

include hδ in
/-- Equal finite image index and the two genuine subgroup inclusions produce
the kernel-times-stabilizer factorization, with both factors constructed. -/
theorem exists_kernel_mul_of_index (hSI : S ≤ I) (hker : δ.ker ≤ I)
    (hindex : I.index = (δ.comp S.subtype).range.index)
    (g : G) (hg : g ∈ I) :
    ∃ (n : δ.ker) (s : S), g = (n : G) * (s : G) := by
  have hmapIndex : (I.map δ).index = (S.map δ).index := by
    rw [Subgroup.index_map_eq I hδ hker]
    simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hindex
  have hle : S.map δ ≤ I.map δ := Subgroup.map_mono hSI
  have himage : S.map δ = I.map δ := by
    apply le_antisymm hle
    by_contra hnot
    have hlt := Subgroup.index_strictAnti (lt_of_le_not_ge hle hnot)
    exact (Nat.ne_of_lt hlt) hmapIndex
  have hgmap : δ g ∈ S.map δ := by
    rw [himage]
    exact Subgroup.mem_map_of_mem δ hg
  obtain ⟨s, hs, hsg⟩ := Subgroup.mem_map.mp hgmap
  have hn : g * s⁻¹ ∈ δ.ker := by
    change δ (g * s⁻¹) = 1
    rw [map_mul, map_inv, hsg, mul_inv_cancel]
  refine ⟨⟨g * s⁻¹, hn⟩, ⟨s, hs⟩, ?_⟩
  simp [mul_assoc]
end Groups

section Characters
variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range) (hδ : Function.Surjective δ)
  (rho : Irr G) (theta : Irr H) (htheta : Irr.LiesAbove j theta rho)
  (S : Subgroup G)

include hδ htheta in
/-- The index premise is the literal restriction-constituent count. The inertia
index and its containment of the determinant kernel are old proved facts. -/
theorem exists_kernel_mul_of_constituent_count
    (hSI : S ≤ DeterminantRestrictionCountsR4.inertia δ j hj hker theta)
    (hcount : Nat.card {xi : Irr H // Irr.LiesAbove j xi rho} =
      (δ.comp S.subtype).range.index)
    (g : G) (hg : g ∈ DeterminantRestrictionCountsR4.inertia δ j hj hker theta) :
    ∃ (n : δ.ker) (s : S), g = (n : G) * (s : G) := by
  let : Finite A := Finite.of_surjective δ hδ
  apply exists_kernel_mul_of_index δ hδ S
    (DeterminantRestrictionCountsR4.inertia δ j hj hker theta) hSI
    (NormalRepresentationInertia.normal_le_inertia δ.ker
      (DeterminantRestrictionCountsR4.kernelCharacter δ j hj hker theta).realization.representation)
    _ g hg
  exact (DeterminantRestrictionCountsR4.constituents_card_eq_inertia_index
    δ j hj hker rho theta htheta).symm.trans hcount
end Characters

end Feit.OrdinaryInertiaKernelCorrectionR6
