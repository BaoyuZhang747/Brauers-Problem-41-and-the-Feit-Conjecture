import Mathlib.GroupTheory.Index

/-! Original D4 full-triality outer actor: A is the actual subgroup of
field x graph automorphisms and contains the graph C3. When A is not
contained in field x C3, its graph projection is onto. Consequently the
actual inverse-image actors A2 and A3 have indices3 and2. Only the standard
indices of C2 and C3 in S3 are source inputs; their pullbacks in A are proved.
This supplies the numerical inputs for the retained common-fibre3-2 join.
No splitting or complement of the full lower pair stabilizer is assumed. -/

namespace Feit.EvenDOriginalActorIndicesR46

variable {P G : Type*} [Group P] [Group G]
  (A : Subgroup (P × G)) (C3 C2 : Subgroup G)

/-- The literal graph projection of the original outer stabilizer. -/
def graphProjection : A →* G := (MonoidHom.snd P G).comp A.subtype

/-- The actual graph C3 and any original actor outside it generate the
whole graph projection, using the standard index-two subgroup law. -/
theorem original_graph_surjective
    (hC3 : ∀ g ∈ C3, (1,g) ∈ A) (hindex3 : C3.index=2)
    (hout : ∃ z : A, z.val.2 ∉ C3) :
    Function.Surjective (graphProjection A) := by
  intro g
  by_cases hg : g ∈ C3
  · exact ⟨⟨(1,g),hC3 g hg⟩,rfl⟩
  obtain ⟨z,hz⟩ := hout
  have hzinv : z.val.2⁻¹ ∉ C3 := by
    intro h
    exact hz (by simpa only [inv_inv] using C3.inv_mem h)
  have hm : g*z.val.2⁻¹ ∈ C3 :=
    (Subgroup.mul_mem_iff_of_index_two hindex3).mpr
      ⟨fun h => False.elim (hg h),fun h => False.elim (hzinv h)⟩
  refine ⟨(⟨(1,g*z.val.2⁻¹),hC3 _ hm⟩ : A)*z,?_⟩
  change (g*z.val.2⁻¹)*z.val.2=g
  exact inv_mul_cancel_right g z.val.2

/-- The indices required in the manuscript's common-fibre induction are
outputs for the original A. The C2/C3 indices are the standard S3 inputs. -/
theorem original_actor_indices
    (hC3 : ∀ g ∈ C3, (1,g) ∈ A)
    (hindex3 : C3.index=2) (hindex2 : C2.index=3)
    (hout : ∃ z : A, z.val.2 ∉ C3) :
    (C2.comap (graphProjection A)).index=3 ∧
      (C3.comap (graphProjection A)).index=2 := by
  have hs := original_graph_surjective A C3 hC3 hindex3 hout
  exact ⟨(C2.index_comap_of_surjective hs).trans hindex2,
    (C3.index_comap_of_surjective hs).trans hindex3⟩

end Feit.EvenDOriginalActorIndicesR46
