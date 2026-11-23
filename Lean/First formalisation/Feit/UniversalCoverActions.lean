import Feit.UniversalCentralCover

/-!
# Kernel and inner-action compatibility of universal-cover lifts

The automorphism lifts preserve the actual covering kernel. Inner
automorphisms lift to inner automorphisms, so a lifted group containing
the quotient's inner automorphisms contains those of the cover as well.
These are consequences of the universal property, not additional fields.
-/

noncomputable section

namespace Feit.UniversalPerfectCentralCover

universe u
variable {T S : Type u} [Group T] [Group S]
variable (C : UniversalPerfectCentralCover T S)

theorem automorphismLift_mem_kernel_iff (α : MulAut S) (t : T) :
    C.automorphismLift α t ∈ C.projection.ker ↔ t ∈ C.projection.ker := by
  simp only [MonoidHom.mem_ker, C.automorphismLift_projection]
  exact map_eq_one_iff α α.injective

/-- The covering kernel is preserved by each lifted automorphism. -/
theorem kernel_map_automorphismLift (α : MulAut S) :
    C.projection.ker.map (C.automorphismLift α).toMonoidHom = C.projection.ker := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (C.automorphismLift_mem_kernel_iff α x).mpr hx
  · intro ht
    obtain ⟨x, rfl⟩ := (C.automorphismLift α).surjective t
    exact ⟨x, (C.automorphismLift_mem_kernel_iff α x).mp ht, rfl⟩

/-- The unique lift of an inner automorphism is conjugation by any preimage. -/
theorem automorphismLift_conj (t : T) :
    C.automorphismLift (MulAut.conj (C.projection t)) = MulAut.conj t := by
  have hf : (MulAut.conj t).toMonoidHom = C.liftHom (MulAut.conj (C.projection t)) := by
    apply C.liftHom_unique
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
  ext x
  exact congrArg (fun f : T →* T => f x) hf.symm

/-- Every inner automorphism of the cover lies in the range of the lift. -/
theorem inner_mem_automorphismLift_range (t : T) :
    MulAut.conj t ∈ C.automorphismLift.range :=
  ⟨MulAut.conj (C.projection t), C.automorphismLift_conj t⟩

/-- Lifting a subgroup containing all quotient inner automorphisms retains
every inner automorphism of the cover. -/
theorem inner_mem_lifted_subgroup (A : Subgroup (MulAut S))
    (hA : ∀ s : S, MulAut.conj s ∈ A) (t : T) :
    MulAut.conj t ∈ A.map C.automorphismLift :=
  ⟨MulAut.conj (C.projection t), hA (C.projection t), C.automorphismLift_conj t⟩

end Feit.UniversalPerfectCentralCover
