import Feit.MatrixProductConstituentRangesR2
import Feit.RepresentationLiteralRangeCornerR14
import Feit.OrdinaryRealization

/-! Exhaust the original six B3 ranges from the literal matrix-unit identity.
The identity is produced by OriginalWholeGenerators on the three actual
shape corners. A nonzero constituent map must have a nonzero compression
into one of the signed ranges; the existing simple-module theorem makes
that map an equivalence. No enumeration or constituent assignment is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalRangeCoverageR48
open Representation RepresentationIdempotentCornerR2 RepresentationLiteralRangeCornerR14
open scoped BigOperators

section Modules
variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup S] [Module R S]
  (n : Fin 3 × Bool → Type*) [∀ l, Fintype (n l)]
  (e : Fin 3 × Bool → Module.End R M)
  (a b : ∀ l, n l → Module.End R M)
  (hgen : (∑ l : Fin 3 × Bool, ∑ j : n l, a l j * e l * b l j)=1)

include hgen in
theorem original_nonzero_compression (f : S →ₗ[R] M) (hf : f ≠ 0) :
    ∃ l : Fin 3 × Bool, ∃ j : n l,
      MatrixProductConstituentRangesR2.rangeHom (e l) (b l j) f ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply hf
  ext x
  have hs := congrArg (fun z : Module.End R M => z (f x)) hgen
  simp only [LinearMap.sum_apply,Module.End.mul_apply,Module.End.one_apply] at hs
  have hz (l : Fin 3 × Bool) (j : n l) : e l (b l j (f x))=0 :=
    congrArg (fun t => (t x).val) (hn l j)
  change f x=0
  simpa only [hz,map_zero,Finset.sum_const_zero] using hs.symm

include hgen in
theorem original_range_equiv [IsSimpleModule R S]
    (hsimple : ∀ l, IsSimpleModule R (LinearMap.range (e l)))
    (f : S →ₗ[R] M) (hf : f ≠ 0) :
    ∃ l : Fin 3 × Bool, Nonempty (S ≃ₗ[R] LinearMap.range (e l)) := by
  obtain ⟨l,j,hj⟩ := original_nonzero_compression n e a b hgen f hf
  letI := hsimple l
  exact ⟨l,⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hj)⟩⟩
end Modules

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (rho : Representation ℂ G V) (tau : Representation ℂ G W)
  [IsIrreducible tau]
  (n : Fin 3 × Bool → Type*) [∀ l, Fintype (n l)]
  (e : Fin 3 × Bool → IntertwiningMap rho rho)
  (a b : ∀ l, n l → IntertwiningMap rho rho)
  (hgen : (∑ l : Fin 3 × Bool, ∑ j : n l, a l j * e l * b l j)=1)
  (hirr : ∀ l, IsIrreducible (e l).range.toRepresentation)

include hgen hirr in
theorem original_constituent_is_signed_range
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ l : Fin 3 × Bool, Nonempty (Representation.Equiv tau (e l).range.toRepresentation) := by
  let A := IntertwiningMap.equivAlgEnd rho
  have hsum : (∑ l : Fin 3 × Bool, ∑ j : n l, A (a l j) * A (e l) * A (b l j))=1 := by
    simpa only [map_sum,map_mul,map_one] using congrArg A hgen
  have hs (l : Fin 3 × Bool) : IsSimpleModule (MonoidAlgebra ℂ G) (Range rho (e l)) := by
    letI := hirr l
    exact IsSimpleModule.congr (moduleRangeEquiv rho (e l)).symm
  have hf' : IntertwiningMap.equivLinearMapAsModule tau rho f ≠ 0 := by
    intro hz
    apply hf
    exact (IntertwiningMap.equivLinearMapAsModule tau rho).injective (hz.trans (map_zero _).symm)
  obtain ⟨l,⟨E⟩⟩ := original_range_equiv n (fun l => A (e l))
    (fun l j => A (a l j)) (fun l j => A (b l j)) hsum hs
    (IntertwiningMap.equivLinearMapAsModule tau rho f) hf'
  let L := E.trans (moduleRangeEquiv rho (e l)).symm
  let t := (IntertwiningMap.equivLinearMapAsModule tau (e l).range.toRepresentation).symm L.toLinearMap
  exact ⟨l,⟨t.ofBijective L.bijective⟩⟩

end Feit.B3LinearOriginalRangeCoverageR48
