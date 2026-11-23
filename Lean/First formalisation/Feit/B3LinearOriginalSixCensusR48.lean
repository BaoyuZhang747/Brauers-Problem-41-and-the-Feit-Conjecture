import Feit.B3LinearOriginalSixFamilyR48
import Feit.B3LinearOriginalSixGeneratorsR48
import Feit.B3LinearOriginalRangeCoverageR48

/-! Exhaustion by the six literal original signed ranges. The three shape
projectors sum to one; the existing signed matrix-unit identity and simple
range compression then identify every actual constituent. Conversely every
constructed range occurs by its literal inclusion. No six-census or
constituent assignment is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixCensusR48
open Representation B3LinearOriginalShapeSourceR48 B3LinearOriginalSixFamilyR48
open B3LinearOriginalWholeGeneratorsR48
open scoped BigOperators

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n Tab : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (q : ℝ) (S : ∀ k, RawShape (A:=A k) (n:=n k) (Tab:=Tab k)
    (p k).range.toRepresentation k (q : ℂ))
  (hshape : ∑ k : Fin 3, p k=1)

include hshape in
theorem original_constituent_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (tau : Representation ℂ G W) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ l : Fin 3 × Bool, Nonempty (Representation.Equiv tau
      (signedRange rho p hp A n Tab q S l).range.toRepresentation) := by
  let a (l : Fin 3 × Bool) (j : n l.1) :=
    liftAdd rho (p l.1) (hp l.1) (S l.1).alpha.toAlgHom
      ((S l.1).eta (Matrix.single j (S l.1).i 1))
  let b (l : Fin 3 × Bool) (j : n l.1) :=
    liftAdd rho (p l.1) (hp l.1) (S l.1).alpha.toAlgHom
      ((S l.1).eta (Matrix.single (S l.1).i j 1))
  have hgen := B3LinearOriginalSixGeneratorsR48.original_six_generators rho p hp A n
    (fun k => (S k).alpha.toAlgHom) (fun k => (S k).eta) (fun k => (S k).i)
    (fun k => (S k).normalizedOperator) hshape
  change (∑ l : Fin 3 × Bool, ∑ j : n l.1,
    a l j * signedRange rho p hp A n Tab q S l * b l j)=1 at hgen
  exact B3LinearOriginalRangeCoverageR48.original_constituent_is_signed_range
    rho tau (fun l => n l.1) (signedRange rho p hp A n Tab q S) a b hgen
    (signedRange_irreducible rho p hp A n Tab q S) f hf

private def rangeInclusion (e : IntertwiningMap rho rho) :
    IntertwiningMap e.range.toRepresentation rho where
  toLinearMap := e.range.toSubmodule.subtype
  isIntertwining' _ := rfl

theorem original_signed_occurs (l : Fin 3 × Bool) :
    characterInnerProduct (character rho p hp A n Tab q S l : G → ℂ) rho.character ≠ 0 := by
  let e := signedRange rho p hp A n Tab q S l
  letI := signedRange_irreducible rho p hp A n Tab q S l
  letI : Nontrivial e.range.toRepresentation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) e.range.toRepresentation.asModule
  letI : Nontrivial ↥e.range.toSubmodule :=
    e.range.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
  change characterInnerProduct e.range.toRepresentation.character rho.character ≠ 0
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner e.range.toRepresentation rho).mpr
  refine ⟨rangeInclusion rho e,?_⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : ↥e.range.toSubmodule)
  intro hz
  apply hx
  apply Subtype.ext
  exact congrArg (fun f : IntertwiningMap e.range.toRepresentation rho => f x) hz

include hshape in
theorem original_constituent_support (chi : Irr G) :
    characterInnerProduct (chi : G → ℂ) rho.character ≠ 0 ↔
      chi ∈ Set.range (character rho p hp A n Tab q S) := by
  constructor
  · intro hchi
    letI := chi.realization.irreducible
    have hocc : characterInnerProduct chi.realization.representation.character rho.character ≠ 0 := by
      change characterInnerProduct chi.realization.character rho.character ≠ 0
      rw [Irr.realization_character]
      exact hchi
    obtain ⟨f,hf⟩ := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.realization.representation rho).mp hocc
    obtain ⟨l,⟨E⟩⟩ := original_constituent_equiv rho p hp A n Tab q S hshape
      chi.realization.representation f hf
    refine ⟨l,Subtype.ext ?_⟩
    exact (Representation.char_iso E).symm.trans chi.realization_character
  · rintro ⟨l,rfl⟩
    exact original_signed_occurs rho p hp A n Tab q S l

variable (z : IntertwiningMap rho rho)
  (hz : ∀ x : IntertwiningMap rho rho, Commute z x)
  (hrestrict : ∀ k (x : ↥(p k).range.toSubmodule), z (x : V)=
    ((S k).alpha (((S k).correctedUnit : A k)^2) x : V))

include hp hshape hz hrestrict in
theorem original_constituent_count (hq : 1 < q) :
    Nat.card {chi : Irr G | characterInnerProduct (chi : G → ℂ) rho.character ≠ 0}=6 := by
  have hset : {chi : Irr G | characterInnerProduct (chi : G → ℂ) rho.character ≠ 0}=
      Set.range (character rho p hp A n Tab q S) := by
    ext chi
    exact original_constituent_support rho p hp A n Tab q S hshape chi
  rw [hset]
  exact original_six_character_count rho p hp A n Tab q S z hz hrestrict hq

end Feit.B3LinearOriginalSixCensusR48
