import Feit.RepresentationNestedRangeR15
import Feit.OrdinaryRealization

/-! The signed primitive range inside one original B3 shape is the same
representation as the range of its extended operator on the whole original
induced space. We reuse the literal corner and nested-range equivalences;
no global projector, representation equivalence or character equality is an
input. The actual corrected-square scalar on the selected shape gives the
global eigenvalue relation needed by the three-pair distinctness argument. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalGlobalSignRangesR48
open Representation RepresentationLiteralRangeCornerR14

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (rho : Representation ℂ G V)
  (p : IntertwiningMap rho rho) (hp : IsIdempotentElem p)
  (f : IntertwiningMap p.range.toRepresentation p.range.toRepresentation)

def globalProjector : IntertwiningMap rho rho := (cornerEquiv rho p hp f).val

theorem globalProjector_apply (v : V) :
    globalProjector rho p hp f v =
      (f (⟨p v, v, rfl⟩ : LinearMap.range p.toLinearMap) : V) :=
  cornerEquiv_apply rho p hp f v

theorem globalProjector_support :
    p * globalProjector rho p hp f = globalProjector rho p hp f ∧
      globalProjector rho p hp f * p = globalProjector rho p hp f :=
  (Subsemigroup.mem_corner_iff hp).mp (cornerEquiv rho p hp f).property

theorem globalProjector_idempotent (hf : IsIdempotentElem f) :
    IsIdempotentElem (globalProjector rho p hp f) := by
  exact congrArg (fun z : hp.Corner => z.val) ((hf.map (cornerEquiv rho p hp)).eq)

theorem localOperator_eq :
    RepresentationNestedRangeR15.localOperator rho p (globalProjector rho p hp f) hp
      (globalProjector_support rho p hp f).1 (globalProjector_support rho p hp f).2 = f := by
  change (cornerEquiv rho p hp).symm (cornerEquiv rho p hp f) = f
  exact (cornerEquiv rho p hp).symm_apply_apply f

def originalRangeEquiv : Representation.Equiv f.range.toRepresentation
    (globalProjector rho p hp f).range.toRepresentation := by
  have E := RepresentationNestedRangeR15.rangeEquiv rho p
    (globalProjector rho p hp f) hp
    (globalProjector_support rho p hp f).1 (globalProjector_support rho p hp f).2
  rw [localOperator_eq rho p hp f] at E
  exact E

theorem originalRange_irreducible [IsIrreducible f.range.toRepresentation] :
    IsIrreducible (globalProjector rho p hp f).range.toRepresentation :=
  Feit.isIrreducible_of_representationEquiv (originalRangeEquiv rho p hp f).symm

variable [FiniteDimensional ℂ V]

theorem originalRange_character :
    f.range.toRepresentation.character =
      (globalProjector rho p hp f).range.toRepresentation.character :=
  Representation.char_iso (originalRangeEquiv rho p hp f)

theorem globalProjector_scalar (z : IntertwiningMap rho rho) (c : ℂ)
    (hz : ∀ x : ↥p.range.toSubmodule, z (x : V) = c • (x : V)) :
    z * globalProjector rho p hp f = c • globalProjector rho p hp f := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change z (globalProjector rho p hp f v) = c • globalProjector rho p hp f v
  rw [globalProjector_apply]
  exact hz (f ⟨p v, v, rfl⟩)

end Feit.B3LinearOriginalGlobalSignRangesR48
