import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The centre is the same torus's common root kernel. Torus evaluation and
the actual lattice quotient construct its dual evaluation equivalence; finite
duality then gives its cardinality and the kernel of its normalizer action.
No centre order, centre-dual equivalence, or faithful action is an input. -/
noncomputable section
namespace Feit.E8A4OriginalCenterEvaluationR50

variable {A Q T Z F : Type*} [CommGroup A] [CommGroup Q]
  [Group T] [Group Z] [CommMonoid F]

/-- The primitive torus evaluation and common-root-kernel identification. -/
structure Source where
  latticeQuotient : A →* Q
  quotient_surjective : Function.Surjective latticeQuotient
  torusEvaluation : T ≃* (A →* Fˣ)
  inclusion : Z →* T
  inclusion_injective : Function.Injective inclusion
  root_kernel : ∀ t : T, t ∈ inclusion.range ↔
    ∀ a ∈ latticeQuotient.ker, torusEvaluation t a = 1

namespace Source
variable (S : Source (A := A) (Q := Q) (T := T) (Z := Z) (F := F))

def pointCharacter (z : Z) : Q →* Fˣ :=
  (QuotientGroup.lift S.latticeQuotient.ker (S.torusEvaluation (S.inclusion z))
    (by
      intro a ha
      exact (S.root_kernel (S.inclusion z)).mp ⟨z, rfl⟩ a ha)).comp
    (QuotientGroup.quotientKerEquivOfSurjective S.latticeQuotient
      S.quotient_surjective).symm.toMonoidHom

theorem pointCharacter_apply (z : Z) (a : A) :
    S.pointCharacter z (S.latticeQuotient a) = S.torusEvaluation (S.inclusion z) a := by
  let e := QuotientGroup.quotientKerEquivOfSurjective S.latticeQuotient S.quotient_surjective
  have he : e (QuotientGroup.mk' S.latticeQuotient.ker a) = S.latticeQuotient a := rfl
  change QuotientGroup.lift S.latticeQuotient.ker (S.torusEvaluation (S.inclusion z))
    (fun a ha => (S.root_kernel (S.inclusion z)).mp ⟨z, rfl⟩ a ha)
    (e.symm (S.latticeQuotient a)) = _
  rw [← he, e.symm_apply_apply]
  rfl

def centerEvaluation : Z →* (Q →* Fˣ) where
  toFun := S.pointCharacter
  map_one' := by
    apply MonoidHom.ext
    intro q
    obtain ⟨a, rfl⟩ := S.quotient_surjective q
    rw [S.pointCharacter_apply, map_one, map_one]
    rfl
  map_mul' z z' := by
    apply MonoidHom.ext
    intro q
    obtain ⟨a, rfl⟩ := S.quotient_surjective q
    change S.pointCharacter (z * z') (S.latticeQuotient a) =
      S.pointCharacter z (S.latticeQuotient a) * S.pointCharacter z' (S.latticeQuotient a)
    rw [S.pointCharacter_apply, S.pointCharacter_apply, S.pointCharacter_apply,
      map_mul, map_mul]
    rfl

theorem centerEvaluation_injective : Function.Injective S.centerEvaluation := by
  intro z z' h
  apply S.inclusion_injective
  apply S.torusEvaluation.injective
  apply MonoidHom.ext
  intro a
  have he := DFunLike.congr_fun h (S.latticeQuotient a)
  exact (S.pointCharacter_apply z a).symm.trans (he.trans (S.pointCharacter_apply z' a))

theorem centerEvaluation_surjective : Function.Surjective S.centerEvaluation := by
  intro chi
  let t := S.torusEvaluation.symm (chi.comp S.latticeQuotient)
  have ht : t ∈ S.inclusion.range := (S.root_kernel t).mpr (by
    intro a ha
    change S.torusEvaluation (S.torusEvaluation.symm (chi.comp S.latticeQuotient)) a = 1
    rw [S.torusEvaluation.apply_symm_apply]
    change chi (S.latticeQuotient a) = 1
    rw [show S.latticeQuotient a = 1 from ha, map_one])
  obtain ⟨z, hz⟩ := ht
  refine ⟨z, ?_⟩
  apply MonoidHom.ext
  intro q
  obtain ⟨a, rfl⟩ := S.quotient_surjective q
  change S.pointCharacter z (S.latticeQuotient a) = chi (S.latticeQuotient a)
  rw [S.pointCharacter_apply, hz]
  exact DFunLike.congr_fun (S.torusEvaluation.apply_symm_apply (chi.comp S.latticeQuotient)) a

def centerEquiv : Z ≃* (Q →* Fˣ) :=
  MulEquiv.ofBijective S.centerEvaluation
    ⟨S.centerEvaluation_injective, S.centerEvaluation_surjective⟩

include S in
theorem original_center_card [Finite Q] [HasEnoughRootsOfUnity F (Monoid.exponent Q)] :
    Nat.card Z = Nat.card Q := by
  exact (Nat.card_congr S.centerEquiv.toEquiv).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q F)

/-- Exact covariance of the original evaluation pairing makes the point
action and the lattice-quotient action have the same kernel. -/
theorem original_action_kernel [Finite Q] [HasEnoughRootsOfUnity F (Monoid.exponent Q)]
    {H : Type*} [Group H] (points : H →* Equiv.Perm Z) (weights : H →* Equiv.Perm Q)
    (hpair : ∀ h z q, S.centerEvaluation (points h z) (weights h q) =
      S.centerEvaluation z q) : points.ker = weights.ker := by
  apply Subgroup.ext
  intro h
  constructor
  · intro hp
    change weights h = 1
    apply Equiv.ext
    intro q
    apply (CommGroup.forall_apply_eq_apply_iff Q (M := F)).mp
    intro chi
    obtain ⟨z, rfl⟩ := S.centerEvaluation_surjective chi
    have he := hpair h z q
    rw [show points h = 1 from hp] at he
    exact he
  · intro hw
    change points h = 1
    apply Equiv.ext
    intro z
    apply S.centerEvaluation_injective
    apply MonoidHom.ext
    intro q
    have he := hpair h z q
    rw [show weights h = 1 from hw] at he
    exact he

end Source
set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check Source.pointCharacter
set_option pp.maxSteps 20000 in
#check Source.pointCharacter_apply
set_option pp.maxSteps 20000 in
#check Source.centerEvaluation
set_option pp.maxSteps 20000 in
#check Source.centerEvaluation_injective
set_option pp.maxSteps 20000 in
#check Source.centerEvaluation_surjective
set_option pp.maxSteps 20000 in
#check Source.centerEquiv
set_option pp.maxSteps 20000 in
#check Source.original_center_card
set_option pp.maxSteps 20000 in
#check Source.original_action_kernel
end Feit.E8A4OriginalCenterEvaluationR50
