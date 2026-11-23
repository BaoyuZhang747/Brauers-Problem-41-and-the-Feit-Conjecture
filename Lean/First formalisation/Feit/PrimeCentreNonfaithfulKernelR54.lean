import Feit.PerfectCentralSimpleGenerationR3
import Feit.UniversalCentralQuotient
import Feit.Ordinary
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The exact nonfaithful kernel branch for covers with centre of order two
or three. The retained normal-subgroup theorem is reused. The top kernel,
including the trivial character, is handled explicitly. No faithfulness,
kernel containment, or source-condition outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.PrimeCentreNonfaithfulKernelR54

variable {G M : Type*} [Group G] [Monoid M]

/-- A noninjective homomorphism kills the prime-order centre of a perfect
group with simple central quotient, including the top-kernel case. -/
theorem center_le_kernel [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (f : G →* M) (hprime : (Nat.card (Subgroup.center G)).Prime)
    (hnon : ¬ Function.Injective f) : Subgroup.center G ≤ f.ker := by
  classical
  by_cases htop : f.ker = ⊤
  · rw [htop]
    exact le_top
  have hcentral : f.ker ≤ Subgroup.center G := by
    by_contra h
    exact htop (PerfectCentralSimpleGenerationR3.normal_eq_top_of_not_le_center f.ker h)
  letI : Fact (Nat.card (Subgroup.center G)).Prime := ⟨hprime⟩
  rcases (f.ker.subgroupOf (Subgroup.center G)).eq_bot_or_eq_top_of_prime_card with hb | ht
  · exfalso
    apply hnon
    apply f.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro g hg
    have hz : (⟨g, hcentral hg⟩ : Subgroup.center G) ∈
        f.ker.subgroupOf (Subgroup.center G) := hg
    have heq : (⟨g, hcentral hg⟩ : Subgroup.center G) = 1 := by
      simpa only [hb, Subgroup.mem_bot] using hz
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val heq)
  · intro g hg
    have hz : (⟨g, hg⟩ : Subgroup.center G) ∈
        f.ker.subgroupOf (Subgroup.center G) := by
      rw [ht]
      trivial
    exact hz

variable {U S : Type} [Group U] [Group S]

/-- The actual universal-cover projection kernel is killed by the same
nonfaithful representation. Simplicity is transported through its actual
quotient isomorphism, rather than postulated for a new model. -/
theorem projection_kernel_le [IsSimpleGroup S]
    (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (chi : OrdinaryIrreducibleCharacter U)
    (hprime : (Nat.card (Subgroup.center U)).Prime)
    (hnon : ¬ Function.Injective chi.representation) :
    C.projection.ker ≤ chi.representation.ker := by
  letI : Group.IsPerfect U := C.perfect
  let e : (U ⧸ Subgroup.center U) ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq (C.center_eq_projection_kernel hS)).trans
      (QuotientGroup.quotientKerEquivOfSurjective C.projection C.surjective)
  letI : IsSimpleGroup (U ⧸ Subgroup.center U) := e.isSimpleGroup
  rw [← C.center_eq_projection_kernel hS]
  exact center_le_kernel chi.representation hprime hnon

/-- In the actual exceptional double or triple cover, the numerical centre
order supplies the prime hypothesis without a character-kernel premise. -/
theorem projection_kernel_le_two_or_three [IsSimpleGroup S]
    (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (chi : OrdinaryIrreducibleCharacter U)
    (hcard : Nat.card (Subgroup.center U) = 2 ∨ Nat.card (Subgroup.center U) = 3)
    (hnon : ¬ Function.Injective chi.representation) :
    C.projection.ker ≤ chi.representation.ker := by
  apply projection_kernel_le C hS chi _ hnon
  rcases hcard with h | h
  · rw [h]
    decide
  · rw [h]
    decide

end Feit.PrimeCentreNonfaithfulKernelR54
