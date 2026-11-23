import Feit.PrimeCentreNonfaithfulKernelR54
import Feit.G2OriginalCoverSourceConditionR54

/-! The original nonfaithful branch in the exceptional double/triple G2
cover dispatcher. Kernel containment is derived for the same character.
Only the ordinary raw data of the actual descended irreducible remain an
internal input; no quotient matched pair or cover source condition is given. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2OriginalNonfaithfulRawCaseR54

theorem nonfaithful_case {U S : Type} [Group U] [Group S] [Finite U]
    [IsSimpleGroup S] (C : UniversalPerfectCentralCover U S)
    (hS : Subgroup.center S = ⊥)
    (hcard : Nat.card (Subgroup.center U) = 2 ∨ Nat.card (Subgroup.center U) = 3)
    (chi : Irr U) (hnon : ¬ Function.Injective chi.realization.representation)
    (D : G2OriginalSourceConditionR54.RawCase S
      (G2OriginalKernelCoverR54.quotientCharacter C chi.realization
        (PrimeCentreNonfaithfulKernelR54.projection_kernel_le_two_or_three
          C hS chi.realization hcard hnon))) :
    Nonempty (G2OriginalCoverSourceConditionR54.RawCase U chi) :=
  ⟨G2OriginalCoverSourceConditionR54.RawCase.kernelContained C hS
    (PrimeCentreNonfaithfulKernelR54.projection_kernel_le_two_or_three
      C hS chi.realization hcard hnon) D⟩

end Feit.G2OriginalNonfaithfulRawCaseR54
