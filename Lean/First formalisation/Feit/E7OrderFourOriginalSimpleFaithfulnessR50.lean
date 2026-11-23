import Feit.E7OrderFourOriginalFaithfulnessR46
import Feit.PerfectCentralSimpleGenerationR3

/-! The original twisted twenty are faithful from the original perfect
group and simple central quotient. The retained normal-subgroup theorem
supplies the proper-normal property internally; the same scalar source
supplies the negative central character. No representation-kernel or
faithfulness outcome is an input. Original E7 and series applicability
remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalSimpleFaithfulnessR50
open E7D4OriginalCentralCensusR45 E7OrderFourOriginalLabelsR46

variable {N : Type} [Group N] [Group.IsPerfect N]
  [IsSimpleGroup (N ⧸ Subgroup.center N)]

theorem original_twisted_faithful
    (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (hZ : Nat.card (Subgroup.center N) = 2)
    (twisted : SignSource N zN TwistedLabel id)
    (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (ht : orderOf twisted.t = 2 ^ (v + 2)) :
    ∀ chi : twisted.series, Function.Injective chi.val.realization.representation := by
  apply E7OrderFourOriginalFaithfulnessR46.original_twisted_faithful
    zN hzN hZ twisted v m hm hcard ht
  intro K hK hproper
  letI : K.Normal := hK
  by_contra hcentral
  exact hproper
    (PerfectCentralSimpleGenerationR3.normal_eq_top_of_not_le_center K hcentral)

set_option pp.maxSteps 20000 in
#check original_twisted_faithful
end Feit.E7OrderFourOriginalSimpleFaithfulnessR50
