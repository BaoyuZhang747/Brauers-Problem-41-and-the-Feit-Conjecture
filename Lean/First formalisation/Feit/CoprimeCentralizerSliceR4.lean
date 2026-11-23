import Feit.CyclicComplementSliceR4
import Feit.NormalizerCyclicEnvelopeR4
import Feit.CoprimeWeightedCosetAverageR3

/-!
# The coprime centralizer slice in the original finite ambient group

Only the exact reviewed general complement-conjugacy input is conditional.
The generated subgroup, cyclic complement, power component, solvability and
normal-subgroup conjugator are all proved. In particular HasCentralizerSlice
is a conclusion rather than an input.
-/

noncomputable section
namespace Feit.CoprimeCentralizerSliceR4
open NormalizerCyclicEnvelopeR4

variable {A : Type} [Group A] [Finite A] (U : Subgroup A)
  (z : Subgroup.normalizer (U : Set A))

theorem slice (input : ComplementConjugacyInputR3.PublishedInput)
    (hcop : (Nat.card U).Coprime (orderOf z.val)) :
    CoprimeWeightedCosetAverageR3.HasCentralizerSlice U z := by
  letI : (normalPart U z).Normal := normal U z
  intro u
  let uE : normalPart U z := ⟨⟨u.val, Subgroup.mem_sup_left u.property⟩, u.property⟩
  have hc : (Nat.card (normalPart U z)).Coprime (orderOf (generator U z)) := by
    rw [normal_card, generator_order]
    exact hcop
  obtain ⟨a, v, hv, he⟩ := CyclicComplementSliceR4.centralizer_slice
    (normalPart U z) (generator U z) (complement U z hcop) input hc uE
  refine ⟨⟨a.val.val, a.property⟩, ⟨v.val.val, v.property⟩, ?_, ?_⟩
  · exact hv.map (envelope U z).subtype
  · exact congrArg (envelope U z).subtype he

end Feit.CoprimeCentralizerSliceR4
