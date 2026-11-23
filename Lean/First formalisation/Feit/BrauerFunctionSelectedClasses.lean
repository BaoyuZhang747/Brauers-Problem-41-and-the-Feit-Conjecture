import Feit.IrreducibleResidueBrauerFunctions
import Feit.SelectedSimpleClassAction
import Feit.IntegralFunctionBasis

/-! Selecting literal irreducible Brauer functions selects the corresponding
actual simple classes. The two selected function families have exactly the
same range, so their integer lattices and basic-set premises agree. -/

noncomputable section
namespace Feit.ResidueBrauerCharacter

open SimpleRepresentationClasses IntegralFunctionBasis

universe u v
variable {p : ℕ} {O E K G : Type u}
  [CommRing O] [Field E] [Field K] [Algebra O E] [Algebra O K]
  [Group G] [Finite G] [IsAlgClosed E] [CharP E p] [CharZero K]
  (hp : p.Prime) (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
  (S : Set (IrreducibleBrauerFunction (K := K) hp r))

theorem selected_function_range :
    Set.range (fun c : SelectedClass (classesOf hp r S) =>
      character (K := K) r (representation E G (selectedClass c))) =
      Set.range (fun χ : S => χ.val.val) := by
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨ofClass hp r (selectedClass c), c.down.property⟩, rfl⟩
  · rintro ⟨χ, rfl⟩
    obtain ⟨c, hc⟩ := ofClass_surjective hp r χ.val
    have hm : c ∈ classesOf hp r S := by
      change ofClass hp r c ∈ S
      rw [hc]
      exact χ.property
    exact ⟨⟨⟨c, hm⟩⟩, congrArg Subtype.val hc⟩

theorem basicSet_iff_selected_classes {I : Type v}
    (a : I → PrimeRegularElement (G := G) p → K) :
    IsBasisOfLattice a (fun χ : S => χ.val.val) ↔
      IsBasisOfLattice a (fun c : SelectedClass (classesOf hp r S) =>
        character (K := K) r (representation E G (selectedClass c))) := by
  unfold IsBasisOfLattice
  rw [selected_function_range hp r S]

/-- The actual function/class correspondence restricts to a bijection on
the source-selected set, not just an equality of cardinalities. -/
def selectedClassEquiv (hinj : Function.Injective (algebraMap O K)) :
    SelectedClass (classesOf hp r S) ≃ S :=
  Equiv.ofBijective
    (fun c => ⟨ofClass hp r (selectedClass c), c.down.property⟩)
    ⟨by
      intro c d h
      apply selectedClass_injective
      apply ofClass_injective hp r hinj
      exact congrArg Subtype.val h,
    by
      intro χ
      obtain ⟨c, hc⟩ := ofClass_surjective hp r χ.val
      have hm : c ∈ classesOf hp r S := by
        change ofClass hp r c ∈ S
        rw [hc]
        exact χ.property
      exact ⟨⟨⟨c, hm⟩⟩, Subtype.ext hc⟩⟩

end Feit.ResidueBrauerCharacter
