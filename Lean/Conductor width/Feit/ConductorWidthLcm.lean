import Feit.ConductorWidthBasic
import Feit.ConductorWidthFields
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-! The field-based minima agree with the least-common-multiple definition
in the conductor-width manuscript, including empty tuples. -/

noncomputable section
namespace Feit.ConductorWidth

theorem hasConductor_finset_sup {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField ℚ ℂ) (hE : ∀ i, HasCyclotomicConductor (E i)) :
    HasCyclotomicConductor (s.sup E) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, bot_le⟩
  | @insert a s ha ih =>
      rw [Finset.sup_insert]
      exact (hE a).sup ih

theorem conductor_finset_sup {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField ℚ ℂ) (hE : ∀ i, HasCyclotomicConductor (E i)) :
    conductor (s.sup E) = s.lcm (fun i => conductor (E i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, Finset.lcm_empty] using conductor_bot
  | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.lcm_insert, lcm_eq_nat_lcm,
        conductor_sup (hE a) (hasConductor_finset_sup s E hE), ih]

theorem characterField_eq_sup_valueField {G : Type*} [Fintype G] (f : G → ℂ) :
    characterField f = Finset.univ.sup (valueField f) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro g
    apply Finset.le_sup (f := valueField f) (Finset.mem_univ g)
    exact IntermediateField.subset_adjoin ℚ {f g} (Set.mem_singleton (f g))
  · exact Finset.sup_le fun g _ => valueField_le f g

theorem characterConductor_eq_lcm {G : Type*} [Fintype G] (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f)) :
    characterConductor f = Finset.univ.lcm (fun g => conductor (valueField f g)) := by
  change conductor (characterField f) = _
  rw [characterField_eq_sup_valueField]
  exact conductor_finset_sup _ _ (fun g => hf.of_le (valueField_le f g))

theorem tuple_conductor_eq_lcm {G : Type*} (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f))
    {n : ℕ} (g : Fin n → G) :
    conductor (tupleField f g) =
      Finset.univ.lcm (fun i => conductor (valueField f (g i))) := by
  exact characterConductor_eq_lcm (f ∘ g) (hf.of_le (tupleField_le f g))

theorem recoversConductor_iff_lcm {G : Type*} (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f))
    {n : ℕ} (g : Fin n → G) :
    RecoversConductor f g ↔
      Finset.univ.lcm (fun i => conductor (valueField f (g i))) = characterConductor f := by
  unfold RecoversConductor
  rw [tuple_conductor_eq_lcm f hf g]

theorem cyclic_tuple_conductor_eq_lcm {G : Type*} [Group G] (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f))
    {n : ℕ} (g : Fin n → G) :
    conductor (cyclicTupleField f g) =
      Finset.univ.lcm (fun i => conductor (cyclicValueField f (g i))) := by
  classical
  have heq : cyclicTupleField f g =
      Finset.univ.sup (fun i => cyclicValueField f (g i)) := by
    apply le_antisymm
    · exact iSup_le fun i => Finset.le_sup (f := fun i => cyclicValueField f (g i))
        (Finset.mem_univ i)
    · exact Finset.sup_le fun i _ => le_iSup (fun i => cyclicValueField f (g i)) i
  rw [heq]
  exact conductor_finset_sup _ _ (fun i => hf.of_le (cyclicValueField_le f (g i)))

theorem cyclicWidth_attained {G : Type*} [Group G] [Finite G] (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f)) :
    ∃ g : Fin (cyclicWidth f) → G,
      conductor (cyclicTupleField f g) = characterConductor f := by
  obtain ⟨n, g, hg⟩ := width_witness f
  have h : {n : ℕ | ∃ g : Fin n → G,
      conductor (cyclicTupleField f g) = characterConductor f}.Nonempty :=
    ⟨n, g, cyclic_recovers_of_recovers f hf g hg⟩
  exact Nat.sInf_mem h

end Feit.ConductorWidth
