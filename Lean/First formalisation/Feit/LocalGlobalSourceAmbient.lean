import Feit.CyclotomicParityNormalization
import Feit.LocalGlobalDyadicAmbient
import Feit.CyclotomicRootExclusionFinite

/-! A single actual ambient for all three source alternatives. Its extra
cyclotomic index is selected from the stated field alternative; every field,
root, character-value and dyadic arithmetic property is then constructed. -/

noncomputable section
namespace Feit.LocalGlobalSourceAmbient

def Regular (m : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  Odd m ∨ Complex.I ∈ K

def FieldCase (m : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  Odd m ∨ Complex.I ∈ K ∨ ∃ r : ℕ, 0 < r ∧ K = cyclotomicField r

structure Alternative (m : ℕ) (K : IntermediateField ℚ ℂ) where
  index : ℕ
  positive : 0 < index
  regular_or_odd : Regular m K ∨ (Odd index ∧ K ≤ cyclotomicField index)

theorem alternative_exists {m : ℕ} {K : IntermediateField ℚ ℂ}
    (hcase : FieldCase m K) : Nonempty (Alternative m K) := by
  rcases hcase with hodd | hI | ⟨r, hr, hKr⟩
  · exact ⟨⟨1, by decide, Or.inl (Or.inl hodd)⟩⟩
  · exact ⟨⟨1, by decide, Or.inl (Or.inr hI)⟩⟩
  · rcases cyclotomicField_I_mem_or_odd_index r with hI | ⟨s, hs, hso, heq⟩
    · exact ⟨⟨1, by decide, Or.inl (Or.inr (hKr ▸ hI))⟩⟩
    · exact ⟨⟨s, hs, Or.inr ⟨hso, le_of_eq (hKr.trans heq)⟩⟩⟩

def alternative {m : ℕ} {K : IntermediateField ℚ ℂ} (hcase : FieldCase m K) :
    Alternative m K := Classical.choice (alternative_exists hcase)

theorem alternative_odd_of_not_regular {m : ℕ} {K : IntermediateField ℚ ℂ}
    (hcase : FieldCase m K) (hn : ¬Regular m K) :
    Odd (alternative hcase).index ∧ K ≤ cyclotomicField (alternative hcase).index :=
  (alternative hcase).regular_or_odd.resolve_left hn

variable (A : Type*) [Group A] [Finite A]
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (t : cyclotomicClosure) (m : ℕ)

def ambient (hm : 0 < m) (hcase : FieldCase m K) :
    LocalGlobalCyclotomicAmbient.DyadicAmbient A K t m (alternative hcase).index :=
  LocalGlobalCyclotomicAmbient.chooseDyadicAmbient A K t m (alternative hcase).index
    (hasCyclotomicConductor_of_finiteDimensional K hK) hm
    (alternative hcase).positive

end Feit.LocalGlobalSourceAmbient
