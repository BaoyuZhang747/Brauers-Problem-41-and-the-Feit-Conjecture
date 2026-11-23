import Feit.Conductor
import Feit.LinearCharacters
import Mathlib.Order.Lattice.Nat

/-! # Conductor widths of actual complex character values

The three minima use literal subfields of the complex numbers. A tuple of
length zero is allowed. Finite source types provide witnesses for all three
minima, so the empty-set convention for the natural infimum is never used
for characters of finite groups.
-/

noncomputable section

namespace Feit.ConductorWidth

universe u
variable {G : Type u}

def valueField (f : G → ℂ) (g : G) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {f g}

def tupleField (f : G → ℂ) {n : ℕ} (g : Fin n → G) : IntermediateField ℚ ℂ :=
  characterField (f ∘ g)

def RecoversConductor (f : G → ℂ) {n : ℕ} (g : Fin n → G) : Prop :=
  conductor (tupleField f g) = characterConductor f

def width (f : G → ℂ) : ℕ :=
  sInf {n | ∃ g : Fin n → G, RecoversConductor f g}

def fieldWidth (f : G → ℂ) : ℕ :=
  sInf {n | ∃ g : Fin n → G, tupleField f g = characterField f}

theorem tupleField_le (f : G → ℂ) {n : ℕ} (g : Fin n → G) :
    tupleField f g ≤ characterField f :=
  characterField_comp_le f g

theorem valueField_le (f : G → ℂ) (g : G) :
    valueField f g ≤ characterField f := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  exact mem_characterField f g

theorem tupleField_eq_of_surjective (f : G → ℂ) {n : ℕ}
    (g : Fin n → G) (hg : Function.Surjective g) :
    tupleField f g = characterField f :=
  characterField_comp_eq_of_surjective f g hg

theorem fieldWidth_witness [Finite G] (f : G → ℂ) :
    ∃ n, ∃ g : Fin n → G, tupleField f g = characterField f := by
  classical
  letI := Fintype.ofFinite G
  exact ⟨Fintype.card G, (Fintype.equivFin G).symm,
    tupleField_eq_of_surjective f _ (Fintype.equivFin G).symm.surjective⟩

theorem width_witness [Finite G] (f : G → ℂ) :
    ∃ n, ∃ g : Fin n → G, RecoversConductor f g := by
  obtain ⟨n, g, hg⟩ := fieldWidth_witness f
  exact ⟨n, g, congrArg conductor hg⟩

theorem width_attained [Finite G] (f : G → ℂ) :
    ∃ g : Fin (width f) → G, RecoversConductor f g :=
  Nat.sInf_mem (width_witness f)

theorem fieldWidth_attained [Finite G] (f : G → ℂ) :
    ∃ g : Fin (fieldWidth f) → G, tupleField f g = characterField f :=
  Nat.sInf_mem (fieldWidth_witness f)

theorem width_le_of_recovers (f : G → ℂ) {n : ℕ} (g : Fin n → G)
    (hg : RecoversConductor f g) : width f ≤ n :=
  Nat.sInf_le ⟨g, hg⟩

theorem width_le_fieldWidth [Finite G] (f : G → ℂ) :
    width f ≤ fieldWidth f := by
  obtain ⟨g, hg⟩ := fieldWidth_attained f
  exact width_le_of_recovers f g (congrArg conductor hg)

section Group
variable [Group G]

def cyclicValueField (f : G → ℂ) (g : G) : IntermediateField ℚ ℂ :=
  characterField (fun j : ℤ => f (g ^ j))

def cyclicTupleField (f : G → ℂ) {n : ℕ} (g : Fin n → G) :
    IntermediateField ℚ ℂ :=
  ⨆ i, cyclicValueField f (g i)

def cyclicWidth (f : G → ℂ) : ℕ :=
  sInf {n | ∃ g : Fin n → G,
    conductor (cyclicTupleField f g) = characterConductor f}

theorem cyclicValueField_le (f : G → ℂ) (g : G) :
    cyclicValueField f g ≤ characterField f :=
  characterField_comp_le f (fun j : ℤ => g ^ j)

theorem cyclicTupleField_le (f : G → ℂ) {n : ℕ} (g : Fin n → G) :
    cyclicTupleField f g ≤ characterField f :=
  iSup_le fun i => cyclicValueField_le f (g i)

theorem tupleField_le_cyclicTupleField (f : G → ℂ) {n : ℕ}
    (g : Fin n → G) : tupleField f g ≤ cyclicTupleField f g := by
  apply characterField_le_iff.mpr
  intro i
  apply (le_iSup (fun i => cyclicValueField f (g i)) i)
  simpa only [cyclicValueField, Function.comp_apply, zpow_one] using
    mem_characterField (fun j : ℤ => f (g i ^ j)) (1 : ℤ)

theorem cyclic_recovers_of_recovers (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f))
    {n : ℕ} (g : Fin n → G) (hg : RecoversConductor f g) :
    conductor (cyclicTupleField f g) = characterConductor f := by
  have hcyc := hf.of_le (cyclicTupleField_le f g)
  apply Nat.le_antisymm
  · exact conductor_le_of_le (cyclicTupleField_le f g) hf
  · rw [← hg]
    exact conductor_le_of_le (tupleField_le_cyclicTupleField f g) hcyc

theorem cyclicWidth_le_width [Finite G] (f : G → ℂ)
    (hf : HasCyclotomicConductor (characterField f)) :
    cyclicWidth f ≤ width f := by
  obtain ⟨g, hg⟩ := width_attained f
  exact Nat.sInf_le ⟨g, cyclic_recovers_of_recovers f hf g hg⟩

end Group
end Feit.ConductorWidth
