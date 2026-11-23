import Feit.ConductorWidthLcm
import Feit.ConductorWidthFieldsLocal
import Feit.ConductorWidthGalois

/-! # Fixed local automorphisms obstruct recovery

These are the actual-field implications used to turn the binary stabilizer
intersection into lower bounds for both manuscript widths.
-/

noncomputable section
namespace Feit.ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

theorem not_recovers_of_local_fixed {n : ℕ} (g : Fin n → G)
    {p : ℕ} (hp : p.Prime) (hpc : p ∣ characterConductor χ.character)
    (hfix : ∀ σ ∈ localGroup χ.field p, ∀ i,
      σ (ConductorWidthGalois.value χ (g i)) = ConductorWidthGalois.value χ (g i)) :
    ¬ RecoversConductor χ.character g := by
  intro hrec
  have hF := χ.hasCyclotomicConductor
  have hle : tupleField χ.character g ≤ cyclotomicField (conductor χ.field / p) := by
    apply characterField_le_iff.mpr
    intro i
    apply (mem_localGroup_fixedField hF p (ConductorWidthGalois.value χ (g i))).mp
    exact (IntermediateField.mem_fixedField_iff (localGroup χ.field p)
      (ConductorWidthGalois.value χ (g i))).mpr (fun σ hσ => hfix σ hσ i)
  have hpos : 0 < conductor χ.field / p :=
    Nat.div_pos (Nat.le_of_dvd (conductor_pos hF) hpc) hp.pos
  have hc := conductor_dvd_cyclotomic_index hpos hle
  change conductor (tupleField χ.character g) = characterConductor χ.character at hrec
  rw [hrec] at hc
  exact not_le_prime_removed hF hp hpc
    ((le_cyclotomic_iff_conductor_dvd hF hpos).mpr hc)

theorem not_cyclic_recovers_of_local_fixed {n : ℕ} (g : Fin n → G)
    {p : ℕ} (hp : p.Prime) (hpc : p ∣ characterConductor χ.character)
    (hfix : ∀ σ ∈ localGroup χ.field p, ∀ i, ∀ j : ℤ,
      σ (ConductorWidthGalois.value χ (g i ^ j)) = ConductorWidthGalois.value χ (g i ^ j)) :
    conductor (cyclicTupleField χ.character g) ≠ characterConductor χ.character := by
  intro hrec
  have hF := χ.hasCyclotomicConductor
  have hle : cyclicTupleField χ.character g ≤ cyclotomicField (conductor χ.field / p) := by
    apply iSup_le
    intro i
    apply characterField_le_iff.mpr
    intro j
    apply (mem_localGroup_fixedField hF p (ConductorWidthGalois.value χ (g i ^ j))).mp
    exact (IntermediateField.mem_fixedField_iff (localGroup χ.field p)
      (ConductorWidthGalois.value χ (g i ^ j))).mpr (fun σ hσ => hfix σ hσ i j)
  have hpos : 0 < conductor χ.field / p :=
    Nat.div_pos (Nat.le_of_dvd (conductor_pos hF) hpc) hp.pos
  have hc := conductor_dvd_cyclotomic_index hpos hle
  rw [hrec] at hc
  exact not_le_prime_removed hF hp hpc
    ((le_cyclotomic_iff_conductor_dvd hF hpos).mpr hc)

theorem le_width_of_local_fixed_obstructions (k : ℕ)
    (h : ∀ n < k, ∀ g : Fin n → G,
      ∃ p, p.Prime ∧ p ∣ characterConductor χ.character ∧
        ∀ σ ∈ localGroup χ.field p, ∀ i,
          σ (ConductorWidthGalois.value χ (g i)) = ConductorWidthGalois.value χ (g i)) :
    k ≤ width χ.character := by
  by_contra hlt
  obtain ⟨g, hg⟩ := width_attained χ.character
  obtain ⟨p, hp, hpc, hfix⟩ := h _ (Nat.lt_of_not_ge hlt) g
  exact not_recovers_of_local_fixed χ g hp hpc hfix hg

theorem le_cyclicWidth_of_local_fixed_obstructions (k : ℕ)
    (h : ∀ n < k, ∀ g : Fin n → G,
      ∃ p, p.Prime ∧ p ∣ characterConductor χ.character ∧
        ∀ σ ∈ localGroup χ.field p, ∀ i, ∀ j : ℤ,
          σ (ConductorWidthGalois.value χ (g i ^ j)) = ConductorWidthGalois.value χ (g i ^ j)) :
    k ≤ cyclicWidth χ.character := by
  by_contra hlt
  obtain ⟨g, hg⟩ := cyclicWidth_attained χ.character χ.hasCyclotomicConductor
  obtain ⟨p, hp, hpc, hfix⟩ := h _ (Nat.lt_of_not_ge hlt) g
  exact not_cyclic_recovers_of_local_fixed χ g hp hpc hfix hg

end Feit.ConductorWidth
