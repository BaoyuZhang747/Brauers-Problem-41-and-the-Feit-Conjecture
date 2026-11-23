import Feit.CharacterExponent

/-! The original U5 field choice in b3:unitary. An irrational value of
the SAME at-most-quadratic character generates its entire field. Thus a
conductor 8p would divide the order of an actual group element; taking a
power contradicts the preceding U4 no-order-8p conclusion. Elementary
divisor arithmetic then gives CF(4p) or CF8. This avoids enumerating
quadratic fields or importing a new classification as a premise.
The actual U4 group-geometric exclusion and prior CF(8p) bound remain
explicit original dependencies; this file does not prove U4. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryQuadraticFieldChoiceR44

variable {G : Type*} [Group G] [Finite G]

theorem value_mem_cyclotomic_order (chi : OrdinaryIrreducibleCharacter G) (g : G) :
    chi.character g ∈ cyclotomicField (orderOf g) := by
  change LinearMap.trace ℂ _ (chi.representation g) ∈ cyclotomicField (orderOf g)
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  apply mem_cyclotomicField_of_pow_eq_one
  have hr := (Polynomial.mem_roots (chi.representation g).charpoly_monic.ne_zero).mp hz
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly (chi.representation g) z).mpr hr
  obtain ⟨v,hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector he
  have hpower : (chi.representation g) ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hvector := hv.pow_apply (orderOf g)
  rw [hpower, Module.End.one_apply] at hvector
  apply smul_left_injective ℂ hv.2
  simpa only [one_smul] using hvector.symm

theorem irrational_value_generates (chi : OrdinaryIrreducibleCharacter G)
    [FiniteDimensional ℚ chi.field] (hdegree : Module.finrank ℚ chi.field ≤ 2)
    (g : G) (hirr : chi.character g ∉ (⊥ : IntermediateField ℚ ℂ)) :
    IntermediateField.adjoin ℚ {chi.character g} = chi.field := by
  let K := IntermediateField.adjoin ℚ {chi.character g}
  have hle : K ≤ chi.field := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact mem_characterField chi.character g
  letI : FiniteDimensional ℚ K := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hne : Module.finrank ℚ K ≠ 1 := by
    intro h
    have hb : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp h
    apply hirr
    rw [← hb]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hge : Module.finrank ℚ chi.field ≤ Module.finrank ℚ K := by omega
  exact IntermediateField.eq_of_le_of_finrank_le hle hge

theorem conductor_ne_of_no_element_order (chi : OrdinaryIrreducibleCharacter G)
    [FiniteDimensional ℚ chi.field] (hdegree : Module.finrank ℚ chi.field ≤ 2)
    (m : ℕ) (hm : 1 < m) (hno : ∀ g : G, orderOf g ≠ m) :
    conductor chi.field ≠ m := by
  intro hcond
  have hnotbot : chi.field ≠ ⊥ := by
    intro hb
    have hle : conductor chi.field ≤ 1 := conductor_le (by decide)
      (hb ▸ (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField 1))
    omega
  have hex : ∃ g, chi.character g ∉ (⊥ : IntermediateField ℚ ℂ) := by
    by_contra hn
    push_neg at hn
    apply hnotbot
    exact le_antisymm (characterField_le_iff.mpr hn) bot_le
  obtain ⟨g,hg⟩ := hex
  have hf := irrational_value_generates chi hdegree g hg
  have hle : chi.field ≤ cyclotomicField (orderOf g) := by
    rw [← hf]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact value_mem_cyclotomic_order chi g
  have hd : m ∣ orderOf g := by
    rw [← hcond]
    exact conductor_dvd_cyclotomic_index (orderOf_pos g) hle
  exact hno (g ^ (orderOf g / m)) (orderOf_pow_orderOf_div (orderOf_pos g).ne' hd)

theorem proper_divisor_eight_prime (p c : ℕ) (hp : p.Prime)
    (hc : c ∣ 8 * p) (hne : c ≠ 8 * p) : c ∣ 4 * p ∨ c ∣ 8 := by
  obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul hc
  rcases (Nat.dvd_prime hp).mp hb with hb | hb
  · right
    simpa [he,hb] using ha
  · have ha4 : a ∣ 4 := by
      obtain ⟨k,hk,hak⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show a ∣ 2 ^ 3 by simpa using ha)
      interval_cases k
      · norm_num [hak]
      · norm_num [hak]
      · norm_num [hak]
      · exfalso
        apply hne
        simpa [hak,hb] using he
    left
    obtain ⟨k,hk⟩ := ha4
    refine ⟨k, ?_⟩
    rw [he,hb,hk]
    ring

/-- The literal U5 conclusion for the prescribed character, conditional
only on the earlier actual no-order U4 and the prior field bound. -/
theorem field_choice (chi : OrdinaryIrreducibleCharacter G)
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank ℚ chi.field ≤ 2)
    (hfield : chi.field ≤ cyclotomicField (8 * p))
    (hno : ∀ g : G, orderOf g ≠ 8 * p) :
    chi.field ≤ cyclotomicField (4 * p) ∨ chi.field ≤ cyclotomicField 8 := by
  have hpos : 0 < 8 * p := Nat.mul_pos (by decide) hp.pos
  letI : NeZero (8 * p) := ⟨hpos.ne'⟩
  letI : FiniteDimensional ℚ chi.field := FiniteDimensional.of_injective
    (IntermediateField.inclusion hfield).toLinearMap
    (IntermediateField.inclusion hfield).injective
  have hne := conductor_ne_of_no_element_order chi hdegree (8 * p)
    (by have := hp.two_le; omega) hno
  have hd := conductor_dvd_cyclotomic_index hpos hfield
  have hbase := le_cyclotomicField_conductor (⟨8 * p,hpos,hfield⟩ : HasCyclotomicConductor chi.field)
  exact (proper_divisor_eight_prime p (conductor chi.field) hp hd hne).elim
    (fun h => Or.inl (hbase.trans (cyclotomicField_le_of_dvd h)))
    (fun h => Or.inr (hbase.trans (cyclotomicField_le_of_dvd h)))

end Feit.B3UnitaryQuadraticFieldChoiceR44
