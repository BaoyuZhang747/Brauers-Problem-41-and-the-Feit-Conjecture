import Feit.CyclotomicIntersectionDegree
import Feit.CyclotomicPrimeLayer
import Feit.RelativePrimarySeparation
import Feit.CyclicRelativeFieldContainment
import Feit.CyclotomicNormGalois

/-! Actual absolute-degree bounds remove higher prime layers. These are
field-theoretic steps in `exc:abelian-two-bound`: neither a Dirichlet-character
bound nor a desired conductor containment is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicAbsoluteDegreeLayers

theorem compositum_relative_degree_dvd_absolute
    (C K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
    [FiniteDimensional ℚ K] [IsGalois ℚ C] :
    K.relfinrank (K ⊔ C) ∣ Module.finrank ℚ C := by
  rw [sup_comm, CyclotomicIntersectionDegree.relative_sup_degree C K]
  exact ⟨_, (IntermediateField.finrank_bot_mul_relfinrank
    (inf_le_left : C ⊓ K ≤ C)).symm.trans (Nat.mul_comm _ _)⟩

/-- Absolute degree prime to p excludes every higher p-layer, even when
the original field does not contain the lower cyclotomic field. -/
theorem prime_layer_containment {n p d : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (C : IntermediateField ℚ ℂ)
    (hC : C ≤ cyclotomicField (n * p ^ d))
    (hcop : (Module.finrank ℚ C).Coprime p) : C ≤ cyclotomicField n := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (n * p ^ d) := ⟨mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne_zero)⟩
  letI : FiniteDimensional ℚ C := RelativePrimarySeparation.finite_of_le hC
  letI : IsAbelianGalois ℚ C :=
    AbelianFieldModularity.subfield_isAbelianGalois (Nat.mul_pos hn (pow_pos hp.pos _)) C hC
  have heq := CyclotomicPrimeLayer.intermediate_eq_base hn hp hpn hcop
    (F := cyclotomicField n ⊔ C) le_sup_left
    (sup_le (cyclotomicField_le_of_dvd (dvd_mul_right _ _)) hC)
    (compositum_relative_degree_dvd_absolute C (cyclotomicField n))
  exact heq ▸ (le_sup_right : C ≤ cyclotomicField n ⊔ C)

/-- Actual dyadic layers over any modulus divisible by four have the
cyclic relative Galois group already constructed from the exponent 1+B. -/
theorem dyadic_layer_containment {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B)
    (a d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField B ≤ F)
    (hambient : F ≤ cyclotomicField (B * 2 ^ d))
    (hdegree : (cyclotomicField B).relfinrank F ∣ 2 ^ a) :
    F ≤ cyclotomicField (B * 2 ^ a) := by
  letI : NeZero B := ⟨hB.ne'⟩
  have htwo : 2 ∣ B := (by decide : 2 ∣ 4).trans hfour
  by_cases had : a ≤ d
  · let E := cyclotomicField (B * 2 ^ d * 1)
    have hKE : cyclotomicField B ≤ E := by
      simpa only [E, mul_one] using cyclotomicField_le_of_dvd (dvd_mul_right B (2 ^ d))
    have hFE : F ≤ E := by simpa only [E, mul_one] using hambient
    have hLE : cyclotomicField (B * 2 ^ a) ≤ E := by
      simpa only [E, mul_one] using cyclotomicField_le_of_dvd
        (Nat.mul_dvd_mul_left B (pow_dvd_pow 2 had))
    apply CyclicFieldDegreeContainment.relative_le_of_relfinrank_dvd
      hKE hFE hLE hbase (cyclotomicField_le_of_dvd (dvd_mul_right B (2 ^ a)))
    · have heq : IntermediateField.restrict hKE = CyclotomicNormUnit.relativeField B 1 d := by
        ext z
        simp only [CyclotomicNormUnit.relativeField, IntermediateField.mem_restrict, mul_one]
      rw [heq]
      exact CyclotomicNormUnit.relativeField_isCyclic (a := d) (B := B) (p := 1)
        hfour (by decide : Odd 1) (Nat.coprime_one_right B)
    · rwa [CyclotomicPrimeLayer.relative_degree hB Nat.prime_two htwo a]
  · exact hambient.trans (cyclotomicField_le_of_dvd
      (Nat.mul_dvd_mul_left B (pow_dvd_pow 2 (by omega : d ≤ a))))

theorem four_index_eq (d : ℕ) : 4 * 2 ^ d * 1 = 2 ^ (d + 2) := by
  simp [pow_add, mul_comm]

theorem four_relative_degree (d : ℕ) :
    (cyclotomicField 4).relfinrank (cyclotomicField (2 ^ (d + 2))) = 2 ^ d := by
  rw [← four_index_eq d, mul_one]
  exact CyclotomicPrimeLayer.relative_degree (by decide) Nat.prime_two (by decide) d

/-- The exact base-four higher-unit bound required for 4 times the degree,
rather than the base-eight bound used by the two-prime carrier. -/
theorem four_layer_containment (a d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 4 ≤ F)
    (hambient : F ≤ cyclotomicField (2 ^ (d + 2)))
    (hdegree : (cyclotomicField 4).relfinrank F ∣ 2 ^ a) :
    F ≤ cyclotomicField (2 ^ (a + 2)) := by
  have hbase_dvd (k : ℕ) : 4 ∣ 2 ^ (k + 2) :=
    pow_dvd_pow 2 (by omega : 2 ≤ k + 2)
  by_cases had : a ≤ d
  · let E := cyclotomicField (4 * 2 ^ d * 1)
    have hKE : cyclotomicField 4 ≤ E := by
      simpa only [E, four_index_eq] using cyclotomicField_le_of_dvd (hbase_dvd d)
    have hFE : F ≤ E := by simpa only [E, four_index_eq] using hambient
    have hLE : cyclotomicField (2 ^ (a + 2)) ≤ E := by
      simpa only [E, four_index_eq] using
        cyclotomicField_le_of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right had 2))
    apply CyclicFieldDegreeContainment.relative_le_of_relfinrank_dvd
      hKE hFE hLE hbase (cyclotomicField_le_of_dvd (hbase_dvd a))
    · exact CyclotomicNormUnit.relativeField_isCyclic (a := d) (B := 4) (p := 1)
        (dvd_refl 4) (by decide : Odd 1) (by decide : Nat.Coprime 4 1)
    · rwa [four_relative_degree a]
  · exact hambient.trans (cyclotomicField_le_of_dvd
      (pow_dvd_pow 2 (Nat.add_le_add_right (by omega : d ≤ a) 2)))

end Feit.CyclotomicAbsoluteDegreeLayers
