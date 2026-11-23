import Feit.ConductorWidthFieldsImage
import Feit.ConjectureEConductor
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Squarefree

/-! # Cyclicity and prime degree of the actual top cyclotomic kernels

The top kernel is cyclic for every prime: above an already-present prime it
has prime order; at first occurrence it embeds in the Galois group of `ℚ_p`.
This avoids imposing a cyclicity hypothesis in the threshold theorem.
-/

noncomputable section
namespace Feit.ConductorWidth

def cyclotomicTopKernel (c p : ℕ) (hpc : p ∣ c) :
    Subgroup (cyclotomicField c ≃ₐ[ℚ] cyclotomicField c) :=
  (IntermediateField.restrict
    (cyclotomicField_le_of_dvd (Nat.div_dvd_of_dvd hpc))).fixingSubgroup

set_option backward.isDefEq.respectTransparency false in
theorem cyclotomicTopKernel_card_of_dvd_div {c p : ℕ}
    (hc : 0 < c) (hp : p.Prime) (hpc : p ∣ c) (hpp : p ∣ c / p) :
    Nat.card (cyclotomicTopKernel c p hpc) = p := by
  letI : NeZero c := ⟨hc.ne'⟩
  letI : IsGalois ℚ (cyclotomicField c) := cyclotomicField_isGalois _
  have hq : 0 < c / p := Nat.div_pos (Nat.le_of_dvd hc hpc) hp.pos
  letI : NeZero (c / p) := ⟨hq.ne'⟩
  let hLC := cyclotomicField_le_of_dvd (Nat.div_dvd_of_dvd hpc)
  let L := IntermediateField.restrict hLC
  change Nat.card L.fixingSubgroup = p
  rw [IsGalois.card_fixingSubgroup_eq_finrank]
  have ht := Module.finrank_mul_finrank ℚ L (cyclotomicField c)
  have hL : Module.finrank ℚ L = Nat.totient (c / p) := by
    rw [← (IntermediateField.restrictAlgEquiv hLC).toLinearEquiv.finrank_eq]
    exact cyclotomicField_finrank _
  rw [hL, cyclotomicField_finrank] at ht
  have hφ : Nat.totient c = Nat.totient (c / p) * p := by
    calc
      Nat.totient c = Nat.totient (p * (c / p)) :=
        congrArg Nat.totient (Nat.mul_div_cancel' hpc).symm
      _ = Nat.totient (c / p) * p := by
        rw [Nat.totient_mul_of_prime_of_dvd hp hpp]
        ac_rfl
  rw [hφ] at ht
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hq) ht

set_option backward.isDefEq.respectTransparency false in
theorem cyclotomicTopKernel_isCyclic {c p : ℕ}
    (hc : 0 < c) (hp : p.Prime) (hpc : p ∣ c) :
    IsCyclic (cyclotomicTopKernel c p hpc) := by
  letI : NeZero c := ⟨hc.ne'⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hpp : p ∣ c / p
  · exact isCyclic_of_prime_card (cyclotomicTopKernel_card_of_dvd_div hc hp hpc hpp)
  have hq : 0 < c / p := Nat.div_pos (Nat.le_of_dvd hc hpc) hp.pos
  let hKC := cyclotomicField_le_of_dvd hpc
  let hLC := cyclotomicField_le_of_dvd (Nat.div_dvd_of_dvd hpc)
  let K := IntermediateField.restrict hKC
  let L := IntermediateField.restrict hLC
  letI : IsCyclotomicExtension {p} ℚ K :=
    IsCyclotomicExtension.equiv {p} ℚ (cyclotomicField p)
      (IntermediateField.restrictAlgEquiv hKC)
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  letI : Normal ℚ K := inferInstance
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let e := IsCyclotomicExtension.autEquivPow (n := p) K
    (Polynomial.cyclotomic.irreducible_rat hp.pos)
  letI : IsCyclic (K ≃ₐ[ℚ] K) := isCyclic_of_injective e.toMonoidHom e.injective
  have hsup : K ⊔ L = ⊤ := by
    apply IntermediateField.lift_injective (cyclotomicField c)
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top,
      cyclotomicField_sup hp.pos hq,
      (hp.coprime_iff_not_dvd.mpr hpp).lcm_eq_mul, Nat.mul_div_cancel' hpc]
  let r := (IntermediateField.restrictRestrictAlgEquivMapHom ℚ K L (cyclotomicField c)).comp
    (IntermediateField.fixingSubgroupEquiv L).toMonoidHom
  exact isCyclic_of_injective r
    ((IntermediateField.restrictRestrictAlgEquivMapHom_injective K L hsup).comp
      (IntermediateField.fixingSubgroupEquiv L).injective)

theorem localGroup_isCyclic {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) {p : ℕ} (hp : p.Prime)
    (hpc : p ∣ conductor F) : IsCyclic (localGroup F p) := by
  rw [localGroup_eq_cyclotomic_image hF p hpc]
  letI : IsCyclic (ambientPrimeKernel F p hpc) :=
    cyclotomicTopKernel_isCyclic (conductor_pos hF) hp hpc
  exact isCyclic_of_surjective
    ((cyclotomicRestriction hF).subgroupMap (ambientPrimeKernel F p hpc))
    ((cyclotomicRestriction hF).subgroupMap_surjective (ambientPrimeKernel F p hpc))

theorem conductor_two_dvd_div_two {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (htwo : 2 ∣ conductor F) :
    2 ∣ conductor F / 2 := by
  have hmod := ConjectureE.conductor_mod_four_ne_two F
  omega

theorem ambientPrimeKernel_two_card {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (htwo : 2 ∣ conductor F) :
    Nat.card (ambientPrimeKernel F 2 htwo) = 2 :=
  cyclotomicTopKernel_card_of_dvd_div (conductor_pos hF) Nat.prime_two htwo
    (conductor_two_dvd_div_two hF htwo)

/-- Images of the literal cyclotomic kernel have order dividing its order. -/
theorem localGroup_card_dvd_ambient {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (p : ℕ) (hpc : p ∣ conductor F) :
    Nat.card (localGroup F p) ∣ Nat.card (ambientPrimeKernel F p hpc) := by
  rw [localGroup_eq_cyclotomic_image hF p hpc]
  exact Subgroup.card_map_dvd _ _

/-- At a repeated prime, minimality makes the prime-order top kernel survive
faithfully in the character-field Galois group. -/
theorem localGroup_card_of_dvd_div {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) {p : ℕ} (hp : p.Prime)
    (hpc : p ∣ conductor F) (hpp : p ∣ conductor F / p) :
    Nat.card (localGroup F p) = p := by
  letI := field_finiteDimensional hF
  have hdiv := localGroup_card_dvd_ambient hF p hpc
  have hamb : Nat.card (ambientPrimeKernel F p hpc) = p :=
    cyclotomicTopKernel_card_of_dvd_div (conductor_pos hF) hp hpc hpp
  rw [hamb] at hdiv
  have hcard : 1 < Nat.card (localGroup F p) :=
    (Subgroup.one_lt_card_iff_ne_bot (localGroup F p)).mpr (localGroup_ne_bot hF hp hpc)
  exact (Nat.dvd_prime_two_le hp hcard).1 hdiv

theorem localGroup_two_card {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (htwo : 2 ∣ conductor F) :
    Nat.card (localGroup F 2) = 2 :=
  localGroup_card_of_dvd_div hF Nat.prime_two htwo
    (conductor_two_dvd_div_two hF htwo)

/-- The squarefreeness conclusion in the odd-conductor equality case follows
from the proved prime-order top layers, not from a separate arithmetic input. -/
theorem odd_conductor_squarefree_of_localGroup_order_two
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hodd : Odd (conductor F))
    (horder : ∀ p, p.Prime → p ∣ conductor F → Nat.card (localGroup F p) = 2) :
    Squarefree (conductor F) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hpc : p ∣ conductor F := (dvd_mul_right p p).trans hpp
  have hdiv : p ∣ conductor F / p := (Nat.dvd_div_iff_mul_dvd hpc).2 hpp
  have heq := (horder p hp hpc).symm.trans (localGroup_card_of_dvd_div hF hp hpc hdiv)
  exact (hodd.ne_two_of_dvd_nat hpc) heq.symm

end Feit.ConductorWidth
