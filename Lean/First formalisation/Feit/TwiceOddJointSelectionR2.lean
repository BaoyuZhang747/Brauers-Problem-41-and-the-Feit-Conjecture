import Feit.OddWeightedFixedPointR2
import Feit.CyclotomicIrrTwoGroupActionR2
import Feit.RestrictionSelectionDomainR2

/-! Joint domain and coefficient selection on the actual degree-two support
of a rational virtual character of a finite two-group. The acting coefficient
group is its actual permutation image, so it need not be assumed finite.
Only the selected support is finite. Odd total natural multiplicity constructs
a rational domain-fixed constituent of odd natural multiplicity; no selected
character, uniqueness or rationality conclusion is supplied as a premise. -/

noncomputable section
namespace Feit.TwiceOddJointSelectionR2
open CyclotomicIrrTwoGroupActionR2

variable {P : Type} [Group P] [Finite P] {Q : Type*} [Group Q]
  (h : BrauerRealisationInput P) (φ : Q →* MulAut P)

private theorem domain_one (χ : Irr P) : Irr.domainConjugate 1 χ = χ := by
  ext g
  simp

private theorem coefficient_commutes (a : (coefficientAction h).range)
    (e : MulAut P) (χ : Irr P) :
    a.val (Irr.domainConjugate e χ) = Irr.domainConjugate e (a.val χ) := by
  obtain ⟨σ, hσ⟩ := a.property
  rw [← hσ]
  exact Irr.galoisConjugate_domainConjugate h σ e χ

/-- The inverse domain action commutes with the actual coefficient action. -/
@[instance_reducible] def jointAction : MulAction (Q × (coefficientAction h).range) (Irr P) where
  smul x χ := Irr.domainConjugate (φ x.1⁻¹) (x.2.val χ)
  one_smul χ := by
    change Irr.domainConjugate (φ ((1 : Q)⁻¹)) χ = χ
    rw [inv_one, map_one, domain_one]
  mul_smul x y χ := by
    change Irr.domainConjugate (φ (x * y).1⁻¹) ((x * y).2.val χ) =
      Irr.domainConjugate (φ x.1⁻¹)
        (x.2.val (Irr.domainConjugate (φ y.1⁻¹) (y.2.val χ)))
    rw [coefficient_commutes]
    ext g
    simp only [Irr.domainConjugate_apply, Prod.fst_mul, Prod.snd_mul,
      mul_inv_rev, map_mul, MulAut.mul_apply, Subgroup.coe_mul, Equiv.Perm.mul_apply]

private theorem product_isPGroup {A B : Type*} [Group A] [Group B]
    (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 (A × B) := by
  intro x
  obtain ⟨a, ha⟩ := hA x.1
  obtain ⟨b, hb⟩ := hB x.2
  refine ⟨a + b, Prod.ext ?_ ?_⟩
  · change x.1 ^ (2 ^ (a + b)) = 1
    rw [pow_add, pow_mul, ha, one_pow]
  · change x.2 ^ (2 ^ (a + b)) = 1
    rw [Nat.add_comm a b, pow_add, pow_mul, hb, one_pow]

private theorem coefficient_image_weight (v : VirtualCharacter P)
    (hv : VirtualCharacter.RationalValuesR2 v)
    (a : (coefficientAction h).range) (χ : Irr P) : v (a.val χ) = v χ := by
  obtain ⟨σ, hσ⟩ := a.property
  rw [← hσ]
  exact VirtualCharacter.coefficient_conjugate_of_rational_r2 h σ v hv χ

private theorem coefficient_image_degree (a : (coefficientAction h).range)
    (χ : Irr P) : (a.val χ).degree = χ.degree := by
  obtain ⟨σ, hσ⟩ := a.property
  rw [← hσ]
  exact Irr.degree_galoisConjugate_r2 h σ χ

include h in
/-- The actual finite degree-two support contains a constituent fixed by
both actions, with odd natural coefficient. Rationality follows from the
fixed-field theorem on the genuine cyclotomic coefficient action. -/
theorem exists_rational_fixed_degree_two
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 Q)
    (v : VirtualCharacter P) (hv : VirtualCharacter.RationalValuesR2 v)
    (hφ : ∀ q g, VirtualCharacter.character v (φ q g) = VirtualCharacter.character v g)
    (hodd : Odd (∑ χ ∈ v.support.filter (fun χ => χ.degree = 2), (v χ).toNat)) :
    ∃ χ : Irr P, χ ∈ v.support ∧ χ.degree = 2 ∧ Odd (v χ).toNat ∧
      χ.field = ⊥ ∧ ∀ q g, χ (φ q g) = χ g := by
  classical
  let := jointAction h φ
  have hw (x : Q × (coefficientAction h).range) (χ : Irr P) : v (x • χ) = v χ := by
    change v (Irr.domainConjugate (φ x.1⁻¹) (x.2.val χ)) = v χ
    rw [RestrictionSelectionDomainR2.coefficient_domain_conjugate _ v (hφ x.1⁻¹),
      coefficient_image_weight h v hv]
  have hd (x : Q × (coefficientAction h).range) (χ : Irr P) :
      (x • χ).degree = χ.degree := by
    change (Irr.domainConjugate (φ x.1⁻¹) (x.2.val χ)).degree = χ.degree
    rw [Irr.degree_domainConjugate_r2, coefficient_image_degree]
  let S := ↥(v.support.filter (fun χ => χ.degree = 2))
  let : MulAction (Q × (coefficientAction h).range) S := {
    smul := fun x χ => ⟨x • χ.val, by
      obtain ⟨hs, hdeg⟩ := Finset.mem_filter.mp χ.property
      apply Finset.mem_filter.mpr
      exact ⟨Finsupp.mem_support_iff.mpr (by rw [hw]; exact Finsupp.mem_support_iff.mp hs),
        (hd x χ.val).trans hdeg⟩⟩
    one_smul := fun χ => Subtype.ext (one_smul _ χ.val)
    mul_smul := fun x y χ => Subtype.ext (mul_smul x y χ.val) }
  have htotal : Odd (∑ χ : S, (v χ.val).toNat) := by
    have he : (∑ χ : S, (v χ.val).toNat) =
        ∑ χ ∈ v.support.filter (fun χ => χ.degree = 2), (v χ).toNat :=
      Finset.sum_coe_sort (v.support.filter (fun χ => χ.degree = 2))
        (fun χ : Irr P => (v χ).toNat)
    rw [he]
    exact hodd
  obtain ⟨χ, hweight, hfixed⟩ := OddWeightedFixedPointR2.exists_fixed_odd_weight
    (product_isPGroup hQ (coefficient_image_isPGroup h hP))
    (fun χ : S => (v χ.val).toNat)
    (fun x χ => congrArg Int.toNat (hw x χ.val)) htotal
  obtain ⟨hs, hdeg⟩ := Finset.mem_filter.mp χ.property
  refine ⟨χ.val, hs, hdeg, hweight, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 h χ.val ⊥ bot_le).mpr
    intro σ
    have he := congrArg Subtype.val
      (hfixed (1, ⟨coefficientAction h σ.val, ⟨σ.val, rfl⟩⟩))
    change Irr.domainConjugate (φ ((1 : Q)⁻¹)) (Irr.galoisConjugate h σ.val χ.val) = χ.val at he
    simpa only [inv_one, map_one, domain_one] using he
  · intro q g
    have he := congrArg Subtype.val (hfixed (q⁻¹, 1))
    change Irr.domainConjugate (φ (q⁻¹)⁻¹) χ.val = χ.val at he
    rw [inv_inv] at he
    simpa only [Irr.domainConjugate_apply] using congrArg (fun η : Irr P => η g) he

end Feit.TwiceOddJointSelectionR2
