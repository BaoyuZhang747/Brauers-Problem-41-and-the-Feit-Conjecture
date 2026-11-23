import Feit.CyclotomicNormRoots

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Feit.CyclotomicNormUnit
variable (a : ℕ) {B p : ℕ} [NeZero B] [NeZero p]

theorem root_power_minpoly (u : (ZMod (B * 2 ^ a * p))ˣ) :
    minpoly ℚ ((totalRoot_primitive B p a).powerBasis ℚ).gen =
      minpoly ℚ (((totalRoot_primitive B p a).pow_of_coprime _
        (ZMod.val_coe_unit_coprime u)).powerBasis ℚ).gen := by
  rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen]
  exact ((totalRoot_primitive B p a).minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (B * 2 ^ a * p)))).symm.trans
      (((totalRoot_primitive B p a).pow_of_coprime _
        (ZMod.val_coe_unit_coprime u)).minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (B * 2 ^ a * p))))

/-- The power-basis isomorphism sends the primitive root to its given unit
power. Both generators have the same rational cyclotomic minimal polynomial. -/
def exponentAutomorphism (u : (ZMod (B * 2 ^ a * p))ˣ) :
    cyclotomicField (B * 2 ^ a * p) ≃ₐ[ℚ] cyclotomicField (B * 2 ^ a * p) :=
  ((totalRoot_primitive B p a).powerBasis ℚ).equivOfMinpoly
    (((totalRoot_primitive B p a).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)).powerBasis ℚ)
    (root_power_minpoly a u)

theorem exponentAutomorphism_root (u : (ZMod (B * 2 ^ a * p))ˣ) :
    exponentAutomorphism a u (totalRoot B p a) = totalRoot B p a ^ (u : ZMod (B * 2 ^ a * p)).val := by
  simpa only [exponentAutomorphism, IsPrimitiveRoot.powerBasis_gen] using
    ((totalRoot_primitive B p a).powerBasis ℚ).equivOfMinpoly_gen _ (root_power_minpoly a u)

theorem exponentAutomorphism_exponent (u : (ZMod (B * 2 ^ a * p))ˣ) :
    (totalRoot_primitive B p a).autToPow ℚ (exponentAutomorphism a u) = u := by
  apply Units.ext
  apply ZMod.val_injective
  apply (totalRoot_primitive B p a).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [(totalRoot_primitive B p a).autToPow_spec ℚ, exponentAutomorphism_root]

theorem exponent_injective : Function.Injective ((totalRoot_primitive B p a).autToPow ℚ) := by
  intro f g hfg
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((totalRoot_primitive B p a).powerBasis ℚ).algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, IsPrimitiveRoot.powerBasis_gen]
  rw [← (totalRoot_primitive B p a).autToPow_spec ℚ f,
    ← (totalRoot_primitive B p a).autToPow_spec ℚ g, hfg]

def automorphism (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    cyclotomicField (B * 2 ^ a * p) ≃ₐ[ℚ] cyclotomicField (B * 2 ^ a * p) :=
  exponentAutomorphism a (carrierUnit hfour hp hBp a)

theorem automorphism_exponent (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    (totalRoot_primitive B p a).autToPow ℚ (automorphism a hfour hp hBp) =
      carrierUnit hfour hp hBp a :=
  exponentAutomorphism_exponent a _

theorem automorphism_order (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    orderOf (automorphism a hfour hp hBp) = 2 ^ a := by
  have h := orderOf_injective ((totalRoot_primitive B p a).autToPow ℚ)
    (exponent_injective a) (automorphism a hfour hp hBp)
  rw [automorphism_exponent, carrierUnit_order (NeZero.pos B)] at h
  exact h.symm

theorem automorphism_rootBF (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    automorphism a hfour hp hBp (rootBF B p a) = rootBF B p a ^ (1 + B) := by
  apply aut_apply_of_exponent (rootBF_primitive B p a)
  have h := autToPow_power (dvd_mul_right (B * 2 ^ a) p)
    (totalRoot_primitive B p a) (rootBF_primitive B p a) p rfl
    (automorphism a hfour hp hBp)
  rw [automorphism_exponent, carrierUnit_left] at h
  rw [← h, principalUnit_val, Nat.cast_add, Nat.cast_one]

theorem automorphism_rootP (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    automorphism a hfour hp hBp (rootP B p a) = rootP B p a := by
  have h := autToPow_power (dvd_mul_left p (B * 2 ^ a))
    (totalRoot_primitive B p a) (rootP_primitive B p a) (B * 2 ^ a) rfl
    (automorphism a hfour hp hBp)
  rw [automorphism_exponent, carrierUnit_right] at h
  simpa only [pow_one] using aut_apply_of_exponent (rootP_primitive B p a)
    (automorphism a hfour hp hBp) 1 (by rw [← h]; simp only [Units.val_one, Nat.cast_one])

theorem automorphism_rootBase (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    automorphism a hfour hp hBp (rootBase B p a) = rootBase B p a := by
  have h := autToPow_power (carrier_base_dvd B p a)
    (totalRoot_primitive B p a) (rootBase_primitive B p a) (2 ^ a) rfl
    (automorphism a hfour hp hBp)
  rw [automorphism_exponent, carrierUnit_fixes_base] at h
  simpa only [pow_one] using aut_apply_of_exponent (rootBase_primitive B p a)
    (automorphism a hfour hp hBp) 1 (by rw [← h]; simp only [Units.val_one, Nat.cast_one])

theorem relativeField_eq_adjoin : relativeField B p a =
    IntermediateField.adjoin ℚ {rootBase B p a} := by
  apply IntermediateField.lift_injective (cyclotomicField (B * 2 ^ a * p))
  change IntermediateField.lift (IntermediateField.restrict
    (cyclotomicField_le_of_dvd (carrier_base_dvd B p a))) = _
  rw [IntermediateField.lift_restrict, IntermediateField.lift_adjoin_simple]
  exact cyclotomicField_eq_adjoin_primitiveRoot (NeZero.pos (B * p))
    ((rootBase_primitive B p a).map_of_injective
      (f := (cyclotomicField (B * 2 ^ a * p)).subtype) Subtype.val_injective)

theorem automorphism_mem_fixingSubgroup (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) :
    automorphism a hfour hp hBp ∈ (relativeField B p a).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, relativeField_eq_adjoin]
  apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
    (automorphism a hfour hp hBp)).mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact automorphism_rootBase a hfour hp hBp

/-- The constructed relative automorphism, not a chosen abstract generator. -/
def relativeGenerator (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    (relativeField B p a).fixingSubgroup :=
  ⟨automorphism a hfour hp hBp, automorphism_mem_fixingSubgroup a hfour hp hBp⟩

theorem relativeGenerator_order (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    orderOf (relativeGenerator a hfour hp hBp) = 2 ^ a := by
  rw [← Subgroup.orderOf_coe]
  exact automorphism_order a hfour hp hBp

theorem relativeGenerator_generates (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    Subgroup.zpowers (relativeGenerator a hfour hp hBp) = ⊤ := by
  apply (Subgroup.card_eq_iff_eq_top _).mp
  rw [Nat.card_zpowers, relativeGenerator_order,
    relativeField_galois_card (NeZero.pos B) (NeZero.pos p) (dvd_trans (by decide : 2 ∣ 4) hfour)]

theorem relativeField_isCyclic (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p) :
    IsCyclic (relativeField B p a).fixingSubgroup :=
  isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨relativeGenerator a hfour hp hBp, relativeGenerator_generates a hfour hp hBp⟩

theorem relativeGenerator_root_ratio (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) :
    (relativeGenerator a hfour hp hBp).val (rootBF B p a) / rootBF B p a = rootF B p a := by
  change automorphism a hfour hp hBp (rootBF B p a) / rootBF B p a = rootBF B p a ^ B
  rw [automorphism_rootBF, pow_add, pow_one,
    mul_div_cancel_left₀ _ ((rootBF_primitive B p a).ne_zero (NeZero.ne (B * 2 ^ a)))]

/-- The exponent description is independent of the primitive-root convention. -/
theorem relativeGenerator_apply_root (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) {ζ : cyclotomicField (B * 2 ^ a * p)}
    (hζ : ζ ^ (B * 2 ^ a) = 1) :
    (relativeGenerator a hfour hp hBp).val ζ = ζ ^ (1 + B) := by
  obtain ⟨k, _, rfl⟩ := (rootBF_primitive B p a).eq_pow_of_pow_eq_one hζ
  change automorphism a hfour hp hBp (rootBF B p a ^ k) = _
  rw [map_pow, automorphism_rootBF, pow_right_comm]

theorem relativeGenerator_ratio_of_primitive (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) {ζ : cyclotomicField (B * 2 ^ a * p)}
    (hζ : IsPrimitiveRoot ζ (B * 2 ^ a)) :
    (relativeGenerator a hfour hp hBp).val ζ / ζ = ζ ^ B := by
  rw [relativeGenerator_apply_root a hfour hp hBp hζ.pow_eq_one,
    pow_add, pow_one, mul_div_cancel_left₀]
  exact hζ.ne_zero (NeZero.ne (B * 2 ^ a))

theorem relativeGenerator_fixes_p_root (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) {ζ : cyclotomicField (B * 2 ^ a * p)} (hζ : ζ ^ p = 1) :
    (relativeGenerator a hfour hp hBp).val ζ = ζ := by
  obtain ⟨k, _, rfl⟩ := (rootP_primitive B p a).eq_pow_of_pow_eq_one hζ
  change automorphism a hfour hp hBp (rootP B p a ^ k) = _
  rw [map_pow, automorphism_rootP]

end Feit.CyclotomicNormUnit
