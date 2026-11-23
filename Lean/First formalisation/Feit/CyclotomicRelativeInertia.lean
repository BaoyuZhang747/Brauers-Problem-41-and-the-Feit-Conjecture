import Feit.CyclotomicInertiaPrimaryImage

/-!
# Dyadic inertia over an odd cyclotomic base

For the third alternative of `exc:local-global-extension`, absolute inertia
fixes a base field contained in an odd cyclotomic subfield.  Its elements are
therefore actual relative inertia automorphisms.  Their dyadic exponent image,
and consequently that of the relative decomposition group, is the full unit
group.  No assertion about character returns or local coboundaries is an input.
-/

noncomputable section
namespace Feit.CyclotomicInertia

open NumberField IsCyclotomicExtension Ideal
open scoped Pointwise

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]
  (P : Ideal (𝓞 E)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(2 : ℤ)})]

/-- The actual exponent action of the relative Galois group. -/
def relativeExponent (K : IntermediateField ℚ E) (d : ℕ) (hd : d ∣ n) :
    Gal(E/K) →* (ZMod d)ˣ :=
  ((ZMod.unitsMap hd).comp (IsCyclotomicExtension.Rat.galEquivZMod n E).toMonoidHom).comp
    (AlgEquiv.restrictScalarsHom ℚ)

omit [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})] in
theorem relative_inertia_eq_comap (K : IntermediateField ℚ E) :
    P.inertia Gal(E/K) =
      (P.inertia Gal(E/ℚ)).comap (AlgEquiv.restrictScalarsHom ℚ) := by
  rfl

theorem inertia_le_fixingSubgroup_of_le_odd (K : IntermediateField ℚ E)
    {r : ℕ} [NeZero r] (hrn : r ∣ n) (hr : Odd r)
    (hK : K ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1}) :
    P.inertia Gal(E/ℚ) ≤ K.fixingSubgroup := by
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hxfix := (odd_cyclotomic_subfield_le_fixedField n E P hrn hr) (hK hx)
  rw [IntermediateField.mem_fixedField_iff] at hxfix
  exact hxfix σ hσ

/-- Absolute inertia elements that fix the base, viewed as actual relative
inertia elements.  The underlying automorphism is unchanged. -/
def inertiaLift (K : IntermediateField ℚ E)
    (hfix : P.inertia Gal(E/ℚ) ≤ K.fixingSubgroup) :
    P.inertia Gal(E/ℚ) →* P.inertia Gal(E/K) where
  toFun σ := ⟨IntermediateField.fixingSubgroupEquiv K ⟨σ.val, hfix σ.property⟩,
    σ.property⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl

omit [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})] in
@[simp] theorem inertiaLift_restrictScalars (K : IntermediateField ℚ E)
    (hfix : P.inertia Gal(E/ℚ) ≤ K.fixingSubgroup)
    (σ : P.inertia Gal(E/ℚ)) :
    (inertiaLift E P K hfix σ).val.restrictScalars ℚ = σ.val := rfl

/-- The exponent bound follows from the actual modulus divisibility. -/
theorem dyadic_exponent_le {c m b : ℕ} (hn : n = 2 ^ (c + 1) * m)
    (hm : Odd m) (hb : 2 ^ b ∣ n) : b ≤ c + 1 := by
  have hd : 2 ^ b ∣ 2 ^ (c + 1) :=
    ((Nat.coprime_two_left.mpr hm).pow_left b).dvd_of_dvd_mul_right (hn ▸ hb)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd

/-- Every dyadic unit is induced by an actual relative inertia automorphism. -/
theorem relative_inertia_reduction_surjective_of_le_odd
    (K : IntermediateField ℚ E) {r : ℕ} [NeZero r]
    (hrn : r ∣ n) (hr : Odd r)
    (hK : K ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1})
    {c m b : ℕ} (hn : n = 2 ^ (c + 1) * m) (hm : Odd m) (hb : 2 ^ b ∣ n) :
    Function.Surjective ((relativeExponent n E K (2 ^ b) hb).comp
      (P.inertia Gal(E/K)).subtype) := by
  have hfix := inertia_le_fixingSubgroup_of_le_odd n E P K hrn hr hK
  have hs := inertia_dyadic_reduction_surjective n E P hn hm
    (dyadic_exponent_le n hn hm hb)
  intro u
  obtain ⟨σ, hσ⟩ := hs u
  exact ⟨inertiaLift E P K hfix σ, hσ⟩

/-- The decomposition group has the same full dyadic image. -/
theorem relative_decomposition_reduction_surjective_of_le_odd
    (K : IntermediateField ℚ E) {r : ℕ} [NeZero r]
    (hrn : r ∣ n) (hr : Odd r)
    (hK : K ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1})
    {c m b : ℕ} (hn : n = 2 ^ (c + 1) * m) (hm : Odd m) (hb : 2 ^ b ∣ n) :
    Function.Surjective ((relativeExponent n E K (2 ^ b) hb).comp
      (MulAction.stabilizer Gal(E/K) P).subtype) := by
  intro u
  obtain ⟨σ, hσ⟩ :=
    relative_inertia_reduction_surjective_of_le_odd n E P K hrn hr hK hn hm hb u
  exact ⟨⟨σ.val, Ideal.inertia_le_stabilizer P σ.property⟩, hσ⟩

/-- The decomposition image equals the entire relative Galois image, as
required by the dyadic subgroup alternative of the cyclic cocycle lemma. -/
theorem relative_decomposition_image_eq_of_le_odd
    (K : IntermediateField ℚ E) {r : ℕ} [NeZero r]
    (hrn : r ∣ n) (hr : Odd r)
    (hK : K ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1})
    {c m b : ℕ} (hn : n = 2 ^ (c + 1) * m) (hm : Odd m) (hb : 2 ^ b ∣ n) :
    ((relativeExponent n E K (2 ^ b) hb).comp
      (MulAction.stabilizer Gal(E/K) P).subtype).range =
        (relativeExponent n E K (2 ^ b) hb).range := by
  have hs := relative_decomposition_reduction_surjective_of_le_odd
    n E P K hrn hr hK hn hm hb
  have hfull := MonoidHom.range_eq_top.mpr hs
  apply le_antisymm
  · rintro y ⟨σ, rfl⟩
    exact ⟨σ.val, rfl⟩
  · rw [hfull]
    exact le_top

/-- A literal odd cyclotomic base supplies the required field containment. -/
theorem cyclotomic_base_le_roots (K : IntermediateField ℚ E)
    {r : ℕ} [NeZero r] [hK : IsCyclotomicExtension {r} ℚ K] (hrn : r ∣ n) :
    K ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1} := by
  have heq : K = IntermediateField.adjoin ℚ {zeta n ℚ E ^ (n / r)} :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (K := ℚ) (L := E) (n := r) K (divisor_root n E hrn)).mp hK
  rw [heq]
  exact IntermediateField.adjoin.mono ℚ _ _
    (Set.singleton_subset_iff.mpr (divisor_root n E hrn).pow_eq_one)

/-- The source-shaped odd cyclotomic base case; field containment is derived
from the actual cyclotomic-extension structure. -/
theorem relative_decomposition_reduction_surjective_of_odd_cyclotomic
    (K : IntermediateField ℚ E) {r : ℕ} [NeZero r]
    [IsCyclotomicExtension {r} ℚ K] (hrn : r ∣ n) (hr : Odd r)
    {c m b : ℕ} (hn : n = 2 ^ (c + 1) * m) (hm : Odd m) (hb : 2 ^ b ∣ n) :
    Function.Surjective ((relativeExponent n E K (2 ^ b) hb).comp
      (MulAction.stabilizer Gal(E/K) P).subtype) :=
  relative_decomposition_reduction_surjective_of_le_odd n E P K hrn hr
    (cyclotomic_base_le_roots n E K hrn) hn hm hb

end Feit.CyclotomicInertia
