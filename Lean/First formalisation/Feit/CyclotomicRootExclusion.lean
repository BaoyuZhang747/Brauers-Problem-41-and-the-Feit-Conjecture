import Feit.CyclotomicGalois

/-!
# Root exclusion detects an actual coefficient automorphism

The finite Galois correspondence separates an element outside an intermediate
field by an automorphism fixing that field. The cyclotomic specialization uses
the literal rational subfield of the complex numbers already defined here.
This supplies the field-theoretic step in `exc:canonical-cyclic-extension`;
no extension character or desired coefficient action is assumed.
-/

noncomputable section
namespace Feit.CyclotomicRootExclusion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- An element outside K is moved by an actual automorphism fixing K. -/
theorem exists_moving_automorphism (K : IntermediateField F E) {x : E} (hx : x ∉ K) :
    ∃ σ : K.fixingSubgroup, (σ : E ≃ₐ[F] E) x ≠ x := by
  by_contra! h
  apply hx
  rw [← IsGalois.fixedField_fixingSubgroup K]
  rw [IntermediateField.mem_fixedField_iff]
  exact fun σ hσ => h ⟨σ, hσ⟩

/-- Fixedness under all relative automorphisms is exactly membership in K. -/
theorem mem_iff_relative_fixed (K : IntermediateField F E) (x : E) :
    x ∈ K ↔ ∀ σ : K.fixingSubgroup, (σ : E ≃ₐ[F] E) x = x := by
  constructor
  · intro hx σ
    exact (IntermediateField.mem_fixingSubgroup_iff K σ.val).mp σ.property x hx
  · intro h
    by_contra hx
    obtain ⟨σ, hσ⟩ := exists_moving_automorphism K hx
    exact hσ (h σ)

/-- A generated value field lies in K precisely when all its values are
fixed by the actual relative Galois group. -/
theorem adjoin_range_le_iff_relative_fixed {X : Type*} (K : IntermediateField F E)
    (f : X → E) :
    IntermediateField.adjoin F (Set.range f) ≤ K ↔
      ∀ σ : K.fixingSubgroup, ∀ t, (σ : E ≃ₐ[F] E) (f t) = f t := by
  rw [IntermediateField.adjoin_le_iff]
  simp only [Set.range_subset_iff]
  constructor
  · intro h σ t
    exact (mem_iff_relative_fixed K (f t)).mp (h t) σ
  · intro h t
    exact (mem_iff_relative_fixed K (f t)).mpr (fun σ => h σ t)

/-- The concrete complex-field version, inside a positive cyclotomic ambient. -/
theorem exists_moving_cyclotomic_automorphism (K : IntermediateField ℚ ℂ)
    {m : ℕ} (hm : 0 < m) (hK : K ≤ cyclotomicField m)
    {x : cyclotomicField m} (hx : (x : ℂ) ∉ K) :
    ∃ σ : (IntermediateField.restrict hK).fixingSubgroup, σ.val x ≠ x := by
  let : NeZero m := ⟨hm.ne'⟩
  exact @exists_moving_automorphism ℚ (cyclotomicField m) _ _ _ _
    (cyclotomicField_isGalois m) (IntermediateField.restrict hK) x
    ((IntermediateField.mem_restrict hK x).not.mpr hx)

end Feit.CyclotomicRootExclusion
