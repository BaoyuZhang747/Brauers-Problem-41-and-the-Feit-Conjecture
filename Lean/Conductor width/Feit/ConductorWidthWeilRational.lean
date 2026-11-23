import Feit.ConductorWidthWeilDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! Rational values of the actual SU3 Weil representation, deduced from
proved invariance under every complex field automorphism. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

theorem representation_character_mem_closure {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ G V) (g : G) : R.character g ∈ cyclotomicClosure := by
  apply cyclotomicField_le_closure (m := Nat.card G) Nat.card_pos
  change LinearMap.trace ℂ V (R g) ∈ cyclotomicField (Nat.card G)
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  apply mem_cyclotomicField_of_pow_eq_one
  have heigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly (R g) z).mpr
    ((Polynomial.mem_roots (R g).charpoly_monic.ne_zero).mp hz)
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heigen
  have hpower : (R g) ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have hvector := hv.pow_apply (Nat.card G)
  rw [hpower, Module.End.one_apply] at hvector
  apply smul_left_injective ℂ hv.2
  simpa only [one_smul] using hvector.symm

theorem rational_of_complex_fixed (z : ℂ) (hz : z ∈ cyclotomicClosure)
    (hfix : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, z = (r : ℂ) := by
  let w : cyclotomicClosure := ⟨z, hz⟩
  have hw : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure, σ w = w := by
    intro σ
    obtain ⟨τ, hτ⟩ := ConductorWidthGalois.exists_extension (L := ℂ) σ.toRingEquiv
    apply Subtype.ext
    exact (hτ w).symm.trans (hfix τ)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed w).mpr hw)
  refine ⟨r, ?_⟩
  exact (congrArg (fun x : cyclotomicClosure => (x : ℂ)) hr).symm

theorem unitaryLinear_character_rational (q : ℕ) [Fact q.Prime] (hq : Admissible q)
    (s : SU3 q) : ∃ r : ℚ,
      (unitaryLinearRepresentation q hq).character (specialInclusion q s) = (r : ℂ) :=
  rational_of_complex_fixed _
    (representation_character_mem_closure (unitaryLinearRepresentation q hq) _)
    (fun τ => unitaryLinear_character_fixed q hq τ s)

end Feit.ConductorWidthWeil
