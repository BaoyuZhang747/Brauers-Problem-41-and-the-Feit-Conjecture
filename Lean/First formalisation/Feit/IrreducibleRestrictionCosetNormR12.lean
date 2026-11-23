import Feit.SchurScalar
import Feit.ComplexCharacterConjugation

/-! The actual full-coset norm from an irreducible restriction.  Averaging
conjugation on endomorphisms lands in the scalar line by Schur's lemma.
Ambient conjugation fixes that line, so its averaged trace is one.
No unitary realization or desired norm identity is supplied. -/

noncomputable section
open scoped BigOperators Classical

namespace Feit.IrreducibleRestrictionCosetNormR12

variable {A V : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (N : Subgroup A) [Fintype N]
  (R : Representation ℂ A V)

def conjugationAverage : Module.End ℂ (Module.End ℂ V) :=
  (Nat.card N : ℂ)⁻¹ • ∑ n : N, (Representation.linHom R R) n.val

theorem average_scalar [Representation.IsIrreducible (R.comp N.subtype)]
    (f : Module.End ℂ V) :
    ∃ a : ℂ, conjugationAverage N R f = a • (1 : Module.End ℂ V) := by
  letI : Invertible (Fintype.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let S := Representation.linHom (R.comp N.subtype) (R.comp N.subtype)
  have hQ : conjugationAverage N R = S.averageMap := by
    simp [conjugationAverage, Representation.averageMap, GroupAlgebra.average,
      invOf_eq_inv, S]
    rfl
  rw [hQ]
  have hi := S.averageMap_invariant f
  have hc := (Representation.mem_linHom_invariants_iff_isIntertwining
    (S.averageMap f)).mp hi
  exact scalar_linearMap_of_commutes (R.comp N.subtype) (S.averageMap f)
    (fun n => LinearMap.ext (hc.isIntertwining n))

theorem ambient_fixes_average [Representation.IsIrreducible (R.comp N.subtype)]
    (g : A) :
    (Representation.linHom R R) g * conjugationAverage N R =
      conjugationAverage N R := by
  apply LinearMap.ext
  intro f
  obtain ⟨a, ha⟩ := average_scalar N R f
  change (Representation.linHom R R) g (conjugationAverage N R f) = _
  rw [ha, map_smul]
  congr 1
  change (R g * 1) * R g⁻¹ = 1
  rw [mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem coset_inverse_sum [Representation.IsIrreducible (R.comp N.subtype)]
    (g : A) :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N,
      R.character (n.val * g) * R.character (n.val * g)⁻¹ = 1 := by
  letI : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have ht (a : A) : LinearMap.trace ℂ (Module.End ℂ V)
      ((Representation.linHom R R) a) = R.character a⁻¹ * R.character a :=
    Representation.char_linHom R R a
  have he : (Nat.card N : ℂ)⁻¹ * ∑ n : N,
      R.character (n.val * g) * R.character (n.val * g)⁻¹ =
      LinearMap.trace ℂ (Module.End ℂ V)
        (conjugationAverage N R * (Representation.linHom R R) g) := by
    simp only [conjugationAverage, smul_mul_assoc, Finset.sum_mul,
      map_smul, map_sum, smul_eq_mul, ← map_mul,
      ht]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _
  rw [he, LinearMap.trace_mul_comm, ambient_fixes_average]
  have horth := Representation.char_orthonormal (R.comp N.subtype) (R.comp N.subtype)
  have hself : Nonempty (Representation.Equiv (R.comp N.subtype) (R.comp N.subtype)) :=
    ⟨Representation.Equiv.refl _⟩
  simp only [conjugationAverage, map_smul, map_sum, smul_eq_mul, ht]
  simpa only [Representation.character, MonoidHom.comp_apply, Subgroup.subtype_apply, Subgroup.coe_inv,
    mul_comm, if_pos hself, Nat.cast_one] using horth

theorem coset_norm_sum [Finite A]
    [Representation.IsIrreducible (R.comp N.subtype)] (g : A) :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N,
      R.character (n.val * g) * star (R.character (n.val * g)) = 1 := by
  simpa only [ComplexCharacterConjugation.character_inv] using coset_inverse_sum N R g

end Feit.IrreducibleRestrictionCosetNormR12
