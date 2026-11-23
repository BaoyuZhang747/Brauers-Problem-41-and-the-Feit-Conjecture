import Feit.TwistedCentralizerAverageR3
import Feit.IsotypicStabilizerTraceR2

/-!
# Coprime powers separate the centralizer slice

For a literal finite subgroup normalized by an element of coprime order, a
subgroup conjugator between two elements of the centralizer slice centralizes
the normalizing element.  This is derived by taking powers; neither uniqueness
of semisimple parts nor a conjugacy assertion is assumed.
-/

noncomputable section
open scoped Classical

namespace Feit.CoprimeCentralizerSeparationR3
open TwistedCentralizerAverageR3

variable {A : Type*} [Group A] (U : Subgroup A) (z : Subgroup.normalizer (U : Set A))

def inverseConjugation : MulAut U := U.normalizerMonoidHom z⁻¹

@[simp] theorem inverseConjugation_val (u : U) :
    ((inverseConjugation U z u : U) : A) = z.val⁻¹ * u.val * z.val := by
  change z.val⁻¹ * u.val * (z.val⁻¹)⁻¹ = _
  rw [inv_inv]

theorem fixed_iff_commute (u : U) :
    u ∈ fixed (inverseConjugation U z) ↔ Commute z.val u.val := by
  change inverseConjugation U z u = u ↔ z.val * u.val = u.val * z.val
  rw [Subtype.ext_iff, inverseConjugation_val]
  constructor
  · intro h
    calc
      z.val * u.val = z.val * (z.val⁻¹ * u.val * z.val) := congrArg _ h.symm
      _ = u.val * z.val := by group
  · intro h
    calc
      z.val⁻¹ * u.val * z.val = z.val⁻¹ * (u.val * z.val) := by group
      _ = z.val⁻¹ * (z.val * u.val) := congrArg _ h.symm
      _ = u.val := by group

theorem fixed_eq_centralizer :
    fixed (inverseConjugation U z) = (Subgroup.centralizer {z.val}).comap U.subtype := by
  ext u
  rw [fixed_iff_commute]
  change z.val * u.val = u.val * z.val ↔ u.val ∈ Subgroup.centralizer {z.val}
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact eq_comm

variable [Finite U]

theorem centralizer_product_pow (v : fixed (inverseConjugation U z)) :
    (z.val * v.val.val) ^ Nat.card U = z.val ^ Nat.card U := by
  have hv : Commute z.val v.val.val := (fixed_iff_commute U z v.val).mp v.property
  have hp : v.val.val ^ Nat.card U = 1 := by
    exact congrArg U.subtype (pow_card_eq_one' (x := v.val))
  rw [hv.mul_pow, hp, mul_one]

/-- The separation hypothesis of exact averaging is a proved consequence of
coprimeness, with no prime or odd-characteristic restriction. -/
theorem separation (hcop : (Nat.card U).Coprime (orderOf z.val))
    (a : U) (v w : fixed (inverseConjugation U z))
    (h : twist (inverseConjugation U z) a v.val = w.val) :
    inverseConjugation U z a = a := by
  have hh := congrArg U.subtype h
  change ((inverseConjugation U z a : U) : A) * v.val.val * a.val⁻¹ = w.val.val at hh
  rw [inverseConjugation_val] at hh
  have hc : MulAut.conj a.val (z.val * v.val.val) = z.val * w.val.val := by
    calc
      _ = z.val * ((z.val⁻¹ * a.val * z.val) * v.val.val * a.val⁻¹) := by
        change a.val * (z.val * v.val.val) * a.val⁻¹ = _
        group
      _ = z.val * w.val.val := congrArg _ hh
  have hn : MulAut.conj a.val (z.val ^ Nat.card U) = z.val ^ Nat.card U := by
    calc
      _ = MulAut.conj a.val ((z.val * v.val.val) ^ Nat.card U) :=
        congrArg _ (centralizer_product_pow U z v).symm
      _ = (MulAut.conj a.val (z.val * v.val.val)) ^ Nat.card U := map_pow _ _ _
      _ = (z.val * w.val.val) ^ Nat.card U := congrArg _ hc
      _ = z.val ^ Nat.card U := centralizer_product_pow U z w
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have hz : MulAut.conj a.val z.val = z.val := by
    calc
      _ = MulAut.conj a.val ((z.val ^ Nat.card U) ^ m) := congrArg _ hm.symm
      _ = (MulAut.conj a.val (z.val ^ Nat.card U)) ^ m := map_pow _ _ _
      _ = z.val := by rw [hn, hm]
  apply Subtype.ext
  rw [inverseConjugation_val]
  change a.val * z.val * a.val⁻¹ = z.val at hz
  have hz' := congrArg (fun x : A => z.val⁻¹ * x * a.val) hz
  calc
    _ = z.val⁻¹ * (a.val * z.val * a.val⁻¹) * a.val := by group
    _ = z.val⁻¹ * z.val * a.val := hz'
    _ = a.val := by group

end Feit.CoprimeCentralizerSeparationR3
