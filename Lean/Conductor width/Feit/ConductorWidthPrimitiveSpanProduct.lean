import Feit.ConductorWidthPrimitiveSpan
import Feit.ConductorWidthProductConductor

/-! Coprime multiplication of primitive-root spans and the exact
squarefree spanning result for the actual complex cyclotomic field. -/

noncomputable section
open scoped Classical Pointwise BigOperators
namespace Feit.ConductorWidth

theorem intermediateField_span_mul (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] :
    (A ⊔ B).toSubalgebra.toSubmodule =
      A.toSubalgebra.toSubmodule * B.toSubalgebra.toSubmodule := by
  rw [IntermediateField.sup_toSubalgebra_of_left, ← Subalgebra.mulMap_range]
  change LinearMap.range ((A.toSubalgebra.mulMap B.toSubalgebra).toLinearMap) = _
  rw [Subalgebra.mulMap_toLinearMap, Submodule.mulMap_range]

theorem primitiveSpan_mul_le {a b : ℕ} (hab : a.Coprime b) :
    primitiveSpan a * primitiveSpan b ≤ primitiveSpan (a * b) := by
  unfold primitiveSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro z ⟨x, hx, y, hy, rfl⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime
    (by simpa only [← hx.eq_orderOf, ← hy.eq_orderOf] using hab),
    ← hx.eq_orderOf, ← hy.eq_orderOf]

theorem primitiveSpan_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hA : primitiveSpan a = (cyclotomicField a).toSubalgebra.toSubmodule)
    (hB : primitiveSpan b = (cyclotomicField b).toSubalgebra.toSubmodule) :
    primitiveSpan (a * b) = (cyclotomicField (a * b)).toSubalgebra.toSubmodule := by
  letI : NeZero a := ⟨ha.ne'⟩
  apply le_antisymm (primitiveSpan_le _)
  have hsup : cyclotomicField a ⊔ cyclotomicField b = cyclotomicField (a * b) := by
    rw [cyclotomicField_sup ha hb, hab.lcm_eq_mul]
  rw [← hsup, intermediateField_span_mul, ← hA, ← hB]
  exact primitiveSpan_mul_le hab

theorem primitiveSpan_one :
    primitiveSpan 1 = (cyclotomicField 1).toSubalgebra.toSubmodule := by
  rw [ConductorWidthProductConductor.cyclotomic_one, IntermediateField.bot_toSubalgebra,
    Algebra.toSubmodule_bot, Submodule.one_eq_span]
  change Submodule.span ℚ {z : ℂ | IsPrimitiveRoot z 1} =
    Submodule.span ℚ ({1} : Set ℂ)
  congr 1
  ext z
  exact (IsPrimitiveRoot.one_right_iff : IsPrimitiveRoot z 1 ↔ z = 1)

theorem primitiveSpan_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    primitiveSpan (∏ p ∈ s, p) =
      (cyclotomicField (∏ p ∈ s, p)).toSubalgebra.toSubmodule := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using primitiveSpan_one
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self _ _)
    have hsp : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply (hpp.coprime_iff_not_dvd).mpr
      intro hdiv
      have he : p = r := (Nat.prime_dvd_prime_iff_eq hpp (hsp r hr)).mp hdiv
      exact hp (he ▸ hr)
    rw [Finset.prod_insert hp]
    exact primitiveSpan_coprime hpp.pos (Finset.prod_pos fun r hr => (hsp r hr).pos)
      hcop (primitiveSpan_prime p hpp) (ih hsp)

theorem primitiveSpan_squarefree (n : ℕ) (hn : Squarefree n) :
    primitiveSpan n = (cyclotomicField n).toSubalgebra.toSubmodule := by
  have hs := primitiveSpan_prime_product n.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  simpa only [Nat.prod_primeFactors_of_squarefree hn] using hs

end Feit.ConductorWidth
