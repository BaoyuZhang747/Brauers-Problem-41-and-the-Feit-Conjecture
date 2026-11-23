import Feit.StandardUnitaryNoGraphArithmeticR7

/-! The actual prime-field Galois group of the SAME quadratic field,
modulo its literal q-Frobenius graph subgroup. Its order and canonical
subgroup generators are intrinsic finite-field facts; no automorphism
classification or corrected-word equality is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.UnitaryPreferredFieldQuotientR8
open QuadraticFiniteFieldTraceOneR2
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def prime : K≃ₐ[ZMod p]K := by
  letI : Finite K := finite_extension F K hquad
  exact FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K

def graphDenominator (f : ℕ) : Subgroup (K≃ₐ[ZMod p]K) :=
  Subgroup.normalClosure (Subgroup.zpowers (prime F K hquad p^f) : Set (K≃ₐ[ZMod p]K))

instance graphDenominator_normal (f : ℕ) : (graphDenominator F K hquad p f).Normal :=
  inferInstanceAs (Subgroup.normalClosure _).Normal

abbrev FieldGroup (f : ℕ) := (K≃ₐ[ZMod p]K) ⧸ graphDenominator F K hquad p f

def quotientMap (f : ℕ) : (K≃ₐ[ZMod p]K)→*FieldGroup F K hquad p f := QuotientGroup.mk' _

def primeClass (f : ℕ) : FieldGroup F K hquad p f := quotientMap F K hquad p f (prime F K hquad p)

theorem graphDenominator_eq (f : ℕ) : graphDenominator F K hquad p f=
    Subgroup.zpowers (prime F K hquad p^f) := by
  letI : Finite K := finite_extension F K hquad
  letI : CommGroup (K≃ₐ[ZMod p]K) := IsCyclic.commGroup
  exact Subgroup.normalClosure_eq_self _

theorem quotient_kernel (f : ℕ) : (quotientMap F K hquad p f).ker=
    Subgroup.zpowers (prime F K hquad p^f) := by
  rw [quotientMap,QuotientGroup.ker_mk',graphDenominator_eq]

theorem quotient_graph (f : ℕ) : quotientMap F K hquad p f (prime F K hquad p^f)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Subgroup.mem_zpowers _))

theorem field_cyclic (f : ℕ) : IsCyclic (FieldGroup F K hquad p f) := by
  letI : Finite K := finite_extension F K hquad
  exact isCyclic_of_surjective (quotientMap F K hquad p f) (QuotientGroup.mk'_surjective _)

theorem prime_spans (f : ℕ) (x : FieldGroup F K hquad p f) :
    x∈Subgroup.zpowers (primeClass F K hquad p f) := by
  letI : Finite K := finite_extension F K hquad
  obtain ⟨tau,rfl⟩ := QuotientGroup.mk'_surjective (graphDenominator F K hquad p f) x
  obtain ⟨k,hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).surjective tau
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨(k.val:ℤ),?_⟩
  change (quotientMap F K hquad p f (prime F K hquad p))^(k.val:ℤ)=_
  rw [zpow_natCast,←map_pow]
  exact congrArg (quotientMap F K hquad p f) hk

variable (f : ℕ) (hq : Nat.card F=p^f)

include hq in
theorem field_degree_pos : 0<f := by
  have hc : 1<Nat.card F := Finite.one_lt_card
  by_contra h
  have hf : f=0 := by omega
  rw [hf,pow_zero] at hq
  omega

include hq in
theorem prime_order : orderOf (prime F K hquad p)=2*f := by
  letI : Finite K := finite_extension F K hquad
  exact (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) K).trans
    (StandardUnitaryNoGraphArithmeticR7.prime_degree F K hquad p f hq)

include hq in
theorem graph_order : orderOf (prime F K hquad p^f)=2 := by
  letI : Finite K := finite_extension F K hquad
  rw [orderOf_pow,prime_order F K hquad p f hq,Nat.gcd_eq_right (dvd_mul_left f 2)]
  simpa only [Nat.mul_comm] using Nat.mul_div_cancel_left 2 (field_degree_pos F p f hq)

include hq in
theorem field_card : Nat.card (FieldGroup F K hquad p f)=f := by
  letI : Finite K := finite_extension F K hquad
  have hc : Nat.card (K≃ₐ[ZMod p]K)=2*f :=
    (IsGalois.card_aut_eq_finrank (ZMod p) K).trans
      (StandardUnitaryNoGraphArithmeticR7.prime_degree F K hquad p f hq)
  have hd : Nat.card (graphDenominator F K hquad p f)=2 := by
    rw [graphDenominator_eq,Nat.card_zpowers,graph_order F K hquad p f hq]
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (graphDenominator F K hquad p f)
  rw [hc,hd] at he
  change 2*f=Nat.card (FieldGroup F K hquad p f)*2 at he
  omega

include hq in
theorem primeClass_order : orderOf (primeClass F K hquad p f)=f := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (prime_spans F K hquad p f),field_card F K hquad p f hq]

include hq in
theorem canonical_subgroup (H : Subgroup (FieldGroup F K hquad p f)) :
    0<f/Nat.card H ∧ Nat.card H∣f ∧
    primeClass F K hquad p f^(f/Nat.card H)∈H ∧
    orderOf (primeClass F K hquad p f^(f/Nat.card H))=Nat.card H ∧
    H=Subgroup.zpowers (primeClass F K hquad p f^(f/Nat.card H)) := by
  letI : Finite K := finite_extension F K hquad
  letI := field_cyclic F K hquad p f
  letI : CommGroup (FieldGroup F K hquad p f) := IsCyclic.commGroup
  have hc := field_card F K hquad p f hq
  have ho : orderOf (primeClass F K hquad p f)=Nat.card (FieldGroup F K hquad p f) :=
    (primeClass_order F K hquad p f hq).trans hc.symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_step_pos _ H
  · simpa only [hc] using Subgroup.card_subgroup_dvd_card H
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_generator_mem _ _ ho H
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_generator_order _ _ ho H
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.subgroup_eq_canonical_zpowers _ _ ho H

end Feit.UnitaryPreferredFieldQuotientR8
