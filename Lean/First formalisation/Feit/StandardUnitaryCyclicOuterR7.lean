import Feit.StandardUnitaryCoefficientFaithfulR7
import Feit.CyclicSubgroupCanonicalGeneratorR6
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic

/-! The actual SU automorphism quotient by GU conjugations is the actual
prime-field automorphism group of the same quadratic field. This is a proved
multiplicative equivalence, not a free cyclic-word model. The original
character-stabilizer image E is therefore cyclic, with its exact order and
canonical prime-Frobenius step derived inside the literal quotient. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryCyclicOuterR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 StandardUnitaryOuterFactorsR7
open SourceUnitaryActionOuterR7 StandardUnitaryStabilizerImageR7

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def primeAutomorphism (tau : K ≃+* K) : K ≃ₐ[ZMod p] K :=
  { tau with
    commutes' := fun z => RingHom.congr_fun
      (Subsingleton.elim (tau.toRingHom.comp (algebraMap (ZMod p) K))
        (algebraMap (ZMod p) K)) z }

def coefficientHom : (K ≃ₐ[ZMod p] K) →* Outer F K hquad n where
  toFun tau := projection F K hquad n (coefficientAutomorphism F K hquad n tau.toRingEquiv)
  map_one' := by
    change projection F K hquad n (coefficientAutomorphism F K hquad n (RingEquiv.refl K))=1
    rw [coefficients_refl,map_one]
  map_mul' tau upsilon := by
    rw [←map_mul,coefficients_comp]
    rfl

def frobeniusClass : Outer F K hquad n := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact coefficientHom F K hquad n p (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem coefficientHom_injective (hn : 3≤n) :
    Function.Injective (coefficientHom F K hquad n p) := by
  intro tau upsilon he
  have hr : tau.toRingEquiv=upsilon.toRingEquiv :=
    StandardUnitaryCoefficientFaithfulR7.coefficients_projection_injective F K hquad n hKL hn he
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun t : K ≃+* K => t x) hr

include hKL in
theorem coefficientHom_surjective (hn : 3≤n) :
    Function.Surjective (coefficientHom F K hquad n p) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.normalClosure (innerDiagonal F K hquad n)) x
  obtain ⟨g,tau,ha⟩ := full_normal_form F K hquad n hKL hn a
  refine ⟨primeAutomorphism K p tau,?_⟩
  change projection F K hquad n (coefficientAutomorphism F K hquad n tau)=projection F K hquad n a
  rw [ha,map_mul,conjugation_projection,one_mul]

def outerEquiv (hn : 3≤n) : (K ≃ₐ[ZMod p] K) ≃* Outer F K hquad n :=
  MulEquiv.ofBijective (coefficientHom F K hquad n p)
    ⟨coefficientHom_injective F K hquad n p hKL hn,
      coefficientHom_surjective F K hquad n p hKL hn⟩

include p hKL in
theorem outer_cyclic (hn : 3≤n) : IsCyclic (Outer F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact isCyclic_of_surjective (coefficientHom F K hquad n p)
    (coefficientHom_surjective F K hquad n p hKL hn)

include hKL in
theorem outer_card (hn : 3≤n) : Nat.card (Outer F K hquad n)=Module.finrank (ZMod p) K := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  rw [←Nat.card_congr (outerEquiv F K hquad n p hKL hn).toEquiv]
  exact IsGalois.card_aut_eq_finrank (ZMod p) K

include hKL in
theorem frobeniusClass_order (hn : 3≤n) :
    orderOf (frobeniusClass F K hquad n p)=Module.finrank (ZMod p) K := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  change orderOf (coefficientHom F K hquad n p
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K))=Module.finrank (ZMod p) K
  rw [orderOf_injective _ (coefficientHom_injective F K hquad n p hKL hn)]
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) K

include p hKL in
theorem image_cyclic (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    IsCyclic (image F K hquad n chi) := by
  letI := outer_cyclic F K hquad n p hKL hn
  infer_instance

include hKL in
theorem image_card_dvd (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    Nat.card (image F K hquad n chi)∣Module.finrank (ZMod p) K := by
  rw [←outer_card F K hquad n p hKL hn]
  exact Subgroup.card_subgroup_dvd_card _

include hKL in
theorem image_canonical_step (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    0<Module.finrank (ZMod p) K/Nat.card (image F K hquad n chi) ∧
    Module.finrank (ZMod p) K/Nat.card (image F K hquad n chi)∣Module.finrank (ZMod p) K ∧
    image F K hquad n chi=Subgroup.zpowers
      (frobeniusClass F K hquad n p^(Module.finrank (ZMod p) K/Nat.card (image F K hquad n chi))) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI := outer_cyclic F K hquad n p hKL hn
  letI : CommGroup (Outer F K hquad n) := IsCyclic.commGroup
  letI : Finite (Outer F K hquad n) := Finite.of_surjective
    (coefficientHom F K hquad n p) (coefficientHom_surjective F K hquad n p hKL hn)
  have hc := outer_card F K hquad n p hKL hn
  have ho : orderOf (frobeniusClass F K hquad n p)=Nat.card (Outer F K hquad n) :=
    (frobeniusClass_order F K hquad n p hKL hn).trans hc.symm
  refine ⟨?_,?_,?_⟩
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_step_pos
      (Outer F K hquad n) (image F K hquad n chi)
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_step_dvd
      (Outer F K hquad n) (image F K hquad n chi)
  · simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.subgroup_eq_canonical_zpowers
      (Outer F K hquad n) (frobeniusClass F K hquad n p) ho (image F K hquad n chi)

end Feit.StandardUnitaryCyclicOuterR7
