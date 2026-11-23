import Feit.ConductorWidthMonomialStructure
import Feit.ConductorWidthMonomialValues
import Mathlib.Data.Nat.GCD.BigOperators

/-! # The original prime-code group is cyclic by abelian and metabelian -/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable {I : Type*} [Fintype I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (B : Submodule Code.F₂ (I → Code.F₂))

def primeCodeScalar : Subgroup (primeCodeGroup p B) :=
  scalarCyclicSubgroup (∏ i, p i)
    (codeSigns p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B)

theorem primeCodeScalar_normal : (primeCodeScalar p B).Normal :=
  scalarCyclicSubgroup_normal (∏ i, p i) _

theorem primeProduct_coprime_two (hodd : ∀ i, p i ≠ 2) : Nat.Coprime 2 (∏ i, p i) :=
  Nat.coprime_prod_right_iff.mpr fun i _ =>
    (Nat.coprime_primes Nat.prime_two (Fact.out : (p i).Prime)).mpr (Ne.symm (hodd i))

theorem primeCodeScalar_isCyclic (hodd : ∀ i, p i ≠ 2) : IsCyclic (primeCodeScalar p B) :=
  scalarCyclicSubgroup_isCyclic (∏ i, p i) _ (primeProduct_coprime_two p hodd)

theorem primeCode_commutator_le_scalar : commutator (primeCodeGroup p B) ≤ primeCodeScalar p B :=
  commutator_le_scalarCyclicSubgroup (∏ i, p i) _

theorem primeCode_metabelian (hodd : ∀ i, p i ≠ 2) : derivedSeries (primeCodeGroup p B) 2 = ⊥ :=
  signedGroup_metabelian (∏ i, p i) _ (primeProduct_coprime_two p hodd)

theorem primeCode_cyclicByAbelian (hodd : ∀ i, p i ≠ 2) :
    ∃ K : Subgroup (primeCodeGroup p B), K.Normal ∧ IsCyclic K ∧ commutator (primeCodeGroup p B) ≤ K :=
  ⟨primeCodeScalar p B, primeCodeScalar_normal p B,
    primeCodeScalar_isCyclic p B hodd, primeCode_commutator_le_scalar p B⟩

end Feit.ConductorWidth.Monomial
