import Feit.CarterCoefficientSupportLineR16

/-! The literal one-double-coset support submodule has dimension one.
Its generator is the same original nonzero coefficient-average operator. -/
noncomputable section
open scoped Classical
namespace Feit.CarterCoefficientSupportSpaceR16
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportR15
open CarterCoefficientDoubleCosetSupportR15 CarterCoefficientSupportLineR16
open ParabolicLeviProjectionR13

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

def supportSpace (P : Subgroup G) (X : Representation K P V) (n : G) :
    Submodule K (IntertwiningMap (coind P.subtype X) (coind P.subtype X)) where
  carrier := {A | ∀ v x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) →
    kernel P X A x v = 0}
  zero_mem' := by intro v x hx; rfl
  add_mem' := by
    intro A B hA hB v x hx
    change kernel P X A x v + kernel P X B x v = 0
    rw [hA v x hx, hB v x hx, zero_add]
  smul_mem' := by
    intro c A hA v x hx
    change c • kernel P X A x v = 0
    rw [hA v x hx, smul_zero]

variable [Fintype G] [Module ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation ℂ L V)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (S : (Module.End ℂ V)ˣ)
  (hS : ∀ (l : L) (v : V), S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))

local notation "X" => inflate P L U hLP hUP hdis hfactor ρ
local notation "M" => coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S.val hS

theorem coefficient_mem : M ∈ supportSpace P X n := by
  intro v x hx
  exact coefficientThetaMap_supportedUnit_eq_zero P L U hLP hUP hdis hfactor ρ n hn S.val hS v x hx

variable [IsIrreducible ρ]
  (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U)

include hS hinter in
theorem supportSpace_eq_span : supportSpace P X n = Submodule.span ℂ {M} := by
  apply le_antisymm
  · intro A hA
    obtain ⟨c, rfl⟩ := exists_scalar_of_support P L U hLP hUP hdis hfactor ρ n hn S hS hinter A hA
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton M))
  · apply Submodule.span_le.mpr
    intro A hA
    obtain rfl := Set.mem_singleton_iff.mp hA
    exact coefficient_mem P L U hLP hUP hdis hfactor ρ n hn S hS

include hS hinter in
theorem supportSpace_finrank : Module.finrank ℂ (supportSpace P X n) = 1 := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  rw [supportSpace_eq_span P L U hLP hUP hdis hfactor ρ n hn S hS hinter]
  have hM : (M : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) ≠ 0 :=
    coefficientThetaMap_ne_zero P L U hLP hUP hdis hfactor ρ n hn S hS hinter
  exact finrank_span_singleton (K := ℂ) (v := M) hM

include hS hinter in
theorem exists_unique_scalar (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (hA : A ∈ supportSpace P X n) : ∃! c : ℂ, A = c • M := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨c, hc⟩ := exists_scalar_of_support P L U hLP hUP hdis hfactor ρ n hn S hS hinter A hA
  refine ⟨c, hc, ?_⟩
  intro d hd
  have hM : (M : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) ≠ 0 :=
    coefficientThetaMap_ne_zero P L U hLP hUP hdis hfactor ρ n hn S hS hinter
  exact smul_left_injective ℂ (m := M) hM (hd.symm.trans hc)

end Feit.CarterCoefficientSupportSpaceR16
