import Feit.CarterCoefficientSupportR15

/-! The actual supported-vector image is supported on its original double coset.
This derives support separation from the literal finite average; it does not
assume a support basis or the original root-group intersection identity. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterCoefficientDoubleCosetSupportR15
open CarterCoefficientSupportR15 CarterCoefficientIntertwinerR15
open RadicalAverageTranslationR14 CoinductionSupport ParabolicLeviProjectionR13

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem theta_supportedUnit_eq_zero (P U : Subgroup G) (hUP : U ≤ P)
    (X : Representation K P V) (n : G) (v : V) (x : G)
    (hx : ¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) :
    theta (K := K) U n (supportedUnit P X v).val x = 0 := by
  have hterm (u : U) :
      (supportedUnit P X v).val (n⁻¹ * (u : G) * x) = 0 := by
    have hp : n⁻¹ * (u : G) * x ∉ P := by
      intro hp
      apply hx
      refine ⟨⟨(u : G)⁻¹, hUP (U.inv_mem u.property)⟩,
        ⟨n⁻¹ * (u : G) * x, hp⟩, ?_⟩
      group
    rw [supportedUnit_apply, dif_neg hp]
  rw [theta_apply]
  simp_rw [hterm]
  simp only [Finset.sum_const_zero, smul_zero]

theorem coefficientThetaMap_supportedUnit_eq_zero
    (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
    [(U.subgroupOf P).Normal] (ρ : Representation K L V) (n : G)
    (hn : n ∈ Subgroup.normalizer (L : Set G)) (T : Module.End K V)
    (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))
    (v : V) (x : G)
    (hx : ¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) :
    (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT
      (supportedUnit P (inflate P L U hLP hUP hdis hfactor ρ) v)).val x = 0 := by
  rw [coefficientThetaMap_apply,
    theta_supportedUnit_eq_zero P U hUP _ n v x hx, map_zero]

end Feit.CarterCoefficientDoubleCosetSupportR15
