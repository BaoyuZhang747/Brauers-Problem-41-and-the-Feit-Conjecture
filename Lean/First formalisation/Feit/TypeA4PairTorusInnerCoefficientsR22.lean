import Feit.TypeA4PairRootGeneratedCoefficientsR21
import Feit.TypeA4PairTorusGenerationR21

/-! On the SAME generated matrix group, an entrywise coefficient action
implemented by a literal lattice-torus unit has trivial field automorphism
and trivial implementer. The actual root conjugation formula and parameter
one derive the scalar equalities; no original Carter-group attachment is
assumed or constructed here. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusInnerCoefficientsR22
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootCoefficientActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairTorusGenerationR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem eq_refl_and_torusUnit_eq_one_of_conjugation (σ : k ≃+* k)
    (t : glued →+ Additive kˣ)
    (hinner : ∀ u : rootGenerated k,
      coefficients σ (u : (Matrix Index Index k)ˣ) =
        torusUnit k t * (u : (Matrix Index Index k)ˣ) * (torusUnit k t)⁻¹) :
    σ = RingEquiv.refl k ∧ torusUnit k t = 1 := by
  have hparameter (i : Fin 8) (a : k) :
      σ a = (t (basisRoot i).val).toMul.val * a := by
    have h := hinner ⟨rootHom k i (Multiplicative.ofAdd a), rootHom_mem k i a⟩
    change coefficients σ (rootHom k i (Multiplicative.ofAdd a)) =
      torusUnit k t * rootHom k i (Multiplicative.ofAdd a) * (torusUnit k t)⁻¹ at h
    rw [coefficients_rootHom, torus_rootHom_conjugation] at h
    exact congrArg Multiplicative.toAdd (rootHom_injective k i h)
  have hone (i : Fin 8) : (t (basisRoot i).val).toMul.val = 1 := by
    have h := hparameter i 1
    rw [map_one, mul_one] at h
    exact h.symm
  have ht : t = 0 := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply rootBasis.ext
    intro i
    apply Additive.toMul.injective
    apply Units.ext
    change (t (rootBasis i)).toMul.val = 1
    exact hone i
  constructor
  · ext a
    simpa only [RingEquiv.refl_apply, hone (0 : Fin 8), one_mul] using hparameter 0 a
  · rw [ht, torusUnit_zero]

theorem eq_refl_and_torusUnit_eq_one_of_inner (σ : k ≃+* k)
    (t : glued →+ Additive kˣ)
    (hinner : coefficientAut k σ =
      MulAut.conj (⟨torusUnit k t, torusUnit_mem k t⟩ : rootGenerated k)) :
    σ = RingEquiv.refl k ∧ torusUnit k t = 1 := by
  apply eq_refl_and_torusUnit_eq_one_of_conjugation k σ t
  intro u
  exact congrArg (fun f : MulAut (rootGenerated k) =>
    (f u : (Matrix Index Index k)ˣ)) hinner

end Feit.TypeA4PairTorusInnerCoefficientsR22
