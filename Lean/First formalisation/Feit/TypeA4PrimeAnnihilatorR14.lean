import Feit.TypeA4PrimeComponentR13
import Feit.TypeA4AnnihilatorR13
import Feit.SourcePositiveHeckeSplitR2

/-! The literal ordered annihilator vanishes at every prime parameter.
The actual rational matrix decomposition is derived from the existing
universal basis and absolute-simplicity inputs. No prime identity or
component eigenvalue is a background premise. -/
noncomputable section
namespace Feit.TypeA4PrimeAnnihilatorR14
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open HeckeAbsoluteSimpleInputR2 TypeA4LongestWordR13 TypeA4AnnihilatorR13

theorem eq_zero_of_split (hBasis : TypeABasisInput.{0})
    (p : ℕ) (hp : p.Prime) {J : Type*} (n : J → ℕ)
    (hn : ∀ j, NeZero (n j))
    (e : TypeA ℚ 5 (p : ℚ) ≃ₐ[ℚ] Π j, Matrix (Fin (n j)) (Fin (n j)) ℚ) :
    annihilator (p : ℚ) = 0 := by
  classical
  apply e.injective
  rw [map_zero]
  funext j
  let rho : TypeA ℚ 5 (p : ℚ) →ₐ[ℚ] Matrix (Fin (n j)) (Fin (n j)) ℚ :=
    (Pi.evalAlgHom ℚ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℚ) j).comp e.toAlgHom
  obtain ⟨m, hm, he⟩ :=
    TypeA4PrimeComponentR13.exists_component_exponent hBasis p hp n hn e j
  change rho (delta (p : ℚ) ^ 2) = (p : ℚ) ^ m • 1 at he
  change rho (annihilator (p : ℚ)) = 0
  unfold annihilator
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨m, List.mem_range.mpr (by omega), ?_⟩
  change rho (delta (p : ℚ) ^ 2 -
    algebraMap ℚ (TypeA ℚ 5 (p : ℚ)) ((p : ℚ) ^ m)) = 0
  rw [map_sub, he, rho.commutes, Algebra.algebraMap_eq_smul_one, sub_self]

theorem prime_eq_zero (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0}) (p : ℕ) (hp : p.Prime) :
    annihilator (p : ℚ) = 0 := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  obtain ⟨m, n, hn, ⟨e⟩⟩ :=
    SourcePositiveHeckeSplitR2.typeA_split hBasis hAbsolute 5 (by decide) (p : ℚ) hpQ
  exact eq_zero_of_split hBasis p hp n hn e

end Feit.TypeA4PrimeAnnihilatorR14
