import Feit.RepresentationEndNaturalBaseChangeR18
import Feit.RepresentationEndCongrR18
import Feit.CarterCoefficientComparisonActionR18

/-! Natural scalar extension of the actual coinduced commutant, followed
by the SAME coefficient comparison. No compatibility premise is supplied. -/
noncomputable section
open scoped TensorProduct
open Representation

namespace Feit.CarterCoefficientCommutantBaseChangeR18
open ParabolicLeviProjectionR13

variable {K G I V : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (rho : Representation K L (I → K))
  (sigma : Representation ℂ L V)
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap K ℂ) rho) sigma)

local notation "rhoP" => inflate P L U hLP hUP hdis hfactor rho
local notation "sigmaP" => inflate P L U hLP hUP hdis hfactor sigma
local notation "RK" => Representation.coind P.subtype (rhoP)
local notation "RC" => Representation.coind P.subtype (sigmaP)
local notation "CPK" => Representation.coindV P.subtype (rhoP)
local notation "E" => CarterNormalizedCoefficientComparisonR18.comparison
  P L U hLP hUP hdis hfactor rho sigma e
local notation "eR" => CarterCoefficientComparisonActionR18.representationEquiv
  P L U hLP hUP hdis hfactor rho sigma e

/-- The natural commutant equivalence uses the already fixed coinduced comparison. -/
def comparison :
    ℂ ⊗[K] IntertwiningMap (RK) (RK) ≃ₐ[ℂ] IntertwiningMap (RC) (RC) :=
  (RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv ℂ (RK)).trans
    (RepresentationEndCongrR18.endCongr (eR))

theorem comparison_tmul_apply
    (a b : ℂ) (T : IntertwiningMap (RK) (RK)) (v : CPK) :
    comparison P L U hLP hUP hdis hfactor rho sigma e (a ⊗ₜ[K] T)
        ((E) (b ⊗ₜ[K] v)) =
      (E) ((a * b) ⊗ₜ[K] T v) := by
  change (eR)
    ((RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv ℂ (RK)
      (a ⊗ₜ[K] T)) ((eR).symm ((eR) (b ⊗ₜ[K] v)))) =
    (eR) ((a * b) ⊗ₜ[K] T v)
  rw [Representation.Equiv.symm_apply_apply,
    RepresentationEndNaturalBaseChangeR18.endBaseChangeEquiv_tmul_apply]

/-- On each original intertwiner, the natural tensor map agrees with the
literal End base change and the SAME conjugation used in generator comparison. -/
theorem comparison_one_tmul_toLinearMap (T : IntertwiningMap (RK) (RK)) :
    (comparison P L U hLP hUP hdis hfactor rho sigma e (1 ⊗ₜ[K] T)).toLinearMap =
      (E).conj (T.toLinearMap.baseChange ℂ) := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (E).surjective v
  change comparison P L U hLP hUP hdis hfactor rho sigma e
      (1 ⊗ₜ[K] T) ((E) x) =
    (E) ((T.toLinearMap.baseChange ℂ) ((E).symm ((E) x)))
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
      rw [comparison_tmul_apply, one_mul, LinearMap.baseChange_tmul]
      rfl

end Feit.CarterCoefficientCommutantBaseChangeR18
