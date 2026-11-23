import Feit.InvariantProjectiveCocycle
import Feit.FiniteCocycleCoefficients

/-! Both invariant normal characters give factors in one actual finite roots-of-unity group.
The lower quotient is identified with the upper quotient by a genuine group equivalence. -/

noncomputable section
namespace Feit.InvariantProjectiveCommonFactors
open InvariantCharacterIntertwiners CyclicIrreducibleExtension

variable {A B V W : Type*} [Group A] [Finite A] [Group B] [Finite B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
variable (N : Subgroup A) [N.Normal] (M : Subgroup B) [M.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (τ : Representation ℂ M W) [Representation.IsIrreducible τ]
  (hinv : ∀ a : A, ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n)
  (hinv₀ : ∀ b : B, ∀ m : M, τ.character (conjugationAction M b m) = τ.character m)
  (e : B ⧸ M ≃* A ⧸ N)

/-- Lower factor transported to the literal common quotient A/N. -/
def lowerComplex : NormalizedCentralCocycle (A ⧸ N) ℂˣ where
  toFun q r := factor M τ hinv₀ (e.symm q) (e.symm r)
  one_left q := by simp
  one_right q := by simp
  cocycle q r s := by
    simpa only [map_mul] using factor_cocycle M τ hinv₀ (e.symm q) (e.symm r) (e.symm s)

@[simp] theorem lowerComplex_apply (q r : A ⧸ N) :
    lowerComplex N M τ hinv₀ e q r = factor M τ hinv₀ (e.symm q) (e.symm r) := rfl

abbrev Coefficients := FiniteCocycleCoefficients.Coefficients
  (factorCocycle N ρ hinv) (lowerComplex N M τ hinv₀ e)

/-- Finiteness is derived from the determinants of the actual two constructions. -/
theorem coefficients_finite : Finite (Coefficients N M ρ τ hinv hinv₀ e) :=
  FiniteCocycleCoefficients.coefficients_finite _ _
    (factor_isOfFinOrder N ρ hinv)
    (fun q r => factor_isOfFinOrder M τ hinv₀ (e.symm q) (e.symm r))

def upperFactor : NormalizedCentralCocycle (A ⧸ N) (Coefficients N M ρ τ hinv hinv₀ e) :=
  FiniteCocycleCoefficients.first (factorCocycle N ρ hinv) (lowerComplex N M τ hinv₀ e)

def lowerFactor : NormalizedCentralCocycle (A ⧸ N) (Coefficients N M ρ τ hinv hinv₀ e) :=
  FiniteCocycleCoefficients.second (factorCocycle N ρ hinv) (lowerComplex N M τ hinv₀ e)

def coefficientInclusion : Coefficients N M ρ τ hinv hinv₀ e →* ℂˣ :=
  (Coefficients N M ρ τ hinv hinv₀ e).subtype

@[simp] theorem upperFactor_value (q r : A ⧸ N) :
    coefficientInclusion N M ρ τ hinv hinv₀ e (upperFactor N M ρ τ hinv hinv₀ e q r) =
      factor N ρ hinv q r := rfl

@[simp] theorem lowerFactor_value (q r : A ⧸ N) :
    coefficientInclusion N M ρ τ hinv hinv₀ e (lowerFactor N M ρ τ hinv hinv₀ e q r) =
      factor M τ hinv₀ (e.symm q) (e.symm r) := rfl

@[simp] theorem lowerFactor_at (q r : B ⧸ M) :
    coefficientInclusion N M ρ τ hinv hinv₀ e (lowerFactor N M ρ τ hinv hinv₀ e (e q) (e r)) =
      factor M τ hinv₀ q r := by simp

/-- Upper multiplication in the actual common finite coefficient group. -/
theorem upper_mul (a b : A) :
    projective N ρ hinv a * projective N ρ hinv b =
      scalarUnit (coefficientInclusion N M ρ τ hinv hinv₀ e
        (upperFactor N M ρ τ hinv hinv₀ e (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) *
      projective N ρ hinv (a * b) := projective_mul N ρ hinv a b

/-- Lower multiplication with exactly the same common quotient and finite coefficients. -/
theorem lower_mul (a b : B) :
    projective M τ hinv₀ a * projective M τ hinv₀ b =
      scalarUnit (coefficientInclusion N M ρ τ hinv hinv₀ e
        (lowerFactor N M ρ τ hinv hinv₀ e
          (e (QuotientGroup.mk' M a)) (e (QuotientGroup.mk' M b)))) *
      projective M τ hinv₀ (a * b) := by
  rw [lowerFactor_at]
  exact projective_mul M τ hinv₀ a b

end Feit.InvariantProjectiveCommonFactors
