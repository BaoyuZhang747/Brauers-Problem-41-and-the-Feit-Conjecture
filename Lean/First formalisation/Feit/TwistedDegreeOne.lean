import Feit.TwistedAlgebraAction
import Feit.TwistedSimpleModules

/-!
# A one-dimensional twisted module trivializes its actual cocycle

Source: `parts/abelian_two_detector.tex`, lines 99–100. An actual module of
dimension one gives an algebra character. Applying it to the constructed
basis units yields the literal cochain, without an obstruction-theory input.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

/-- Endomorphisms of the scalar line are evaluated at its actual basis vector. -/
def scalarLineCharacter : Module.End K K →ₐ[K] K where
  toFun T := T 1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' S T := by
    change S (T 1) = S 1 * T 1
    rw [← mul_one (T 1), ← smul_eq_mul, S.map_smul]
    simp [smul_eq_mul, mul_comm]
  commutes' r := by simp

/-- The images of actual basis units are the trivializing cochain. -/
theorem isCoboundary_of_algebraCharacter
    (φ : algebra f hf hn →ₐ[K] K) : IsCoboundary f := by
  let b : P → Kˣ := fun x => Units.map φ.toMonoidHom (basisUnit f hf hn x)
  refine ⟨b, ?_⟩
  funext x y
  symm
  apply (div_eq_iff_eq_mul).mpr
  apply Units.ext
  change φ (basisElement f hf hn x) * φ (basisElement f hf hn y) =
    (f x y : K) * φ (basisElement f hf hn (x * y))
  rw [← map_mul, basisElement_mul, map_smul, smul_eq_mul]

/-- Any actual one-dimensional module kills the cocycle obstruction. -/
theorem isCoboundary_of_module_finrank_one
    (M : Type*) [AddCommGroup M] [Module K M]
    [Module (algebra f hf hn) M] [IsScalarTower K (algebra f hf hn) M]
    (h : Module.finrank K M = 1) : IsCoboundary f := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one h
  let φ : algebra f hf hn →ₐ[K] K :=
    scalarLineCharacter.comp
      ((e.symm.conjAlgEquiv K).toAlgHom.comp (Algebra.lsmul K K M))
  exact isCoboundary_of_algebraCharacter f hf hn φ

end Feit.TwistedGroupAlgebra
