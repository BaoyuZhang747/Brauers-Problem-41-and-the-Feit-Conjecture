import Feit.SL3CanonicalTransvectionGenerationR55
import Feit.TrialityOriginalSubsystemFiniteMapR55

/-! The original A2 parameter formulas give the two finite-subsystem
diagrams on the canonical six root positions. The algebraic realization
and its actual root identification remain explicit; an arbitrary gen,
generation conclusion or generator-covariance outcome is not supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCanonicalRootParameterR55
open scoped MatrixGroups
open SL3CanonicalTransvectionGenerationR55 TrialityOriginalSubsystemFiniteMapR55

/-- Entrywise coefficient maps preserve the literal transvection parameter. -/
theorem map_generator {K L : Type*} [Field K] [Field L]
    (s : K →+* L) (z : RootIndex × K) :
    Matrix.SpecialLinearGroup.map s (generator K z) =
      generator L (z.1, s z.2) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change s ((1 + Matrix.single z.1.val.1 z.1.val.2 z.2) i j) =
    (1 + Matrix.single z.1.val.1 z.1.val.2 (s z.2)) i j
  by_cases h : z.1.val.1 = i ∧ z.1.val.2 = j <;>
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h]

variable (k : Type*) [Field k] [Fintype k]
  {G : Type*} [Group G]
  (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)
  (rootIndex : RootIndex → Fin 6) (c : RootIndex → ℤ)
  (hroot : ∀ r t, algebraicHom k x e (generator (AlgebraicClosure k) (r,t)) =
    x (rootIndex r) ((c r : AlgebraicClosure k) * t))

include hroot in
/-- Integer root-normalization signs are fixed by every coefficient map. -/
theorem original_parameter_diagram
    (A : G →* G) (s : AlgebraicClosure k →+* AlgebraicClosure k)
    (hA : ∀ i t, A (x i t) = x i (s t))
    (z : RootIndex × AlgebraicClosure k) :
    A (algebraicHom k x e (generator (AlgebraicClosure k) z)) =
      algebraicHom k x e
        (Matrix.SpecialLinearGroup.map s (generator (AlgebraicClosure k) z)) := by
  rcases z with ⟨r,t⟩
  rw [map_generator, hroot, hroot, hA, map_mul, map_intCast]

include hroot in
/-- The same parameter law extends to every element of the algebraic SL3. -/
theorem original_algebraic_covariance
    (A : G →* G) (s : AlgebraicClosure k →+* AlgebraicClosure k)
    (hA : ∀ i t, A (x i t) = x i (s t))
    (M : SL(3, AlgebraicClosure k)) :
    A (algebraicHom k x e M) =
      algebraicHom k x e (Matrix.SpecialLinearGroup.map s M) :=
  original_generated_covariance k x e (generator (AlgebraicClosure k))
    (closure_range_generator (AlgebraicClosure k)) A
    (Matrix.SpecialLinearGroup.map s)
    (original_parameter_diagram k x e rootIndex c hroot A s hA) M

include hroot in
/-- The actual q-Frobenius root formula supplies the finite fixed-point diagram. -/
theorem original_q_parameter_diagram
    (Fq : G →* G)
    (hq : ∀ i t, Fq (x i t) =
      x i (E7CoordinateLattice.finiteFieldClosureFrobenius k t))
    (z : RootIndex × AlgebraicClosure k) :
    Fq (algebraicHom k x e (generator (AlgebraicClosure k) z)) =
      algebraicHom k x e
        (E7CoordinateLattice.specialLinearClosureFrobenius k (Fin 3)
          (generator (AlgebraicClosure k) z)) :=
  original_parameter_diagram k x e rootIndex c hroot Fq
    (E7CoordinateLattice.finiteFieldClosureFrobenius k) hq z

end Feit.TrialityCanonicalRootParameterR55
