import Feit.AlgebraModuleScalarExtensionR2
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Absolute simplicity of the genuine tensor extension forces the original
endomorphism algebra to consist of base-field scalars. No commutation-of-Hom
with base change assumption is needed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.AlgebraModuleScalarExtensionR2

variable (k K A V : Type*) [Field k] [Field K] [Algebra k K]
  [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
  [IsScalarTower k A V]

attribute [local instance] extensionModule

/-- The scalar is obtained in the algebraically closed extension by Schur,
then descended using one nonzero basis coordinate of the original module. -/
theorem scalarEnd_surjective_of_extension_simple [FiniteDimensional k V]
    [IsSimpleModule A V] [IsAlgClosed K]
    [IsSimpleModule (K ⊗[k] A) (K ⊗[k] V)] :
    Function.Surjective (algebraMap k (Module.End A V)) := by
  classical
  let : Nontrivial V := IsSimpleModule.nontrivial A V
  let : DivisionRing (Module.End (K ⊗[k] A) (K ⊗[k] V)) :=
    Module.End.instDivisionRing
  let b := Module.finBasis k V
  let i : Fin (Module.finrank k V) := ⟨0, Module.finrank_pos⟩
  intro f
  obtain ⟨z, hz⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := Module.End (K ⊗[k] A) (K ⊗[k] V))).2
        (extendEnd k K A V f)
  let c : k := b.repr (f (b i)) i
  have hc : algebraMap k K c = z := by
    have h := congrArg
      (fun g : Module.End (K ⊗[k] A) (K ⊗[k] V) =>
        (b.baseChange K).repr (g (1 ⊗ₜ[k] b i)) i) hz
    simpa [c, Algebra.smul_def] using h.symm
  refine ⟨c, ?_⟩
  ext v
  apply b.repr.injective
  ext j
  apply (algebraMap k K).injective
  have h := congrArg
    (fun g : Module.End (K ⊗[k] A) (K ⊗[k] V) =>
      (b.baseChange K).repr (g (1 ⊗ₜ[k] v)) j) hz
  have h' : z * algebraMap k K (b.repr v j) = algebraMap k K (b.repr (f v) j) := by
    simpa [Algebra.smul_def] using h
  simpa [← hc] using h'

end Feit.AlgebraModuleScalarExtensionR2
