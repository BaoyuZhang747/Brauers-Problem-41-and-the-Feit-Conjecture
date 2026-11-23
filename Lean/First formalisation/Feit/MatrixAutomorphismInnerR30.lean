import Feit.MatrixProductSimpleActionR27
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-! Reuse the retained classification of simple matrix-column actions to
obtain the inner implementer needed in the stable crossed Hecke block. -/
noncomputable section
namespace Feit.MatrixAutomorphismInnerR30
open Feit.StandardMatrixProductCornerR2 Feit.MatrixProductSimpleActionR27
open scoped Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [Nonempty n]

theorem exists_inner (theta : Matrix n n K ≃ₐ[K] Matrix n n K) :
    ∃ J : (Matrix n n K)ˣ,
      ∀ x, theta x = (J : Matrix n n K) * x * J.inv := by
  let rho : MatrixProduct (K := K) (fun _ : Unit => n) →ₐ[K] Module.End K (n → K) :=
    (Matrix.toLinAlgEquiv'.toAlgHom.comp theta.toAlgHom).comp
      (Pi.evalAlgHom K (fun _ : Unit => Matrix n n K) ())
  have hsurj : Function.Surjective rho := by
    intro f
    refine ⟨fun _ => theta.symm (LinearMap.toMatrixAlgEquiv' f), ?_⟩
    change Matrix.toLinAlgEquiv' (theta (theta.symm (LinearMap.toMatrixAlgEquiv' f))) = f
    rw [theta.apply_symm_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  have hsimple : IsSimpleAction rho := by
    intro P hP
    by_cases hzero : P = ⊥
    · exact Or.inl hzero
    · right
      apply top_unique
      intro w _
      obtain ⟨v, hv, hv0⟩ := P.ne_bot_iff.mp hzero
      obtain ⟨f, hf⟩ := IsSimpleModule.toSpanSingleton_surjective
        (Module.End K (n → K)) hv0 w
      change f v = w at hf
      obtain ⟨a, ha⟩ := hsurj f
      have h := hP a v hv
      rw [ha] at h
      exact hf ▸ h
  obtain ⟨i, e, he⟩ := exists_column_equivalence (fun _ : Unit => n) rho hsimple
  have heq (M : Matrix n n K) (x : n → K) :
      e (M *ᵥ x) = theta M *ᵥ e x :=
    he (fun _ => M) x
  let J : (Matrix n n K)ˣ :=
    Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hJ (x : n → K) : (J : Matrix n n K) *ᵥ x = e x := by
    change (LinearMap.toMatrix' e.toLinearMap).mulVec x = e x
    exact LinearMap.toMatrix'_mulVec e.toLinearMap x
  have hcomm (M : Matrix n n K) :
      (J : Matrix n n K) * M = theta M * (J : Matrix n n K) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ, hJ]
    exact heq M x
  refine ⟨J, fun M => ?_⟩
  have h := congrArg (fun A : Matrix n n K => A * J.inv) (hcomm M)
  simpa only [mul_assoc, Units.val_inv, mul_one] using h.symm

end Feit.MatrixAutomorphismInnerR30
