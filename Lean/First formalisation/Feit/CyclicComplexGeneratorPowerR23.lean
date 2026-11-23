import Feit.CyclicComplexConstituentExtensionR20
import Feit.RationalConstituentGeneratorPowerR23

/-! Transport a fixed rational generator-power identity through the SAME
range map, constituent equivalence and ambient scalar-extension comparison.
The extension is the existing literal conjugate of the supplied R; no new
representation, correction or constituent is selected. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CyclicComplexGeneratorPowerR23

variable {K V V₀ W W₀ : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W₀] [Module ℂ W₀]

def comparisonMap (j : V →ₗ[K] V₀) (e : W ≃ₗ[ℂ] ℂ ⊗[K] V)
    (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀) : W →ₗ[ℂ] W₀ :=
  c.toLinearMap.comp ((j.baseChange ℂ).comp e.toLinearMap)

theorem baseChange_intertwines (j : V →ₗ[K] V₀)
    (A : Module.End K V) (D : Module.End K V₀)
    (h : ∀ x, j (A x) = D (j x)) (y : ℂ ⊗[K] V) :
    j.baseChange ℂ (A.baseChange ℂ y) = D.baseChange ℂ (j.baseChange ℂ y) := by
  have hj : j.comp A = D.comp j := by
    ext x
    exact h x
  have hb := congrArg (fun f : V →ₗ[K] V₀ => f.baseChange ℂ) hj
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
  exact LinearMap.congr_fun hb y

theorem comparison_pow_apply (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀)
    (D : Module.End K V₀) (Q : Module.End ℂ W₀)
    (hQ : c.conjRingEquiv (D.baseChange ℂ) = Q)
    (m : ℕ) (y : ℂ ⊗[K] V₀) :
    c ((D ^ m).baseChange ℂ y) = (Q ^ m) (c y) := by
  have hp : c.conjRingEquiv ((D ^ m).baseChange ℂ) = Q ^ m := by
    rw [LinearMap.baseChange_pow, map_pow, hQ]
  have hv := LinearMap.congr_fun hp (c y)
  change c ((D ^ m).baseChange ℂ (c.symm (c y))) = (Q ^ m) (c y) at hv
  simpa only [LinearEquiv.symm_apply_apply] using hv

variable {G : Type*} [Group G]
  (phi : MulAut G) (R : Representation K (CyclicAutomorphismAmbient.Ambient phi) V)
  (tau : Representation K G V) (sigma : Representation ℂ G W)
  (e : Representation.Equiv sigma (IntegralReduction.baseChange (k := ℂ) tau))
  (j : V →ₗ[K] V₀) (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀)
  (D : Module.End K V₀) (Q : Module.End ℂ W₀)

theorem extension_generator_pow_apply
    (hQ : c.conjRingEquiv (D.baseChange ℂ) = Q) (m : ℕ)
    (hpower : ∀ v, j (R ((CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) v) =
      (D ^ m) (j v)) (x : W) :
    comparisonMap j e.toLinearEquiv c
      (CyclicComplexConstituentExtensionR20.extension phi R tau sigma e
        ((CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) x) =
      (Q ^ m) (comparisonMap j e.toLinearEquiv c x) := by
  let a := (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m
  calc
    comparisonMap j e.toLinearEquiv c
        (CyclicComplexConstituentExtensionR20.extension phi R tau sigma e a x) =
        c (j.baseChange ℂ ((R a).baseChange ℂ (e x))) := by
      change c (j.baseChange ℂ (e (e.symm ((R a).baseChange ℂ (e x))))) = _
      exact congrArg (fun y => c (j.baseChange ℂ y)) (e.right_inv _)
    _ = c ((D ^ m).baseChange ℂ (j.baseChange ℂ (e x))) :=
      congrArg c (baseChange_intertwines j (R a) (D ^ m) hpower (e x))
    _ = (Q ^ m) (comparisonMap j e.toLinearEquiv c x) :=
      comparison_pow_apply c D Q hQ m (j.baseChange ℂ (e x))

end Feit.CyclicComplexGeneratorPowerR23
