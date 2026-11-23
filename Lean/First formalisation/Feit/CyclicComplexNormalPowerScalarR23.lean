import Feit.CyclicComplexComparisonInjectiveR23
import Feit.CyclicComplexPowerLawR23

/-! The SAME comparison map intertwines the normal action. A fixed generator-
power law and an actual ambient scalar then reflect through its injectivity.
All comparison/normal/power/scalar laws are intermediate data for the original
caller, which derives them from its retained construction. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CyclicComplexNormalPowerScalarR23

variable {K G V V₀ W W₀ : Type*} [Field K] [Algebra K ℂ] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W₀] [Module ℂ W₀]

theorem rangeMap_intertwines (tau : Representation K G V)
    (rho : Representation K G V₀) (S : Subrepresentation rho)
    (t : Representation.Equiv tau S.toRepresentation) (g : G) (v : V) :
    CyclicComplexComparisonInjectiveR23.rangeMap S.toSubmodule t.toLinearEquiv (tau g v) =
      rho g (CyclicComplexComparisonInjectiveR23.rangeMap S.toSubmodule t.toLinearEquiv v) := by
  exact congrArg Subtype.val (LinearMap.congr_fun (t.isIntertwining' g) v)

theorem comparisonMap_intertwines (tau : Representation K G V)
    (rhoK : Representation K G V₀) (sigma : Representation ℂ G W)
    (rhoC : Representation ℂ G W₀)
    (e : Representation.Equiv sigma (IntegralReduction.baseChange (k := ℂ) tau))
    (c : Representation.Equiv (IntegralReduction.baseChange (k := ℂ) rhoK) rhoC)
    (j : V →ₗ[K] V₀) (hj : ∀ g v, j (tau g v) = rhoK g (j v)) (g : G) (x : W) :
    CyclicComplexGeneratorPowerR23.comparisonMap j e.toLinearEquiv c.toLinearEquiv
      (sigma g x) =
      rhoC g (CyclicComplexGeneratorPowerR23.comparisonMap j e.toLinearEquiv c.toLinearEquiv x) := by
  calc
    CyclicComplexGeneratorPowerR23.comparisonMap j e.toLinearEquiv c.toLinearEquiv
        (sigma g x) = c (j.baseChange ℂ ((tau g).baseChange ℂ (e x))) :=
      congrArg (fun y => c (j.baseChange ℂ y)) (LinearMap.congr_fun (e.isIntertwining' g) x)
    _ = c ((rhoK g).baseChange ℂ (j.baseChange ℂ (e x))) :=
      congrArg c (CyclicComplexGeneratorPowerR23.baseChange_intertwines
        j (tau g) (rhoK g) (hj g) (e x))
    _ = rhoC g (CyclicComplexGeneratorPowerR23.comparisonMap j e.toLinearEquiv c.toLinearEquiv x) :=
      LinearMap.congr_fun (c.isIntertwining' g) (j.baseChange ℂ (e x))

theorem scalar_of_normal_power (phi : MulAut G)
    (R : Representation ℂ (CyclicAutomorphismAmbient.Ambient phi) W)
    (rho : Representation ℂ G W₀) (q : W →ₗ[ℂ] W₀) (hq : Function.Injective q)
    (D : Module.End ℂ W₀)
    (hnormal : ∀ g x, q (R (SemidirectProduct.inl g) x) = rho g (q x))
    (hpower : CyclicComplexPowerLawR23.Holds q R
      (CyclicAutomorphismRepresentationR14.generatorElement phi) D)
    (g : G) (m : ℕ) (hm : 4 ∣ m) (a : ℂ)
    (hscalar : (rho g).comp (D ^ m) = a • (1 : Module.End ℂ W₀)) :
    R (SemidirectProduct.inl g *
      (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) =
        a • (1 : Module.End ℂ W) := by
  apply LinearMap.ext
  intro x
  apply hq
  change q (R (SemidirectProduct.inl g *
    (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) x) = q (a • x)
  calc
    q (R (SemidirectProduct.inl g *
        (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) x) =
        q (R (SemidirectProduct.inl g)
          (R ((CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) x)) := by
      rw [map_mul]
      rfl
    _ = rho g (q (R ((CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m) x)) :=
      hnormal g _
    _ = rho g ((D ^ m) (q x)) := congrArg (rho g) (hpower m hm x)
    _ = a • q x := LinearMap.congr_fun hscalar (q x)
    _ = q (a • x) := (map_smul q a x).symm

end Feit.CyclicComplexNormalPowerScalarR23
