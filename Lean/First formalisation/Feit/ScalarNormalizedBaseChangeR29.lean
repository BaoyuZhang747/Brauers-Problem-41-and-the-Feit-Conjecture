import Feit.CyclicComplexSemilinearReturnR20

/-! Scalar normalization of an actual coefficient-field operator after tensor
extension. The canonical coefficient action is constructed from the identity
on the original vector space; no return or semilinear operator is supplied. -/
noncomputable section
open scoped TensorProduct
namespace Feit.ScalarNormalizedBaseChangeR29
open ModularCyclicExtension (scalarUnit scalarUnit_commute)

variable {K Ω V : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [AddCommGroup V] [Module K V]

def extendedUnit : (Module.End K V)ˣ →* (Module.End Ω (Ω ⊗[K] V))ˣ :=
  Units.map (Module.End.baseChangeHom K Ω V).toMonoidHom

theorem extendedUnit_scalar (mu : Kˣ) :
    extendedUnit (Ω := Ω) (V := V) (scalarUnit mu) =
      scalarUnit (Units.map (algebraMap K Ω).toMonoidHom mu) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  change ((mu : K) • (1 : Module.End K V)).baseChange Ω x =
    algebraMap K Ω (mu : K) • x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul a v =>
    change a ⊗ₜ[K] ((mu : K) • v) = algebraMap K Ω (mu : K) • (a ⊗ₜ[K] v)
    rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

def normalized (c : Ωˣ) (T : (Module.End K V)ˣ) :
    (Module.End Ω (Ω ⊗[K] V))ˣ := scalarUnit c * extendedUnit T

theorem normalized_apply (c : Ωˣ) (T : (Module.End K V)ˣ) (x : Ω ⊗[K] V) :
    (normalized c T).val x = (c : Ω) • T.val.baseChange Ω x := rfl

theorem normalized_period (c : Ωˣ) (T : (Module.End K V)ˣ) (mu : Kˣ) (f : ℕ)
    (hT : T ^ f = scalarUnit mu⁻¹)
    (hc : c ^ f = Units.map (algebraMap K Ω).toMonoidHom mu) :
    normalized c T ^ f = 1 := by
  change (scalarUnit c * extendedUnit T) ^ f = 1
  rw [(scalarUnit_commute c (extendedUnit T)).mul_pow,
    ← map_pow, ← map_pow, hc, hT, extendedUnit_scalar, map_inv, map_inv]
  exact mul_inv_cancel _

variable {G : Type*} [Group G]

theorem normalized_covariance (rho : Representation K G V)
    (a : MulAut G) (c : Ωˣ) (T : (Module.End K V)ˣ)
    (hT : ∀ g, T.val * rho g * T.inv = rho (a g)) (g : G) :
    (normalized c T).val * IntegralReduction.baseChange (k := Ω) rho g *
      (normalized c T).inv = IntegralReduction.baseChange (k := Ω) rho (a g) := by
  have hu : T * rho.asGroupHom g * T⁻¹ = rho.asGroupHom (a g) := Units.ext (hT g)
  have he := congrArg (extendedUnit (Ω := Ω) (V := V)) hu
  simp only [map_mul, map_inv] at he
  have h : normalized c T * extendedUnit (rho.asGroupHom g) * (normalized c T)⁻¹ =
      extendedUnit (rho.asGroupHom (a g)) := by
    change (scalarUnit c * extendedUnit T) * extendedUnit (rho.asGroupHom g) *
      (scalarUnit c * extendedUnit T)⁻¹ = _
    rw [mul_inv_rev]
    calc
      _ = scalarUnit c *
          (extendedUnit T * extendedUnit (rho.asGroupHom g) * (extendedUnit T)⁻¹) *
          (scalarUnit c)⁻¹ := by simp only [mul_assoc]
      _ = scalarUnit c * extendedUnit (rho.asGroupHom (a g)) * (scalarUnit c)⁻¹ := by rw [he]
      _ = extendedUnit (rho.asGroupHom (a g)) := by
        rw [(scalarUnit_commute c (extendedUnit (rho.asGroupHom (a g)))).eq]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Units.val h

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

def coefficientEquiv (sigma : Ω ≃ₐ[K] Ω) :
    (Ω ⊗[K] V) ≃ₛₗ[RingHomClass.toRingHom sigma.toRingEquiv] (Ω ⊗[K] V) :=
  CyclicComplexSemilinearReturnR20.tensorEquiv (RingEquiv.refl K) sigma.toRingEquiv
    (fun k => sigma.commutes k) (LinearEquiv.refl K V)

theorem coefficientEquiv_tmul (sigma : Ω ≃ₐ[K] Ω) (a : Ω) (v : V) :
    coefficientEquiv (V := V) sigma (a ⊗ₜ[K] v) = sigma a ⊗ₜ[K] v := rfl

theorem coefficientEquiv_baseChange (sigma : Ω ≃ₐ[K] Ω) (q : Module.End K V)
    (x : Ω ⊗[K] V) :
    coefficientEquiv sigma (q.baseChange Ω x) = q.baseChange Ω (coefficientEquiv sigma x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientEquiv_representation (sigma : Ω ≃ₐ[K] Ω)
    (rho : Representation K G V) (g : G) (x : Ω ⊗[K] V) :
    coefficientEquiv sigma (IntegralReduction.baseChange (k := Ω) rho g x) =
      IntegralReduction.baseChange (k := Ω) rho g (coefficientEquiv sigma x) :=
  coefficientEquiv_baseChange sigma (rho g) x

theorem coefficientEquiv_normalized (sigma : Ω ≃ₐ[K] Ω)
    (c : Ωˣ) (T : (Module.End K V)ˣ) (x : Ω ⊗[K] V) :
    coefficientEquiv sigma ((normalized c T).val x) =
      (sigma (c : Ω) / (c : Ω)) • (normalized c T).val (coefficientEquiv sigma x) := by
  rw [normalized_apply, LinearEquiv.map_smulₛₗ, coefficientEquiv_baseChange,
    normalized_apply, smul_smul, div_mul_cancel₀ _ c.ne_zero]
  rfl

end Feit.ScalarNormalizedBaseChangeR29
