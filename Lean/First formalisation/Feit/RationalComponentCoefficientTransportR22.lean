import Feit.SemilinearCommutantRealizationR22
import Feit.HeckeRationalComponentSemilinearR16

/-! The same rational matrix correction transports to the canonical coefficient
realization. Its inverse transports by the two unit identities in the selected
matrix block. No rational inverse preimage or invariant primitive range for B
is assumed: a component is unital only in its whole block. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalComponentCoefficientTransportR22
open Representation RationalHeckeCornerR2 MatrixComponentRangeR14
open StandardMatrixProductCornerR2 SemilinearCommutantRealizationR22

variable {G V W A ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Ring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (rho : Representation ℂ G V) (tau : Representation ℂ G W) (σ : ℂ ≃+* ℂ)

local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ

variable (E : V ≃ₛₗ[σ.toRingHom] W) (hE : ∀ g x, E (rho g x) = tau g (E x))
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap rho rho)

local notation "β" => realization rho tau σ E hE A α
local notation "θ" => commutantEquiv rho tau σ E hE
local notation "c₁" => component n rho (matrixDecomposition n eA rho α)
local notation "c₂" => component n tau (matrixDecomposition n eA tau β)

theorem component_rational_conjugate (i : ι) (b₀ : Matrix (n i) (n i) ℚ) :
    θ (c₁ i (b₀.map (algebraMap ℚ ℂ))) = c₂ i (b₀.map (algebraMap ℚ ℂ)) := by
  rw [HeckeRationalComponentSemilinearR16.component_rational_eq,
    HeckeRationalComponentSemilinearR16.component_rational_eq]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  change E (α (1 ⊗ₜ[ℚ] eA.symm (Pi.single i b₀)) (E.symm y)) =
    β (1 ⊗ₜ[ℚ] eA.symm (Pi.single i b₀)) y
  rw [realization_tmul, map_one]

theorem component_one_conjugate (i : ι) : θ (c₁ i 1) = c₂ i 1 := by
  simpa only [Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _)] using
    component_rational_conjugate n eA rho tau σ E hE α i 1

/-- Forward rational transport and actual invertibility imply inverse transport. -/
theorem component_inverse_conjugate (i : ι) (B : (Matrix (n i) (n i) ℂ)ˣ)
    (b₀ : Matrix (n i) (n i) ℚ) (hB : B.val = b₀.map (algebraMap ℚ ℂ)) :
    θ (c₁ i B.inv) = c₂ i B.inv := by
  have hone := component_one_conjugate n eA rho tau σ E hE α i
  have hval : θ (c₁ i B.val) = c₂ i B.val := by
    rw [hB]
    exact component_rational_conjugate n eA rho tau σ E hE α i b₀
  have hmul : θ (c₁ i B.inv) * c₂ i B.val = c₂ i 1 := by
    rw [← hval, ← map_mul, ← component_mul, B.inv_val, hone]
  calc
    θ (c₁ i B.inv) = θ (c₁ i B.inv) * c₂ i 1 := by
      rw [← hone, ← map_mul, ← component_mul, mul_one]
    _ = θ (c₁ i B.inv) * (c₂ i B.val * c₂ i B.inv) := by
      rw [← component_mul, B.val_inv]
    _ = (θ (c₁ i B.inv) * c₂ i B.val) * c₂ i B.inv := (mul_assoc _ _ _).symm
    _ = c₂ i 1 * c₂ i B.inv := by rw [hmul]
    _ = c₂ i B.inv := by rw [← component_mul, one_mul]

theorem component_inverse_transport (i : ι) (B : (Matrix (n i) (n i) ℂ)ˣ)
    (b₀ : Matrix (n i) (n i) ℚ) (hB : B.val = b₀.map (algebraMap ℚ ℂ)) (x : V) :
    E (c₁ i B.inv x) = c₂ i B.inv (E x) := by
  have h := congrArg (fun f : IntertwiningMap tau tau => f (E x))
    (component_inverse_conjugate n eA rho tau σ E hE α i B b₀ hB)
  change E (c₁ i B.inv (E.symm (E x))) = c₂ i B.inv (E x) at h
  simpa only [LinearEquiv.symm_apply_apply] using h

/-- The original corrected generator uses the same B inverse on both sides. -/
theorem corrected_transport (i : ι) (B : (Matrix (n i) (n i) ℂ)ˣ)
    (b₀ : Matrix (n i) (n i) ℚ) (hB : B.val = b₀.map (algebraMap ℚ ℂ))
    (Q₁ : Module.End ℂ V) (Q₂ : Module.End ℂ W)
    (hQ : ∀ x, E (Q₁ x) = Q₂ (E x)) (x : V) :
    E (Q₁ (c₁ i B.inv x)) = Q₂ (c₂ i B.inv (E x)) := by
  rw [hQ, component_inverse_transport n eA rho tau σ E hE α i B b₀ hB]

end Feit.RationalComponentCoefficientTransportR22
