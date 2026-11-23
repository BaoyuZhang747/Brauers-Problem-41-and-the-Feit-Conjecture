import Feit.MatrixComponentPrimitiveCorrectionR15
import Feit.SemilinearRangeRestrictionR2

/-! The original semilinear return survives selected-component correction.
The supported B operator has inverse only in its E-corner; its inverse
commutation is proved there, without an ambient supported-unit assumption. -/

noncomputable section
namespace Feit.MatrixComponentSemilinearCorrectionR15

open MatrixComponentRangeR14 MatrixComponentPrimitiveCorrectionR15

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (ρ : Representation K G V)
  (φ : StandardMatrixProductCornerR2.MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ) (i : ι)
  (B : (Matrix (n i) (n i) K)ˣ)
  (σ : K →+* K) (S : V →ₛₗ[σ] V)
  (hSE : ∀ x, S (component n ρ φ i 1 x) = component n ρ φ i 1 (S x))
  (hSB : ∀ x, S (component n ρ φ i (B : Matrix (n i) (n i) K) x) =
    component n ρ φ i (B : Matrix (n i) (n i) K) (S x))

include hSE hSB in
/-- The inverse in the original E-corner commutes with the same S. -/
theorem supported_inverse_commutes (x : V) :
    S (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) x) =
      component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) (S x) := by
  let E := component n ρ φ i (1 : Matrix (n i) (n i) K)
  let T := component n ρ φ i (B : Matrix (n i) (n i) K)
  let U := component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)
  have hEU : E * U = U := by
    dsimp only [E, U]
    rw [← component_mul, one_mul]
  have hUE : U * E = U := by
    dsimp only [E, U]
    rw [← component_mul, mul_one]
  have hTU : T * U = E := by
    dsimp only [T, U, E]
    rw [← component_mul, Units.mul_inv]
  have hUT : U * T = E := by
    dsimp only [T, U, E]
    rw [← component_mul, Units.inv_mul]
  have heu (z : V) : E (U z) = U z :=
    congrArg (fun f : Representation.IntertwiningMap ρ ρ => f z) hEU
  have hue (z : V) : U (E z) = U z :=
    congrArg (fun f : Representation.IntertwiningMap ρ ρ => f z) hUE
  have htu (z : V) : T (U z) = E z :=
    congrArg (fun f : Representation.IntertwiningMap ρ ρ => f z) hTU
  have hut (z : V) : U (T z) = E z :=
    congrArg (fun f : Representation.IntertwiningMap ρ ρ => f z) hUT
  change S (U x) = U (S x)
  calc
    S (U x) = S (E (U x)) := congrArg S (heu x).symm
    _ = E (S (U x)) := hSE (U x)
    _ = U (T (S (U x))) := (hut (S (U x))).symm
    _ = U (S (T (U x))) := congrArg U (hSB (U x)).symm
    _ = U (S (E x)) := congrArg (fun z : V => U (S z)) (htu x)
    _ = U (E (S x)) := congrArg U (hSE x)
    _ = U (S x) := hue (S x)

variable (D : (Module.End K V)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) * (component n ρ φ i M).toLinearMap * ↑D⁻¹ =
      (component n ρ φ i ((B : Matrix (n i) (n i) K) * M *
        (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)
  (F : Representation.IntertwiningMap ρ ρ)
  (hEF : component n ρ φ i 1 * F = F) (hFE : F * component n ρ φ i 1 = F)
  (hSF : ∀ x, S (F x) = F (S x)) (c : K)
  (hSD : ∀ x, S ((D : Module.End K V) x) = c • (D : Module.End K V) (S x))

include hSE hSB hSD in
/-- The SAME original scalar return holds on the original supported carrier. -/
theorem originalCorrection_return (x : LinearMap.range F.toLinearMap) :
    SemilinearRangeRestrictionR2.restrict F.toLinearMap S (fun z => (hSF z).symm)
      ((originalCorrection n ρ φ i D B hinner F hEF hFE).val x) =
    c • (originalCorrection n ρ φ i D B hinner F hEF hFE).val
      (SemilinearRangeRestrictionR2.restrict F.toLinearMap S (fun z => (hSF z).symm) x) := by
  apply Subtype.ext
  change S ((originalCorrection n ρ φ i D B hinner F hEF hFE).val x : V) =
    c • ((originalCorrection n ρ φ i D B hinner F hEF hFE).val
      (SemilinearRangeRestrictionR2.restrict F.toLinearMap S (fun z => (hSF z).symm) x) : V)
  calc
    _ = S ((D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V))) :=
      congrArg S (originalCorrection_apply n ρ φ i D B hinner F hEF hFE x)
    _ = c • (D : Module.End K V) (S (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V))) := hSD _
    _ = c • (D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (S (x : V))) :=
      congrArg (fun z : V => c • (D : Module.End K V) z)
        (supported_inverse_commutes n ρ φ i B σ S hSE hSB (x : V))
    _ = _ := congrArg (fun z : V => c • z)
      (originalCorrection_apply n ρ φ i D B hinner F hEF hFE
        (SemilinearRangeRestrictionR2.restrict F.toLinearMap S (fun z => (hSF z).symm) x)).symm

end Feit.MatrixComponentSemilinearCorrectionR15
