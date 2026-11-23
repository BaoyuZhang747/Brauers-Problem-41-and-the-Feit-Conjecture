import Feit.MatrixComponentInnerTransportR14
import Feit.RepresentationNestedRangeR15

/-! Correct only the selected original component, then carry the SAME unit to
the original supported range by the constructed double-inclusion equivalence.
The supported component B is never asserted to be a unit on the ambient V. -/

noncomputable section
namespace Feit.MatrixComponentPrimitiveCorrectionR15

open MatrixComponentRangeR14 MatrixComponentInnerTransportR14
open HeckeBlockCorrectionR14 HeckeBlockRangeCorrectionR14 RepresentationNestedRangeR15

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (ρ : Representation K G V)
  (φ : StandardMatrixProductCornerR2.MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ) (i : ι)
  (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) * (component n ρ φ i M).toLinearMap * ↑D⁻¹ =
      (component n ρ φ i ((B : Matrix (n i) (n i) K) * M *
        (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)

local notation "E" => component n ρ φ i (1 : Matrix (n i) (n i) K)
local notation "W" => LinearMap.range (Representation.IntertwiningMap.toLinearMap E)

/-- The component correction is a unit only on the actual whole-block range. -/
def blockCorrection : (Module.End K W)ˣ := by
  let R : Representation K G W := (E).range.toRepresentation
  exact corrected R (blockAction n ρ φ i).toAlgHom
    (restrictedD n ρ φ i D B hinner) B

theorem blockCorrection_apply (x : W) :
    ((blockCorrection n ρ φ i D B hinner).val x : V) =
      (D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V)) := by
  change ((restrictedD n ρ φ i D B hinner).val
    (blockAction n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) x) : V) = _
  exact (restrictedD_apply n ρ φ i D B hinner _).trans
    (congrArg (D : Module.End K V)
      (blockAction_apply n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) x))

theorem blockCorrection_pow (r : ℕ) (hD : D ^ r = 1) (hB : B ^ r = 1) :
    blockCorrection n ρ φ i D B hinner ^ r = 1 := by
  let R : Representation K G W := (E).range.toRepresentation
  exact corrected_pow R (blockAction n ρ φ i).toAlgHom
    (restrictedD n ρ φ i D B hinner) B
    (restricted_inner n ρ φ i D B hinner) r
    (restrictedD_pow n ρ φ i D B hinner r hD) hB

variable (F : Representation.IntertwiningMap ρ ρ)
  (hEF : component n ρ φ i (1 : Matrix (n i) (n i) K) * F = F)
  (hFE : F * component n ρ φ i (1 : Matrix (n i) (n i) K) = F)

local notation "hE" => component_one_idempotent n ρ φ i
local notation "L" => localOperator ρ E F hE hEF hFE
local notation "q" => rangeEquiv ρ E F hE hEF hFE

/-- Local full-commutant surjectivity derives stability of every supported F. -/
theorem blockCorrection_commutes :
    Commute (blockCorrection n ρ φ i D B hinner).val (L).toLinearMap := by
  let R : Representation K G W := (E).range.toRepresentation
  obtain ⟨M, hM⟩ := (blockAction n ρ φ i).surjective L
  have h := corrected_commutes R (blockAction n ρ φ i).toAlgHom
    (restrictedD n ρ φ i D B hinner) B
    (restricted_inner n ρ φ i D B hinner) M
  change Commute (blockCorrection n ρ φ i D B hinner).val
    (blockAction n ρ φ i M).toLinearMap at h
  simpa only [hM] using h

/-- Transport the actual restricted corrected unit through literal inclusion. -/
def originalCorrection : (Module.End K (LinearMap.range F.toLinearMap))ˣ :=
  Units.map ((q).toLinearEquiv.conjRingEquiv.toMonoidHom)
    (rangeUnit (L).toLinearMap (blockCorrection n ρ φ i D B hinner)
      (blockCorrection_commutes n ρ φ i D B hinner F hEF hFE))

/-- The original vector sees exactly D followed by the selected B inverse. -/
theorem originalCorrection_apply (x : LinearMap.range F.toLinearMap) :
    ((originalCorrection n ρ φ i D B hinner F hEF hFE).val x : V) =
      (D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V)) := by
  change (q ((rangeUnit (L).toLinearMap (blockCorrection n ρ φ i D B hinner)
      (blockCorrection_commutes n ρ φ i D B hinner F hEF hFE)).val ((q).symm x)) : V) = _
  exact (rangeEquiv_apply ρ E F hE hEF hFE _).trans
    ((blockCorrection_apply n ρ φ i D B hinner ((q).symm x).val).trans
      (congrArg (fun z : V => (D : Module.End K V)
        (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) z))
        (rangeEquiv_symm_apply ρ E F hE hEF hFE x)))

theorem originalCorrection_pow (r : ℕ) (hD : D ^ r = 1) (hB : B ^ r = 1) :
    originalCorrection n ρ φ i D B hinner F hEF hFE ^ r = 1 := by
  let u := rangeUnit (L).toLinearMap (blockCorrection n ρ φ i D B hinner)
    (blockCorrection_commutes n ρ φ i D B hinner F hEF hFE)
  let f := Units.map ((q).toLinearEquiv.conjRingEquiv.toMonoidHom)
  have hu : u ^ r = 1 := rangeUnit_pow _ _ _ r
    (blockCorrection_pow n ρ φ i D B hinner r hD hB)
  exact (map_pow f u r).symm.trans ((congrArg f hu).trans (map_one f))

/-- Original group covariance survives the two actual restrictions. -/
theorem originalCorrection_intertwines (ψ : G →* G)
    (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (ψ g))
    (g : G) (x : LinearMap.range F.toLinearMap) :
    (originalCorrection n ρ φ i D B hinner F hEF hFE).val
        (F.range.toRepresentation g x) =
      F.range.toRepresentation (ψ g)
        ((originalCorrection n ρ φ i D B hinner F hEF hFE).val x) := by
  apply Subtype.ext
  have hmul := congrArg (fun t : Module.End K V => t * (D : Module.End K V)) (hD g)
  have hd : (D : Module.End K V) * ρ g = ρ (ψ g) * (D : Module.End K V) := by
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hmul
  have hb := LinearMap.congr_fun
    ((component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)).isIntertwining' g) (x : V)
  change ((originalCorrection n ρ φ i D B hinner F hEF hFE).val
    (F.range.toRepresentation g x) : V) = ρ (ψ g)
      ((originalCorrection n ρ φ i D B hinner F hEF hFE).val x : V)
  calc
    _ = (D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (ρ g (x : V))) :=
      originalCorrection_apply n ρ φ i D B hinner F hEF hFE _
    _ = (D : Module.End K V) (ρ g (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V))) := congrArg (D : Module.End K V) hb
    _ = ρ (ψ g) ((D : Module.End K V) (component n ρ φ i
        (↑B⁻¹ : Matrix (n i) (n i) K) (x : V))) := LinearMap.congr_fun hd _
    _ = _ := congrArg (ρ (ψ g))
      (originalCorrection_apply n ρ φ i D B hinner F hEF hFE x).symm

end Feit.MatrixComponentPrimitiveCorrectionR15
