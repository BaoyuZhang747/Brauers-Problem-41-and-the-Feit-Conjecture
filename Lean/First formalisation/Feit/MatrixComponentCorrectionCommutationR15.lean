import Feit.MatrixComponentPrimitiveCorrectionR15

/-! On the selected original block, the correction commutes with every
original self-intertwiner. Compression identifies its actual local matrix;
innerness outside the selected factor is not assumed or concluded. -/

noncomputable section
namespace Feit.MatrixComponentCorrectionCommutationR15

open MatrixComponentRangeR14 MatrixComponentInnerTransportR14
open MatrixComponentPrimitiveCorrectionR15 HeckeBlockCorrectionR14

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (ρ : Representation K G V)
  (φ : StandardMatrixProductCornerR2.MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ) (i : ι)

local notation "E" => component n ρ φ i (1 : Matrix (n i) (n i) K)
local notation "W" => LinearMap.range (Representation.IntertwiningMap.toLinearMap E)

/-- The coordinate of an original self-intertwiner acts literally on E(V). -/
theorem blockAction_original_value (T : Representation.IntertwiningMap ρ ρ) (x : W) :
    (blockAction n ρ φ i (φ.symm T i) x : V) = T (x : V) := by
  have hx : E (x : V) = (x : V) := by
    obtain ⟨y, hy⟩ := x.property
    change E y = (x : V) at hy
    have hid : E * E = E := component_one_idempotent n ρ φ i
    exact (congrArg E hy).symm.trans
      ((congrArg (fun t : Representation.IntertwiningMap ρ ρ => t y) hid).trans hy)
  have hc := congrArg (fun t : Representation.IntertwiningMap ρ ρ => t (x : V))
    (component_compress n ρ φ i T)
  have hz := congrArg (fun t : Representation.IntertwiningMap ρ ρ => t (x : V))
    (component_one_central n ρ φ i T).eq
  exact (blockAction_apply n ρ φ i (φ.symm T i) x).trans
    (hc.symm.trans ((congrArg (fun z : V => E (T z)) hx).trans
      (hz.trans (congrArg T hx))))

variable (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) * (component n ρ φ i M).toLinearMap * ↑D⁻¹ =
      (component n ρ φ i ((B : Matrix (n i) (n i) K) * M *
        (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)

include hinner in
/-- This is a value statement on the original selected block, not a global
innerness statement or an assertion that supported B is an ambient unit. -/
theorem corrected_original_commutes (T : Representation.IntertwiningMap ρ ρ) (x : W) :
    (D : Module.End K V) (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)
      (T (x : V))) =
    T ((D : Module.End K V) (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)
      (x : V))) := by
  let R : Representation K G W := (E).range.toRepresentation
  let C := blockCorrection n ρ φ i D B hinner
  have hc := corrected_commutes R (blockAction n ρ φ i).toAlgHom
    (restrictedD n ρ φ i D B hinner) B
    (restricted_inner n ρ φ i D B hinner) (φ.symm T i)
  have hv := LinearMap.congr_fun hc.eq x
  change C.val (blockAction n ρ φ i (φ.symm T i) x) =
    blockAction n ρ φ i (φ.symm T i) (C.val x) at hv
  have hl : (C.val (blockAction n ρ φ i (φ.symm T i) x) : V) =
      (D : Module.End K V) (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)
        (T (x : V))) :=
    (blockCorrection_apply n ρ φ i D B hinner _).trans
      (congrArg (fun z : V => (D : Module.End K V)
        (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K) z))
        (blockAction_original_value n ρ φ i T x))
  have hr : (blockAction n ρ φ i (φ.symm T i) (C.val x) : V) =
      T ((D : Module.End K V) (component n ρ φ i (↑B⁻¹ : Matrix (n i) (n i) K)
        (x : V))) :=
    (blockAction_original_value n ρ φ i T (C.val x)).trans
      (congrArg T (blockCorrection_apply n ρ φ i D B hinner x))
  exact hl.symm.trans ((congrArg (fun z : W => (z : V)) hv).trans hr)

end Feit.MatrixComponentCorrectionCommutationR15
