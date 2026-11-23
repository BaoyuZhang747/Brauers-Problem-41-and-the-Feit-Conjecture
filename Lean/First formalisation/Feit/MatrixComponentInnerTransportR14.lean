import Feit.MatrixComponentRangeR14
import Feit.HeckeBlockRangeCorrectionR14

/-! Innerness on the original selected matrix component suffices. Its identity
forces stability of the original central-idempotent range. The same D then
restricts, and the component unit B acts as a unit only on that range. -/

noncomputable section
namespace Feit.MatrixComponentInnerTransportR14

open MatrixComponentRangeR14 HeckeBlockRangeCorrectionR14 HeckeBlockCorrectionR14

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (ρ : Representation K G V)
  (φ : StandardMatrixProductCornerR2.MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ) (i : ι)
  (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) * (component n ρ φ i M).toLinearMap * ↑D⁻¹ =
      (component n ρ φ i ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)

include hinner

/-- The component identity already forces stability; it is not a new input. -/
theorem component_stable :
    Commute (D : Module.End K V) (component n ρ φ i 1).toLinearMap := by
  have h := hinner 1
  have hc : (D : Module.End K V) * (component n ρ φ i 1).toLinearMap * ↑D⁻¹ =
      (component n ρ φ i 1).toLinearMap := by
    simpa only [mul_one, Units.mul_inv] using h
  have ht := congrArg (fun f : Module.End K V => f * (D : Module.End K V)) hc
  change (D : Module.End K V) * (component n ρ φ i 1).toLinearMap =
    (component n ρ φ i 1).toLinearMap * (D : Module.End K V)
  simpa only [mul_assoc, Units.inv_mul, mul_one] using ht

/-- Restrict the original D to the same literal whole-component range. -/
def restrictedD :
    (Module.End K (LinearMap.range (component n ρ φ i 1).toLinearMap))ˣ :=
  rangeUnit (component n ρ φ i 1).toLinearMap D (component_stable n ρ φ i D B hinner)

theorem restrictedD_apply (x : LinearMap.range (component n ρ φ i 1).toLinearMap) :
    ((restrictedD n ρ φ i D B hinner).val x : V) = (D : Module.End K V) (x : V) := rfl

theorem restrictedD_inv_apply (x : LinearMap.range (component n ρ φ i 1).toLinearMap) :
    (((restrictedD n ρ φ i D B hinner)⁻¹).val x : V) =
      (↑D⁻¹ : Module.End K V) (x : V) := rfl

theorem restrictedD_pow (r : ℕ) (hD : D ^ r = 1) :
    restrictedD n ρ φ i D B hinner ^ r = 1 :=
  rangeUnit_pow _ _ _ r hD

/-- Restriction preserves the original group covariance. -/
theorem restrictedD_covariance (ψ : G →* G)
    (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (ψ g)) (g : G) :
    let R : Representation K G (LinearMap.range (component n ρ φ i 1).toLinearMap) :=
      (component n ρ φ i 1).range.toRepresentation
    (restrictedD n ρ φ i D B hinner).val * R g *
      ((restrictedD n ρ φ i D B hinner)⁻¹).val = R (ψ g) := by
  dsimp only
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (D : Module.End K V) (ρ g ((↑D⁻¹ : Module.End K V) (x : V))) =
    ρ (ψ g) (x : V)
  exact LinearMap.congr_fun (hD g) (x : V)

/-- The same selected-component conjugation acts on its literal range. -/
theorem restricted_conjugation (M : Matrix (n i) (n i) K)
    (x : LinearMap.range (component n ρ φ i 1).toLinearMap) :
    (restrictedD n ρ φ i D B hinner).val
      (blockAction n ρ φ i M (((restrictedD n ρ φ i D B hinner)⁻¹).val x)) =
    blockAction n ρ φ i
      ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K)) x := by
  apply Subtype.ext
  have hd := restrictedD_apply n ρ φ i D B hinner
    (blockAction n ρ φ i M (((restrictedD n ρ φ i D B hinner)⁻¹).val x))
  have hm := blockAction_apply n ρ φ i M
    (((restrictedD n ρ φ i D B hinner)⁻¹).val x)
  have hi := restrictedD_inv_apply n ρ φ i D B hinner x
  have hout := blockAction_apply n ρ φ i
    ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K)) x
  have h := LinearMap.congr_fun (hinner M) (x : V)
  exact hd.trans ((congrArg (D : Module.End K V)
    (hm.trans (congrArg (component n ρ φ i M) hi))).trans (h.trans hout.symm))

/-- The derived full local action satisfies the exact correction hypothesis. -/
theorem restricted_inner (M : Matrix (n i) (n i) K) :
    let R : Representation K G (LinearMap.range (component n ρ φ i 1).toLinearMap) :=
      (component n ρ φ i 1).range.toRepresentation
    let α : Matrix (n i) (n i) K →ₐ[K] Representation.IntertwiningMap R R :=
      (blockAction n ρ φ i).toAlgHom
    (restrictedD n ρ φ i D B hinner).val * actionMap R α M *
        ((restrictedD n ρ φ i D B hinner)⁻¹).val =
      (actingUnit R α B).val * actionMap R α M * ((actingUnit R α B)⁻¹).val := by
  dsimp only
  let R : Representation K G (LinearMap.range (component n ρ φ i 1).toLinearMap) :=
    (component n ρ φ i 1).range.toRepresentation
  let α : Matrix (n i) (n i) K →ₐ[K] Representation.IntertwiningMap R R :=
    (blockAction n ρ φ i).toAlgHom
  have h : (restrictedD n ρ φ i D B hinner).val * actionMap R α M *
      ((restrictedD n ρ φ i D B hinner)⁻¹).val =
    actionMap R α ((B : Matrix (n i) (n i) K) * M *
      (↑B⁻¹ : Matrix (n i) (n i) K)) := by
    apply LinearMap.ext
    intro x
    exact restricted_conjugation n ρ φ i D B hinner M x
  change _ = actionMap R α (B : Matrix (n i) (n i) K) *
    actionMap R α M * actionMap R α (↑B⁻¹ : Matrix (n i) (n i) K)
  simpa only [map_mul] using h

end Feit.MatrixComponentInnerTransportR14
