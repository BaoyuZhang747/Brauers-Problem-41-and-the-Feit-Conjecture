import Feit.RationalA4InnerResponseExtensionsR23

/-! A retained inner-action certificate removes the SAME correction at its
periods. The matrix unit acts on the whole-block range, not on the ambient
space. A fixed supported range embedding then transports powers of the SAME
given extension; neither its B nor its R is selected again. -/
noncomputable section
namespace Feit.MatrixComponentGeneratorPowerR23
open MatrixComponentRangeR14 MatrixComponentInnerTransportR14
open MatrixComponentPrimitiveCorrectionR15 HeckeBlockCorrectionR14

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem map_pow_apply (j : W →ₗ[K] V) (A : Module.End K W) (C : Module.End K V)
    (h : ∀ x, j (A x) = C (j x)) (m : ℕ) (x : W) :
    j ((A ^ m) x) = (C ^ m) (j x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [pow_succ, Module.End.mul_apply, ih, h]

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (phi : StandardMatrixProductCornerR2.MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap rho rho) (i : ι)
  (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ N : Matrix (n i) (n i) K,
    D.val * (component n rho phi i N).toLinearMap * D.inv =
      (component n rho phi i (B.val * N * B.inv)).toLinearMap)

/-- Only the B period is needed: the original D power remains literal. -/
theorem blockCorrection_pow_eq (m : ℕ) (hB : B ^ m = 1) :
    blockCorrection n rho phi i D B hinner ^ m =
      restrictedD n rho phi i D B hinner ^ m := by
  let R : Representation K G (LinearMap.range (component n rho phi i 1).toLinearMap) :=
    (component n rho phi i 1).range.toRepresentation
  let alpha := (blockAction n rho phi i).toAlgHom
  let D0 := restrictedD n rho phi i D B hinner
  have hb : actingUnit R alpha B ^ m = 1 := by
    change (Units.map (actionMap R alpha).toMonoidHom B) ^ m = 1
    rw [← map_pow, hB, map_one]
  change (D0 * (actingUnit R alpha B)⁻¹) ^ m = D0 ^ m
  rw [
    (acting_commute R alpha D0 B (restricted_inner n rho phi i D B hinner)).inv_right.mul_pow,
    inv_pow, hb, inv_one, mul_one]

variable (F : Representation.IntertwiningMap rho rho)
  (hEF : component n rho phi i 1 * F = F)
  (tau : Representation K G W)
  (t : Representation.Equiv tau F.range.toRepresentation)
  {H : Type*} [Group H] (R : Representation K H W) (g : H)
  (hgen : ∀ x, (t (R g x) : V) = D.val (component n rho phi i B.inv (t x : V)))

include hinner hEF hgen

/-- The fixed extension and fixed range map transport D's power exactly. -/
theorem generator_pow_apply (m : ℕ) (hB : B ^ m = 1) (x : W) :
    (t (R (g ^ m) x) : V) = (D.val ^ m) (t x : V) := by
  let Z := LinearMap.range (component n rho phi i 1).toLinearMap
  let j0 : W →ₗ[K] V := F.range.toSubmodule.subtype.comp t.toLinearEquiv.toLinearMap
  have hj0 (x : W) : component n rho phi i 1 (j0 x) = j0 x := by
    change component n rho phi i 1 (t x : V) = (t x : V)
    obtain ⟨y, hy⟩ := (t x).property
    rw [← hy]
    exact congrArg (fun f : Representation.IntertwiningMap rho rho => f y) hEF
  let j : W →ₗ[K] Z := LinearMap.codRestrict Z j0 (fun x => ⟨j0 x, hj0 x⟩)
  have hj (x : W) : j (R g x) = (blockCorrection n rho phi i D B hinner).val (j x) := by
    apply Subtype.ext
    change (t (R g x) : V) = ((blockCorrection n rho phi i D B hinner).val (j x) : V)
    exact (hgen x).trans (blockCorrection_apply n rho phi i D B hinner (j x)).symm
  have hp := map_pow_apply j (R g) (blockCorrection n rho phi i D B hinner).val hj m x
  have hv := congrArg Units.val (blockCorrection_pow_eq n rho phi i D B hinner m hB)
  simp only [Units.val_pow_eq_pow_val] at hv
  rw [hv] at hp
  have ht := congrArg (fun y : Z => (y : V)) hp
  calc
    (t (R (g ^ m) x) : V) =
        (((restrictedD n rho phi i D B hinner).val ^ m) (j x) : V) := by
      rw [map_pow]
      exact ht
    _ = (D.val ^ m) (t x : V) :=
      map_pow_apply Z.subtype (restrictedD n rho phi i D B hinner).val D.val
        (fun y => restrictedD_apply n rho phi i D B hinner y) m (j x)

/-- The retained SAME fourth-power proof discharges the correction period. -/
theorem generator_pow_apply_of_four_dvd (hBfour : B ^ 4 = 1)
    (m : ℕ) (hm : 4 ∣ m) (x : W) :
    (t (R (g ^ m) x) : V) = (D.val ^ m) (t x : V) := by
  have hB : B ^ m = 1 := by
    obtain ⟨q, rfl⟩ := hm
    rw [pow_mul, hBfour, one_pow]
  exact generator_pow_apply n rho phi i D B hinner F hEF tau t R g hgen m hB x

end Feit.MatrixComponentGeneratorPowerR23
