import Feit.MatrixComponentRangeR14
import Feit.HeckeBlockRangeCorrectionR14

/-! Restrict the SAME ambient operators to the actual central-idempotent
isotypic range. Ambient inner action implies block stability; pointwise
commutant fixation does likewise. The derived blockAction retains its literal
matrix/operator dictionary, and periods, commutation and covariance descend.
No arbitrary block-stability or replacement representation is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6SameBlockOperatorsR44
open Representation StandardMatrixProductCornerR2 MatrixComponentRangeR14
open HeckeBlockRangeCorrectionR14

variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap rho rho) (i : I)

abbrev blockSpace := LinearMap.range (component n rho phi i 1).toLinearMap
abbrev blockRepresentation : Representation K G (blockSpace n rho phi i) :=
  (component n rho phi i 1).range.toRepresentation

abbrev localAction (M : Matrix (n i) (n i) K) : Module.End K (blockSpace n rho phi i) :=
  (blockAction n rho phi i M).toLinearMap

theorem inner_fixes_block (D : (Module.End K V)ˣ) (B : (MatrixProduct (K := K) n)ˣ)
    (hinner : ∀ a, D.val * (phi a).toLinearMap * D.inv =
      (phi (B.val * a * B.inv)).toLinearMap) :
    Commute D.val (component n rho phi i 1).toLinearMap := by
  have hb : B.val * Pi.single i (1 : Matrix (n i) (n i) K) * B.inv = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k
      have h := congrFun B.val_inv i
      simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.one_apply, mul_one] using h
    · simp [hk, Ne.symm hk]
  have hfix : D.val * (component n rho phi i 1).toLinearMap * D.inv =
      (component n rho phi i 1).toLinearMap := by
    simpa only [component, hb] using hinner (Pi.single i 1)
  have h := congrArg (fun x : Module.End K V => x * D.val) hfix
  exact show D.val * (component n rho phi i 1).toLinearMap =
      (component n rho phi i 1).toLinearMap * D.val from
    by simpa only [mul_assoc, D.inv_val, mul_one] using h

theorem fixed_commutant_fixes_block (D : (Module.End K V)ˣ)
    (hfixed : ∀ a : IntertwiningMap rho rho,
      D.val * a.toLinearMap * D.inv = a.toLinearMap) :
    Commute D.val (component n rho phi i 1).toLinearMap := by
  have h := congrArg (fun x : Module.End K V => x * D.val)
    (hfixed (component n rho phi i 1))
  exact show D.val * (component n rho phi i 1).toLinearMap =
      (component n rho phi i 1).toLinearMap * D.val from
    by simpa only [mul_assoc, D.inv_val, mul_one] using h

def blockUnit (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap) :
    (Module.End K (blockSpace n rho phi i))ˣ :=
  rangeUnit (component n rho phi i 1).toLinearMap D hD

theorem blockUnit_apply (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap)
    (x : blockSpace n rho phi i) :
    ((blockUnit n rho phi i D hD).val x : V) = D.val (x : V) := rfl

theorem blockUnit_pow (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap)
    (m : ℕ) (hm : D ^ m = 1) : blockUnit n rho phi i D hD ^ m = 1 :=
  rangeUnit_pow _ D hD m hm

theorem blockUnit_commute (D E : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap)
    (hE : Commute E.val (component n rho phi i 1).toLinearMap) (hDE : Commute D E) :
    Commute (blockUnit n rho phi i D hD) (blockUnit n rho phi i E hE) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (congrArg Units.val hDE.eq) (x : V)

theorem blockUnit_covariance (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap) (a : G →* G)
    (hcov : ∀ g, D.val * rho g * D.inv = rho (a g)) (g : G) :
    (blockUnit n rho phi i D hD).val * blockRepresentation n rho phi i g *
      (blockUnit n rho phi i D hD).inv = blockRepresentation n rho phi i (a g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (hcov g) (x : V)

theorem blockUnit_conjugation (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap)
    (M N : Matrix (n i) (n i) K)
    (hMN : D.val * (component n rho phi i M).toLinearMap * D.inv =
      (component n rho phi i N).toLinearMap) :
    (blockUnit n rho phi i D hD).val * localAction n rho phi i M *
      (blockUnit n rho phi i D hD).inv = localAction n rho phi i N := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change D.val ((blockAction n rho phi i M ((blockUnit n rho phi i D hD).inv x) :
    blockSpace n rho phi i) : V) = (blockAction n rho phi i N x : V)
  rw [blockAction_apply, blockAction_apply]
  exact LinearMap.congr_fun hMN (x : V)

theorem blockUnit_fixes_local_commutant (D : (Module.End K V)ˣ)
    (hfixed : ∀ a : IntertwiningMap rho rho,
      D.val * a.toLinearMap * D.inv = a.toLinearMap)
    (M : Matrix (n i) (n i) K) :
    (blockUnit n rho phi i D (fixed_commutant_fixes_block n rho phi i D hfixed)).val *
        localAction n rho phi i M *
      (blockUnit n rho phi i D (fixed_commutant_fixes_block n rho phi i D hfixed)).inv =
        localAction n rho phi i M :=
  blockUnit_conjugation n rho phi i D
    (fixed_commutant_fixes_block n rho phi i D hfixed) M M (hfixed _)

end Feit.E6SameBlockOperatorsR44
