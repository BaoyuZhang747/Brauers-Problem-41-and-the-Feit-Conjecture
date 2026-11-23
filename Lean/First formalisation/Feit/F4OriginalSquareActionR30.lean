import Feit.F4OriginalFlagOperatorsR29
import Feit.F4OriginalConstituentBlockR30
import Feit.CyclicSquareAmbientR19
import Feit.CyclicCharacterStabilizerR12

/-! The original exceptional permutation squared centralizes the full Hecke
action. Consequently every original principal constituent is fixed by the
field automorphism, and a constituent not fixed by the exceptional generator
has exactly its square subgroup as inertia. No character labels or inertia
equality are supplied as background. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalSquareActionR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4OriginalFlagOperatorsR29 RationalHeckeCornerR2
open StandardMatrixProductCornerR2 MatrixComponentRangeR14

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

theorem tensorDiagram_involution (a : ℂ ⊗[ℚ] Hecke f) :
    tensorDiagram sigma f hr D n H (tensorDiagram sigma f hr D n H a) = a := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c a =>
      change c ⊗ₜ[ℚ] H.diagram (H.diagram a) = c ⊗ₜ[ℚ] a
      rw [diagram_involution sigma f hr D n H]

include H in
theorem square_rational_commutes (a : Hecke f) :
    (exceptionalUnit sigma f hr D ^ 2).val * D.hecke a =
      D.hecke a * (exceptionalUnit sigma f hr D ^ 2).val := by
  change ((exceptionalUnit sigma f hr D).val ^ 2) * D.hecke a =
    D.hecke a * ((exceptionalUnit sigma f hr D).val ^ 2)
  rw [pow_two, mul_assoc, rational_intertwining sigma f hr D n H a,
    ← mul_assoc, rational_intertwining sigma f hr D n H (H.diagram a),
    diagram_involution sigma f hr D n H, mul_assoc]

theorem square_full_commutes (a : ℂ ⊗[ℚ] Hecke f) :
    (gamma sigma f hr D ^ 2).val * (H.full a).toLinearMap =
      (H.full a).toLinearMap * (gamma sigma f hr D ^ 2).val := by
  change ((gamma sigma f hr D).val ^ 2) * (H.full a).toLinearMap =
    (H.full a).toLinearMap * ((gamma sigma f hr D).val ^ 2)
  rw [pow_two, mul_assoc, full_intertwining sigma f hr D n H a,
    ← mul_assoc, full_intertwining sigma f hr D n H
      (tensorDiagram sigma f hr D n H a),
    tensorDiagram_involution sigma f hr D n H, mul_assoc]

include H in
theorem square_endomorphism_commutes
    (T : IntertwiningMap (complexFlag sigma f hr D) (complexFlag sigma f hr D)) :
    Commute (gamma sigma f hr D ^ 2).val T.toLinearMap := by
  obtain ⟨a, rfl⟩ := H.full.surjective T
  exact square_full_commutes sigma f hr D n H a

include H in
theorem principal_square_fixed (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi) :
    ∀ g, chi ((automorphism sigma (2 * f) hr ^ 2) g) = chi g := by
  obtain ⟨i, ⟨_, hcrit⟩, _⟩ :=
    F4OriginalConstituentBlockR30.exists_unique_block sigma f hr D n H chi hchi
  apply (hcrit (automorphism sigma (2 * f) hr ^ 2) (gamma sigma f hr D ^ 2)
    (CyclicSquareAmbientR19.square_covariance (automorphism sigma (2 * f) hr)
      (complexFlag sigma f hr D) (gamma sigma f hr D)
      (gamma_covariance sigma f hr D))).mp
  exact square_endomorphism_commutes sigma f hr D n H _

include H in
theorem nonstable_inertia_image (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    (CyclicCharacterStabilizerR12.stabilizer (automorphism sigma (2 * f) hr) chi).map
      (Subgroup.zpowers (automorphism sigma (2 * f) hr)).subtype =
        Subgroup.zpowers (automorphism sigma (2 * f) hr ^ 2) := by
  rw [CyclicCharacterStabilizerR12.stabilizer_image]
  let a := automorphism sigma (2 * f) hr
  let C := SelectorStabilizerGeometryR2.automorphisms chi
  have hsq : a ^ 2 ∈ C :=
    (Irr.automorphism_eq_self_iff _ chi).mpr
      (principal_square_fixed sigma f hr D n H chi hchi)
  have hna : a ∉ C := fun ha => hnot ((Irr.automorphism_eq_self_iff _ chi).mp ha)
  apply le_antisymm
  · rintro x ⟨hx, hfix⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hpart : (a ^ 2) ^ (z / 2) ∈ C := C.zpow_mem hsq (z / 2)
    have heq : a ^ z = a ^ (z % 2) * (a ^ 2) ^ (z / 2) := by
      rw [← zpow_ofNat a 2, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨z / 2, ?_⟩
      simpa only [hz, zpow_zero, one_mul] using heq.symm
    · have ha : a ∈ C := by
        have hm := C.mul_mem hfix (C.inv_mem hpart)
        rw [heq, hz, zpow_one, mul_inv_cancel_right] at hm
        exact hm
      exact False.elim (hna ha)
  · exact le_inf
      (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers a 2))
      (Subgroup.zpowers_le_of_mem hsq)

end Feit.F4OriginalSquareActionR30
