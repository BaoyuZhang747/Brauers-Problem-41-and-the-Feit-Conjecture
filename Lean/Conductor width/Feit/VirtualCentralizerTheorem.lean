import Feit.VirtualDeterminantScalarCorrection
import Feit.VirtualDiagonalKernels

/-!
# The virtual-character centralizer corollary

This is round08 `exc:virtual-centralizer`, with the literal fibre product
and quotient by the diagonal full centralizer. The same determinant-corrected
extension has both the simultaneous Galois return and the normalized
centralizer values. The only published inputs are the stated ordinary
cyclotomic realization instances used to define coefficient Galois actions.
-/

noncomputable section
namespace Feit.VirtualCentralizer
open VirtualDiagonalCentralizer

theorem pullbackIrr_field {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (χ : Irr H) : (VirtualFiberProduct.pullbackIrr e χ).field = χ.field := by
  simp [VirtualFiberProduct.pullbackIrr]

variable {A : Type*} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]

/-- The source pairing is transported through the literal kernel identifications. -/
theorem kernel_pairing (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (β : VirtualCharacter (Ambient N H)) :
    characterInnerProduct
      (fun x : (quotientProjection N).ker × (subgroupProjection N H).ker =>
        VirtualCharacter.character β
          (VirtualFiberProduct.normalInclusion (quotientProjection N) (subgroupProjection N H) x))
      (fun x => VirtualFiberProduct.pullbackIrr (upperKernelEquiv N) χ x.1 *
        star (VirtualFiberProduct.pullbackIrr (lowerKernelEquiv N H) θ x.2)) =
    characterInnerProduct
      (fun x : N × N.subgroupOf H =>
        VirtualCharacter.character β (normalProductInclusion N H x))
      (fun x => χ x.1 * star (θ x.2)) := by
  have h := VirtualFiberProduct.pairing_comp_equiv
    ((upperKernelEquiv N).prodCongr (lowerKernelEquiv N H))
    (fun x : N × N.subgroupOf H =>
      VirtualCharacter.character β (normalProductInclusion N H x))
    (fun x => χ x.1 * star (θ x.2))
  have he (x : (quotientProjection N).ker × (subgroupProjection N H).ker) :
      normalProductInclusion N H
        (((upperKernelEquiv N).prodCongr (lowerKernelEquiv N H)) x) =
      VirtualFiberProduct.normalInclusion (quotientProjection N) (subgroupProjection N H) x := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  have hp (x : (quotientProjection N).ker × (subgroupProjection N H).ker) :
      (((upperKernelEquiv N).prodCongr (lowerKernelEquiv N H)) x).1 =
        upperKernelEquiv N x.1 := rfl
  have hq (x : (quotientProjection N).ker × (subgroupProjection N H).ker) :
      (((upperKernelEquiv N).prodCongr (lowerKernelEquiv N H)) x).2 =
        lowerKernelEquiv N H x.2 := rfl
  simpa only [he, hp, hq, VirtualFiberProduct.pullbackIrr_apply] using h

omit [Finite A] in
theorem diagonal_upper_centralizes_kernel (hC : centralizer N ≤ H)
    (c : centralizer N) :
    (diagonalInclusion N H hC c).val.1 ∈
      Subgroup.centralizer ((quotientProjection N).ker : Set A) := by
  change (c : A) ∈ Subgroup.centralizer ((QuotientGroup.mk' N).ker : Set A)
  rw [QuotientGroup.ker_mk']
  exact c.property

omit [Finite A] in
theorem diagonal_lower_centralizes_kernel (hC : centralizer N ≤ H)
    (c : centralizer N) :
    (diagonalInclusion N H hC c).val.2 ∈
      Subgroup.centralizer ((subgroupProjection N H).ker : Set H) := by
  intro m hm
  apply Subtype.ext
  exact c.property (m : A) ((QuotientGroup.eq_one_iff (m : A)).mp hm)

/-- The exact virtual-centralizer conclusion, including the common returns
of the preceding lemma for the same chosen pair of genuine extensions. -/
theorem extensions_with_common_return_and_normalized_centralizer
    (hcover : N ⊔ H = ⊤) (hC : centralizer N ≤ H)
    (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (hexX : ∃ X0 : Irr A, ∀ n : N, X0 n.val = χ n)
    (hexY : ∃ Y : Irr H, ∀ m : N.subgroupOf H, Y m.val = θ m)
    (hfields : χ.field ≤ θ.field)
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (hvalues : ∀ q, VirtualCharacter.character β q ∈ θ.field)
    (hpairing : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (quotientMap N H hC) (quotientMap_surjective N H hC) β)
        (normalProductInclusion N H x))
      (fun x => χ x.1 * star (θ x.2)) = 1)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hD : BrauerRealisationInput (Ambient N H))
    (hQ : BrauerRealisationInput (Ambient N H ⧸
      VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H)))
    (hE : BrauerRealisationInput (A ⧸ N)) :
    ∃ X : Irr A, ∃ Y : Irr H,
      (∀ n : N, X n.val = χ n) ∧
      (∀ m : N.subgroupOf H, Y m.val = θ m) ∧
      (∀ c : centralizer N, X c.val / X 1 = Y ⟨c.val, hC c.property⟩ / Y 1) ∧
      (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure θ.field σ →
        ∃ a : (A ⧸ N) →* ℂˣ,
          Irr.galoisConjugate hA σ X = X.twist (a.comp (quotientProjection N)) ∧
          Irr.galoisConjugate hH σ Y = Y.twist (a.comp (subgroupProjection N H))) := by
  obtain ⟨X0, extX⟩ := hexX
  obtain ⟨Y, extY⟩ := hexY
  let χK := VirtualFiberProduct.pullbackIrr (upperKernelEquiv N) χ
  let θK := VirtualFiberProduct.pullbackIrr (lowerKernelEquiv N H) θ
  have hx : ∀ n : (quotientProjection N).ker, X0 n.val = χK n := by
    intro n
    simpa only [χK, VirtualFiberProduct.pullbackIrr_apply, upperKernelEquiv_coe] using
      extX (upperKernelEquiv N n)
  have hy : ∀ m : (subgroupProjection N H).ker, Y m.val = θK m := by
    intro m
    simpa only [θK, VirtualFiberProduct.pullbackIrr_apply, lowerKernelEquiv_coe] using
      extY (lowerKernelEquiv N H m)
  let βD := VirtualCharacter.inflate (quotientMap N H hC)
    (quotientMap_surjective N H hC) β
  have hχK : χK.field = χ.field := pullbackIrr_field _ χ
  have hθK : θK.field = θ.field := pullbackIrr_field _ θ
  have hfieldsK : χK.field ≤ θK.field := by rwa [hχK, hθK]
  have hvaluesK : ∀ d, VirtualCharacter.character βD d ∈ θK.field := by
    intro d
    rw [hθK]
    change VirtualCharacter.character
      (VirtualCharacter.inflate (quotientMap N H hC) (quotientMap_surjective N H hC) β) d ∈ _
    rw [VirtualCharacter.character_inflate]
    exact hvalues _
  have hpairingK : characterInnerProduct
      (fun x : (quotientProjection N).ker × (subgroupProjection N H).ker =>
        VirtualCharacter.character βD
          (VirtualFiberProduct.normalInclusion (quotientProjection N) (subgroupProjection N H) x))
      (fun x => χK x.1 * star (θK x.2)) = 1 := by
    rw [kernel_pairing]
    exact hpairing
  let surjA := QuotientGroup.mk'_surjective N
  let surjH := subgroupProjection_surjective N H hcover
  let X := VirtualDeterminant.correctedUpper (quotientProjection N) (subgroupProjection N H)
    surjA surjH χK θK X0 Y hx hy βD
  refine ⟨X, Y, ?_, extY, ?_, ?_⟩
  · intro n
    have hn := VirtualDeterminant.correctedUpper_restrict
      (quotientProjection N) (subgroupProjection N H) surjA surjH χK θK X0 Y hx hy βD
      ((upperKernelEquiv N).symm n)
    have hnv : (((upperKernelEquiv N).symm n : (quotientProjection N).ker) : A) = n := by
      have he := upperKernelEquiv_coe N ((upperKernelEquiv N).symm n)
      rw [MulEquiv.apply_symm_apply] at he
      exact he.symm
    simpa only [χK, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.apply_symm_apply, hnv] using hn
  · intro c
    have hdegree := VirtualDeterminant.multiplicity_degree_one
      (quotientProjection N) (subgroupProjection N H) surjA surjH χK θK X0 Y hx hy βD hpairingK
    exact VirtualDeterminant.correctedUpper_normalized_of_inflation
      (quotientProjection N) (subgroupProjection N H) surjA surjH χK θK X0 Y hx hy
      (quotientMap N H hC) (quotientMap_surjective N H hC) β hdegree
      (diagonalInclusion N H hC c) (quotientMap_diagonal N H hC c)
      (diagonal_upper_centralizes_kernel N H hC c)
      (diagonal_lower_centralizes_kernel N H hC c)
  · intro σ hσ
    have hσK : FixesFieldInCyclotomicClosure θK.field σ := by rwa [hθK]
    exact VirtualDeterminant.chosen_extensions_common_return
      (quotientProjection N) (subgroupProjection N H) surjA surjH χK θK X0 Y hx hy βD
      hfieldsK hvaluesK hpairingK hA hH hD hQ hE σ hσK

end Feit.VirtualCentralizer
