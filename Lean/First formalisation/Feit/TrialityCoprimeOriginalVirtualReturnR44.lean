import Feit.VirtualDeterminantTheorem
import Feit.VirtualCentralizerTheorem
import Feit.CyclicIrreducibleExtension

/-! Literal ordinary extension pair in original triality Step2. The existing
virtual determinant theorem is applied on A/N and its actual H projection.
Cyclic invariance constructs both starting extensions. The retained kernel
equivalences transport the SAME original chi/theta and virtual-character
pairing, and the resulting corrected pair has a common quotient-line return
on the original A and H. There is no central cover or descent step here.
The actual virtual character and its K-valuedness/pairing are original source
inputs to be supplied by the same toral tensor construction. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCoprimeOriginalVirtualReturnR44
open CharacterExtensions VirtualDiagonalCentralizer

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]

/-- Same original character extensions with the same quotient-line return,
obtained directly from the actual fibre-product virtual character. -/
theorem original_cyclic_pair
    (hcover : N ⊔ H = ⊤)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinvChi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvTheta : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (beta : VirtualCharacter (Ambient N H))
    (hvalues : ∀ d, VirtualCharacter.character beta d ∈ theta.field)
    (hpairing : characterInnerProduct
      (fun x : N × N.subgroupOf H =>
        VirtualCharacter.character beta (normalProductInclusion N H x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hD : BrauerRealisationInput (Ambient N H))
    (hQ : BrauerRealisationInput (Ambient N H ⧸
      VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H)))
    (hE : BrauerRealisationInput (A ⧸ N)) :
    ∃ X : CharacterExtensions N chi,
    ∃ Y : CharacterExtensions (N.subgroupOf H) theta,
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure theta.field tau →
        ∃ ell : (A ⧸ N) →* ℂˣ,
          (∀ g : A, (tau (X.val.closureValue g) : ℂ) =
            (ell (QuotientGroup.mk' N g) : ℂ) * X g) ∧
          (∀ h : H, (tau (Y.val.closureValue h) : ℂ) =
            (ell (QuotientGroup.mk' N (h : A)) : ℂ) * Y h) := by
  let e : H ⧸ N.subgroupOf H ≃* A ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq (subgroupProjection_ker N H).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (subgroupProjection N H) (subgroupProjection_surjective N H hcover))
  letI : IsCyclic (H ⧸ N.subgroupOf H) := e.isCyclic.mpr inferInstance
  obtain ⟨X0⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions N chi hinvChi
  obtain ⟨Y0⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions
    (N.subgroupOf H) theta hinvTheta
  let chiK := VirtualFiberProduct.pullbackIrr (upperKernelEquiv N) chi
  let thetaK := VirtualFiberProduct.pullbackIrr (lowerKernelEquiv N H) theta
  have hx : ∀ n : (quotientProjection N).ker, X0.val n.val = chiK n := by
    intro n
    simpa only [chiK, VirtualFiberProduct.pullbackIrr_apply, upperKernelEquiv_coe]
      using X0.property (upperKernelEquiv N n)
  have hy : ∀ m : (subgroupProjection N H).ker, Y0.val m.val = thetaK m := by
    intro m
    simpa only [thetaK, VirtualFiberProduct.pullbackIrr_apply, lowerKernelEquiv_coe]
      using Y0.property (lowerKernelEquiv N H m)
  have hchiK : chiK.field = chi.field := VirtualCentralizer.pullbackIrr_field _ chi
  have hthetaK : thetaK.field = theta.field := VirtualCentralizer.pullbackIrr_field _ theta
  have hfieldsK : chiK.field ≤ thetaK.field := by rwa [hchiK, hthetaK]
  have hvaluesK : ∀ d, VirtualCharacter.character beta d ∈ thetaK.field := by
    intro d
    rw [hthetaK]
    exact hvalues d
  have hpairingK : characterInnerProduct
      (fun x : (quotientProjection N).ker × (subgroupProjection N H).ker =>
        VirtualCharacter.character beta
          (VirtualFiberProduct.normalInclusion (quotientProjection N) (subgroupProjection N H) x))
      (fun x => chiK x.1 * star (thetaK x.2)) = 1 := by
    rw [VirtualCentralizer.kernel_pairing]
    exact hpairing
  obtain ⟨X, Y, hX, hY, hreturn⟩ :=
    VirtualDeterminant.extensions_with_common_galois_return
      (quotientProjection N) (subgroupProjection N H)
      (QuotientGroup.mk'_surjective N) (subgroupProjection_surjective N H hcover)
      chiK thetaK ⟨X0.val, hx⟩ ⟨Y0.val, hy⟩
      hfieldsK beta hvaluesK hpairingK hA hH hD hQ hE
  have hXoriginal (n : N) : X n.val = chi n := by
    have h := hX ((upperKernelEquiv N).symm n)
    have hn : (((upperKernelEquiv N).symm n : (quotientProjection N).ker) : A) = n := by
      have he := upperKernelEquiv_coe N ((upperKernelEquiv N).symm n)
      rw [MulEquiv.apply_symm_apply] at he
      exact he.symm
    simpa only [chiK, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.apply_symm_apply, hn] using h
  have hYoriginal (m : N.subgroupOf H) : Y m.val = theta m := by
    have h := hY ((lowerKernelEquiv N H).symm m)
    have hm : (((lowerKernelEquiv N H).symm m : (subgroupProjection N H).ker) : H) = m := by
      have he := lowerKernelEquiv_coe N H ((lowerKernelEquiv N H).symm m)
      rw [MulEquiv.apply_symm_apply] at he
      exact he.symm
    simpa only [thetaK, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.apply_symm_apply, hm] using h
  refine ⟨⟨X, hXoriginal⟩, ⟨Y, hYoriginal⟩, ?_⟩
  intro tau htau
  have htauK : FixesFieldInCyclotomicClosure thetaK.field tau := by rwa [hthetaK]
  obtain ⟨ell, hupper, hlower⟩ := hreturn tau htauK
  refine ⟨ell, ?_, ?_⟩
  · intro g
    have h := congrArg (fun z : Irr A => z g) hupper
    simpa only [Irr.galoisConjugate_apply, Irr.twist_apply, MonoidHom.comp_apply] using h
  · intro h
    have hh := congrArg (fun z : Irr H => z h) hlower
    simpa only [Irr.galoisConjugate_apply, Irr.twist_apply, MonoidHom.comp_apply,
      quotientProjection, subgroupProjection, Subgroup.subtype_apply] using hh

end Feit.TrialityCoprimeOriginalVirtualReturnR44
