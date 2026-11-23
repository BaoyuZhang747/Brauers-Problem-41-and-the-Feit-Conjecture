import Feit.E6ProperLeviNonsplitPowerR43

/-! E6 O4/O8 for the actual supplement, rather than the full semidirect
ambient. The kernel need only be normal in B. The original coordinate
homomorphism B -> regular group semidirect field/graph group preserves
the literal kernel power. No normality in the larger ambient is imposed. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviSupplementPowerR43

theorem cyclic_kernel_skew_power
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    {N E B : Type*} [Group N] [Group E] [Group B]
    (rho : E →* MulAut N) (coord : B →* N ⋊[rho] E)
    (inner : N →* End G) (phi : E) (F0 F : End G)
    (hnatural : ∀ n : N, F0 * inner n = inner (rho phi n) * F0)
    (H : Subgroup B) [H.Normal] (K : H →* Aut G) (graphPart : E → End G)
    (hK : ∀ b : H, (K b).hom = inner (coord b.val).left * graphPart (coord b.val).right)
    (a : B) (y : N) (ha : coord a = (⟨y, phi⟩ : N ⋊[rho] E)) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
    (hroot : F0 ^ (r + 1) = graphPart (phi ^ (r + 1)) * F) :
    (inner y * F0) ^ (r + 1) =
      F ≫ (K (CyclicQuotientActionExtension.powerElement H a)).hom := by
  obtain ⟨hpower, hright⟩ := E6ProperLeviNonsplitPowerR43.actual_semidirect_power
    k G rho inner phi F0 F hnatural y (r + 1) (graphPart (phi ^ (r + 1))) hroot
  have hcoord : coord (CyclicQuotientActionExtension.powerElement H a).val =
      (⟨y, phi⟩ : N ⋊[rho] E) ^ (r + 1) := by
    rw [CyclicQuotientActionExtension.powerElement_coe, horder, map_pow, ha]
  rw [hK, hcoord, hright]
  exact hpower

end Feit.E6ProperLeviSupplementPowerR43
