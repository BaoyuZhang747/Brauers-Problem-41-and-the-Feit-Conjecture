import Feit.FiniteBimoduleContractionEquivalenceR8
import Feit.SkewLeviCompactSupportR8

/-! The original normal/intersection coordinates are converted to the
literal subgroupOf coordinates consumed by the finite common-cover theorem.
The same original characters and sign are retained; the full contraction
sum and its denominator are reindexed by the proved equivalences. -/
noncomputable section
namespace Feit.SkewLeviOriginalContractionTransportR9
open ClassicalCompactSupportInterfaceR8
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
variable {N0 M0 : Type} [Group N0] [Group M0]

def lowerEquiv (eM : M0 ≃* (N ⊓ B : Subgroup A)) : M0 ≃* N.subgroupOf B :=
  eM.trans (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B).symm

theorem normal_product (eN : N0 ≃* N) (eM : M0 ≃* (N ⊓ B : Subgroup A))
    (n : N0) (m : M0) :
    VirtualDiagonalCentralizer.normalProductInclusion N B (eN n,lowerEquiv N B eM m)=
      OddDualityFiberGeometryR2.normalInclusion N B (eN n,eM m) := by
  apply Subtype.ext
  rfl

variable {L : Type} [Field L] {p : ℕ}
  (C : PublishedCompactSupport L p) (X : Geometry L) (ell : CoefficientPrime p)
  [Finite A] [Finite N0] [Finite M0]
  (a : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)

theorem signed_contraction (eN : N0 ≃* N) (eM : M0 ≃* (N ⊓ B : Subgroup A))
    (chi : Irr N0) (beta : Irr M0) (s : ℕ)
    (hc : FiniteBimoduleContractionR8.contract
      (fun x : N0 × M0 => eulerTrace C X ell a
        (OddDualityFiberGeometryR2.normalInclusion N B (eN x.1,eM x.2)))
      (beta : M0 → ℂ)=fun n => (-1:ℂ)^s*chi n) :
    FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell a
        (VirtualDiagonalCentralizer.normalProductInclusion N B x))
      (VirtualFiberProduct.pullbackIrr (lowerEquiv N B eM).symm beta : N.subgroupOf B → ℂ)=
      fun n => (-1:ℂ)^s*(VirtualFiberProduct.pullbackIrr eN.symm chi) n := by
  have hb : (VirtualFiberProduct.pullbackIrr (lowerEquiv N B eM).symm beta : N.subgroupOf B → ℂ)=
      fun m => beta ((lowerEquiv N B eM).symm m) := by
    funext m
    exact VirtualFiberProduct.pullbackIrr_apply _ beta m
  rw [hb]
  funext n
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  have he := FiniteBimoduleContractionEquivalenceR8.comp_equiv eN (lowerEquiv N B eM)
    (fun x => eulerTrace C X ell a (VirtualDiagonalCentralizer.normalProductInclusion N B x))
    (fun m => beta ((lowerEquiv N B eM).symm m)) (eN.symm n)
  have he' : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell a (VirtualDiagonalCentralizer.normalProductInclusion N B x))
      (fun m => beta ((lowerEquiv N B eM).symm m)) n=
    FiniteBimoduleContractionR8.contract
      (fun x : N0 × M0 => eulerTrace C X ell a
        (OddDualityFiberGeometryR2.normalInclusion N B (eN x.1,eM x.2)))
      (beta : M0 → ℂ) (eN.symm n) := by
    simpa only [eN.apply_symm_apply,(lowerEquiv N B eM).symm_apply_apply,normal_product] using he.symm
  exact he'.trans (congrFun hc (eN.symm n))

end Feit.SkewLeviOriginalContractionTransportR9
