import Feit.SkewLeviFiberCoverRestrictionR9
import Feit.ClassicalCompactSupportInterfaceR8
import Feit.FiniteBimoduleContractionEquivalenceR8

/-! The same actual compact-support action is restricted to the generated
cover through its proved fibre equivalence. Its full diagonal identity,
literal normal Euler trace and inverse-right contraction are transported
without a new geometric comparison or a supplied trace-equality premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SkewLeviCoverCompactSupportR9
open ClassicalCompactSupportInterfaceR8
variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
local notation "N0" => SkewLeviFiberCoverRestrictionR9.normal N B
local notation "B0" => SkewLeviFiberCoverRestrictionR9.lower N B
local notation "eN" => SkewLeviFiberCoverRestrictionR9.normalEquiv N B
local notation "eM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv N B
local notation "eD" => SkewLeviFiberCoverRestrictionR9.equivalence N B

variable (a : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)

def action : OddDualityFiberGeometryR2.Ambient N0 B0 →* CategoryTheory.Aut X.obj :=
  a.comp (eD).toMonoidHom

theorem diagonal_identity (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
    (hd : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      a (VirtualDiagonalCentralizer.diagonalInclusion N B hC c)=1)
    (c : VirtualDiagonalCentralizer.centralizer N0) :
    action X N B a
      (VirtualDiagonalCentralizer.diagonalInclusion N0 B0
        (SkewLeviFiberCoverRestrictionR9.centralizer_le_lower N B hC) c)=1 := by
  change a (eD (VirtualDiagonalCentralizer.diagonalInclusion N0 B0
    (SkewLeviFiberCoverRestrictionR9.centralizer_le_lower N B hC) c))=1
  rw [SkewLeviFiberCoverRestrictionR9.diagonal]
  exact hd _

theorem euler_at (g : OddDualityFiberGeometryR2.Ambient N0 B0) :
    eulerTrace C X ell (action X N B a) g=eulerTrace C X ell a (eD g) := rfl

theorem normal_euler_at (n : N0) (m : (N0).subgroupOf B0) :
    eulerTrace C X ell (action X N B a)
      (VirtualDiagonalCentralizer.normalProductInclusion N0 B0 (n,m))=
    eulerTrace C X ell a
      (VirtualDiagonalCentralizer.normalProductInclusion N B (eN n,eM m)) := by
  rw [euler_at,SkewLeviFiberCoverRestrictionR9.normal_product]

theorem contraction_at (beta : Irr (N.subgroupOf B)) (n : N0) :
    FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell (action X N B a)
        (VirtualDiagonalCentralizer.normalProductInclusion N0 B0 x))
      (VirtualFiberProduct.pullbackIrr eM beta : (N0).subgroupOf B0 → ℂ) n=
    FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell a (VirtualDiagonalCentralizer.normalProductInclusion N B x))
      (beta : N.subgroupOf B → ℂ) (eN n) := by
  have ht : (fun x : N0 × (N0).subgroupOf B0 => eulerTrace C X ell (action X N B a)
        (VirtualDiagonalCentralizer.normalProductInclusion N0 B0 x))=
      fun x => eulerTrace C X ell a
        (VirtualDiagonalCentralizer.normalProductInclusion N B (eN x.1,eM x.2)) := by
    funext x
    exact normal_euler_at C X ell N B a x.1 x.2
  have hb : (VirtualFiberProduct.pullbackIrr eM beta : (N0).subgroupOf B0 → ℂ)=
      fun m => beta (eM m) := by
    funext m
    exact VirtualFiberProduct.pullbackIrr_apply eM beta m
  rw [ht,hb]
  exact FiniteBimoduleContractionEquivalenceR8.comp_equiv eN eM
      (fun x => eulerTrace C X ell a (VirtualDiagonalCentralizer.normalProductInclusion N B x))
      (beta : N.subgroupOf B → ℂ) n

theorem signed_contraction (chi : Irr N) (beta : Irr (N.subgroupOf B)) (s : ℕ)
    (hc : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell a (VirtualDiagonalCentralizer.normalProductInclusion N B x))
      (beta : N.subgroupOf B → ℂ)=fun n => (-1:ℂ)^s*chi n) :
    FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell (action X N B a)
        (VirtualDiagonalCentralizer.normalProductInclusion N0 B0 x))
      (VirtualFiberProduct.pullbackIrr eM beta : (N0).subgroupOf B0 → ℂ)=
      fun n => (-1:ℂ)^s*(VirtualFiberProduct.pullbackIrr eN chi) n := by
  funext n
  rw [contraction_at,hc,VirtualFiberProduct.pullbackIrr_apply]

end Feit.SkewLeviCoverCompactSupportR9
