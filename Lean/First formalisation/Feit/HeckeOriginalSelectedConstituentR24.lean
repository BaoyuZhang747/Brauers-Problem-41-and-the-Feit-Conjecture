import Feit.SimpleCommutantConstituentR24
import Feit.HeckeOriginalPrimitiveExtensionR18

/-! A named irreducible constituent supported on the SAME original Hecke
component is equivalent to its already selected primitive range. The map into
the component is derived from the original occurrence map and its support.
Neither the primitive nor its prescribed extension is reselected. -/
noncomputable section
namespace Feit.HeckeOriginalSelectedConstituentR24
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18

variable {K G V U H : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [Ring H] [Algebra K H]
  (rho : Representation K G V) (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) [IsSimpleRing he.Corner]
  (pi : he.Corner) (hpi : IsPrimitive pi)
  (tau : Representation K G U) [IsIrreducible tau]
  (f : IntertwiningMap tau rho) (hf : f ≠ 0)
  (hsupport : ∀ x, Phi e (f x) = f x)

include hpi hf hsupport in
/-- Support means that the original constituent occurs in this component.
The conclusion names the existing pi, so its chosen Ext and later nu persist. -/
theorem exists_equiv_selected_primitive :
    ∃ a : he.Corner,
      ∃ t : Representation.Equiv tau (Phi pi.val).range.toRepresentation,
        ∀ x, (t x : V) = Phi pi.val (Phi a.val (f x)) := by
  let fE : IntertwiningMap tau (localRepresentation rho Phi e) :=
    { toLinearMap := f.toLinearMap.codRestrict
        (IntertwiningMap.range rho rho (Phi e)).toSubmodule
        (fun x => ⟨f x, hsupport x⟩)
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (f.isIntertwining' g) x }
  have hfE : fE ≠ 0 := by
    intro hz
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun v : IntertwiningMap tau (localRepresentation rho Phi e) =>
      (v x : V)) hz
  obtain ⟨a, t, ht⟩ := SimpleCommutantConstituentR24.exists_equiv_selected_range
    (localRepresentation rho Phi e) (cornerAction rho Phi e he) pi hpi tau fE hfE
  refine ⟨a, t.trans (HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi), ?_⟩
  intro x
  have hx := congrArg (fun y : (IntertwiningMap.range rho rho (Phi e)).toSubmodule =>
    (y : V)) (ht x)
  exact (HeckeOriginalPrimitiveExtensionR18.rangeEquiv_apply rho Phi e he pi (t x)).trans
    (hx.trans ((cornerAction_apply rho Phi e he pi
      (cornerAction rho Phi e he a (fE x))).trans
      (congrArg (Phi pi.val) (cornerAction_apply rho Phi e he a (fE x)))))

end Feit.HeckeOriginalSelectedConstituentR24
