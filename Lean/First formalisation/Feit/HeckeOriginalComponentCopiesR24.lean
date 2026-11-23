import Feit.SimpleCommutantCyclicEvaluationR24
import Feit.HeckeOriginalPrimitiveExtensionR18

/-! Literal evaluation identifies the whole corrected local component with
copies of its SAME prescribed original primitive extension. The multiplicity
space is the actual normal Hom space from the original primitive range. No
isotypy, decomposition, character formula or new primitive is supplied. -/

noncomputable section
open scoped TensorProduct
namespace Feit.HeckeOriginalComponentCopiesR24
open Representation PrimitiveIdempotentR2
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeLocalCornerCorrectionR18

variable {G V H : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring H] [Algebra ℂ H] (rho : Representation ℂ G V)
  (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)
  [IsSimpleRing he.Corner] (pi : he.Corner)

local notation "R" => localRepresentation rho Phi e
local notation "A" => cornerAction rho Phi e he
local notation "q" => HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi
local notation "M" => IntertwiningMap
  (Subrepresentation.toRepresentation (IntertwiningMap.range rho rho (Phi (Subtype.val pi)))) (R)
local notation "MN" => IntertwiningMap
  (Subrepresentation.toRepresentation (IntertwiningMap.range (R) (R) ((A) pi))) (R)

/-- The multiplicity space uses the original range, through the existing
value-preserving comparison with the nested range. -/
def multiplicityEquiv : (M) ≃ₗ[ℂ] (MN) where
  toFun f := f.comp (q).toIntertwiningMap
  invFun f := f.comp (q).symm.toIntertwiningMap
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg f ((q).apply_symm_apply x)
  right_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg f ((q).symm_apply_apply x)
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

variable (Q : (Module.End ℂ V)ˣ) (delta : H ≃ₐ[ℂ] H)
  (hQ : ∀ a : H, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G) (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "D" => correction rho Phi e he Q delta hQ B hinner
local notation "hc" => correction_commutes rho Phi e he Q delta hQ B hinner
local notation "hv" => correction_covariance rho Phi e he Q delta hQ B hinner psi.toMonoidHom hcov
local notation "hr" => correction_pow rho Phi e he Q delta hQ B hinner (orderOf psi) hQr hBr
local notation "Nested" => HeckeLocalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
local notation "Ext" => HeckeOriginalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
local notation "Comp" => representation psi (R) (D) (hv) (hr)
local notation "homs" => multiplicityEquiv rho Phi e he pi

/-- Only the two existing range comparisons are tensored; the original
primitive extension is not reselected. -/
def tensorComparison : Representation.Equiv
    (Representation.tprod (Representation.trivial ℂ (Ambient psi) (M)) (Ext))
    (Representation.tprod (Representation.trivial ℂ (Ambient psi) (MN)) (Nested)) := by
  let t := HeckeOriginalPrimitiveExtensionR18.extensionEquiv
    rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
  refine Representation.Equiv.mk
    (TensorProduct.congr (homs) t.symm.toLinearEquiv) ?_
  intro g
  ext f x
  change (homs) f ⊗ₜ[ℂ] t.symm ((Ext) g x) =
    (homs) f ⊗ₜ[ℂ] (Nested) g (t.symm x)
  exact congrArg (fun y => (homs) f ⊗ₜ[ℂ] y)
    (LinearMap.congr_fun (t.symm.isIntertwining' g) x)

/-- All copies of the one prescribed extension, with the actual normal Hom
space as multiplicity factor and no decomposition premise. -/
def evaluationEquiv (hpi : IsPrimitive pi) : Representation.Equiv
    (Representation.tprod (Representation.trivial ℂ (Ambient psi) (M)) (Ext))
    (Comp) :=
  (tensorComparison rho Phi e he pi Q delta hQ B hinner psi hcov hQr hBr).trans
    (SimpleCommutantCyclicEvaluationR24.evaluationEquiv
      (R) (A) pi hpi (D) (hc) psi (hv) (hr))

theorem evaluationEquiv_tmul (hpi : IsPrimitive pi)
    (f : M) (x : LinearMap.range (Phi pi.val).toLinearMap) :
    evaluationEquiv rho Phi e he pi Q delta hQ B hinner psi hcov hQr hBr hpi
      (f ⊗ₜ[ℂ] x) = f x := by
  change SimpleCommutantCyclicEvaluationR24.evaluationEquiv
    (R) (A) pi hpi (D) (hc) psi (hv) (hr)
      ((homs) f ⊗ₜ[ℂ] (q).symm x) = f x
  have h := SimpleCommutantCyclicEvaluationR24.evaluationEquiv_tmul
    (R) (A) pi hpi (D) (hc) psi (hv) (hr) ((homs) f) ((q).symm x)
  have hval : ((homs) f) ((q).symm x) = f x :=
    congrArg f ((q).apply_symm_apply x)
  exact h.trans hval

/-- The whole corrected component has the multiplicity character of that
SAME extension; the multiplicity is derived from its original normal Hom space. -/
theorem character_eq_finrank_multiple (hpi : IsPrimitive pi) (g : Ambient psi) :
    Representation.character (Comp) g =
      (Module.finrank ℂ (M) : ℂ) * Representation.character (Ext) g := by
  have h := congrFun (Representation.char_iso
    (k := ℂ) (G := Ambient psi)
    (V := (M) ⊗[ℂ] (LinearMap.range (Phi pi.val).toLinearMap))
    (W := LinearMap.range (Phi e).toLinearMap)
    (ρ := Representation.tprod (Representation.trivial ℂ (Ambient psi) (M)) (Ext))
    (σ := (Comp))
    (evaluationEquiv rho Phi e he pi Q delta hQ B hinner psi hcov hQr hBr hpi)) g
  rw [Representation.char_tensor] at h
  have ht : Representation.character (Representation.trivial ℂ (Ambient psi) (M)) g =
      (Module.finrank ℂ (M) : ℂ) := by
    change LinearMap.trace ℂ (M) (1 : Module.End ℂ (M)) = _
    exact LinearMap.trace_one ℂ (M)
  simpa only [Pi.mul_apply, ht] using h.symm

end Feit.HeckeOriginalComponentCopiesR24
