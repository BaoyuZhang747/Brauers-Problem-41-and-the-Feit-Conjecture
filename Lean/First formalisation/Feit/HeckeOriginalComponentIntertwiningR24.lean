import Feit.CommutantRangeIntertwiningR24
import Feit.HeckeOriginalPrimitiveExtensionR18

/-! Every normal-group map from the SAME original idempotent range into its
local component respects the prescribed corrected generator. The full local
commutant and its centrality are derived from the original Phi/Q/B data.
No covariance of the map, splitting or new range comparison is supplied. -/
noncomputable section
namespace Feit.HeckeOriginalComponentIntertwiningR24
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeLocalCornerCorrectionR18

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring H] [Algebra K H] (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)
  (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G) (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "R" => localRepresentation rho Phi e
local notation "A" => cornerAction rho Phi e he
local notation "D" => correction rho Phi e he Q delta hQ B hinner
local notation "hc" => correction_commutes rho Phi e he Q delta hQ B hinner
local notation "hv" => correction_covariance rho Phi e he Q delta hQ B hinner psi.toMonoidHom hcov
local notation "hr" => correction_pow rho Phi e he Q delta hQ B hinner (orderOf psi) hQr hBr
local notation "Nested" => HeckeLocalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr
local notation "Ext" => HeckeOriginalPrimitiveExtensionR18.extension
  rho Phi e he Q delta hQ B hinner psi hcov hQr hBr

/-- The original normal intertwiner automatically respects the SAME prescribed
cyclic generator; no additional intertwining premise is imposed. -/
theorem intertwines_generator (pi : he.Corner) (hpi : IsIdempotentElem pi)
    (f : IntertwiningMap (Phi pi.val).range.toRepresentation (R))
    (x : LinearMap.range (Phi pi.val).toLinearMap) :
    (D).val (f x) = f ((Ext) pi (generatorElement psi) x) := by
  let q := HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi
  let fp := f.comp q.toIntertwiningMap
  have hn (y : LinearMap.range ((A) pi).toLinearMap) :
      (D).val (fp y) = fp ((Nested) pi (generatorElement psi) y) := by
    have h := CommutantRangeIntertwiningR24.intertwines_rangeOperator
      (R) (D) (hc) ((A) pi) (hpi.map (A)) fp y
    have hg : (Nested) pi (generatorElement psi) y =
        (CommutantRangeExtensionR18.rangeOperator (R) (D) (hc) ((A) pi)).val y := by
      apply Subtype.ext
      exact CommutantRangeExtensionR18.extension_generator_apply
        (R) (D) (hc) psi (hv) (hr) ((A) pi) y
    exact h.trans (congrArg fp hg.symm)
  calc
    (D).val (f x) = (D).val (f (q (q.symm x))) :=
      congrArg (fun y => (D).val (f y)) (q.apply_symm_apply x).symm
    _ = f (q ((Nested) pi (generatorElement psi) (q.symm x))) := hn (q.symm x)
    _ = f ((Ext) pi (generatorElement psi) x) :=
      congrArg f (HeckeOriginalPrimitiveExtensionR18.extension_apply
        rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi
        (generatorElement psi) x).symm

/-- Literal values retain the original Q and the inverse of the SAME corner B. -/
theorem generator_value (pi : he.Corner) (hpi : IsIdempotentElem pi)
    (f : IntertwiningMap (Phi pi.val).range.toRepresentation (R))
    (x : LinearMap.range (Phi pi.val).toLinearMap) :
    Q.val (Phi B.inv.val (f x : V)) =
      (f ((Ext) pi (generatorElement psi) x) : V) := by
  have h := congrArg (fun y : LinearMap.range (Phi e).toLinearMap => (y : V))
    (intertwines_generator rho Phi e he Q delta hQ B hinner psi hcov hQr hBr pi hpi f x)
  exact (correction_apply rho Phi e he Q delta hQ B hinner (f x)).symm.trans h

end Feit.HeckeOriginalComponentIntertwiningR24
