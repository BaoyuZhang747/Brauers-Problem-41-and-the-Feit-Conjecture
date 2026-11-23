import Feit.E6O8StabilizerCoordinatesR44

/-! Original O8 skew relations inside the actual character stabilizer A.
The canonical kernel action supplies its own dictionary and graph naturality.
Regular-embedding naturality, kernel conjugation and the nonsplit power
are then the retained R43 theorems on those SAME objects. No hpsi/hpower,
split complement, full field-group scheme action or A=ambient is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8StabilizerSkewRelationsR44
open AlgebraicSchemeActionR8 E6O8StabilizerCoordinatesR44

variable {V E : Type*} [Group V] [CommGroup E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E)) (Gamma : Subgroup E) [Gamma.Normal]
  (k : Type) [Field k] (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (regularPoints : V →* (base k ⟶ Greg.X))
  (phi : E) (F0 : End G) (Freg : End Greg)
  (hinner : ∀ v : V, ((Aut.toEnd G).comp I) v ≫ ireg =
    ireg ≫ GroupSchemeInnerEndR12.innerEnd k Greg (regularPoints v))
  (hFreg : F0 ≫ ireg = ireg ≫ Freg)
  (hpoint : ∀ v : V, GroupSchemeFixedPointActionR8.pointEnd k Freg (regularPoints v) =
    regularPoints (rho phi v))

include hcompat in
theorem actual_graph_naturality (b : fieldKernel rho A P Gamma) (v : V) :
    E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph (coordinates rho A P b.val).right *
        ((Aut.toEnd G).comp I) v =
      ((Aut.toEnd G).comp I) (rho (coordinates rho A P b.val).right v) *
        E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph (coordinates rho A P b.val).right :=
  E6O8OriginalKernelActionR44.original_graph_naturality rho Gamma (A ⊓ P) k G I graph hcompat
    (kernelEquiv rho A P Gamma b) v

theorem actual_field_graph_commutation
    (hcomm : ∀ g : Gamma, F0 * (Aut.toEnd G) (graph g) = (Aut.toEnd G) (graph g) * F0)
    (b : fieldKernel rho A P Gamma) :
    F0 * E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph (coordinates rho A P b.val).right =
      E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph (coordinates rho A P b.val).right * F0 :=
  E6O8OriginalKernelActionR44.original_field_graph_commutation rho Gamma (A ⊓ P) k G graph
    F0 hcomm (kernelEquiv rho A P Gamma b)

include hinner hFreg hpoint in
/-- The actual O8 hpsi, derived on the original kernel in P.subgroupOf A. -/
theorem original_kernel_covariance
    (hcomm : ∀ g : Gamma, F0 * (Aut.toEnd G) (graph g) = (Aut.toEnd G) (graph g) * F0)
    (a : P.subgroupOf A) (y : V)
    (hcoord : coordinates rho A P a = (⟨y, phi⟩ : V ⋊[rho] E))
    (b : fieldKernel rho A P Gamma) :
    (schemeAction rho A P Gamma k G I graph hcompat b).hom ≫ ((Aut.toEnd G) (I y) * F0) =
      ((Aut.toEnd G) (I y) * F0) ≫
        (schemeAction rho A P Gamma k G I graph hcompat
          (conjugationAction (fieldKernel rho A P Gamma) a b)).hom := by
  exact E6ProperLeviKernelCovarianceR43.scheme_kernel_covariance
    k G rho (coordinates rho A P) (fieldKernel rho A P Gamma) ((Aut.toEnd G).comp I)
    (schemeAction rho A P Gamma k G I graph hcompat)
    (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) F0 phi
    (scheme_dictionary rho A P Gamma k G I graph hcompat)
    (E6ProperLeviRegularSchemePowerR43.regular_conjugation_natural
      k G Greg ireg rho regularPoints ((Aut.toEnd G).comp I) phi F0 Freg hinner hFreg hpoint)
    (actual_graph_naturality rho A P Gamma k G I graph hcompat)
    (actual_field_graph_commutation rho A P Gamma k G graph F0 hcomm) a y hcoord b

include hinner hFreg hpoint in
/-- The actual O8 hpower retains the literal a^(r+1) in the original kernel. -/
theorem original_nonsplit_power (F : End G) (a : P.subgroupOf A) (y : V)
    (hcoord : coordinates rho A P a = (⟨y, phi⟩ : V ⋊[rho] E)) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' (fieldKernel rho A P Gamma) a) = r + 1)
    (hroot : F0 ^ (r + 1) = E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph
      (phi ^ (r + 1)) * F) :
    ((Aut.toEnd G) (I y) * F0) ^ (r + 1) =
      F ≫ (schemeAction rho A P Gamma k G I graph hcompat
        (CyclicQuotientActionExtension.powerElement (fieldKernel rho A P Gamma) a)).hom := by
  exact E6ProperLeviSupplementPowerR43.cyclic_kernel_skew_power
    k G rho (coordinates rho A P) ((Aut.toEnd G).comp I) phi F0 F
    (E6ProperLeviRegularSchemePowerR43.regular_conjugation_natural
      k G Greg ireg rho regularPoints ((Aut.toEnd G).comp I) phi F0 Freg hinner hFreg hpoint)
    (fieldKernel rho A P Gamma) (schemeAction rho A P Gamma k G I graph hcompat)
    (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph)
    (scheme_dictionary rho A P Gamma k G I graph hcompat) a y hcoord r horder hroot

end Feit.E6O8StabilizerSkewRelationsR44
