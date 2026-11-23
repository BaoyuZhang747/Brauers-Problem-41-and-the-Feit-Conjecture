import Feit.E6O8StabilizerCoordinatesR44

/-! Derive the original normal-inner and scalar clauses of the R41 fibre
construction on B=P.subgroupOf A. A regular embedding supplies the SAME
regular conjugation square and normal rational-point inclusion. Inner
naturality across that embedding then gives the literal normal translation.
The actual scalar subgroup's trivial outer/inner coordinates give its
kernel inclusion and trivial action. No normal-inner or scalar-action
conclusion is a premise, and the full scalar subgroup is retained. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalNormalInputsR44
open AlgebraicSchemeActionR8 E6O8StabilizerCoordinatesR44
open HomogeneousSkewFiberSchemeIdentitiesR8 GroupSchemeImageNormalizerR8

variable {V E : Type} [Group V] [Group E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E)) (Gamma : Subgroup E) [Gamma.Normal]
  (k : Type) [Field k] (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (regularPoints : V →* (base k ⟶ Greg.X))
  (hinner : ∀ v : V, (I v).hom ≫ ireg =
    ireg ≫ (innerHom k Greg (regularPoints v)).hom)
  (N : Subgroup A) [N.Normal] (eta : N →* (base k ⟶ G.X))
  (heta : ∀ n : N, eta n ≫ ireg.hom.hom = regularPoints n.val.val.left)

include hinner in
/-- A scalar central in the actual regular group SCHEME acts trivially on
the derived scheme, by cancellation in the regular embedding. -/
theorem regular_inner_trivial (v : V)
    (hregular : innerHom k Greg (regularPoints v) = 1) : I v = 1 := by
  have he : (I v).hom ≫ ireg = (1 : Aut G).hom ≫ ireg := by
    rw [hinner, hregular]
    change ireg ≫ 𝟙 Greg = 𝟙 G ≫ ireg
    rw [Category.comp_id, Category.id_comp]
  apply Aut.ext
  apply Grp.hom_ext
  apply (cancel_mono ireg.hom.hom).mp
  exact congrArg (fun f : G ⟶ Greg => f.hom.hom) he

include hinner heta in
/-- Normal rational points induce their own literal inner scheme automorphism. -/
theorem regular_inner_on_normal (n : N) :
    I n.val.val.left = innerHom k G (eta n) := by
  have hn := inner_natural k ireg (eta n)
  rw [heta] at hn
  have he := (hinner n.val.val.left).trans hn.symm
  apply Aut.ext
  apply Grp.hom_ext
  apply (cancel_mono ireg.hom.hom).mp
  exact congrArg (fun f : G ⟶ Greg => f.hom.hom) he

include hinner heta in
/-- This derives the actual hiInner on the original intersection, including
the specific kernel-inclusion proof consumed by the constructed fibre. -/
theorem original_normal_translation
    (hNright : ∀ n : N, n.val.val.right = 1)
    (m : (N ⊓ P.subgroupOf A : Subgroup A)) :
    (schemeAction rho A P Gamma k G I graph hcompat
      (intersectionIntoH N (P.subgroupOf A) (fieldKernel rho A P Gamma)
        (subgroup_in_kernel rho A P Gamma N hNright) m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (intersectionToN N (P.subgroupOf A) m))
        (eta (intersectionToN N (P.subgroupOf A) m)) := by
  let n : N := intersectionToN N (P.subgroupOf A) m
  let b : fieldKernel rho A P Gamma := intersectionIntoH N (P.subgroupOf A)
    (fieldKernel rho A P Gamma) (subgroup_in_kernel rho A P Gamma N hNright) m
  let g : Gamma := ⟨n.val.val.right, by rw [hNright n]; exact Gamma.one_mem⟩
  have hg : g = 1 := Subtype.ext (hNright n)
  have hk : schemeAction rho A P Gamma k G I graph hcompat b = I n.val.val.left := by
    change I n.val.val.left * graph g = I n.val.val.left
    rw [hg, map_one, mul_one]
  change (schemeAction rho A P Gamma k G I graph hcompat b).hom.hom.hom =
    SchemeGroupTranslationsR8.translate k G (eta n) (eta n)
  rw [hk, regular_inner_on_normal rho A k G Greg ireg I regularPoints hinner N eta heta n]
  exact inner_translation k G (eta n)

/-- The original scalar subgroup remains the full specified C. Only its
literal trivial outer coordinate and central scheme action are used. -/
theorem original_scalar_identity (C : Subgroup A)
    (hCright : ∀ c : C, c.val.val.right = 1)
    (hCinner : ∀ c : C, I c.val.val.left = 1)
    (m : (C ⊓ P.subgroupOf A : Subgroup A)) :
    schemeAction rho A P Gamma k G I graph hcompat
      (intersectionIntoH C (P.subgroupOf A) (fieldKernel rho A P Gamma)
        (subgroup_in_kernel rho A P Gamma C hCright) m) = 1 := by
  apply scalar_identity rho A P Gamma k G I graph hcompat
  · exact hCright ⟨m.val, m.property.1⟩
  · exact hCinner ⟨m.val, m.property.1⟩

include hinner in
/-- The full original scalar clause from centrality in the REGULAR scheme.
Triviality of its derived-group action is derived, not supplied. -/
theorem original_scalar_from_regular (C : Subgroup A)
    (hCright : ∀ c : C, c.val.val.right = 1)
    (hCregular : ∀ c : C, innerHom k Greg (regularPoints c.val.val.left) = 1)
    (m : (C ⊓ P.subgroupOf A : Subgroup A)) :
    schemeAction rho A P Gamma k G I graph hcompat
      (intersectionIntoH C (P.subgroupOf A) (fieldKernel rho A P Gamma)
        (subgroup_in_kernel rho A P Gamma C hCright) m) = 1 :=
  original_scalar_identity rho A P Gamma k G I graph hcompat C hCright
    (fun c => regular_inner_trivial k G Greg ireg I regularPoints hinner
      c.val.val.left (hCregular c)) m

end Feit.E6O8OriginalNormalInputsR44
