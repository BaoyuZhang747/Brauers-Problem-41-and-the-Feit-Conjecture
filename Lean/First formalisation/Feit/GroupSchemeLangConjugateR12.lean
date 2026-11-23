import Feit.GroupSchemeInnerEndR12
import Feit.FiniteModelSteinbergConjugateR11
import Feit.FiniteModelSteinbergGeneralR11

/-! A Lang witness gives an actual inner scheme conjugacy. The same witness
transports the original finite-model certificate; no inverse Frobenius or
recognition from equality on field points is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLangConjugateR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem lang_intertwines (sigma : End G) (p h : base k ⟶ G.X)
    (hh : h⁻¹ * pointEnd k sigma h = p) :
    (innerHom k G h).hom ≫ sigma =
      (innerEnd k G p * sigma) ≫ (innerHom k G h).hom := by
  have hs : pointEnd k sigma h = h * p := by
    calc
      pointEnd k sigma h = h * (h⁻¹ * pointEnd k sigma h) := by group
      _ = h * p := by rw [hh]
  change sigma * innerEnd k G h = innerEnd k G h * (innerEnd k G p * sigma)
  rw [innerEnd_natural, hs, map_mul, mul_assoc]

theorem lang_conjugate (sigma : End G) (p h : base k ⟶ G.X)
    (hh : h⁻¹ * pointEnd k sigma h = p) :
    (innerHom k G h).symm.conj sigma = innerEnd k G p * sigma := by
  rw [Iso.conj_apply]
  change (innerHom k G h).hom ≫ sigma ≫ (innerHom k G h).inv = _
  rw [← Category.assoc, lang_intertwines k G sigma p h hh]
  calc
    _ = (innerEnd k G p * sigma) ≫
        ((innerHom k G h).hom ≫ (innerHom k G h).inv) := Category.assoc _ _ _
    _ = (innerEnd k G p * sigma) ≫ 𝟙 G :=
      congrArg (fun q : G ⟶ G => (innerEnd k G p * sigma) ≫ q)
        (innerHom k G h).hom_inv_id
    _ = innerEnd k G p * sigma := Category.comp_id _

theorem exists_conjugate_of_domain
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (sigma : End G) (hDomain : FiniteModelSteinbergR11.Domain K k G sigma)
    (p : base k ⟶ G.X) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k sigma h = p ∧
      (innerHom k G h).symm.conj sigma = innerEnd k G p * sigma ∧
      FiniteModelSteinbergR11.Domain K k G (innerEnd k G p * sigma) := by
  obtain ⟨h, hh⟩ := hLang K k G sigma hDomain p
  have hc := lang_conjugate k G sigma p h hh
  refine ⟨h, hh, hc, ?_⟩
  rw [← hc]
  exact FiniteModelSteinbergConjugateR11.domain_conjugate K k G sigma hDomain
    (innerHom k G h).symm

end Feit.GroupSchemeLangConjugateR12
