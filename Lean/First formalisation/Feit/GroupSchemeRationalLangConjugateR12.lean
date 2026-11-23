import Feit.GroupSchemeLangConjugateR12
import Feit.GroupSchemePointEndPowerR11
import Feit.CenterFreeEndomorphismRationalityR12

/-! Equality of the two actual return maps makes the SAME Lang conjugator
rational. Trivial point centre and genuine point surjectivity remain
explicit; neither follows here from Lang surjectivity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeRationalLangConjugateR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemePointEndPowerR11 GroupSchemeLangConjugateR12

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem fixed_conjugator (sigma F : End G) (p h : base k ⟶ G.X) (m : ℕ)
    (hh : h⁻¹ * pointEnd k sigma h = p)
    (hroot : sigma ^ m = F) (hcorrect : (innerEnd k G p * sigma) ^ m = F)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hsurj : Function.Surjective (pointEnd k F)) :
    pointEnd k F h = h := by
  have hs : sigma * innerEnd k G h =
      innerEnd k G h * (innerEnd k G p * sigma) :=
    lang_intertwines k G sigma p h hh
  have hp := congrArg (pointEndHom k) hs
  rw [map_mul, map_mul] at hp
  have hi : Function.Semiconj (fun x : base k ⟶ G.X => h * x * h⁻¹)
      (pointEnd k (innerEnd k G p * sigma)) (pointEnd k sigma) := by
    intro x
    have hx := congrArg (fun e : Monoid.End (base k ⟶ G.X) => e x) hp
    change pointEnd k sigma (pointEnd k (innerEnd k G h) x) =
      pointEnd k (innerEnd k G h) (pointEnd k (innerEnd k G p * sigma) x) at hx
    simpa only [innerEnd_point] using hx.symm
  apply CenterFreeEndomorphismRationalityR12.fixed_conjugator_of_equal_iterates
    (pointEnd k F) (pointEnd k (innerEnd k G p * sigma)) (pointEnd k sigma)
    h m hcenter hsurj hi
  · funext x
    rw [iterate_apply, hcorrect]
    rfl
  · funext x
    rw [iterate_apply, hroot]
    rfl

theorem exists_rational_conjugate
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (sigma F : End G) (hDomain : FiniteModelSteinbergR11.Domain K k G sigma)
    (p : base k ⟶ G.X) (m : ℕ)
    (hroot : sigma ^ m = F) (hcorrect : (innerEnd k G p * sigma) ^ m = F)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hsurj : Function.Surjective (pointEnd k F)) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k sigma h = p ∧ pointEnd k F h = h ∧
      (innerHom k G h).symm.conj sigma = innerEnd k G p * sigma := by
  obtain ⟨h, hh⟩ := hLang K k G sigma hDomain p
  exact ⟨h, hh, fixed_conjugator k G sigma F p h m hh hroot hcorrect hcenter hsurj,
    lang_conjugate k G sigma p h hh⟩

end Feit.GroupSchemeRationalLangConjugateR12
