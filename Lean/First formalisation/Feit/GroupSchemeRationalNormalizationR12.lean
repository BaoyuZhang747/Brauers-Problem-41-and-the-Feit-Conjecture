import Feit.GroupSchemeCorrectionRationalityR12
import Feit.GroupSchemeRationalLangConjugateR12

/-! The SAME inner correction and Lang conjugator in the exceptional
normalization argument. These are actual scheme return maps. Membership
of b in the original Levi is preserved by using the given b, rather than
choosing a replacement correction. Point centre and surjectivity are
explicit until their geometric application is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeRationalNormalizationR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem correction_fixed (sigma F : End G) (b y0 : base k ⟶ G.X) (m : ℕ)
    (hroot : sigma ^ m = F)
    (hcorrect : (innerEnd k G b * (innerEnd k G y0 * sigma)) ^ m = F)
    (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hsurj : Function.Surjective ((pointEnd k F).comp (pointEnd k sigma))) :
    pointEnd k F (b * y0) = b * y0 ∧ pointEnd k F b = b := by
  have hc : (innerEnd k G (b * y0) * sigma) ^ m = F := by
    simpa only [map_mul, mul_assoc] using hcorrect
  have hcomm : Commute F sigma := by
    rw [← hroot]
    exact Commute.pow_self sigma m
  have hcommc : Commute F (innerEnd k G (b * y0) * sigma) := by
    rw [← hc]
    exact Commute.pow_self _ m
  have hf := GroupSchemeCorrectionRationalityR12.fixed_of_corrected_commute
    k G F sigma (b * y0) hcenter hsurj hcomm hcommc
  refine ⟨hf, ?_⟩
  rw [map_mul, hy0] at hf
  exact mul_right_cancel hf

theorem same_rational_conjugator
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (sigma F : End G) (hDomain : FiniteModelSteinbergR11.Domain K k G sigma)
    (b y0 : base k ⟶ G.X) (m : ℕ)
    (hroot : sigma ^ m = F)
    (hcorrect : (innerEnd k G b * (innerEnd k G y0 * sigma)) ^ m = F)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hsurj : Function.Surjective (pointEnd k F)) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k sigma h = b * y0 ∧ pointEnd k F h = h ∧
      (innerHom k G h).symm.conj sigma =
        innerEnd k G b * (innerEnd k G y0 * sigma) := by
  have hc : (innerEnd k G (b * y0) * sigma) ^ m = F := by
    simpa only [map_mul, mul_assoc] using hcorrect
  obtain ⟨h, hh, hfix, hconj⟩ :=
    GroupSchemeRationalLangConjugateR12.exists_rational_conjugate k G K hLang
      sigma F hDomain (b * y0) m hroot hc hcenter hsurj
  refine ⟨h, hh, hfix, ?_⟩
  simpa only [map_mul, mul_assoc] using hconj

end Feit.GroupSchemeRationalNormalizationR12
