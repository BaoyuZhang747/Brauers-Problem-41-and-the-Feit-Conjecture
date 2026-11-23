import Feit.FiniteModelPointBijectivityR12
import Feit.GroupSchemeRationalNormalizationR12

/-! Actual finite-model data discharge point surjectivity in the SAME
exceptional correction and rational-conjugator argument. Only the precise
registered Lang background remains, along with geometric centre and actual
scheme return hypotheses. No separate point-bijectivity input is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeDomainRationalNormalizationR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemePointEndPowerR11

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem return_point_bijective (sigma F : End G)
    (hDomain : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hroot : sigma ^ m = F) : Function.Bijective (pointEnd k F) := by
  have hs := FiniteModelPointBijectivityR12.point_bijective K k G sigma hDomain
  have heq : (pointEnd k sigma)^[m] = pointEnd k F := by
    funext x
    change (pointEnd k sigma)^[m] x = x ≫ F.hom.hom
    simpa only [hroot] using (GroupSchemePointEndPowerR11.iterate_apply k sigma m x)
  exact heq ▸ hs.iterate m

theorem same_rational_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (sigma F : End G) (hDomain : FiniteModelSteinbergR11.Domain K k G sigma)
    (b y0 : base k ⟶ G.X) (m : ℕ)
    (hroot : sigma ^ m = F)
    (hcorrect : (innerEnd k G b * (innerEnd k G y0 * sigma)) ^ m = F)
    (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    (pointEnd k F (b * y0) = b * y0 ∧ pointEnd k F b = b) ∧
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k sigma h = b * y0 ∧ pointEnd k F h = h ∧
      (innerHom k G h).symm.conj sigma =
        innerEnd k G b * (innerEnd k G y0 * sigma) := by
  have hs := FiniteModelPointBijectivityR12.point_bijective K k G sigma hDomain
  have hF := return_point_bijective K k G sigma F hDomain m hroot
  exact ⟨GroupSchemeRationalNormalizationR12.correction_fixed k G sigma F b y0 m
      hroot hcorrect hy0 hcenter (hF.2.comp hs.2),
    GroupSchemeRationalNormalizationR12.same_rational_conjugator k G K hLang
      sigma F hDomain b y0 m hroot hcorrect hcenter hF.2⟩

end Feit.GroupSchemeDomainRationalNormalizationR12
