import Feit.EvenDOriginalProductQuotientsR58
import Feit.OriginalBDRDesignatedSourceR57

/-! The common primal ambient group and Levi of the actual constant and
varying positive-image product models. The scheme and finite-point maps are
the identities on their shared carriers. The Levi inclusion square is derived
from the two literal component factorizations. No independent common-model
dictionary, duality, series, trace comparison or original-model inhabitant is
assumed. Exact quotient/action and regularity transports remain separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductCommonR58
open GeneralReductiveDLSourceR57 EvenDTrialityVaryingImagesR55
open EvenDOriginalProductModelsR58 EvenDOriginalProductQuotientsR58
open OriginalBDRDesignatedSourceR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientSkewWordR8
open HomogeneousQuotientProductNaturalityR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Construct the common primal dictionary on the two actual product models.
Both point equivalences are the identity; their scheme-map equations are proved.
The parabolic inclusions agree because both factor through the same product ell. -/
def commonParabolics {F k : Type} [Field F] [Fintype F] [Field k] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A₀ : ImageParabolics D (Fin (r+1)) (fun _ => 0) M ell)
    (A₁ : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic₀ : ConnectedGroupVariety k (∏ᶜ A₀.P))
    (hParabolic₁ : ConnectedGroupVariety k (∏ᶜ A₁.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete₀ : CompleteQuotient (parabolicQuotient A₀ hQuotient).quotient)
    (hComplete₁ : CompleteQuotient (parabolicQuotient A₁ hQuotient).quotient)
    (hUnipotentRadical₀ : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A₀.P (fun _ => D.U) A₀.iU))
    (hUnipotentRadical₁ : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A₁.P
        (fun a : Fin (r+1) => (image D a.val).J) A₁.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k
      (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)))
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ ∏ᶜ fun _ : Fin (r+1) => D.G)
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : (∏ᶜ fun _ : Fin (r+1) => D.U) ⟶ V)
    (hImageSquare : qImage ≫ j =
      inclusion k (Fin (r+1)) (fun _ => D.G) (fun _ => D.U) (fun _ => D.i) ≫
        SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (r+1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop) :
    CommonParabolics
      (constantProductModel (F := F) D r M ell psiM hrestrict FG FM hpowerG hpowerM
        A₀ hQuotient hReductive hParabolic₀ hLevi hComplete₀
        hUnipotentRadical₀ hPositive V j hj qImage hImageSquare hImageInjective)
      (varyingProductModel (F := F) D r M ell psiM hrestrict FG FM hpowerG hpowerM
        A₁ hQuotient hReductive hParabolic₁ hLevi hComplete₁
        hUnipotentRadical₁ hPositive) where
  upper := Iso.refl _
  lower := Iso.refl _
  upperFrobenius := by
    change groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) ≫ 𝟙 _ =
      𝟙 _ ≫ groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)
    simp only [Category.comp_id, Category.id_comp]
  lowerFrobenius := by
    change groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
        (predecessor r) (ambientStep k r M (Iso.refl M) psiM) ≫ 𝟙 _ =
      𝟙 _ ≫ groupMap k (Fin (r+1)) (fun _ => M) (fun _ => M)
        (predecessor r) (ambientStep k r M (Iso.refl M) psiM)
    simp only [Category.comp_id, Category.id_comp]
  inclusion := by
    change inclusion k (Fin (r+1)) A₁.P (fun _ => M) A₁.iM ≫
        inclusion k (Fin (r+1)) (fun _ => D.G) A₁.P A₁.iP ≫ 𝟙 _ =
      𝟙 _ ≫ inclusion k (Fin (r+1)) A₀.P (fun _ => M) A₀.iM ≫
        inclusion k (Fin (r+1)) (fun _ => D.G) A₀.P A₀.iP
    simpa only [Category.comp_id, Category.id_comp] using
      (product_levi_factor A₁).trans (product_levi_factor A₀).symm
  upperFixed := MulEquiv.refl _
  lowerFixed := MulEquiv.refl _
  upperFixed_val := by
    intro x
    change x.val = x.val ≫ 𝟙 _
    exact (Category.comp_id _).symm
  lowerFixed_val := by
    intro x
    change x.val = x.val ≫ 𝟙 _
    exact (Category.comp_id _).symm

end Feit.EvenDOriginalProductCommonR58
