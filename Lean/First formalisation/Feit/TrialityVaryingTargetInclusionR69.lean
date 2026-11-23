import Feit.EvenDOriginalProductModelsR58
import Feit.HomogeneousQuotientTranslationsR8

/-! Exact target field of the constructed varying product model.
Only the existing geometric model telescope is used. No original finite
coordinates, trace, radical equality or selected character is an input.
The normalization equivalence transports an already derived raw statement;
it does not supply the original raw normalization or its model attachment. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.TrialityVaryingTargetInclusionR69
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GeneralReductiveDLSourceR57 EvenDTrialityVaryingImagesR55
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 EvenDOriginalProductModelsR58

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- The literal target inclusion retained by the public model constructor. -/
theorem target_inclusion_eq
    (k F : Type) [Field k] [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun a : Fin (r+1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))) :
    (EvenDOriginalProductModelsR58.varyingProductModel
      D r M ell psiM hrestrict FG FM hpowerG hpowerM A hQuotient
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive).j =
    (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j)) := by
  rfl

/-- Transport on the identical target carrier and point, with no normalization premise. -/
theorem normalizes_target_iff
    (k F : Type) [Field k] [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun a : Fin (r+1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)))
    (b : base k ⟶ (∏ᶜ fun _ : Fin (r+1) => D.G).X)
    (c : (∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
      (image D (r+1)).J) ⟶ (∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
      (image D (r+1)).J)) :
    HomogeneousQuotientTranslationsR8.Normalizes k (i := (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j))) b c ↔
    HomogeneousQuotientTranslationsR8.Normalizes k (i := (EvenDOriginalProductModelsR58.varyingProductModel
      D r M ell psiM hrestrict FG FM hpowerG hpowerM A hQuotient
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive).j) b c := by
  rw [target_inclusion_eq k F D r M ell psiM hrestrict FG FM hpowerG hpowerM
    A hQuotient hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive]
  exact Iff.rfl

end Feit.TrialityVaryingTargetInclusionR69
