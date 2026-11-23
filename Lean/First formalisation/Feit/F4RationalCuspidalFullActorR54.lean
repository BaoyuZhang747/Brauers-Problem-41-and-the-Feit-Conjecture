import Feit.F4RationalCuspidalRawConclusionR32
import Feit.F4OriginalCoxeterFullActorR54

/-! The exact public R32 full-weight-family caller, composed with the
actual same-pair full-actor adapter. Its twelve dependent raw arguments are
inferred from the retained caller instead of re-elaborating their expanded
specialized completion types. No finish, upper or matched pair is an input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.F4RationalCuspidalFullActorR54
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30 F4CoxeterCoefficientRowsR30
open F4FullWeightFamilySelectionR32 F4HeckeFourierPolynomialSumsR32
open F4RationalCuspidalRawConclusionR32
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Same actual raw data, literal character and full stabilizer. -/
abbrev from_full_weight_families
  (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
  (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed (pointEnd L sigma0) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
  (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
  (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
  (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
    chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
  (row : Fin 3)
  (models : F4RationalCuspidalGlobalR31.Models
    (sigma := pointEnd L sigma0) (hr := hr)
      (root f hr (decide (row = 0)))) {B : Type*} :=
  fun D thetaK M hM raw htrace hA hH hN2 hQ2 htheta hcompare =>
    F4OriginalCoxeterFullActorR54.of_conclusion (pointEnd L sigma0) f hr A chi
      (F4RationalCuspidalRawConclusionR32.from_full_weight_families
        F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models
        (B := B) D thetaK M hM raw htrace hA hH hN2 hQ2 htheta hcompare)

end Feit.F4RationalCuspidalFullActorR54
