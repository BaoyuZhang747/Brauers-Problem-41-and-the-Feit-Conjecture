import Feit.SkewEndomorphismNaturalityR8

/-! A faithful actual lower inclusion reflects the upper skew relations.
The lower power and commutation equations are proved by cancellation, not
supplied independently. Product and fixed-object maps retain monicity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace Feit.SkewFaithfulRestrictionR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open SkewGroupSchemeFixedR8
open SkewEndomorphismNaturalityR8

theorem productMap_mono {M G : C} (i : M ⟶ G) [Mono i] (r : ℕ) :
    Mono (productMap i r) := by
  constructor
  intro Z f g h
  apply Pi.hom_ext
  intro j
  apply (cancel_mono i).mp
  have hj := congrArg (fun k => k ≫ Pi.π (fun _ : Fin r => G) j) h
  simpa only [Category.assoc,productMap_projection] using hj

theorem fixedMap_mono {M G : C} (i : M ⟶ G) [Mono i]
    (FM : End M) (FG : End G) (hF : i ≫ FG = FM ≫ i) :
    Mono (fixedMap i FM FG hF) := by
  constructor
  intro Z f g h
  apply equalizer.hom_ext
  apply (cancel_mono i).mp
  have hh := congrArg (fun k => k ≫ equalizer.ι FG (𝟙 G)) h
  simpa only [Category.assoc,fixedMap_inclusion] using hh

theorem fixedProductMap_mono {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    Mono (fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r) := by
  letI := productMap_mono i r
  exact fixedMap_mono (productMap i r) _ _
    (productMap_skew i sigmaM sigmaG psiM psiG hsigma hpsi r)

theorem lower_power {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hpower : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    (psiM^r : End M) = FM ≫ sigmaM.hom := by
  apply (cancel_mono i).mp
  calc
    (psiM^r : End M) ≫ i = i ≫ (psiG^r : End G) :=
      (power_square i psiM psiG hpsi r).symm
    _ = i ≫ FG ≫ sigmaG.hom := by rw [hpower]
    _ = FM ≫ i ≫ sigmaG.hom := by rw [←Category.assoc,hF,Category.assoc]
    _ = (FM ≫ sigmaM.hom) ≫ i := by rw [hsigma,←Category.assoc]

theorem lower_commute {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i)
    (hcomm : sigmaG.hom ≫ psiG = psiG ≫ sigmaG.hom) :
    sigmaM.hom ≫ psiM = psiM ≫ sigmaM.hom := by
  apply (cancel_mono i).mp
  calc
    (sigmaM.hom ≫ psiM) ≫ i = sigmaM.hom ≫ i ≫ psiG := by
      rw [Category.assoc,←hpsi]
    _ = i ≫ sigmaG.hom ≫ psiG := by
      rw [←Category.assoc,←hsigma,Category.assoc]
    _ = i ≫ psiG ≫ sigmaG.hom := by rw [hcomm]
    _ = (psiM ≫ sigmaM.hom) ≫ i := by
      rw [←Category.assoc,hpsi,Category.assoc,hsigma,←Category.assoc]

def lowerFixedIso {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hpower : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    fixedProduct M sigmaM psiM r ≅ fixedGroup M FM :=
  fixedIso M sigmaM psiM FM r hr
    (lower_power i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hpower)

theorem lowerFixedIso_natural {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hpower : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r ≫
      (fixedIso G sigmaG psiG FG r hr hpower).hom =
    (lowerFixedIso i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hr hpower).hom ≫
      fixedMap i FM FG hF :=
  fixedIso_natural i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hr _ hpower

theorem lowerFixedIso_inverse_component {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hpower : (psiG^r : End G) = FG ≫ sigmaG.hom) (j : Fin r) :
    (lowerFixedIso i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hr hpower).inv ≫
      equalizer.ι (skewEnd M sigmaM psiM r) (𝟙 _) ≫ Pi.π (fun _ : Fin r => M) j =
        equalizer.ι FM (𝟙 M) ≫ (psiM^j.val : End M) :=
  fixedIso_inverse_component M sigmaM psiM FM r hr _ j

theorem lower_skewEnd_pow {M G : C} (i : M ⟶ G) [Mono i]
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hcomm : sigmaG.hom ≫ psiG = psiG ≫ sigmaG.hom)
    (hpower : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    (skewEnd M sigmaM psiM r^r : End (product M r)) = productMap FM r :=
  skewEnd_pow M sigmaM psiM FM r hr
    (lower_commute i sigmaM sigmaG psiM psiG hsigma hpsi hcomm)
    (lower_power i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hpower)

end Feit.SkewFaithfulRestrictionR8
