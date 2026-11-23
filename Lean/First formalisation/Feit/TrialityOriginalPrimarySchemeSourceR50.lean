import Feit.TrialityPrimaryFiniteLeviLocalR48
import Feit.HomogeneousLangFiberProductActionR8

/-! The original T3 finite primary fibre receives its action from the SAME
stable radical and ambient scheme automorphisms. The retained scheme action
proves the normal restriction; only the published normal-only DL contraction
is supplied. No splitting, full fibre action or local pair is an input.
The original rotated-model/Levi/radical dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
namespace Feit.TrialityOriginalPrimarySchemeSourceR50
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 ClassicalCompactSupportInterfaceR8 CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Primitive scheme maps for the original stable radical and its Frobenius
image. All actions below are constructed from these maps. -/
structure SchemeData {A : Type} [Group A] (N B : Subgroup A) [N.Normal] where
  G : Grp (Over (Spec (CommRingCat.of k)))
  U : Grp (Over (Spec (CommRingCat.of k)))
  V : Grp (Over (Spec (CommRingCat.of k)))
  i : U ⟶ G
  j : V ⟶ G
  Q : QuotientData k G U i
  R : QuotientData k G V j
  W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j)
  orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient
  orbit_square : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap
  F : G ⟶ G
  step : U ⟶ V
  step_square : i ≫ F = step ≫ j
  finiteType : LocallyOfFiniteType (locus k Q R F step step_square orbit).hom
  quasiCompact : QuasiCompact (locus k Q R F step step_square orbit).hom
  closedDiagonal : IsClosedImmersion
    (pullback.diagonal (locus k Q R F step step_square orbit).hom)
  point : N →* (base k ⟶ G.X)
  ambient : B →* Aut G
  radical : B → Aut U
  image : B → Aut V
  radical_square : ∀ b, i ≫ (ambient b).hom = (radical b).hom ≫ i
  image_square : ∀ b, j ≫ (ambient b).hom = (image b).hom ≫ j
  covariance : ∀ b n, point n ≫ (ambient b).hom.hom.hom =
    point (SkewLeviFiberProduct.action N B b n)
  fixed_point : ∀ n, point n ≫ F.hom.hom = point n
  commutes : ∀ b, (ambient b).hom ≫ F = F ≫ (ambient b).hom
  inner : ∀ m : (N ⊓ B : Subgroup A),
    (ambient (Subgroup.inclusion inf_le_right m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (point (Subgroup.inclusion inf_le_left m))
        (point (Subgroup.inclusion inf_le_left m))

variable {k} {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
    (D : SchemeData k N B)

def geometry : Geometry k where
  obj := locus k D.Q D.R D.F D.step D.step_square D.orbit
  locallyOfFiniteType := D.finiteType
  quasiCompact := D.quasiCompact
  closedDiagonal := D.closedDiagonal

def fibreAction : VirtualDiagonalCentralizer.Ambient N B →* Aut (geometry N B D).obj :=
  HomogeneousLangFiberProductActionR8.action k D.i D.j D.Q D.R D.W
    D.orbit D.orbit_square D.F D.step D.step_square N B D.point D.ambient
    D.radical D.image D.radical_square D.image_square D.covariance D.fixed_point D.commutes

/-- Literal two-sided translation on N times the original normal intersection. -/
def normalAction : (N × N.subgroupOf B) →* Aut (geometry N B D).obj :=
  (HomogeneousLangFiberProductActionR8.normalAction k D.i D.j D.Q D.R D.W
    D.orbit D.orbit_square D.F D.step D.step_square N B D.point D.ambient
    D.radical D.image D.radical_square D.image_square D.fixed_point D.inner).comp
      ((MonoidHom.id N).prodMap
        (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B).toMonoidHom)

theorem original_normal_restriction (x : N × N.subgroupOf B) :
    fibreAction N B D (VirtualDiagonalCentralizer.normalProductInclusion N B x) =
      normalAction N B D x := by
  exact HomogeneousLangFiberProductActionR8.normal_restriction k D.i D.j D.Q D.R D.W
    D.orbit D.orbit_square D.F D.step D.step_square N B D.point D.ambient
    D.radical D.image D.radical_square D.image_square D.covariance D.fixed_point
    D.commutes D.inner (x.1,CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B x.2)

theorem original_normal_trace {p : ℕ} (C : PublishedCompactSupport k p)
    (ell : CoefficientPrime p) (x : N × N.subgroupOf B) :
    eulerTrace C (geometry N B D) ell (fibreAction N B D)
      (VirtualDiagonalCentralizer.normalProductInclusion N B x) =
    eulerTrace C (geometry N B D) ell (normalAction N B D) x := by
  change (∑ i ∈ Finset.range (C.lastDegree (geometry N B D) ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation (geometry N B D) ell i).character
      (fibreAction N B D (VirtualDiagonalCentralizer.normalProductInclusion N B x))) =
    ∑ i ∈ Finset.range (C.lastDegree (geometry N B D) ell + 1),
      (-1 : ℂ)^i * (C.automorphismRepresentation (geometry N B D) ell i).character
        (normalAction N B D x)
  rw [original_normal_restriction]

section Original
variable [Finite A] (H : Subgroup A) (E : Subgroup (A ⧸ N))
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (D3 : SchemeData k (actualNormal N E) (actualLower N H E))
    {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (sign : ℕ) (hp : p.Prime) (hInt : IntegerTraceInput C)

local notation "NE" => actualNormal N E
local notation "HE" => actualLower N H E
local notation "chiE" => normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)
local notation "thetaE" => VirtualFiberProduct.pullbackIrr
  (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta

variable
    (hchi : ∀ a n, (normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)) (conjugationAction (actualNormal N E) a n) = (normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)) n)
    (htheta : ∀ h t, (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta) (conjugationAction (Subgroup.subgroupOf (actualNormal N E) (actualLower N H E)) h t) = (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta) t)
    (hfields : chi.field ≤ theta.field)
    (hDL : FiniteBimoduleContractionR8.contract
      (eulerTrace C (geometry (actualNormal N E) (actualLower N H E) D3) ell (normalAction (actualNormal N E) (actualLower N H E) D3))
      ((VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta) : _ → ℂ) = fun n => (-1 : ℂ)^sign * (normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)

/-- The precise primary Source is produced from the original scheme maps;
normal-only DL is transported to the constructed full finite action. -/
def originalSource : TrialityPrimaryFiniteLeviLocalR48.Source N H E chi theta
    (k := k) (p := p) where
  cohomology := C
  variety := geometry NE HE D3
  prime := ell
  action := fibreAction NE HE D3
  sign := sign
  char_prime := hp
  integerTrace := hInt
  upperInvariant := hchi
  lowerInvariant := htheta
  fields := hfields
  normalDL := by
    have he : (fun x => eulerTrace C (geometry NE HE D3) ell (fibreAction NE HE D3)
      (VirtualDiagonalCentralizer.normalProductInclusion NE HE x)) =
        eulerTrace C (geometry NE HE D3) ell (normalAction NE HE D3) := by
      funext x
      exact original_normal_trace NE HE D3 C ell x
    rw [he]
    exact hDL
  brauer := hBrauer

include D3 C ell sign hp hInt hchi htheta hfields hDL hBrauer in
theorem original_primary_pair_from_scheme_maps
    [IsCyclic (A ⧸ N)] [IsAlgClosed k] [CharP k p] (hcover : N ⊔ H = ⊤) :
    TrialityFiniteLeviOriginalLocalR48.LocalConclusion N H E hcover chi theta := by
  exact TrialityPrimaryFiniteLeviLocalR48.original_primary_pair_from_compact_support
    N H E hcover chi theta
    (originalSource N H E chi theta D3 C ell sign hp hInt hchi htheta hfields hDL hBrauer)
end Original

#check SchemeData
#check original_normal_restriction
#check original_normal_trace
#check originalSource
#check original_primary_pair_from_scheme_maps
end Feit.TrialityOriginalPrimarySchemeSourceR50
