import Feit.EvenDOriginalFibreRestrictionR43
import Feit.E6ProperLeviConstructedFiberMatchedR43
import Feit.EvenDTrialityGeometricSubgroupR43

/-! The one-graph geometric character is constructed on the exact preimage
inside the common triality fibre. The R41 canonical skew Lang geometry and
its full scheme action are used directly, then transported by the proved
original-group-preserving fibre isomorphism. Its normal trace is identified
with the original two-sided action on the same scheme, with the same n,m.

The original scheme/radical/quotient maps, covariance, power and inner-action
dictionaries, and normal cohomological comparison remain explicit geometric
premises. The comparison is an internal manuscript obligation, not a new
cited final conclusion. No coefficient-one character, full-fibre action,
replacement faithful actor, or SL-specific matrix realization is input.
-/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDConstructedPreimageGeometryR44
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open EvenDOriginalFibreRestrictionR43 EvenDTrialityCommonFibreR43

variable (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
  {A : Type} [Group A] [Finite A] (N Hfull : Subgroup A) [N.Normal]
  (Actor : Subgroup (A ⧸ N))
variable (H : Subgroup (lowerActor N Hfull Actor)) [H.Normal] (a : (lowerActor N Hfull Actor)) (K : H →* Aut G) (sU : H → Aut U)
  (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom)
local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G (K (powerElement H a)) psi (r + 1)
variable (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫
    skewEnd G (K (powerElement H a)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred
  hQuotient hOrbit Q T Phi step hstep
variable (eta : N →* (base k ⟶ G.X)) (F : End G)
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement H a)).hom)
  (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom =
    eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) h n))
  (ha : ∀ n, eta n ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) a n))
  (hNH : N.subgroupOf (lowerActor N Hfull Actor) ≤ H)
  (hiInner : ∀ m : (N ⊓ (lowerActor N Hfull Actor) : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N (lowerActor N Hfull Actor) H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m)))
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N (lowerActor N Hfull Actor) H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha (lowerActor N Hfull Actor) le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N (lowerActor N Hfull Actor) H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner
local notation "D" => preimageActor N Hfull Actor
local notation "hD" => normal_le_preimageActor N Hfull Actor
local notation "fullAct" => transportAction N Hfull Actor act

/-- The actual normal action on the constructed scheme, transported into
the common fibre. The lower normal coordinate is the SAME original m. -/
theorem normal_action_original (n : N) (m : N.subgroupOf Hfull) :
    fullAct (intoSubgroup N Hfull D hD (n,m)) =
      normalAct (n, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm m)) := by
  rw [normal_action]
  have hprod : VirtualDiagonalCentralizer.normalProductInclusion N (lowerActor N Hfull Actor)
      (n, (lowerNormalEquiv N Hfull Actor).symm m) =
      OddDualityFiberGeometryR2.normalInclusion N (lowerActor N Hfull Actor)
        (n, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm m)) := by
    apply Subtype.ext
    rfl
  rw [hprod]
  exact ProperLeviRegularFiberActionR41.normal_restriction k i N (lowerActor N Hfull Actor) H a K sU hsU
    r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha
    hNH hiInner (lowerActor N Hfull Actor) le_rfl (n, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm m))

include hK hNH hiInner in
/-- Construct v_i on the actual common-fibre subgroup from the original
normal-only comparison. Its field and coefficient are proved outputs. -/
theorem exists_geometric_character
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)
    (chi : Irr N) (theta : Irr (N.subgroupOf Hfull)) (s : ℕ)
    (hComparison : FiniteBimoduleContractionR8.contract
      (fun x : N × N.subgroupOf Hfull => eulerTrace C X ell normalAct
        (x.1, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm x.2)))
      (theta : _ → ℂ) = fun n => (-1 : ℂ)^s * chi n) :
    ∃ v : VirtualCharacter D,
      (∀ d, VirtualCharacter.character v d ∈ theta.field) ∧
      characterInnerProduct
        (fun x : N × N.subgroupOf Hfull => VirtualCharacter.character v
          (intoSubgroup N Hfull D hD x))
        (fun x => chi x.1 * star (theta x.2)) = 1 := by
  let v : VirtualCharacter D := ((-1 : ℤ)^s) • F4EqualCohomologyR35.omega C X ell fullAct
  have hvalues (d : D) : VirtualCharacter.character v d =
      (-1 : ℂ)^s * eulerTrace C X ell fullAct d := by
    simp only [v, VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, F4EqualCohomologyR35.omega_values]
  have htrace (x : N × N.subgroupOf Hfull) :
      eulerTrace C X ell fullAct (intoSubgroup N Hfull D hD x) =
      eulerTrace C X ell normalAct
        (x.1, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm x.2)) := by
    exact congrArg (fun f : Aut (X).obj => eulerTrace C X ell (MonoidHom.id _) f)
      (normal_action_original k i N Hfull Actor H a K sU hsU r horder hgen psi hpsi
        j hi hft hqc haff hQuotient Q T step hstep hImage eta F hF hpower hK ha hNH hiInner x.1 x.2)
  refine ⟨v, ?_, ?_⟩
  · intro d
    rw [hvalues]
    obtain ⟨z, hz⟩ := hInt inferInstance hp inferInstance X ell D fullAct d
    rw [hz]
    exact theta.field.mul_mem (theta.field.pow_mem (theta.field.neg_mem theta.field.one_mem) s)
      (theta.field.intCast_mem z)
  · letI : Fintype (N × N.subgroupOf Hfull) := Fintype.ofFinite _
    rw [characterInnerProduct_comm]
    simp only [hvalues, htrace]
    rw [characterInnerProduct_const_mul_right,
      ← FiniteBimoduleContractionR8.pairing_conjugate, hComparison]
    have hs : (fun n : N => (-1 : ℂ)^s * chi n) =
        VirtualCharacter.character (Finsupp.single chi ((-1 : ℤ)^s)) := by
      rw [VirtualCharacter.character_single]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hs, VirtualCharacter.coefficient_eq_pairing]
    simp only [Finsupp.single_eq_same, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← mul_pow]
    norm_num

end Feit.EvenDConstructedPreimageGeometryR44
