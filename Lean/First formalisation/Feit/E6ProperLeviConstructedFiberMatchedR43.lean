import Feit.E6ProperLeviSeriesMatchedR43
import Feit.ProperLeviRegularFiberActionR41
import Feit.ExceptionalProperLeviOriginalGeometryR34

/-! The E6 proper-Levi geometric join uses the constructed skew Lang
scheme and its constructed full fiber action. Only the normal two-sided
cohomology comparison is supplied by the original DL/BDR argument.
Full fiber equivariance and triviality of the full diagonal centralizer
are derived by the retained R41 scheme construction, before cohomology.
The same series, theta, original normal group and action image are retained.
This is conditional on the displayed original scheme/series dictionaries;
it does not settle the two excluded odd twisted anti-line routes. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviConstructedFiberMatchedR43
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2

variable (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (H : Subgroup B) [H.Normal] (a : B) (K : H →* Aut G) (sU : H → Aut U)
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
  (step : product U (r + 1) ⟶ J) (hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred
  hQuotient hOrbit Q T Phi step hstep
variable (eta : N →* (base k ⟶ G.X)) (F : End G)
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement H a)).hom)
  (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom = eta (SkewLeviFiberProduct.action N B h n))
  (ha : ∀ n, eta n ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N B a n))
  (hNH : N.subgroupOf B ≤ H)
  (hiInner : ∀ m : (N ⊓ B : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m)))
  (hCH : (VirtualDiagonalCentralizer.centralizer N).subgroupOf B ≤ H)
  (hzero : ∀ m : (VirtualDiagonalCentralizer.centralizer N ⊓ B : Subgroup A),
    K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer N) B H hCH m) = 1)
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N B H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha B le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N B H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

include hNH hiInner hCH hzero hK

/-- Original normal-only comparison and actual skew quotient data imply
the matched relation for the SAME original character and full actor image. -/
theorem exists_original_realization
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)
    (hcover : N ⊔ B = ⊤) (hproper : N ⊓ B < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ B)
    (chi : Irr N) (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (R : (N.subgroupOf B → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf B))) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf B), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (b : B) (theta : Irr (N.subgroupOf B)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf B) b) theta ∈ series)
    (hCovariance : ∀ (b : B) (theta : Irr (N.subgroupOf B)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf B) b) theta).closureValue n =
        R theta.closureValue (conjugationAction N b.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf B)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (hComparison : ∀ (theta : Irr (N.subgroupOf B)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x : N × N.subgroupOf B => eulerTrace C X ell normalAct
          (x.1, intersectionEquiv N B x.2)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr (N.subgroupOf B), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ D : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
        D.pair.alpha.field = theta.field := by
  have hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      act (VirtualDiagonalCentralizer.diagonalInclusion N B hC c) = 1 :=
    ProperLeviRegularFiberActionR41.diagonal_identity k i N B H a K sU hsU
      r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha
      hCH hzero B le_rfl hC
  have htrace : (fun x => eulerTrace C X ell act
        (VirtualDiagonalCentralizer.normalProductInclusion N B x)) =
      (fun x : N × N.subgroupOf B => eulerTrace C X ell normalAct
        (x.1, intersectionEquiv N B x.2)) := by
    funext x
    have hprod : VirtualDiagonalCentralizer.normalProductInclusion N B x =
        OddDualityFiberGeometryR2.normalInclusion N B (x.1, intersectionEquiv N B x.2) := by
      apply Subtype.ext
      rfl
    have he := ProperLeviRegularFiberActionR41.normal_restriction k i N B H a K sU hsU
      r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha
      hNH hiInner B le_rfl (x.1, intersectionEquiv N B x.2)
    rw [hprod]
    exact congrArg (fun f : Aut (X).obj => eulerTrace C X ell (MonoidHom.id _) f) he
  apply E6ProperLeviSeriesMatchedR43.exists_original_series_realization
    hp C hInt X ell N B hcover hproper hC act hdiag chi hinv R series s d
    hSigned hseries hCovariance hGalois
  · intro theta ht
    rw [htrace]
    exact hComparison theta ht
  · exact hBrauer

end Feit.E6ProperLeviConstructedFiberMatchedR43
