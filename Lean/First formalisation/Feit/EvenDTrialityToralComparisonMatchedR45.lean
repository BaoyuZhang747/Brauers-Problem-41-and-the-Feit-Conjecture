import Feit.EvenDTrialityToralRawMatchedR44
import Feit.ProperLeviFrobeniusComparisonR35

/-! Original toral normal-source comparison connected to the actual raw
matched construction. The normal S x T action is the one on the retained
raw skew inverse image. The same compact-support theory and an actual
normal-equivariant projection context compare its normal contraction with
the ordinary DL operator. The BDR shift and ordinary rational-series sign
are combined; no total signed chi contraction is assumed.

The raw-to-quotient/constant-to-varying identification is explicitly inside
hRawNormalBDR, in the precise normal-only published scope. It is not supplied
by Borel independence or by the projection context alone. In particular this
source neither equates the raw inverse image with its quotient variety nor
cites a full-actor comparison. Exact original source models, eta/chi and
the context must remain the same as in the manuscript's toral branch. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators IsMulCommutative
namespace Feit.EvenDTrialityToralComparisonMatchedR45
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 EvenDOriginalRawActorR44
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G U : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) [Mono i] [Mono i.hom.hom]
  {B : Type} [Group B] (H : Subgroup B) [H.Normal] (a : B)
  (K : H →* Aut G) (sU : H → Aut U)
  (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a) = r+1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom)

local notation "inc" => productMap i (r+1)
local notation "Phi" => skewEnd G (K (powerElement H a)) psi (r+1)
local notation "c" => CategoricalSkewAmbientActionR8.ambientAction G H a K r horder hgen
local notation "hpres" => CategoricalSkewRadicalActionR8.ambient_normalizes i H a K sU hsU r horder hgen

variable {S : Type} [Group S] (T : Subgroup S) [IsMulCommutative T]
  (phiS : B →* MulAut S) (phiT : B →* MulAut T)
  (eS : S →* (base k ⟶ G.X)) (eT : T →* (base k ⟶ G.X))
  (hKS : ∀ (h : H) n, eS n ≫ (K h).hom.hom.hom = eS (phiS h n))
  (hKT : ∀ (h : H) t, eT t ≫ (K h).hom.hom.hom = eT (phiT h t))
  (haS : ∀ n, eS n ≫ psi.hom.hom = eS (phiS a n))
  (haT : ∀ t, eT t ≫ psi.hom.hom = eT (phiT a t))
  (F : End G)
  (hFS : ∀ n, eS n ≫ F.hom.hom = eS n)
  (hFT : ∀ t, eT t ≫ F.hom.hom = eT t)
  (hpower : (psi^(r+1) : End G) = F ≫ (K (powerElement H a)).hom)
  (v : T →* Aut U)
  (hv : ∀ t, Normalizes k (i := i) (eT t) (v t).hom)

local notation "eST" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eS
local notation "eTT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eT
local notation "cU" => radicalAction k i H a K sU hsU r horder hgen
local notation "hcU" => radical_square k i H a K sU hsU r horder hgen
local notation "hcF" => CategoricalSkewAmbientCommutationR8.ambient_commutes G H a K r horder hgen psi hpsi
local notation "hcovS" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eS phiS H a K horder hgen hKS haS
local notation "hcovT" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eT phiT H a K horder hgen hKT haT
local notation "hfixS" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H a K r psi eS F hFS hpower
local notation "hfixT" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H a K r psi eT F hFT hpower

local notation "rho" => EvenDOriginalRawActorR44.action k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT F hFS hFT hpower v hv
local notation "normal" => F4RawLangActionR35.normalAction k inc Phi eST eTT (torusRadicalAction k a r phiT v) (torus_tuple_normalizes k i a r psi phiT eT haT v hv) hfixS hfixT

variable [Finite S] [Finite T] [Finite B]
  (hft : LocallyOfFiniteType
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hqc : QuasiCompact
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hdiag : IsClosedImmersion (pullback.diagonal
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom))

local notation "X" => EvenDRawTorusGeometryR44.geometry k inc Phi hft hqc hdiag

variable {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
  (eta : T →* ℂˣ) (heta : ∀ b : B, ∀ t : T, eta (phiT b t) = eta t)


open EvenDTrialityA2FieldsR44 (line line_apply)
local notation "et" => line eta
include heta in
private theorem line_invariant (z : B) (t : T) : et (phiT z t) = et t := by
  simp only [line_apply, heta]
local notation "heti" => line_invariant T phiT eta heta

local instance torusFintype : Fintype T := Fintype.ofFinite _

include hsU horder hgen hpsi hKS hKT haS haT heta in
/-- The precise normal BDR and ordinary DL inputs derive the signed raw
contraction and hence the original toral matched pair. -/
theorem exists_original_matched_from_normal_comparison
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hab : ∀ z t, (phiT z t : S)=phiS z t)
    (hT : T≠⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, phiS z∈(MulAut.conj : S →* MulAut S).range → z=1)
    (chi : Irr S)
    (D : CompactSupportEquivariantContextR9.Input k (S × T))
    (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (dShift rankSign : ℕ)
    (hRawNormalBDR :
      FiniteBimoduleContractionR8.contract (eulerTrace C X ell normal) (et : T → ℂ)=
        fun n => (-1 : ℂ)^dShift * FiniteBimoduleContractionR8.contract
          (eulerTrace C D.source ell D.sourceAction) (et : T → ℂ) n)
    (hOrdinaryDL :
      FiniteBimoduleContractionR8.contract (eulerTrace C D.target ell D.targetAction)
        (et : T → ℂ)=fun n => (R (et).realization.closureCharacter n : ℂ))
    (hSameSeries : ∀ n, (R (et).realization.closureCharacter n : ℂ)=
      (-1 : ℂ)^rankSign * chi n)
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage (EvenDOriginalAmbientFibreR44.normal phiS)).map
          (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv phiS).symm).toMonoidHom),
      P.pair.alpha.field=(et).field := by
  have hcompare := ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
    hp C hSupport hIso ell X normal (MonoidHom.id (S × T)) D R
    ({et} : Set (Irr T)) dShift
    (by intro theta htheta; have heq : theta=et := htheta; subst theta; exact hRawNormalBDR)
    (by intro theta htheta; have heq : theta=et := htheta; subst theta; exact hOrdinaryDL)
    et (by rfl)
  let epsilon : ℤ := (-1)^(dShift+rankSign)
  have hepsilon : epsilon*epsilon=1 := by
    dsimp [epsilon]
    rw [← mul_pow]
    norm_num
  have hraw (n : S) : (Nat.card T : ℂ)⁻¹ * ∑ t : T, et t *
      eulerTrace C X ell normal (n,t)=(epsilon : ℂ)*chi n := by
    have h := congrFun hcompare n
    change FiniteBimoduleContractionR8.contract
      (eulerTrace C X ell normal) (et : T → ℂ) n = _ at h
    rw [hSameSeries] at h
    have hsign : (epsilon : ℂ)=(-1 : ℂ)^dShift * (-1 : ℂ)^rankSign := by
      simp only [epsilon,pow_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [hsign]
    simpa only [FiniteBimoduleContractionR8.contract,mul_assoc,mul_comm]
      using h
  exact EvenDTrialityToralRawMatchedR44.exists_toral_original_matched
    k i H a K sU hsU r horder hgen psi hpsi T phiS phiT eS eT hKS hKT haS haT
    F hFS hFT hpower v hv hft hqc hdiag C ell eta heta hp hInt hab hT hcentre
    houter chi epsilon hepsilon hraw hBrauer

end Feit.EvenDTrialityToralComparisonMatchedR45
