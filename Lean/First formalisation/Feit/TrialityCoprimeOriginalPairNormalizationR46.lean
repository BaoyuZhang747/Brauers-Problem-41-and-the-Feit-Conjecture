import Feit.TrialityCoprimeOriginalPairSeedR45
import Feit.TrialityCoprimeOriginalNormalizedWordR45
import Feit.E6O7PositiveLeviImageR45

/-! Original triality T1 data supply the three premises of the retained
T2 norm/Lang normalization. The pair is the literal algebraic-Levi and
whole rational-series stabilizer; initial membership, inner Levi membership
and normal intersection are proved from actual squares, dual conjugacy
and the faithful dual normalizer quotient. No corrected word, norm-one,
P-membership or normal-intersection conclusion is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityCoprimeOriginalPairNormalizationR46
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open FiniteModelFixedActionR12 CyclicAutomorphismAmbient LangNormCarrier
open E6O7AlgebraicSeriesPairR45 TrialityCoprimeOriginalPairSeedR45

variable (K k : Type) [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  (sigma F : End G) (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)

variable {X : Type} [MulAction (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=
    pointEnd k (representative a) n.val)

local notation "f" => fixedMap k (D.inclusion x) FL F hFL
local notation "lower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper

variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)
  (t : TD)
local notation "P" => pairStabilizer x lower (series t)

include himage hcov hrational hupper in
/-- Same original pair, same rational correction and same norm/Lang witness. -/
theorem exists_original_pair_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
    (tauL : End (D.group x)) (y0 : fixedPoints k F)
    (hrep : representative (⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl (f b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤ →* Q)
    (hq : q.ker=(f).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (haorder : orderOf (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m) :
    ∃ (b : fixedPoints k FL) (h : fixedPoints k F) (w : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)),
      w=(⟨f b*y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) ∧
      w∈P ∧ w^m=1 ∧ orderOf w=m ∧
      QuotientGroup.mk' (normal (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) w=generator (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ∧
      (innerEnd k (D.group x) b.val*tauL)^m=FL ∧
      (innerEnd k G (pointMap k (D.inclusion x) b.val*y0.val)*sigma)^m=F ∧
      twistedProduct (pointEnd k sigma) (pointMap k (D.inclusion x) b.val*y0.val) m=1 ∧
      h.val⁻¹*pointEnd k sigma h.val=pointMap k (D.inclusion x) b.val*y0.val ∧
      (GroupSchemeImageNormalizerR8.innerHom k G h.val).symm.conj sigma=
        innerEnd k G (pointMap k (D.inclusion x) b.val*y0.val)*sigma := by
  letI : IsDominant tauL.hom.hom.left := hTauDominant
  letI : IsReduced (D.group x).X.left := hLeviReduced
  have hdominant : (tauL ≫ D.inclusion x).hom.hom.left.ker=
      (D.inclusion x).hom.hom.left.ker :=
    E6O7PositiveLeviImageR45.positive_source_image k tauL (D.inclusion x)
  have hword : (⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈P :=
    initial_word_in_pair k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 sigma tauL hrep hsquare hdominant z hz hdual
  have hnormal : ∀ n : fixedPoints k F,
      (SemidirectProduct.inl n : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈P → n∈(f).range := by
    intro n hn
    exact normal_pair_in_fixed_image k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper
      series t q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport n hn
  have hlevi : ∀ b : fixedPoints k FL,
      (SemidirectProduct.inl (f b) : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈P :=
    levi_points_in_pair k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper
      (series t) hinner
  exact TrialityCoprimeOriginalNormalizedWordR45.exists_original_corrected_word
    K k (D.group x) G hLang (D.inclusion x) tauL FL sigma F hDomainL hDomainG
      m hroot y0 hsquare hFL P hword hnormal hlevi haorder

end Feit.TrialityCoprimeOriginalPairNormalizationR46
