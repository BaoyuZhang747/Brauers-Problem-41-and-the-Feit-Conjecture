import Feit.TrialityCoprimeOriginalPairSeedR45
import Feit.TrialityCoprimeOriginalPairCharacterR45
import Feit.E6O7PositiveLeviImageR45
import Feit.NormalizerCyclicQuotientR14
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! Original triality T1 group conclusions from the actual algebraic Levi/
rational-series pair. Initial word membership and the normal intersection
are derived by the original PairSeed source application, then the existing
cyclic quotient and supplement theorems supply A=SP and P/(P intersect S).
The same original lower image is identified with P intersect S. These are
not assumed normalizer/supplement/intersection/quotient outcomes. The exact
chosen-theta identification is the separate original PairCharacter theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalPairStructureR46
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  (a0 : MulAut (fixedPoints k F))

variable {X : Type} [MulAction (Ambient a0) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient a0 → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F a0 a n).val=pointEnd k (representative a) n.val)

local notation "f" => fixedMap k (D.inclusion x) FL F hFL
local notation "lower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper

variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient a0) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


variable (t : TD)
local notation "P" => pairStabilizer x lower (series t)
local notation "L" => Subgroup.map (SemidirectProduct.inl : fixedPoints k F →* Ambient a0) (MonoidHom.range f)

include himage hcov hrational hupper in
theorem original_pair_structure
    (y0 : fixedPoints k F) (sigma : End G) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut a0⟩ : Ambient a0)=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut a0⟩ : Ambient a0)∈MulAction.stabilizer (Ambient a0) x,
      dualOperator ⟨⟨y0,generatorAut a0⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl (f b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤ →* Q)
    (hq : q.ker=(f).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹) :
    normal a0 ⊔ P=⊤ ∧ P ⊓ normal a0=L ∧
      Nonempty (P ⧸ (normal a0).subgroupOf P ≃* Subgroup.zpowers a0) := by
  letI : IsDominant tauL.hom.hom.left := hTauDominant
  letI : IsReduced (D.group x).X.left := hLeviReduced
  have hword : (⟨y0,generatorAut a0⟩ : Ambient a0)∈P :=
    initial_word_in_pair k G F a0 D x representative himage FL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 sigma tauL hrep hsquare
      (E6O7PositiveLeviImageR45.positive_source_image k tauL (D.inclusion x)) z hz hdual
  have hgen : Subgroup.zpowers (QuotientGroup.mk' (normal a0)
      (⟨y0,generatorAut a0⟩ : Ambient a0))=⊤ := by
    have hg : QuotientGroup.mk' (normal a0) (⟨y0,generatorAut a0⟩ : Ambient a0)=
        generator a0 := (quotientEquiv a0).injective rfl
    rw [hg]
    exact top_unique (fun a _ => generator_spans a0 a)
  have hcarrier : NormalizerCyclicQuotientR14.carrier P
      (⟨y0,generatorAut a0⟩ : Ambient a0)=P :=
    sup_eq_left.mpr (Subgroup.zpowers_le.mpr hword)
  have hcover : normal a0 ⊔ P=⊤ := by
    have hh := NormalizerCyclicQuotientR14.ambient_cover (normal a0) P
      (⟨y0,generatorAut a0⟩ : Ambient a0) hgen
    rwa [hcarrier] at hh
  have hintersection : P ⊓ normal a0=L := by
    ext a
    constructor
    · rintro ⟨hp,hn⟩
      have ha : a=(SemidirectProduct.inl a.left : Ambient a0) := by
        apply SemidirectProduct.ext
        · rfl
        · exact hn
      have hp' : (SemidirectProduct.inl a.left : Ambient a0)∈P := ha ▸ hp
      have hl := normal_pair_in_fixed_image k G F a0 D x representative himage
        FL hFL hcomm hupper series t q hq iDual Lstar qstar hqstar
        quotientDual hfaithful hcentral htransport a.left hp'
      exact ⟨a.left,hl,ha.symm⟩
    · rintro ⟨n,⟨b,rfl⟩,rfl⟩
      exact ⟨levi_points_in_pair k G F a0 D x representative himage FL hFL hcomm hupper
        (series t) hinner b, SemidirectProduct.rightHom_inl _⟩
  exact ⟨hcover,hintersection,⟨(CoprimeMultiplicitySourceGeometryR2.quotientEquiv
    (normal a0) P hcover).trans (quotientEquiv a0)⟩⟩

include himage hcov hrational hupper in
/-- The manuscript T1 normalizer U is the SAME chosen-theta pair. Its
supplement, literal lower intersection and quotient are all conclusions. -/
theorem original_theta_pair_structure
    (y0 : fixedPoints k F) (sigma : End G) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut a0⟩ : Ambient a0)=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut a0⟩ : Ambient a0)∈MulAction.stabilizer (Ambient a0) x,
      dualOperator ⟨⟨y0,generatorAut a0⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl (f b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤ →* Q)
    (hq : q.ker=(f).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype P ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (sign : ℕ)
    (hchi : Irr.automorphism a0 chi=chi) (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient a0) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism (lower a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F a0 a.val).symm n)) :
    let U := ((SelectorStabilizerGeometryR2.automorphisms theta).comap lower).map
      (MulAction.stabilizer (Ambient a0) x).subtype
    normal a0 ⊔ U=⊤ ∧ U ⊓ normal a0=L ∧
      Nonempty (U ⧸ (normal a0).subgroupOf U ≃* Subgroup.zpowers a0) := by
  let U := ((SelectorStabilizerGeometryR2.automorphisms theta).comap lower).map
    (MulAction.stabilizer (Ambient a0) x).subtype
  change normal a0 ⊔ U=⊤ ∧ U ⊓ normal a0=L ∧
    Nonempty (U ⧸ (normal a0).subgroupOf U ≃* Subgroup.zpowers a0)
  have hpair : P=U :=
    TrialityCoprimeOriginalPairCharacterR45.original_theta_pair_equality
      k G F a0 D x representative himage FL hFL hcomm hupper
      series dualOperator hcov hpartition R chi theta t sign hchi htheta heq hunique hR
  have hstructure := original_pair_structure k G F a0 D x representative himage
    FL hFL hcomm hupper FD series dualOperator hcov hrational t y0 sigma tauL hrep hsquare
    hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
    quotientDual hfaithful hcentral htransport
  exact (congrArg (fun V : Subgroup (Ambient a0) =>
    normal a0 ⊔ V=⊤ ∧ V ⊓ normal a0=L ∧
      Nonempty (V ⧸ (normal a0).subgroupOf V ≃* Subgroup.zpowers a0)) hpair).mp hstructure

end Feit.TrialityOriginalPairStructureR46
