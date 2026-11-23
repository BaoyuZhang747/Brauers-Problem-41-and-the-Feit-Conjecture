import Feit.EvenDOriginalCharacterSelectedLeviR50
import Feit.EvenDOriginalOperatorGeometryR50

/-! SAME original-character conclusion from primitive normal geometry fixed
before beta selection. The sole change to the actual selected-Levi caller is
replacement of its beta-indexed Source factory by RawSource, varying SkewData
and universal ordinary/normal-radical operators on the original M-series.
The actual parent still selects y/l/u/beta and returns the same full actor and
literal original lower character. Case1 needs an M-stable radical, not a
sigma-stable parabolic. Original geometry and Case2 remain separate gates. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCharacterOperatorLeviR50
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open SelectorStabilizerGeometryR2 EvenDOriginalBranchEmbeddingR46
open EvenDOriginalCyclicLeviActorR50 EvenDOriginalCharacterRootR50

local instance {S : Type} [Group S] [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
local instance {S : Type} [Group S] [Finite S] (sigma : MulAut S) :
    Finite (S ⋊[(Subgroup.zpowers sigma).subtype] Subgroup.zpowers sigma) :=
  Finite.of_equiv (S × Subgroup.zpowers sigma) SemidirectProduct.equivProd.symm

theorem original_character_operator_Levi
    {G : Type*} [Group G]
    {S X T D Q Qstar : Type} [Group S] [Finite S] [Group T] [Group D]
    [Group Q] [Group Qstar] [MulAction (MulAut S) X]
    (x : X) (M : Subgroup S)
    (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr S)) (rationalSeries : T → Set (Irr M))
    (phi : MulAut S) (phiStar : MulAut T) (chi : Irr S)
    (hchi : chi∈globalSeries s) (hchiFixed : Irr.automorphism phi chi=chi)
    (hfieldCovariance : ∀ t psi, psi∈globalSeries t ↔
      Irr.automorphism phi psi∈globalSeries (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b)
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut S) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := S) x →* Q) (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := S) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : S)∈MulAction.stabilizer (MulAut S) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : S),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ g : G, F g=g ↔ ∃ v : S, e v=g)
    (hphi : ∀ v : S, e (phi v)=f (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : S, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ y : S,
      primalLevi ((MulAut.conj y*phi) • x)=
        (primalLevi x).map (MulAut.conj (e y)*f).toMonoidHom)
    (hFstable : (primalLevi x).map F.toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) F hFstable v))
    (hLangRoot : Function.Surjective (fun v : G => v⁻¹*f v))
    (houter : ∀ z : Subgroup.zpowers phi,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1)
    (hLower : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ m : M, (lower a m : S)=a.val m)
    {O : Type} [Group O] (rho : O →* MulAut S)
    (hNormalForm : ∀ a : MulAut S, ∃ n : S, ∃ o : O,
      a=MulAut.conj n*rho o)
    (hSelected : ((automorphisms chi).comap rho).map rho=Subgroup.zpowers phi)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta∈rationalSeries s ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ))
    (hDLCovariance : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ beta, beta∈rationalSeries s → ∀ n,
      R (Irr.domainConjugate (lower a) beta).closureValue n=
        R beta.closureValue (a.val n))
    (hGalois : ∀ beta, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n=tau (R beta.closureValue n))
    (geometry : ∀ (y : S) (l : M)
      (hp : MulAut.conj ((l : S)*y)*phi∈pairStabilizer x lower (rationalSeries s)),
      orderedNorm f (e (l : S)*e y) r=1 →
      (element G (e (l : S)*e y) f)^r=element G 1 F →
      EvenDOriginalOperatorGeometryR50.Input
        (Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi)).subtype M
        (cyclicLower x M lower (rationalSeries s) _ hp)
        (cyclicLower_apply x M lower (rationalSeries s) _ hp hLower)
        (rationalSeries s) R)
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    ∃ beta : Irr M, beta∈rationalSeries s ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) ∧
      chi.field≤beta.field ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ eM : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(eM m).val,(eM m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (eM m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  apply EvenDOriginalCharacterSelectedLeviR50.original_character_selected_Levi
    x M lower dualLevi i s hcentral globalSeries rationalSeries phi phiStar chi
    hchi hchiFixed hfieldCovariance hpartition hdual hclasses dualAction
    hdualNormalizer hglobalCovariance hcovariance Fstar hrational q hq qstar duality
    hrepresentative hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty
    hLowerPartition F f r hroot e he hfixed hphi primalLevi hLevi hLeviAction
    hFstable hLangLevi hLangRoot houter hLower rho hNormalForm hSelected
    R sign hUnique hDLCovariance hGalois ?_ hproper hcentre hBrauer
  intro y l hp hnorm hpower beta hbeta hsigned
  exact Classical.choice (EvenDOriginalOperatorGeometryR50.source_for_selected
    (Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi)).subtype M
    (cyclicLower x M lower (rationalSeries s) _ hp)
    (cyclicLower_apply x M lower (rationalSeries s) _ hp hLower)
    (rationalSeries s) R (geometry y l hp hnorm hpower) chi beta hbeta sign hsigned)

set_option pp.maxSteps 20000 in
#check original_character_operator_Levi
end Feit.EvenDOriginalCharacterOperatorLeviR50
