import Feit.EvenDOriginalSameQuotientInnerR50
import Feit.EvenDOriginalSeriesRootR49

/-! Same-character D3–D5 assembly. The actual ambient character selects y
internally. Its SAME primal algebraic-Levi action square constructs tau,
while F-stability constructs FM. The SAME full quotient supplies the exact
inner stabilizer through the new restriction lemma. Retained norm/Lang
correction then returns the rational root, its original order/outer action,
and actual lower automorphism. No y, pair membership, inner kernel outcome,
selected Levi restriction or corrected actor is a premise. Actual rational
fixed-point/Levi/duality/Lang source applications remain explicit; the
whole even-D promotion is held, and root-word case coverage is separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCharacterRootR50
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7

/-- Literal restriction of a map preserving the same algebraic Levi. -/
def leviRestriction {G : Type*} [Group G] (L : Subgroup G) (a : MulAut G)
    (h : L.map a.toMonoidHom=L) : MulAut L :=
  (a.subgroupMap L).trans (MulEquiv.subgroupCongr h)

theorem leviRestriction_apply {G : Type*} [Group G] (L : Subgroup G)
    (a : MulAut G) (h : L.map a.toMonoidHom=L) (v : L) :
    (leviRestriction L a h v : G)=a v := rfl

theorem exists_original_character_root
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
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1) :
    ∃ y : S, MulAut.conj y*phi∈pairStabilizer x lower (rationalSeries s) ∧
      ∃ (l : M) (u : S),
      MulAut.conj ((l : S)*y)*phi∈pairStabilizer x lower (rationalSeries s) ∧
      orderedNorm f (e (l : S)*e y) r=1 ∧
      F (e (l : S))=e (l : S) ∧
      (element G (e (l : S)*e y) f)^r=element G 1 F ∧
      u*(phi u)⁻¹=(l : S)*y ∧
      MulAut.conj u*phi*(MulAut.conj u)⁻¹=MulAut.conj ((l : S)*y)*phi ∧
      orderOf (MulAut.conj ((l : S)*y)*phi)=orderOf phi ∧
      ∃ b : MulAut M,
        (∀ m : M, (b m : S)=(MulAut.conj ((l : S)*y)*phi) m) ∧
        (∀ z : Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi),
          z.val∈(MulAut.conj : S →* MulAut S).range → z=1) ∧
        ((MulAut.conj : S →* MulAut S).range ⊔
          Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi) =
          (MulAut.conj : S →* MulAut S).range ⊔ Subgroup.zpowers phi) ∧
        ∀ chi : Irr S,
          Irr.automorphism (MulAut.conj ((l : S)*y)*phi) chi =
            Irr.automorphism phi chi := by
  obtain ⟨y,hy⟩ := EvenDOriginalCharacterPairLiftR50.exists_original_character_pair_lift
    x M lower dualLevi i s hcentral globalSeries rationalSeries phi phiStar chi
    hchi hchiFixed hfieldCovariance hpartition hdual hclasses dualAction
    hdualNormalizer hglobalCovariance hcovariance Fstar hrational q hq
    qstar duality hrepresentative
  have hinner := EvenDOriginalSameQuotientInnerR50.original_same_quotient_inner
    x M lower (dualLevi x) i s hcentral rationalSeries hLeviInner hLowerInner
    dualAction hcovariance Fstar hrational q hqker qstar hqstar hqstarKer
    duality hrepresentative hnonempty hLowerPartition
  have hyLabel := ((mem_pair_iff x lower (rationalSeries s) _).mp hy).1
  have hmap : (primalLevi x).map (MulAut.conj (e y)*f).toMonoidHom=primalLevi x := by
    have hh := hLeviAction y
    rw [MulAction.mem_stabilizer_iff.mp hyLabel] at hh
    exact hh.symm
  obtain ⟨l,u,hrest⟩ := EvenDOriginalSeriesRootR49.exists_original_series_root
    F f r hroot e he hfixed phi hphi M (primalLevi x) hLevi
    (pairStabilizer x lower (rationalSeries s)) hinner y hy
    (leviRestriction (primalLevi x) (MulAut.conj (e y)*f) hmap)
    (leviRestriction (primalLevi x) F hFstable)
    (leviRestriction_apply _ _ hmap) (leviRestriction_apply _ _ hFstable)
    hLangLevi hLangRoot houter
  refine ⟨y,hy,l,u,?_,hrest⟩
  have hm := EvenDOriginalInnerSeriesNormalizerR50.original_Levi_inner_mem
    x M lower (rationalSeries s) hLeviInner hLowerInner l
  have hmul := (pairStabilizer x lower (rationalSeries s)).mul_mem hm hy
  simpa only [map_mul,mul_assoc] using hmul

set_option pp.maxSteps 20000 in
#check leviRestriction
set_option pp.maxSteps 20000 in
#check leviRestriction_apply
set_option pp.maxSteps 20000 in
#check exists_original_character_root
end Feit.EvenDOriginalCharacterRootR50
