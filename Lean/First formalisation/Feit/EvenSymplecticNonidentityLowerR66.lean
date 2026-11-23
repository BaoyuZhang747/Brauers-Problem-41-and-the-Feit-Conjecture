import Feit.EvenSymplecticNonidentityGeneratorR66
import Feit.SignedGaloisOperatorFieldR7

/-! Original nonidentity Type C lower-character join for the SAME GIVEN chi.
The accepted generator supplies every selected exponent and corrected witness.
The additional uniform inputs are the actual signed ordinary DL bijection,
coefficient covariance, compatible pair-actor covariance and literal restriction
of that actor to the SAME rational Levi. These inputs require the precise
original source152[86] interpretation; an arbitrary operator is not such an
interpretation. They do not supply a selected beta, its field or its fixation.

The one chosen beta has the signed DL equality, uniqueness, field containment
and fixation by the SAME returned lower b. All generator, norm, conjugator,
order, separation and full-actor witnesses are preserved. Actual scheme action,
normal trace comparison, properness and the final matched relation remain
separate. No original dictionary inhabitant or whole-family result is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenSymplecticNonidentityLowerR66
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7

/-- The unique original signed lower character for GIVEN chi, with its field
and corrected-generator invariance derived on the same selected witnesses. -/
theorem original_given_lower
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type*} [Group G]
    {X T D Q Qstar : Type} [Group T] [Group D] [Group Q] [Group Qstar]
    [MulAction (MulAut (symplecticGroup K n)) X]
    (x : X) (M : Subgroup (symplecticGroup K n))
    (lower : MulAction.stabilizer (MulAut (symplecticGroup K n)) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T) (hs : s≠1)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr (symplecticGroup K n)))
    (rationalSeries : T → Set (Irr M))
    (phiStar : MulAut T) (chi : Irr (symplecticGroup K n))
    (hchi : chi∈globalSeries s)
    (hfieldCovariance : ∀ k t psi, psi∈globalSeries t ↔
      Irr.automorphism (fieldGenerator K n ^ k) psi∈globalSeries ((phiStar^k) t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : ∀ k, dualLevi ((fieldGenerator K n ^ k) • x)=
      (dualLevi x).map (phiStar^k).toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ v : symplecticGroup K n, a=MulAut.conj v • b)
    (dualAction : MulAction.stabilizer (MulAut (symplecticGroup K n)) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := symplecticGroup K n) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ v : primalNormalizer (S := symplecticGroup K n) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q v)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (v : symplecticGroup K n),v.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := symplecticGroup K n) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : symplecticGroup K n)∈
        MulAction.stabilizer (MulAut (symplecticGroup K n)) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : symplecticGroup K n),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (frob : MulAut G) (e : symplecticGroup K n →* G)
    (he : Function.Injective e)
    (hfixed : ∀ g : G, (frob^f) g=g ↔ ∃ v : symplecticGroup K n, e v=g)
    (hphi : ∀ v : symplecticGroup K n, e (fieldGenerator K n v)=frob (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : symplecticGroup K n, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ k (y : symplecticGroup K n),
      primalLevi ((MulAut.conj y*fieldGenerator K n ^ k) • x)=
        (primalLevi x).map (MulAut.conj (e y)*frob^k).toMonoidHom)
    (hFstable : (primalLevi x).map (frob^f).toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) (frob^f) hFstable v))
    (hLangRoot : ∀ k, 0<k → Function.Surjective (fun v : G => v⁻¹*(frob^k) v))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (symplecticGroup K n → cyclotomicClosure)) (rankSign : ℕ)
    (hSigned : ∀ eta : Irr (symplecticGroup K n), eta∈globalSeries s →
      ∃! beta : Irr M, beta∈rationalSeries s ∧
        ∀ g, eta g=((-1 : cyclotomicClosure)^rankSign * R beta.closureValue g : ℂ))
    (hGalois : ∀ beta : Irr M, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : symplecticGroup K n),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hDLCovariance : ∀ z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      (∀ eta, eta∈rationalSeries s ↔ Irr.automorphism (lower z) eta∈rationalSeries s) →
      ∀ beta : Irr M, beta∈rationalSeries s → ∀ g : symplecticGroup K n,
        R (Irr.automorphism (lower z) beta).closureValue g=
          R beta.closureValue (z.val.symm g))
    (hRestriction : ∀ (z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x) (m : M),
      (lower z m : symplecticGroup K n)=z.val m) :
    let a := fieldGenerator K n
    let d := orderOf a / Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    let r := Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    0<d ∧ d*r=f ∧
    ∃ y : symplecticGroup K n,
      MulAut.conj y*a^d∈pairStabilizer x lower (rationalSeries s) ∧
    ∃ (l : M) (u : symplecticGroup K n),
      MulAut.conj ((l : symplecticGroup K n)*y)*a^d∈pairStabilizer x lower (rationalSeries s) ∧
      orderedNorm (frob^d) (e (l : symplecticGroup K n)*e y) r=1 ∧
      (element G (e (l : symplecticGroup K n)*e y) (frob^d))^r=element G 1 (frob^f) ∧
      u*((a^d) u)⁻¹=(l : symplecticGroup K n)*y ∧
      MulAut.conj u*a^d*(MulAut.conj u)⁻¹=MulAut.conj ((l : symplecticGroup K n)*y)*a^d ∧
      orderOf (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)=r ∧
      Irr.automorphism (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) chi=chi ∧
      ∃ b : MulAut M,
        (∀ m : M, (b m : symplecticGroup K n)=
          (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) m) ∧
        (∀ z : Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d),
          z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1) ∧
        ((MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ⊔
          Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)=
            automorphisms chi) ∧
        ∃ beta : Irr M, beta∈rationalSeries s ∧
          (∀ g, chi g=((-1 : cyclotomicClosure)^rankSign * R beta.closureValue g : ℂ)) ∧
          (∀ eta : Irr M, eta∈rationalSeries s →
            (∀ g, chi g=((-1 : cyclotomicClosure)^rankSign * R eta.closureValue g : ℂ)) →
              eta=beta) ∧
          chi.field≤beta.field ∧ Irr.automorphism b beta=beta := by
  classical
  intro a d r
  obtain ⟨hdpos,hdr,y,hy,l,u,hpair,hnorm,hpower,hu,hconj,horder,hchiFixed,
      b,hb,houter,hfull⟩ :=
    original_given_corrected_generator K n f hn hf hcard hFieldOrder hAut hOuter
      x M lower dualLevi i s hs hcentral globalSeries rationalSeries phiStar chi hchi
      hfieldCovariance hpartition hdual hclasses dualAction hdualNormalizer
      hglobalCovariance hcovariance Fstar hrational q hq qstar duality hrepresentative
      hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty hLowerPartition
      frob e he hfixed hphi primalLevi hLevi hLeviAction hFstable hLangLevi hLangRoot
  obtain ⟨hc,hseries⟩ :=
    (mem_pair_iff x lower (rationalSeries s)
      (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)).mp hpair
  let z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x :=
    ⟨MulAut.conj ((l : symplecticGroup K n)*y)*a^d,hc⟩
  have hbl : b=lower z := by
    apply MulEquiv.ext
    intro m
    apply Subtype.ext
    exact (hb m).trans (hRestriction z m).symm
  obtain ⟨beta,hbeta,hunique⟩ := hSigned chi hchi
  have hfield : chi.field≤beta.field :=
    SignedGaloisOperatorFieldR7.field_le R chi beta rankSign hbeta.2
      (hGalois beta hbeta.1)
  have hbetaFixed : Irr.automorphism (lower z) beta=beta := by
    apply hunique _
    refine ⟨(hseries beta).mp hbeta.1, ?_⟩
    intro g
    have hchiAt : chi (z.val.symm g)=chi g := by
      simpa only [Irr.automorphism_apply] using
        congrArg (fun eta : Irr (symplecticGroup K n) => eta g) hchiFixed
    calc
      chi g = chi (z.val.symm g) := hchiAt.symm
      _ = ((-1 : cyclotomicClosure)^rankSign *
          R beta.closureValue (z.val.symm g) : ℂ) := hbeta.2 _
      _ = ((-1 : cyclotomicClosure)^rankSign *
          R (Irr.automorphism (lower z) beta).closureValue g : ℂ) := by
        rw [hDLCovariance z hseries beta hbeta.1]
  refine ⟨hdpos,hdr,y,hy,l,u,hpair,hnorm,hpower,hu,hconj,horder,hchiFixed,
    b,hb,houter,hfull,beta,hbeta.1,hbeta.2,?_,hfield,?_⟩
  · intro eta heta heq
    exact hunique eta ⟨heta,heq⟩
  · rw [hbl]
    exact hbetaFixed

end Feit.EvenSymplecticNonidentityLowerR66
