import Feit.EvenSymplecticNonidentitySchemeR66
import Feit.VirtualFiberProductTransport
import Feit.VirtualCentralizerTheorem

/-! SAME returned Type C beta on the literal normalized subgroup.
The complete Scheme telescope and all its original witnesses are retained.
Conjugation by the SAME u^-1 determines both coordinates, the lower character,
the series and the ordinary coefficient operator. No new Lang or beta choice,
selected trace premise, or normal-product comparison is supplied.
The actual universal DL/operator interpretation and full normal-product scheme
action are subsequent original-input joins. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
namespace Feit.EvenSymplecticNonidentityNormalizedR66
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct

private def transportOperator
    {S M Mprime : Type*} [Group S] [Group M] [Group Mprime]
    (eN : MulAut S) (eM : M ≃* Mprime)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)) :
    (Mprime → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure) where
  toFun f g := R (fun m => f (eM m)) (eN.symm g)
  map_add' f g := by
    funext v
    change R ((fun m => f (eM m)) + (fun m => g (eM m))) (eN.symm v) = _
    rewrite [map_add]
    rfl
  map_smul' c f := by
    funext v
    change R (c • (fun m => f (eM m))) (eN.symm v) = _
    rewrite [map_smul]
    rfl

private theorem pullback_cancel
    {M Mprime : Type*} [Group M] [Group Mprime]
    (eM : M ≃* Mprime) (theta : Irr M) :
    pullbackIrr eM (pullbackIrr eM.symm theta) = theta := by
  ext m
  simp only [pullbackIrr_apply, MulEquiv.symm_apply_apply]

private theorem transport_apply
    {S M Mprime : Type*} [Group S] [Group M] [Group Mprime]
    [Finite M] [Finite Mprime]
    (eN : MulAut S) (eM : M ≃* Mprime)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (theta : Irr M) (g : S) :
    transportOperator eN eM R (pullbackIrr eM.symm theta).closureValue g =
      R theta.closureValue (eN.symm g) := by
  change R (fun m => (pullbackIrr eM.symm theta).closureValue (eM m)) (eN.symm g) = _
  have h : (fun m => (pullbackIrr eM.symm theta).closureValue (eM m)) = theta.closureValue := by
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe, pullbackIrr_apply, MulEquiv.symm_apply_apply]
  rw [h]

set_option maxHeartbeats 400000 in
theorem original_given_normalized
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
      (lower z m : symplecticGroup K n)=z.val m)
    (n0 t : ℕ) (blockSize : Fin (t+1) → ℕ)
    (hblockPositive : ∀ j, 0 < blockSize j)
    (hrank : n = n0 + ∑ j, blockSize j)
    (hOrderAmbient : (Nat.card (symplecticGroup K n)).factorization 2 = f * n^2)
    (hOrderLevi : (Nat.card M).factorization 2 =
      f * (n0^2 + ∑ j, Nat.choose (blockSize j) 2))
    (k Kmodel : Type) [Field k] [IsAlgClosed k] [Field Kmodel] [Fintype Kmodel]
    [Algebra Kmodel k]
    (GA H : Grp (Over (Spec (CommRingCat.of k))))
    (iota : H ⟶ GA) [Mono iota.hom.hom]
    (Phi : End GA) (pointEquiv : G ≃* (base k ⟶ GA.X))
    (hPointFrob : ∀ g : G, pointEquiv (frob g) = pointEnd k Phi (pointEquiv g))
    (FH : End H) (hFHsquare : FH ≫ iota = iota ≫ Phi^f)
    (hDomainPhi : FiniteModelSteinbergR11.Domain Kmodel k GA Phi)
    (hDomainFH : FiniteModelSteinbergR11.Domain Kmodel k H FH)
    (eFixed : symplecticGroup K n ≃* fixedPoints k (Phi^f))
    (heFixed : ∀ v, (eFixed v).val = pointEquiv (e v))
    (eLevi : M ≃* fixedPoints k FH)
    (heLevi : ∀ m : M, pointMap k iota (eLevi m).val = pointEquiv (e (m : symplecticGroup K n)))
    (hSchemeRestriction : ∀ (j : ℕ) (z : symplecticGroup K n), 0<j →
      (MulAut.conj z * fieldGenerator K n^j) • x = x →
      ∃ tau : End H,
        tau ≫ iota = iota ≫ (innerEnd k GA (pointEquiv (e z)) * Phi^j)) :
    let a := fieldGenerator K n
    let d := orderOf a / Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    let r := Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    (Nat.card M).factorization 2 < (Nat.card (symplecticGroup K n)).factorization 2 ∧
    M < ⊤ ∧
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
          chi.field≤beta.field ∧ Irr.automorphism b beta=beta ∧
          let eta := pointEquiv.toMonoidHom.comp e
          let F := Phi^f
          let sigma := Phi^d
          let h := (eta u)⁻¹
          let Sigma := innerEnd k GA (eta ((l : symplecticGroup K n)*y)) * sigma
          ∃ (tau : End H)
            (hFh : pointEnd k F h = h)
            (hSigmaDomain : FiniteModelSteinbergR11.Domain Kmodel k GA Sigma)
            (hTauDomain : FiniteModelSteinbergR11.Domain Kmodel k H tau)
            (hSigmaReturn : Sigma^r = F) (hTauReturn : tau^r = FH),
            h⁻¹ * pointEnd k sigma h = eta ((l : symplecticGroup K n)*y) ∧
            sigma^r = F ∧
            tau ≫ iota = iota ≫ Sigma ∧
            tau ≫ conjugatedInclusion k iota h = conjugatedInclusion k iota h ≫ sigma ∧
            (∀ v, eFixed ((MulAut.conj ((l : symplecticGroup K n)*y)*a^d) v) =
              fixedAut k GA Kmodel Sigma F
                (commute_of_power k GA Sigma F r hSigmaReturn) hSigmaDomain (eFixed v)) ∧
            (∀ m, eLevi (b m) = fixedAut k H Kmodel tau FH
              (commute_of_power k H tau FH r hTauReturn) hTauDomain (eLevi m)) ∧
            let jFixed := conjugatedFixedMap k iota FH F hFHsquare h hFh
            let jS := eFixed.symm.toMonoidHom.comp (jFixed.comp eLevi.toMonoidHom)
            jS = (MulAut.conj u⁻¹).toMonoidHom.comp M.subtype ∧
            jS.range = M.map (MulAut.conj u⁻¹).toMonoidHom ∧
            (∀ m, jS (b m) = (a^d) (jS m)) ∧
            jS.range.map (a^d).toMonoidHom = jS.range ∧
             let eN : MulAut (symplecticGroup K n) := MulAut.conj u⁻¹
             let Mprime := M.map eN.toMonoidHom
             let eM : M ≃* Mprime := eN.subgroupMap M
             let bPrime : MulAut Mprime := MulAut.congr eM b
             let betaPrime := pullbackIrr eM.symm beta
             let Rprime := transportOperator eN eM R
             let seriesPrime : Set (Irr Mprime) :=
               (pullbackIrr eM.symm) '' rationalSeries s
             (∀ m, (eM m : symplecticGroup K n) = jS m) ∧
             (∀ m, (bPrime m : symplecticGroup K n) = (a^d) (m : symplecticGroup K n)) ∧
             (∀ m, eM (b m) = bPrime (eM m)) ∧
             (∀ m, betaPrime (eM m) = beta m) ∧
             betaPrime.field = beta.field ∧ chi.field ≤ betaPrime.field ∧
             Irr.automorphism bPrime betaPrime = betaPrime ∧
             pullbackIrr eN.symm chi = chi ∧
             betaPrime ∈ seriesPrime ∧
             (∀ thetaPrime : Irr Mprime, thetaPrime ∈ seriesPrime ↔
               pullbackIrr eM thetaPrime ∈ rationalSeries s) ∧
             (∀ (theta : Irr M) (g : symplecticGroup K n),
               Rprime (pullbackIrr eM.symm theta).closureValue g =
                 R theta.closureValue (eN.symm g)) ∧
             (∀ g, chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
               (Rprime betaPrime.closureValue g : ℂ)) ∧
             (∀ thetaPrime : Irr Mprime, thetaPrime ∈ seriesPrime →
               (∀ g, chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
                 (Rprime thetaPrime.closureValue g : ℂ)) → thetaPrime = betaPrime) := by
  intro a d r
  obtain ⟨hvaluation, hproper, hd, hdr, y, hy, l, u, hpair, hnorm, hpower,
    hu, hconj, horder, hchiFixed, b, hb, houter, hfull, beta, hbeta, hsign,
    huniq, hfield, hbetaFixed, hScheme⟩ :=
    EvenSymplecticNonidentitySchemeR66.original_given_scheme K n f hn hf hcard hFieldOrder hAut hOuter
      x M lower dualLevi i s hs hcentral globalSeries rationalSeries phiStar chi hchi
      hfieldCovariance hpartition hdual hclasses dualAction hdualNormalizer
      hglobalCovariance hcovariance Fstar hrational q hq qstar duality hrepresentative
      hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty hLowerPartition
      frob e he hfixed hphi primalLevi hLevi hLeviAction hFstable hLangLevi hLangRoot
      R rankSign hSigned hGalois hDLCovariance hRestriction
      n0 t blockSize hblockPositive hrank hOrderAmbient hOrderLevi
      k Kmodel GA H iota Phi pointEquiv hPointFrob FH hFHsquare hDomainPhi hDomainFH
      eFixed heFixed eLevi heLevi hSchemeRestriction
  refine ⟨hvaluation, hproper, hd, hdr, y, hy, l, u, hpair, hnorm, hpower,
    hu, hconj, horder, hchiFixed, b, hb, houter, hfull, beta, hbeta, hsign,
    huniq, hfield, hbetaFixed, ?_⟩
  intro eta F sigma h Sigma
  obtain ⟨tau, hFh, hSigmaDomain, hTauDomain, hSigmaReturn, hTauReturn,
    hLang, hRoot, htau, hConjugate, hUpper, hLower, hRest⟩ := hScheme
  refine ⟨tau, hFh, hSigmaDomain, hTauDomain, hSigmaReturn, hTauReturn,
    hLang, hRoot, htau, hConjugate, hUpper, hLower, ?_⟩
  intro jFixed jS
  obtain ⟨hJ, hRange, hAction, hStable⟩ := hRest
  refine ⟨hJ, hRange, hAction, hStable, ?_⟩
  intro eN Mprime eM bPrime betaPrime Rprime seriesPrime
  have heM : ∀ m : M, (eM m : symplecticGroup K n) = jS m := by
    intro m
    change jS = (MulAut.conj u⁻¹).toMonoidHom.comp M.subtype at hJ
    rewrite [hJ]
    rfl
  have hIntertwine : ∀ m : M, eM (b m) = bPrime (eM m) := by
    intro m
    change eM (b m) = eM (b (eM.symm (eM m)))
    rw [eM.symm_apply_apply]
  have hPure : ∀ m : Mprime,
      (bPrime m : symplecticGroup K n) = (a^d) (m : symplecticGroup K n) := by
    intro m
    obtain ⟨m0, rfl⟩ := eM.surjective m
    rw [← hIntertwine, heM, heM]
    exact hAction m0
  have hBetaValue : ∀ m : M, betaPrime (eM m) = beta m := by
    intro m
    exact (pullbackIrr_apply eM.symm beta (eM m)).trans
      (congrArg (fun m => beta m) (eM.symm_apply_apply m))
  have hBetaField : betaPrime.field = beta.field :=
    VirtualCentralizer.pullbackIrr_field eM.symm beta
  have hBetaFixed : Irr.automorphism bPrime betaPrime = betaPrime := by
    apply (Irr.automorphism_eq_self_iff bPrime betaPrime).mpr
    intro m
    obtain ⟨m0, rfl⟩ := eM.surjective m
    rw [← hIntertwine, hBetaValue, hBetaValue]
    exact (Irr.automorphism_eq_self_iff b beta).mp hbetaFixed m0
  have hChiValue : ∀ g, chi (eN.symm g) = chi g := by
    intro g
    change chi ((MulAut.conj u⁻¹).symm g) = chi g
    simpa only [MulAut.conj_symm_apply, inv_inv] using chi.apply_conj g u
  have hChi : pullbackIrr eN.symm chi = chi := by
    ext g
    rw [pullbackIrr_apply]
    exact hChiValue g
  have hMember : betaPrime ∈ seriesPrime := ⟨beta, hbeta, rfl⟩
  have hSeries : ∀ thetaPrime : Irr Mprime, thetaPrime ∈ seriesPrime ↔
      pullbackIrr eM thetaPrime ∈ rationalSeries s := by
    intro thetaPrime
    constructor
    · rintro ⟨theta, htheta, rfl⟩
      rwa [pullback_cancel]
    · intro htheta
      refine ⟨pullbackIrr eM thetaPrime, htheta, ?_⟩
      exact pullback_cancel eM.symm thetaPrime
  have hOperator : ∀ (theta : Irr M) (g : symplecticGroup K n),
      Rprime (pullbackIrr eM.symm theta).closureValue g =
        R theta.closureValue (eN.symm g) := transport_apply eN eM R
  have hSign : ∀ g, chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
      (Rprime betaPrime.closureValue g : ℂ) := by
    intro g
    change chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
      (Rprime (pullbackIrr eM.symm beta).closureValue g : ℂ)
    rw [hOperator]
    exact (hChiValue g).symm.trans (hsign (eN.symm g))
  have hUnique : ∀ thetaPrime : Irr Mprime, thetaPrime ∈ seriesPrime →
      (∀ g, chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
        (Rprime thetaPrime.closureValue g : ℂ)) → thetaPrime = betaPrime := by
    rintro thetaPrime ⟨theta, htheta, rfl⟩ heq
    have ht : theta = beta := huniq theta htheta (by
      intro g
      have hh := heq (eN g)
      rw [hOperator, eN.symm_apply_apply] at hh
      have hc : chi (eN g) = chi g := chi.apply_conj g u⁻¹
      rwa [hc] at hh)
    exact congrArg (pullbackIrr eM.symm) ht
  exact ⟨heM, hPure, hIntertwine, hBetaValue, hBetaField,
    hBetaField.symm ▸ hfield, hBetaFixed, hChi, hMember, hSeries,
    hOperator, hSign, hUnique⟩

end Feit.EvenSymplecticNonidentityNormalizedR66
