import Feit.EvenSymplecticNonidentityProperLowerR66
import Feit.GroupSchemeConjugatedFixedInclusionR12
import Feit.FiniteModelSteinbergRootR12

/-! SAME-witness Type C scheme and finite-action application.
The original ProperLower input telescope and all its witnesses are retained.
The new inputs identify the actual ambient point group/positive Frobenius and
actual Levi fixed groups, and give the universal scheme restriction on every
positive corrected pair stabilizer. Source152[86] supplies these structural
bindings on the original Sp/full-centralizer construction; finite point
stability alone is not a scheme restriction theorem.

The selected restriction, both scheme returns, finite-model domains and
finite actions are derived. The same u gives h=(e u)^-1 and the literal
conjugate Mprime. No new Lang or character witness is selected. Normal DL
trace/operator transport and the final matched relation remain separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
namespace Feit.EvenSymplecticNonidentitySchemeR66
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12

private theorem point_power
    (k : Type) [Field k] (GA : Grp (Over (Spec (CommRingCat.of k))))
    {S : Type*} [Group S] (eta : S →* (base k ⟶ GA.X))
    (a : MulAut S) (Phi : End GA)
    (hstep : ∀ v, eta (a v) = pointEnd k Phi (eta v)) :
    ∀ j v, eta ((a^j) v) = pointEnd k (Phi^j) (eta v) := by
  intro j
  induction j with
  | zero =>
    intro v
    change eta v = eta v ≫ 𝟙 GA.X
    exact (Category.comp_id _).symm
  | succ j ih =>
    intro v
    calc
      eta ((a^(j+1)) v) = eta (a ((a^j) v)) := by
        rw [pow_succ', MulAut.mul_apply]
      _ = pointEnd k Phi (eta ((a^j) v)) := hstep _
      _ = pointEnd k Phi (pointEnd k (Phi^j) (eta v)) := by rw [ih]
      _ = pointEnd k (Phi^(j+1)) (eta v) := by
        rw [pow_succ']
        exact (congrArg (fun q : Monoid.End (base k ⟶ GA.X) => q (eta v))
          (map_mul (pointEndHom k) Phi (Phi^j))).symm

private theorem corrected_return
    (k : Type) [Field k] (GA : Grp (Over (Spec (CommRingCat.of k))))
    (sigma F : End GA) (p h : base k ⟶ GA.X) (r : ℕ)
    (hh : h⁻¹ * pointEnd k sigma h = p)
    (hf : pointEnd k F h = h) (hroot : sigma^r = F) :
    (innerEnd k GA p * sigma)^r = F := by
  rw [← lang_conjugate k GA sigma p h hh, ← Iso.conj_pow, hroot, Iso.conj_apply]
  have hc : (innerHom k GA h).hom ≫ F = F ≫ (innerHom k GA h).hom := by
    have he := innerEnd_natural k GA F h
    rw [hf] at he
    exact he
  calc
    (innerHom k GA h).hom ≫ F ≫ (innerHom k GA h).inv =
        ((innerHom k GA h).hom ≫ F) ≫ (innerHom k GA h).inv :=
      (Category.assoc _ _ _).symm
    _ = (F ≫ (innerHom k GA h).hom) ≫ (innerHom k GA h).inv := by rw [hc]
    _ = F ≫ ((innerHom k GA h).hom ≫ (innerHom k GA h).inv) := Category.assoc _ _ _
    _ = F := by rw [(innerHom k GA h).hom_inv_id, Category.comp_id]

private theorem restricted_return
    (k : Type) [Field k] (GA H : Grp (Over (Spec (CommRingCat.of k))))
    (iota : H ⟶ GA) [Mono iota.hom.hom]
    (tau FH : End H) (Sigma F : End GA) (r : ℕ)
    (htau : tau ≫ iota = iota ≫ Sigma)
    (hF : FH ≫ iota = iota ≫ F) (hreturn : Sigma^r = F) : tau^r = FH := by
  have hp : ∀ j : ℕ, (tau^j) ≫ iota = iota ≫ (Sigma^j) := by
    intro j
    induction j with
    | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
    | succ j ih =>
      calc
        (tau^(j+1)) ≫ iota = (tau^j) ≫ (tau ≫ iota) := by
          simp only [pow_succ', End.mul_def, Category.assoc]
        _ = (tau^j) ≫ (iota ≫ Sigma) := by rw [htau]
        _ = iota ≫ (Sigma^(j+1)) := by
          rw [← Category.assoc, ih]
          simp only [pow_succ', End.mul_def, Category.assoc]
  have hs : (tau^r) ≫ iota = FH ≫ iota :=
    ((hp r).trans (congrArg (fun q => iota ≫ q) hreturn)).trans hF.symm
  apply Grp.hom_ext
  apply (cancel_mono iota.hom.hom).mp
  exact congrArg (fun q : H ⟶ GA => q.hom.hom) hs

/-- Derive the original scheme restriction and literal finite action on the SAME witnesses. -/
theorem original_given_scheme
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
            jS.range.map (a^d).toMonoidHom = jS.range := by
  intro a d r
  obtain ⟨hvaluation, hproper, hd, hdr, y, hy, l, u, hpair, hnorm, hpower,
    hu, hconj, horder, hchiFixed, b, hb, houter, hfull, beta, hbeta, hsign,
    huniq, hfield, hbetaFixed⟩ := EvenSymplecticNonidentityProperLowerR66.original_given_proper_lower K n f hn hf hcard hFieldOrder hAut hOuter
      x M lower dualLevi i s hs hcentral globalSeries rationalSeries phiStar chi hchi
      hfieldCovariance hpartition hdual hclasses dualAction hdualNormalizer
      hglobalCovariance hcovariance Fstar hrational q hq qstar duality hrepresentative
      hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty hLowerPartition
      frob e he hfixed hphi primalLevi hLevi hLeviAction hFstable hLangLevi hLangRoot
      R rankSign hSigned hGalois hDLCovariance hRestriction
      n0 t blockSize hblockPositive hrank hOrderAmbient hOrderLevi
  refine ⟨hvaluation, hproper, hd, hdr, y, hy, l, u, hpair, hnorm, hpower,
    hu, hconj, horder, hchiFixed, b, hb, houter, hfull, beta, hbeta, hsign,
    huniq, hfield, hbetaFixed, ?_⟩
  intro eta F sigma h Sigma
  let c : MulAut (symplecticGroup K n) := MulAut.conj ((l : symplecticGroup K n)*y)*a^d
  have hEtaStep : ∀ v, eta (a v) = pointEnd k Phi (eta v) := by
    intro v
    change pointEquiv (e (fieldGenerator K n v)) = pointEnd k Phi (pointEquiv (e v))
    rw [hphi, hPointFrob]
  have hEtaPower := point_power k GA eta a Phi hEtaStep
  have hRoot : sigma^r = F := by
    change (Phi^d)^r = Phi^f
    rw [← pow_mul, hdr]
  have hr : 0<r := by
    by_contra hnot
    have hr0 : r=0 := Nat.eq_zero_of_not_pos hnot
    change d*r=f at hdr
    rw [hr0, mul_zero] at hdr
    exact (Nat.ne_of_gt hf) hdr.symm
  have hUF : pointEnd k F (eta u) = eta u := by
    have hz := (eFixed u).property
    change pointEnd k (Phi^f) (eFixed u).val = (eFixed u).val at hz
    rw [heFixed] at hz
    exact hz
  have hFh : pointEnd k F h = h := by
    change pointEnd k F (eta u)⁻¹ = (eta u)⁻¹
    rw [map_inv, hUF]
  have hh : h⁻¹ * pointEnd k sigma h = eta ((l : symplecticGroup K n)*y) := by
    change ((eta u)⁻¹)⁻¹ * pointEnd k (Phi^d) (eta u)⁻¹ = _
    rw [inv_inv, map_inv, ← hEtaPower d u, ← map_inv, ← map_mul, hu]
  have hSigmaReturn : Sigma^r = F := corrected_return k GA sigma F
    (eta ((l : symplecticGroup K n)*y)) h r hh hFh hRoot
  have hSigmaDomain : FiniteModelSteinbergR11.Domain Kmodel k GA Sigma :=
    corrected_domain k GA Kmodel sigma
      (FiniteModelSteinbergPowerR11.domain_power Kmodel k GA Phi hDomainPhi d hd)
      (eta ((l : symplecticGroup K n)*y)) h hh
  have hstabilizes : c • x = x :=
    MulAction.mem_stabilizer_iff.mp (pair_le_levi x lower (rationalSeries s) hpair)
  obtain ⟨tau, htau⟩ := hSchemeRestriction d ((l : symplecticGroup K n)*y) hd hstabilizes
  have hTauReturn : tau^r = FH :=
    restricted_return k GA H iota tau FH Sigma F r htau hFHsquare hSigmaReturn
  have hTauDomain : FiniteModelSteinbergR11.Domain Kmodel k H tau :=
    FiniteModelSteinbergRootR12.domain_root Kmodel k H tau FH r hr hTauReturn hDomainFH
  have hFixedMap : ∀ m : M, fixedMap k iota FH F hFHsquare (eLevi m) =
      eFixed (m : symplecticGroup K n) := by
    intro m
    apply Subtype.ext
    exact (heLevi m).trans (heFixed (m : symplecticGroup K n)).symm
  have hUpper : ∀ v, eFixed (c v) = fixedAut k GA Kmodel Sigma F
      (commute_of_power k GA Sigma F r hSigmaReturn) hSigmaDomain (eFixed v) := by
    intro v
    apply Subtype.ext
    change (eFixed (c v)).val = pointEnd k Sigma (eFixed v).val
    rw [heFixed, heFixed]
    change eta (c v) = pointEnd k Sigma (eta v)
    have hp : pointEnd k Sigma (eta v) =
        eta ((l : symplecticGroup K n)*y) * pointEnd k sigma (eta v) *
          (eta ((l : symplecticGroup K n)*y))⁻¹ := by
      change pointEndHom k (innerEnd k GA (eta ((l : symplecticGroup K n)*y)) * sigma) (eta v) = _
      rw [map_mul]
      exact innerEnd_point k GA _ _
    rw [hp]
    change eta (((l : symplecticGroup K n)*y) * ((a^d) v) *
      ((l : symplecticGroup K n)*y)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hEtaPower]
  have hLower : ∀ m, eLevi (b m) = fixedAut k H Kmodel tau FH
      (commute_of_power k H tau FH r hTauReturn) hTauDomain (eLevi m) := by
    intro m
    apply fixedMap_injective k iota FH F hFHsquare
    calc
      fixedMap k iota FH F hFHsquare (eLevi (b m)) =
          eFixed (b m : symplecticGroup K n) := hFixedMap _
      _ = eFixed (c (m : symplecticGroup K n)) := congrArg eFixed (hb m)
      _ = fixedAut k GA Kmodel Sigma F
          (commute_of_power k GA Sigma F r hSigmaReturn) hSigmaDomain
            (eFixed (m : symplecticGroup K n)) := hUpper _
      _ = fixedMap k iota FH F hFHsquare (fixedAut k H Kmodel tau FH
          (commute_of_power k H tau FH r hTauReturn) hTauDomain (eLevi m)) := by
        rw [fixedMap_equivariant k Kmodel iota FH F hFHsquare tau Sigma htau
          (commute_of_power k H tau FH r hTauReturn)
          (commute_of_power k GA Sigma F r hSigmaReturn) hTauDomain hSigmaDomain,
          hFixedMap]
  refine ⟨tau, hFh, hSigmaDomain, hTauDomain, hSigmaReturn, hTauReturn,
    hh, hRoot, htau,
    conjugatedInclusion_intertwines k iota tau sigma
      (eta ((l : symplecticGroup K n)*y)) h hh htau,
    hUpper, hLower, ?_⟩
  intro jFixed jS
  have hJ : jS = (MulAut.conj u⁻¹).toMonoidHom.comp M.subtype := by
    apply MonoidHom.ext
    intro m
    apply eFixed.injective
    change eFixed (eFixed.symm (jFixed (eLevi m))) =
      eFixed (u⁻¹ * (m : symplecticGroup K n) * (u⁻¹)⁻¹)
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [conjugatedFixedMap_val, heLevi, heFixed]
    change (eta u)⁻¹ * eta (m : symplecticGroup K n) * ((eta u)⁻¹)⁻¹ =
      eta (u⁻¹ * (m : symplecticGroup K n) * (u⁻¹)⁻¹)
    simp only [map_mul, map_inv]
  have hRange : jS.range = M.map (MulAut.conj u⁻¹).toMonoidHom := by
    rw [hJ]
    ext v
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, m.property, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hConjugate : MulAut.conj u⁻¹ * c = a^d * MulAut.conj u⁻¹ := by
    change MulAut.conj u * a^d * (MulAut.conj u)⁻¹ = c at hconj
    rw [map_inv, ← hconj]
    group
  have hAction : ∀ m, jS (b m) = (a^d) (jS m) := by
    intro m
    rw [hJ]
    change MulAut.conj u⁻¹ (b m : symplecticGroup K n) =
      (a^d) (MulAut.conj u⁻¹ (m : symplecticGroup K n))
    rw [hb]
    exact congrArg (fun z : MulAut (symplecticGroup K n) => z (m : symplecticGroup K n)) hConjugate
  refine ⟨hJ, hRange, hAction, ?_⟩
  have heq : (a^d).toMonoidHom.comp jS = jS.comp b.toMonoidHom := by
    apply MonoidHom.ext
    intro m
    exact (hAction m).symm
  have hbrange : b.toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top_of_surjective _ b.surjective
  rw [MonoidHom.map_range, heq, MonoidHom.range_comp, hbrange, ← MonoidHom.range_eq_map]

end Feit.EvenSymplecticNonidentitySchemeR66
