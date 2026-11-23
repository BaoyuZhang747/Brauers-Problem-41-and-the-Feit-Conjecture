import Feit.E6ZeroOriginalRepeatedCharacterR59
import Feit.E6ZeroOrientedJordanInputsR57
import Feit.E6ZeroDiagonalFixedRhoR56
import Feit.E6ZeroNeutralOddSplitMatchedR57
import Feit.E6ZeroNeutralCoefficientModelsR57

/-! The SAME prescribed repeated nonconstant split A2-cubed character.
The canonical family yields its actual restriction, rationality and full
natural actor fixation. Only then is the unique real extension selected.
The quotient-line torsor and the universal SAME-D central-dual series law
derive its shifted neutral series; the rational representative is handled by
its actual conjugator. One coefficient field supplies all models and both
uniformly guarded CE inputs, before the unchanged original pair endpoint.
Actual regular embedding, duality, series, CE/block, Lang and cover domains
remain precise original inputs. The ZERO witness is the permitted fresh24p
witness in the SAME fixed image, not the manuscript's old12p element. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroRepeatedSplitGivenCharacterR59
open scoped MatrixGroups IsMulCommutative
open E6ZeroCyclicLabelsR53 E6ZeroOrientedJordanInputsR57
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
open NumberField AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {U : Type*} [Group U] [Finite U]
  (unipotent : Triple 3 → Irr U) (hinjective : Function.Injective unipotent)
  (hrational : ∀ i, (unipotent i).field ≤ ⊥)
  (hU : BrauerRealisationInput U)
  (coefficientLabel : Gamma → Triple 3 → Triple 3)
  (hlabel : ∀ sigma i, Irr.galoisConjugate hU sigma (unipotent i) =
    unipotent (coefficientLabel sigma i))


variable {Gtilde : Type} {JDual : Type*} [Group Gtilde] [Finite Gtilde] [Group JDual]
  (jParameter : JDual) (hs : orderOf jParameter = 3)
  (hcommon : Monoid.exponent JDual = Monoid.exponent Gtilde)
  (J : JDual → Triple 3 → Irr Gtilde) (hT : BrauerRealisationInput Gtilde)
  (exponent : Gamma → ℕ)
  (hcoprime : ∀ sigma, Nat.Coprime (exponent sigma) (Monoid.exponent Gtilde))
  (hroot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent Gtilde = 1 →
    sigma z = z ^ exponent sigma)
  (hSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent Gtilde) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent Gtilde = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate hT sigma (J jParameter i) = J (jParameter ^ r) (coefficientLabel sigma i))
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)


variable (dualTorus : Subgroup JDual) (hsTorus : jParameter ∈ dualTorus)
  (conjugationLabel : JDual → JDual → Triple 3 → Triple 3)
  (hconjugation : ∀ t w, jParameter ∈ dualTorus → w ∈ Subgroup.normalizer (dualTorus : Set JDual) →
    w * jParameter * w⁻¹ = t → ∀ i,
    J t (conjugationLabel t w i) = J jParameter i)
  (v : JDual) (hvTorus : v ∈ Subgroup.normalizer (dualTorus : Set JDual))
  (hvs : v * jParameter * v⁻¹ = jParameter⁻¹)
  (hflip : ∀ i, conjugationLabel jParameter⁻¹ v i = flip i)


variable (phiT gammaT : MulAut Gtilde) (p0 : ℕ)
  (hfieldJ : ∀ i g, J jParameter i g = J (jParameter ^ p0) i (phiT.symm g))
  (hgraphJ : ∀ i g, J jParameter i g = J jParameter (flip i) (gammaT.symm g))


variable {D : Type} [Group D] [Fintype D]
  (piN : Gtilde →* D) (hpiN : Function.Surjective piN)
  (rhoFamily : Triple 3 → OrdinaryIrreducibleCharacter D)
  (hinflateN : ∀ i t, J jParameter i t = (rhoFamily i).character (piN t))
  (phiN gammaN : MulAut D)
  (hphiN : ∀ t, piN (phiT t) = phiN (piN t))
  (hgammaN : ∀ t, piN (gammaT t) = gammaN (piN t))


variable {Q O P : Type} [Group Q] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (action : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hkerQ : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  [hcyclicD : IsCyclic (D ⧸ S)] (hoddD : Odd (Nat.card (D ⧸ S)))
  (hD : BrauerRealisationInput D)
  (hmap : ∀ x : O × P, S.map (action x).toMonoidHom = S)
  (chiLift : O × P → MulAut Q)
  (hchiLift : ∀ x q, pi (chiLift x q) = CharacterExtensions.subgroupAut S (action x) (hmap x) (pi q))

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ hpiN hinflateN hphiN hgammaN
  S action pi hpi hkerQ chi hcentral hcyclicD hoddD hD hmap chiLift hchiLift in
theorem from_prescribed_repeated_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ i, J jParameter i ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J jParameter) hfamily unipotent)
    (label0 : Triple 3) (hrepeated : Repeated label0) (hmoved : ¬ Fixed label0)
    (himage : S = M.map piN) (eQM : Q ≃* M)
    (hCoverSquare : ∀ q, piN (eQM q : Gtilde) = ((pi q : S) : D))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chi.pullback eQM.symm.toMonoidHom eQM.symm.surjective)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J jParameter label0, hfamily label0⟩))
    (hpmod3 : p0 % 3 = 1 ∨ p0 % 3 = 2)
    {At : Type} [Group At] [Finite At]
    (Nt : Subgroup At) [Nt.Normal]
    (quot : At →* Ambient action) (hquot : Function.Surjective quot)
    (quotN : Nt →* normalN action) (hquotN : Function.Surjective quotN)
    (hsquare : ∀ n : Nt, (quotN n : Ambient action) = quot (n : At))
    (hkernel : quot.ker ≤ Nt)
    (hCS : ∀ eta : Irr Nt,
      (∀ a : At, ∀ n : Nt, eta (MulAut.conjNormal a n) = eta n) →
        Nonempty (CharacterExtensions Nt eta))
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f] [NeZero p0] [CharP L p0]
    (hp : p0.Prime) (hp5 : 5 ≤ p0) (hK : Nat.card K = p0 ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p0) (hcop : Nat.Coprime 24 p0)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* D)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x))
    (hgraphCoord : coords graph = (1,Multiplicative.ofAdd 1))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed Fsc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ p0)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹)
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e+1))
    (hfieldAction : action field = phiN) (hgraphAction : action graph = gammaN)
    {Label : Type} (series : Label → Set (Irr D))
    (hpartition : ∀ s t (psi : Irr D), psi ∈ series s → psi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ x t psi, psi ∈ series t →
      Irr.automorphism (action x) psi ∈ series (perm x t))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).NavarroStableTraceInput (normalN action))
    {Vdual Gdual : Type} [Group Vdual] [Group Gdual]
    (representative : Label → Gdual) (Fdual : Gdual →* Gdual)
    (semisimple : Gdual → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → Vdual →* Gdual) (zeta3 zeta6 : Vdual)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (neutralIndex : Fin 3)
    (neutralB neutralZ neutralS : Gdual)
    (hneutralZ : neutralZ ∈ Subgroup.center Gdual) (hneutralZ3 : neutralZ ^ 3 = 1)
    (hneutral : neutralS = (MulAut.conj neutralB)
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) * neutralZ)
    (hsemisimple : semisimple neutralS) (hdualFixed : Fdual neutralS = neutralS)

    (classOf : Gdual → Label)
    (jDualMap : Gdual →* JDual) (jDualParameter : jDualMap neutralS = jParameter)
    (jUpSeries : JDual → Set (Irr Gtilde))
    (jCanonicalSeries : ∀ t, J jParameter t ∈ jUpSeries jParameter)
    (jSeriesIsotypy : ∀ t : Gdual, semisimple t → Fdual t = t →
      ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ series (classOf t), ∀ x, theta x = psi (piN x))
    (dualLine : (D ⧸ S →* ℂˣ) →* Gdual)
    (dualLineCentral : ∀ eta, dualLine eta ∈ Subgroup.center Gdual)
    (dualLineFixed : ∀ eta, Fdual (dualLine eta) = dualLine eta)
    (hSeriesTwist : ∀ (eta : D ⧸ S →* ℂˣ) (t : Gdual),
      semisimple t → Fdual t = t → ∀ theta : Irr D,
        theta ∈ series (classOf t) ↔
        theta.twist (eta.comp (QuotientGroup.mk' S)) ∈
          series (classOf (dualLine eta * t)))
    (hCentralSemisimple : ∀ z : Gdual, z ∈ Subgroup.center Gdual → z ^ 3 = 1 →
      ∀ t : Gdual, semisimple t → semisimple (z * t))
    (hConjugateSemisimple : ∀ g t : Gdual, semisimple t → semisimple ((MulAut.conj g) t))
    (hRepresentative : ∀ t : Gdual, semisimple t → Fdual t = t →
      ∃ g : Gdual, Fdual g = g ∧ representative (classOf t) = (MulAut.conj g) t)
    (componentOrder : ℕ) (hcomponent : componentOrder ∣ 3)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field D))
    (hblocks : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) → ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (residue ell hell) Fbasis (series t))
    (hCEpublished : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (representative t) → Fdual (representative t) = representative t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p0 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (representative t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := D) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift D) (CEblocks ell hell t) => psi.val.val)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*p0) ∧ P.pair.alpha.degree = 1 := by
  classical
  have hupper := E6ZeroOrientedJordanInputsR57.cubic_field_bound
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta label0
  have hconjugate := E6ZeroOrientedJordanInputsR57.conjugate_value
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta dualTorus hsTorus
    conjugationLabel hconjugation v hvTorus hvs hflip label0
  have hfieldValues : (∀ t, J jParameter label0 (phiT t) = J jParameter label0 t) ∨
      (∀ t, J jParameter label0 (phiT t) = J jParameter (flip label0) t) := by
    rcases hpmod3 with hp1 | hp2
    · exact Or.inl (fun t => (E6ZeroOrientedJordanInputsR57.field_value jParameter hs J
        dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip
        phiT p0 hfieldJ label0 t).1 hp1)
    · exact Or.inr (fun t => (E6ZeroOrientedJordanInputsR57.field_value jParameter hs J
        dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip
        phiT p0 hfieldJ label0 t).2 hp2)
  obtain ⟨htrace,hchiRational,hphi,hgamma⟩ :=
    E6ZeroOriginalRepeatedCharacterR59.prescribed_repeated_inputs
      M Eset (J jParameter) hfamily unipotent uniform hinjective label0 hrepeated hmoved
      piN S himage pi eQM hCoverSquare (rhoFamily label0) (hinflateN label0) chi hStep3
      hupper hconjugate phiT gammaT phiN gammaN hphiN hgammaN hfieldValues
      (E6ZeroOrientedJordanInputsR57.graph_value jParameter J gammaT hgraphJ label0)
  let theta : Irr S := Irr.ofOrdinary (simpleCharacter S pi hpi hkerQ chi hcentral)
  have hrestriction (s : S) : (rhoFamily label0).character (s : D) = theta s := by
    obtain ⟨q,rfl⟩ := hpi s
    exact (htrace q).symm.trans (simpleCharacter_apply S pi hpi hkerQ chi hcentral q).symm
  let rhoCan : CharacterExtensions S theta := ⟨Irr.ofOrdinary (rhoFamily label0), hrestriction⟩
  have hdiagonal : ∀ d : D, ∀ s : S,
      (simpleCharacter S pi hpi hkerQ chi hcentral).character (conjugationAction S d s) =
        (simpleCharacter S pi hpi hkerQ chi hcentral).character s := by
    intro d s
    change theta (conjugationAction S d s) = theta s
    rw [← hrestriction, ← hrestriction]
    exact (rhoFamily label0).character_conj (s : D) d
  -- The exact outer-coordinate generation and action preservation give all actors.
  have houterFixed : ∀ x : O × P, ∀ s : S,
      (rhoFamily label0).character (action x (s : D)) = (rhoFamily label0).character s := by
    let H : Subgroup (O × P) :=
      { carrier := {x | ∀ s : S, (rhoFamily label0).character (action x (s : D)) =
            (rhoFamily label0).character s}
        one_mem' := by intro s; simp
        mul_mem' := by
          intro x y hx hy s
          let sy := CharacterExtensions.subgroupAut S (action y) (hmap y) s
          change (rhoFamily label0).character (action (x*y) (s:D)) = _
          rw [map_mul, MulAut.mul_apply]
          exact (hx sy).trans (hy s)
        inv_mem' := by
          intro x hx s
          let sx := CharacterExtensions.subgroupAut S (action x⁻¹) (hmap x⁻¹) s
          have h := hx sx
          change (rhoFamily label0).character (action x (action x⁻¹ (s:D))) =
            (rhoFamily label0).character (action x⁻¹ (s:D)) at h
          simpa only [map_inv, MulAut.apply_inv_self] using h.symm }
    have hfH : field ∈ H := by
      intro s
      rw [hfieldAction]
      exact hphi s
    have hgH : graph ∈ H := by
      intro s
      rw [hgraphAction]
      exact hgamma s
    intro x
    let k := (coords x).1.toAdd.val
    let l := (coords x).2.toAdd.val
    have hx : x = field ^ k * graph ^ l := by
      apply coords.injective
      rw [map_mul, map_pow, map_pow, hfieldCoord, hgraphCoord]
      apply Prod.ext
      · change (coords x).1 = Multiplicative.ofAdd (1 : ZMod f) ^ k * 1 ^ l
        rw [one_pow, mul_one, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
      · change (coords x).2 = 1 ^ k * Multiplicative.ofAdd (1 : ZMod 2) ^ l
        rw [one_pow, one_mul, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
    exact (hx.symm ▸ H.mul_mem (H.pow_mem hfH k) (H.pow_mem hgH l))
  have hchiFixed : ∀ x q, chi.character (chiLift x q) = chi.character q := by
    intro x q
    rw [htrace, htrace, hchiLift]
    exact houterFixed x (pi q)
  obtain ⟨rhoStar,hrealStar,hfieldStar,hbotStar,hfixedStar,huniqueStar⟩ :=
    E6ZeroDiagonalFixedRhoR56.exists_original_rho S pi hpi hkerQ chi hcentral
      hchiRational hoddD hD hdiagonal action hmap chiLift hchiLift hchiFixed
  obtain ⟨eta,heta,_⟩ := CharacterExtensions.existsUnique_twist S theta rhoCan rhoStar
  have hcanSeries : rhoCan.val ∈ series (classOf neutralS) := by
    have hj : J jParameter label0 ∈ jUpSeries (jDualMap neutralS) := by
      rw [jDualParameter]
      exact jCanonicalSeries label0
    obtain ⟨psi,hpsi,hpsiInflate⟩ := jSeriesIsotypy neutralS hsemisimple hdualFixed
      (J jParameter label0) hj
    have heq : psi = rhoCan.val := by
      apply Irr.ext
      intro d
      obtain ⟨t,rfl⟩ := hpiN d
      exact (hpsiInflate t).symm.trans (hinflateN label0 t)
    exact heq ▸ hpsi
  have hetacube : eta ^ 3 = 1 := by
    letI : Finite C := Finite.of_surjective connecting honto
    have hC (c : C) : c ^ 3 = 1 :=
      (orderOf_dvd_iff_pow_eq_one).mp ((orderOf_dvd_natCard c).trans hcard)
    apply MonoidHom.ext
    intro x
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective S x
    have hd : d ^ 3 ∈ S := by
      rw [← hkerS, MonoidHom.mem_ker, map_pow]
      exact hC (boundary d)
    have hq : (QuotientGroup.mk' S d) ^ 3 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff _).mpr hd
    change eta (QuotientGroup.mk' S d) ^ 3 = 1
    rw [← map_pow, hq, map_one]
  let z := dualLine eta
  have hz : z ∈ Subgroup.center Gdual := dualLineCentral eta
  have hz3 : z ^ 3 = 1 := by rw [← map_pow, hetacube, map_one]
  let shifted := z * neutralS
  have hshiftSemi : semisimple shifted := hCentralSemisimple z hz hz3 neutralS hsemisimple
  have hshiftFixed : Fdual shifted = shifted := by
    change Fdual (dualLine eta * neutralS) = dualLine eta * neutralS
    rw [map_mul, dualLineFixed, hdualFixed]
  have htwist : rhoCan.val.twist (eta.comp (QuotientGroup.mk' S)) = rhoStar.val := by
    apply Irr.ext
    intro d
    have he := congrArg (fun X : CharacterExtensions S theta => X d) heta
    simpa only [Irr.twist_apply, MonoidHom.comp_apply, CharacterExtensions.smul_apply] using he
  have hocc : rhoStar.val ∈ series (classOf shifted) := by
    rw [← htwist]
    exact (hSeriesTwist eta neutralS hsemisimple hdualFixed rhoCan.val).mp hcanSeries
  obtain ⟨g,hgFixed,hrep⟩ := hRepresentative shifted hshiftSemi hshiftFixed
  let chosen := (MulAut.conj g) shifted
  have hchosenSemi : semisimple chosen := hConjugateSemisimple g shifted hshiftSemi
  have hchosenFixed : Fdual chosen = chosen := by
    change Fdual (g * shifted * g⁻¹) = g * shifted * g⁻¹
    rw [map_mul, map_mul, map_inv, hgFixed, hshiftFixed]
  have hzNeutral : neutralZ * z ∈ Subgroup.center Gdual :=
    (Subgroup.center Gdual).mul_mem hneutralZ hz
  have hzNeutral3 : (neutralZ * z) ^ 3 = 1 := by
    have hc : Commute neutralZ z := Subgroup.mem_center_iff.mp hz neutralZ
    rw [hc.mul_pow, hneutralZ3, hz3, one_mul]
  have hchosenNeutral : chosen = (MulAut.conj (g * neutralB))
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) *
        (neutralZ * z) := by
    let a := E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex
    have hzs : z * neutralS = neutralS * z :=
      (Subgroup.mem_center_iff.mp hz neutralS).symm
    have hshift : shifted = (MulAut.conj neutralB) a * (neutralZ * z) := by
      change z * neutralS = _
      rw [hzs, hneutral, mul_assoc]
    have hcentralConj : (MulAut.conj g) (neutralZ * z) = neutralZ * z := by
      change g * (neutralZ * z) * g⁻¹ = neutralZ * z
      rw [(Subgroup.mem_center_iff.mp hzNeutral g)]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    have hcompose : (MulAut.conj g) ((MulAut.conj neutralB) a) =
        (MulAut.conj (g * neutralB)) a := by
      simp only [MulAut.conj_apply, mul_inv_rev]
      group
    change (MulAut.conj g) shifted = _
    rw [hshift, map_mul, hcentralConj, hcompose]
  obtain ⟨Fbasis,hFbasis,hmodels⟩ := E6ZeroNeutralCoefficientModelsR57.exists_field_models hD
  letI : NumberField Fbasis := hFbasis
  exact E6ZeroNeutralOddSplitMatchedR57.from_original_series
    S action pi hpi hkerQ chi hcentral rhoStar hrealStar hchiRational hoddD hD
    hdiagonal hmap chiLift hchiLift hchiFixed Nt quot hquot quotN hquotN hsquare hkernel hCS
    F tau i hi field graph hcompat hgraph houter f e m p0 hp hp5 hK hf hk hcop coords
    hfieldCoord hO hL hA hpower hfixed B hgraphB hLangB htF j hker hjB hFj hgraphCoord
    jAut hjAut hjAutSurj hconj lift hlift hSub hBB hBU Fsc tauSc piG hpiF Bsc Tsc hB hFBsc
    htBsc hkerG hcube h2primary hSmodel Delta hcentralB hinter boundary torus connecting
    hkerS hnaturality honto hcard threeSylow hDelta hnoncomm hfieldDelta hgraphDelta hP hcardP
    series (classOf shifted) hocc hpartition perm hperm Fbasis residue hSerre hNavarro
    representative Fdual semisimple Good hgoodE6 evaluate zeta3 zeta6 h3 h6 neutralIndex
    (g * neutralB) (neutralZ * z) chosen hzNeutral hzNeutral3 hchosenNeutral hrep
    hchosenSemi hchosenFixed componentOrder hcomponent hmodels CEblocks
    (hblocks Fbasis hmodels) (hCEpublished Fbasis)

end Feit.E6ZeroRepeatedSplitGivenCharacterR59
