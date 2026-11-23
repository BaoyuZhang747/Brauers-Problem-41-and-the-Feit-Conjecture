import Feit.E6ZeroOriginalConstantPacketR59
import Feit.E6ZeroOrbitOddSplitSeriesR57
import Feit.E6ZeroOrientedJordanInputsR57
import Feit.ComponentQuotientDescent
import Feit.TypeASourceTransportR43
import Feit.CentralCharacter
import Feit.VirtualFiberProductTransport

/-! Original split constant-label branch at p congruent to -1 modulo three.
The SAME prescribed character is retained. Only the selected graph-fixed
constituent is shown field-fixed; the other two are not asserted fixed.
The actual canonical packet selects a graph-fixed constituent, then inverse
diagonal pullback and centre-kernel descent retain the prescribed matrices.
The original endpoint and full-stabilizer transport return the SAME pair to
the prescribed character. Structural and precise published domains remain
explicit; no selected trace, rationality, labels or realization is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroConstantMinusGivenQuotientR66
open E6ZeroOriginalConstantPacketR59 E6ZeroCyclicLabelsR53

/-- Use the retained packet theorem with auxiliary identity field maps only
for rationality and unique graph-fixed selection. The ACTUAL field map then
fixes that member by packet preservation and graph commutation. -/
private theorem selected_packet_inputs {T N : Type} [Group T] [Finite T]
    [Group N] [Finite N] (j : N →* T) (upper : Irr T)
    [Torsor C3 (Packet j upper)] (deltaN : MulAut N)
    (htranslate : ∀ (theta : Packet j upper) n,
      (generator • theta).val n = theta.val (deltaN n))
    (hT : BrauerRealisationInput T) (hN : BrauerRealisationInput N)
    (hrational : upper.field = ⊥)
    (gamma phi : MulAut N) (gammaT phiT : MulAut T)
    (hgammaSquare : ∀ n, j (gamma n) = gammaT (j n))
    (hphiSquare : ∀ n, j (phi n) = phiT (j n))
    (hgammaUpper : ∀ t, upper (gammaT t) = upper t)
    (hphiUpper : ∀ t, upper (phiT t) = upper t)
    (hgammaDelta : ∀ n, deltaN (gamma n) = gamma (deltaN.symm n))
    (hcommute : Function.Commute gamma phi) :
    (∀ theta : Packet j upper, theta.val.field = ⊥) ∧
      ∃ theta : Packet j upper,
        (∀ n, theta.val (gamma n) = theta.val n) ∧
        (∀ n, theta.val (phi n) = theta.val n) := by
  obtain ⟨hpacketRational, _hidentity, theta0, hthetaGraph, hunique⟩ :=
    packet_inputs j upper deltaN htranslate hT hN hrational
      gamma (1 : MulAut N) gammaT (1 : MulAut T)
      hgammaSquare (by intro n; rfl) hgammaUpper (by intro t; rfl)
      hgammaDelta 1 (by decide)
      (by intro n; change deltaN n = (deltaN ^ 1) n; rw [pow_one])
      (by intro n; rfl)
  have hcov : Irr.automorphism phiT.symm upper = upper.twist 1 := by
    rw [Irr.twist_one]
    apply Irr.ext
    intro t
    simpa only [Irr.automorphism_apply, MulEquiv.symm_symm] using hphiUpper t
  have hmem := OrdinaryPacketAutomorphismR6.liesAbove_of_twist_covariance
    j phi.symm phiT.symm
    (OrdinaryPacketAutomorphismR6.inverse_square j phi phiT hphiSquare)
    upper theta0.val 1 (fun _ => rfl) hcov theta0.property
  have heq : Irr.automorphism phi.symm theta0.val =
      Irr.domainConjugate phi theta0.val := by
    apply Irr.ext
    intro n
    simp only [Irr.automorphism_apply, MulEquiv.symm_symm, Irr.domainConjugate_apply]
  let beta : Packet j upper := ⟨Irr.domainConjugate phi theta0.val, heq ▸ hmem⟩
  have hbetaGraph (n : N) : beta.val (gamma n) = beta.val n := by
    change Irr.domainConjugate phi theta0.val (gamma n) =
      Irr.domainConjugate phi theta0.val n
    calc
      Irr.domainConjugate phi theta0.val (gamma n) = theta0.val (phi (gamma n)) :=
        Irr.domainConjugate_apply phi theta0.val (gamma n)
      _ = theta0.val (gamma (phi n)) := congrArg theta0.val (hcommute n).symm
      _ = theta0.val (phi n) := hthetaGraph (phi n)
      _ = Irr.domainConjugate phi theta0.val n :=
        (Irr.domainConjugate_apply phi theta0.val n).symm
  have hbeta : beta = theta0 := hunique beta hbetaGraph
  have hthetaField (n : N) : theta0.val (phi n) = theta0.val n := by
    have hv := congrArg (fun theta : Packet j upper => theta.val n) hbeta
    change Irr.domainConjugate phi theta0.val n = theta0.val n at hv
    exact (Irr.domainConjugate_apply phi theta0.val n).symm.trans hv
  exact ⟨hpacketRational, theta0, hthetaGraph, hthetaField⟩

private theorem packet_power {T N : Type} [Group T] [Finite T]
    [Group N] [Finite N] (j : N →* T) (upper : Irr T)
    [Torsor C3 (Packet j upper)] (deltaN : MulAut N)
    (htranslate : ∀ (theta : Packet j upper) n,
      (generator • theta).val n = theta.val (deltaN n))
    (k : ℕ) (theta : Packet j upper) (n : N) :
    (generator ^ k • theta).val n = theta.val ((deltaN ^ k) n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_smul, htranslate, ih]
      simp only [pow_succ, MulAut.mul_apply]

private theorem quotient_power {N S : Type} [Group N] [Group S]
    (q : N →* S) (deltaN : MulAut N) (deltaS : MulAut S)
    (hsquare : ∀ n, q (deltaN n) = deltaS (q n)) (k : ℕ) (n : N) :
    q ((deltaN ^ k) n) = (deltaS ^ k) (q n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hsquare, ih]

private theorem centre_preserved {Q : Type} [Group Q]
    (e : MulAut Q) {x : Q} (hx : x ∈ Subgroup.center Q) :
    e x ∈ Subgroup.center Q := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  simpa only [map_mul] using congrArg e ((Subgroup.mem_center_iff.mp hx) z)

private theorem selected_coordinates {T N Q S : Type}
    [Group T] [Finite T] [Group N] [Finite N] [Group Q] [Group S] [Finite S]
    (j : N →* T) (upper : Irr T) [Torsor C3 (Packet j upper)]
    (deltaN : MulAut N)
    (htranslate : ∀ (theta : Packet j upper) n,
      (generator • theta).val n = theta.val (deltaN n))
    (given : OrdinaryIrreducibleCharacter Q) (eQN : Q ≃* N)
    (hgiven : Irr.LiesAbove j
      (Irr.ofOrdinary (given.pullbackOfEquiv eQN.symm)) upper)
    (theta0 : Packet j upper)
    (q : N →* S) (pi : Q →* S) (hpi : Function.Surjective pi)
    (hpiSquare : ∀ x, pi x = q (eQN x))
    (hkerQ : pi.ker = Subgroup.center Q)
    (hcentral : given.centralCharacter = 1)
    (deltaS : MulAut S) (hdeltaSquare : ∀ n, q (deltaN n) = deltaS (q n)) :
    ∃ (eQ : MulAut Q) (selected : OrdinaryIrreducibleCharacter Q)
      (rho : Irr S) (labels : Fin 3 → Irr S),
      (∀ x, selected.character x = given.character (eQ x)) ∧
      (∀ x, selected.character x = theta0.val (eQN x)) ∧
      (∀ n, rho (q n) = theta0.val n) ∧
      (∀ x, selected.character x = rho (pi x)) ∧
      Function.Injective labels ∧ labels 0 = rho ∧
      (∀ k : Fin 3, ∀ x, rho ((deltaS ^ (k : ℕ)) x) = labels k x) := by
  classical
  let givenP : Packet j upper :=
    ⟨Irr.ofOrdinary (given.pullbackOfEquiv eQN.symm), hgiven⟩
  have hgen : ∀ c : C3, ∃ k : Fin 3, generator ^ (k : ℕ) = c := by decide
  obtain ⟨k, hk⟩ := hgen (givenP /ₛ theta0)
  have hword : generator ^ (k : ℕ) • theta0 = givenP := by
    rw [hk]
    exact sdiv_smul givenP theta0
  have hvalue (n : N) :
      given.character (eQN.symm n) = theta0.val ((deltaN ^ (k : ℕ)) n) := by
    have h := congrArg (fun theta : Packet j upper => theta.val n) hword
    exact h.symm.trans (packet_power j upper deltaN htranslate k theta0 n)
  let eQ : MulAut Q := (eQN.trans (deltaN ^ (k : ℕ)).symm).trans eQN.symm
  let selected : OrdinaryIrreducibleCharacter Q := given.pullbackOfEquiv eQ
  have hselected (x : Q) : selected.character x = theta0.val (eQN x) := by
    change given.character (eQN.symm ((deltaN ^ (k : ℕ)).symm (eQN x))) = _
    rw [hvalue, MulEquiv.apply_symm_apply]
  have hselectedKernel : pi.ker ≤ selected.representation.ker := by
    intro x hx
    have hz : x ∈ Subgroup.center Q := hkerQ ▸ hx
    have hez := centre_preserved eQ hz
    change given.representation (eQ x) = 1
    apply (given.centralCharacter_eq_one_iff ⟨eQ x, hez⟩).mp
    rw [hcentral]
    rfl
  let ordinaryS : OrdinaryIrreducibleCharacter S :=
    selected.descend pi hpi hselectedKernel
  let rho : Irr S := Irr.ofOrdinary ordinaryS
  have hdescent (x : Q) : rho (pi x) = selected.character x :=
    selected.descend_character_apply pi hpi hselectedKernel x
  have htrace (n : N) : rho (q n) = theta0.val n := by
    have h := hdescent (eQN.symm n)
    rw [hpiSquare, eQN.apply_symm_apply] at h
    exact h.trans ((hselected (eQN.symm n)).trans
      (congrArg theta0.val (eQN.apply_symm_apply n)))
  let labels : Fin 3 → Irr S := fun l =>
    Irr.domainConjugate (deltaS ^ (l : ℕ)) rho
  have hlabelValues (l : Fin 3) (n : N) :
      (generator ^ (l : ℕ) • theta0).val n = labels l (q n) := by
    rw [packet_power j upper deltaN htranslate]
    rw [← htrace, quotient_power q deltaN deltaS hdeltaSquare]
    exact (Irr.domainConjugate_apply (deltaS ^ (l : ℕ)) rho (q n)).symm
  have hinjective : Function.Injective labels := by
    intro l r hlr
    have he : generator ^ (l : ℕ) • theta0 = generator ^ (r : ℕ) • theta0 := by
      apply Subtype.ext
      apply Irr.ext
      intro n
      rw [hlabelValues, hlabelValues, hlr]
    have hpow := smul_right_cancel theta0 he
    have hdistinct : Function.Injective (fun l : Fin 3 => (generator ^ (l : ℕ) : C3)) :=
      by decide
    exact hdistinct hpow
  refine ⟨eQ, selected, rho, labels, (fun _ => rfl), hselected,
    htrace, (fun x => (hdescent x).symm), hinjective, ?_, ?_⟩
  · apply Irr.ext
    intro x
    change Irr.domainConjugate (deltaS ^ (0 : ℕ)) rho x = rho x
    exact (Irr.domainConjugate_apply (deltaS ^ (0 : ℕ)) rho x).trans (by rfl)
  · intro l x
    exact (Irr.domainConjugate_apply (deltaS ^ (l : ℕ)) rho x).symm

private theorem fixed_of_coordinates {N O P : Type} [Group N] [Group O] [Group P]
    (phi : O × P →* MulAut N) (theta : Irr N) (field graph : O × P)
    (f : ℕ) [NeZero f]
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hgraphCoord : coords graph = (1, Multiplicative.ofAdd 1))
    (hfield : ∀ n, theta (phi field n) = theta n)
    (hgraph : ∀ n, theta (phi graph n) = theta n) :
    ∀ x : O × P, ∀ n : N, theta (phi x n) = theta n := by
  let H : Subgroup (O × P) :=
    { carrier := {x | ∀ n : N, theta (phi x n) = theta n}
      one_mem' := by intro n; simp
      mul_mem' := by
        intro x y hx hy n
        rw [map_mul, MulAut.mul_apply]
        exact (hx (phi y n)).trans (hy n)
      inv_mem' := by
        intro x hx n
        have h := hx (phi x⁻¹ n)
        simpa only [map_inv, MulAut.apply_inv_self] using h.symm }
  have hfH : field ∈ H := hfield
  have hgH : graph ∈ H := hgraph
  intro x
  let k := (coords x).1.toAdd.val
  let l := (coords x).2.toAdd.val
  have hx : x = field ^ k * graph ^ l := by
    apply coords.injective
    rw [map_mul, map_pow, map_pow, hfieldCoord, hgraphCoord]
    apply Prod.ext
    · change (coords x).1 = Multiplicative.ofAdd (1 : ZMod f) ^ k * 1 ^ l
      rw [one_pow, mul_one, ← ofAdd_nsmul, Nat.smul_one_eq_cast,
        ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
    · change (coords x).2 = 1 ^ k * Multiplicative.ofAdd (1 : ZMod 2) ^ l
      rw [one_pow, one_mul, ← ofAdd_nsmul, Nat.smul_one_eq_cast,
        ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
  exact (hx.symm ▸ H.mul_mem (H.pow_mem hfH k) (H.pow_mem hgH l))


open scoped MatrixGroups
open E6ZeroOrientedJordanInputsR57
open NumberField AbelianTwoSemidirectGeometry E6ZeroNeutralParameterOrderR56
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter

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



variable {N S O P Q : Type} [Group N] [Group S] [Group O] [Group P]
  [Group Q] [Finite Q] [Group.IsPerfect Q] [Finite N] [Finite S] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (phi : O × P →* MulAut N) (action : O × P →* MulAut S)
  (q : N →* S) (hq : Function.Surjective q)
  (hqaction : ∀ e, q.comp (phi e).toMonoidHom = (action e).toMonoidHom.comp q)

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ
  phi action q hq hqaction in
/-- The fixed-label original branch for the prescribed centre-trivial
character, using the actual forward regular-dual quotient and a universal
restriction clause at explicit eligible lifts. Selection, ordinary matrix
descent, the three labels and return to the full stabilizer are deductions. -/
theorem from_original_constant_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ l, J jParameter l ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J jParameter) hfamily unipotent)
    (label0 : Triple 3) (hconstant : Fixed label0)
    (eNM : N ≃* M) (eQN : Q ≃* N)
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : S →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f] [NeZero p0] [CharP L p0]
    (hp : p0.Prime) (hp5 : 5 ≤ p0) (hK : Nat.card K = p0 ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p0) (hcop : Nat.Coprime 24 p0)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (S ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : S ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* S)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x))
    (hgraphCoord : coords graph = (1, Multiplicative.ofAdd 1))
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hkerQ : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hcentral : chiQ.centralCharacter = 1)
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl (jAut z x) =
      z * SemidirectProduct.inl x * z⁻¹)
    (delta : MulAut S)
    (hform : ∀ a : MulAut S, ∃ b : Ambient action, ∃ k : Fin 3,
      a = jAut b * delta ^ (k : ℕ))
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hnoncomm : ¬ IsMulCommutative (normalN action))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : ∀ eta : OrdinaryIrreducibleCharacter Q, BrauerRealisationInput eta.automorphismStabilizer)
    (hBU : ∀ eta : OrdinaryIrreducibleCharacter Q, ∀ H : Subgroup eta.automorphismStabilizer, BrauerRealisationInput H)
    {Vdual G Label : Type} [Group Vdual] [Group G]
    (hCS2 : ∀ eta : Irr N,
      (∀ x : O × P, ∀ n : N, eta (phi x n) = eta n) →
        Nonempty (CharacterExtensions (normalN phi) (bottomCharacter phi eta)))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e + 1))
    (hAN : BrauerRealisationInput (Ambient phi))
    (hNN : BrauerRealisationInput (normalN phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (series : Label → Set (Irr N)) (label : Label)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (parameter : Label → G) (Fdual : G →* G)
    (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → Vdual →* G) (zeta3 zeta6 : Vdual)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hneutral : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hfixedParameter : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p0 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val))
    (hpiSquare : ∀ x, pi x = q (eQN x))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullbackOfEquiv (eQN.trans eNM).symm)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J jParameter label0, hfamily label0⟩))
    (deltaN : MulAut N)
    (hdeltaSquare : ∀ n, q (deltaN n) = delta (q n))
    (hPacket : ∀ l : Triple 3, Fixed l →
      ∃ packetTorsor : Torsor C3 (Packet (M.subtype.comp eNM.toMonoidHom) (J jParameter l)),
        letI := packetTorsor
        ∀ (theta : Packet (M.subtype.comp eNM.toMonoidHom) (J jParameter l)) n,
          (generator • theta).val n = theta.val (deltaN n))
    (hN : BrauerRealisationInput N)
    (hgammaSquare : ∀ n, (eNM (phi graph n) : Gtilde) = gammaT (eNM n : Gtilde))
    (hphiSquare : ∀ n, (eNM (phi field n) : Gtilde) = phiT (eNM n : Gtilde))
    (hgammaDelta : ∀ n, deltaN (phi graph n) = phi graph (deltaN.symm n))
    (hpmod3 : p0 % 3 = 2)
    (hphiDelta : ∀ n, phi field (deltaN n) = (deltaN ^ p0) (phi field n))
    (upSeries : JDual → Set (Irr Gtilde))
    (hCanonicalSeries : ∀ l, J jParameter l ∈ upSeries jParameter)
    (dualQuotient : JDual →* G) (hDualParameter : dualQuotient jParameter = s)
    (jSemisimple : JDual → Prop) (hJSemisimple : jSemisimple jParameter)
    (hRestrictionSeries : ∀ t : Label,
      semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ jLift : JDual, jSemisimple jLift → dualQuotient jLift = parameter t →
      ∀ upper ∈ upSeries jLift, ∀ theta : Irr N,
        Irr.LiesAbove (M.subtype.comp eNM.toMonoidHom) theta upper → theta ∈ series t) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField (24 * p0) ∧ R.pair.alpha.degree = 1 := by
  classical
  let jN : N →* Gtilde := M.subtype.comp eNM.toMonoidHom
  have hupper := E6ZeroOrientedJordanInputsR57.cubic_field_bound
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta label0
  have hconjugate := E6ZeroOrientedJordanInputsR57.conjugate_value
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta dualTorus hsTorus
    conjugationLabel hconjugation v hvTorus hvs hflip label0
  have hupperRational := constant_upper_rational (J jParameter) label0 hconstant hupper hconjugate
  obtain ⟨packetTorsor, htranslate⟩ := hPacket label0 hconstant
  letI : Torsor C3 (Packet jN (J jParameter label0)) := packetTorsor
  have hflipFixed : flip label0 = label0 := by
    have h : ∀ l : Triple 3, Fixed l → flip l = l := by decide
    exact h label0 hconstant
  have hgammaUpper (t : Gtilde) : J jParameter label0 (gammaT t) = J jParameter label0 t := by
    rw [E6ZeroOrientedJordanInputsR57.graph_value jParameter J gammaT hgraphJ, hflipFixed]
  have hphiUpper (t : Gtilde) : J jParameter label0 (phiT t) = J jParameter label0 t := by
    have h := (E6ZeroOrientedJordanInputsR57.field_value jParameter hs J dualTorus hsTorus
      conjugationLabel hconjugation v hvTorus hvs hflip phiT p0 hfieldJ label0 t).2 hpmod3
    simpa only [hflipFixed] using h
  have hcommute : Function.Commute (phi graph) (phi field) := by
    intro n
    simpa only [map_mul, MulAut.mul_apply] using
      congrArg (fun x : O × P => phi x n) houter.eq.symm
  obtain ⟨hpacketRational, theta0, hthetaGraph, hthetaField⟩ :=
    selected_packet_inputs jN (J jParameter label0) deltaN htranslate hT hN hupperRational
      (phi graph) (phi field) gammaT phiT hgammaSquare hphiSquare
      hgammaUpper hphiUpper hgammaDelta hcommute
  have hgiven : Irr.LiesAbove jN
      (Irr.ofOrdinary (chiQ.pullbackOfEquiv eQN.symm)) (J jParameter label0) := by
    obtain ⟨theta, c, hconstituent, horbit⟩ := hStep3
    have hrestrict := E6ZeroOriginalGivenCharacterR58.component_orbit_restriction
      M Eset (J jParameter) hfamily unipotent uniform label0 theta c horbit
    let chiM : M → ℂ := fun m => chiQ.character ((eQN.trans eNM).symm m)
    have hmem : characterInnerProduct chiM (fun m : M => J jParameter label0 m) ≠ 0 := by
      change characterInnerProduct chiM (fun m : M => theta.val m) ≠ 0 at hconstituent
      have heq : (fun m : M => theta.val m) = (fun m : M => J jParameter label0 m) :=
        funext hrestrict
      rw [heq] at hconstituent
      exact hconstituent
    have hpair := VirtualFiberProduct.pairing_comp_equiv eNM chiM
      (fun m : M => J jParameter label0 m)
    have hpull : (fun n : N => chiM (eNM n)) =
        (fun n : N => chiQ.character (eQN.symm n)) := by
      funext n
      change chiQ.character (eQN.symm (eNM.symm (eNM n))) = _
      rw [eNM.symm_apply_apply]
    rw [hpull] at hpair
    change characterInnerProduct (fun n : N => chiQ.character (eQN.symm n))
      (fun n : N => J jParameter label0 (jN n)) ≠ 0
    intro hz
    exact hmem (hpair.symm.trans hz)
  obtain ⟨eQ, selected, rho, labels, hselectedGiven, hselected,
    htrace, hinflate, hlabels, hzero, htransport⟩ :=
    selected_coordinates jN (J jParameter label0) deltaN htranslate chiQ eQN hgiven
      theta0 q pi hpi hpiSquare hkerQ hcentral delta hdeltaSquare
  have hselectedRational : theta0.val.field = ⊥ := hpacketRational theta0
  have hinv : ∀ x : O × P, ∀ n : N, theta0.val (phi x n) = theta0.val n :=
    fixed_of_coordinates phi theta0.val field graph f coords hfieldCoord hgraphCoord
      hthetaField hthetaGraph
  have hocc : theta0.val ∈ series label := by
    apply hRestrictionSeries label ?_ ?_ jParameter hJSemisimple
      (hDualParameter.trans hparameter.symm) (J jParameter label0)
      (hCanonicalSeries label0) theta0.val theta0.property
    · rw [hparameter]
      exact hsemisimple
    · rw [hparameter]
      exact hfixedParameter
  obtain ⟨selectedPair, hpairField, hpairDegree⟩ :=
    E6ZeroOrbitOddSplitSeriesR57.from_original_neutral_series
      phi action q hq hqaction theta0.val rho htrace hselectedRational
      F tau i hi field graph hcompat hgraph houter f e m p0 hp hp5 hK hf hk hcop
      coords hfieldCoord hO hL hA hpower hfixed B hgraphB hLangB htF
      j hker hjB hFj hgraphCoord pi hpi hkerQ selected hinflate jAut hjAut hconj
      delta labels hlabels hzero htransport hform lift hlift hnoncomm hSub
      (hBB selected) (hBU selected) hCS2 hP hcardP hAN hNN hI hinv
      series label hocc hpartition perm hperm Fbasis C hSerre hNavarro
      parameter Fdual semisimple Good hgoodE6 evaluate zeta3 zeta6 h3 h6 k
      b z s hz hz3 hneutral hparameter hsemisimple hfixedParameter componentOrder
      hcomponent hmodels CEblocks hblocks hCEpublished
  have hstabilizer := TypeASourceTransportR43.stabilizer_map_of_trace
    (rho := selected) chiQ eQ hselectedGiven
  let R := TypeASourceTransportR43.onEquiv selectedPair chiQ eQ hselectedGiven
    chiQ.automorphismStabilizer hstabilizer
  refine ⟨R, ?_, ?_⟩
  · change selectedPair.pair.alpha.field = cyclotomicField (24 * p0)
    exact hpairField
  · change selectedPair.pair.alpha.degree = 1
    exact hpairDegree

end Feit.E6ZeroConstantMinusGivenQuotientR66
