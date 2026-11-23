import Feit.E6ZeroOrientedJordanInputsR57
import Feit.E6ZeroOrientedRawOddMatchedR57

/-! Original oriented odd-period cover pairs from the SAME canonical Jordan
family and its literal simple restriction. The coefficient and ordinary
isogeny attachments derive the cubic field and field/graph actions used by
the existing raw generator caller. The actual generator E, odd period,
finite cyclic data, torus, simple group and cover dictionaries stay explicit.
No independent X or Y is selected by this attachment. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedJordanOddMatchedR57
open scoped MatrixGroups
open CyclicAutomorphismAmbient E6ZeroCyclicLabelsR53
open E6ZeroOrientedJordanInputsR57 (Gamma)

variable {U : Type*} [Group U] [Finite U]
  (unipotent : Triple 3 → Irr U) (hinjective : Function.Injective unipotent)
  (hrational : ∀ i, (unipotent i).field ≤ ⊥)
  (hU : BrauerRealisationInput U)
  (coefficientLabel : Gamma → Triple 3 → Triple 3)
  (hlabel : ∀ sigma i, Irr.galoisConjugate hU sigma (unipotent i) =
    unipotent (coefficientLabel sigma i))


variable {Gtilde Gdual : Type*} [Group Gtilde] [Finite Gtilde] [Group Gdual]
  (parameter : Gdual) (hs : orderOf parameter = 3)
  (hcommon : Monoid.exponent Gdual = Monoid.exponent Gtilde)
  (J : Gdual → Triple 3 → Irr Gtilde) (hT : BrauerRealisationInput Gtilde)
  (exponent : Gamma → ℕ)
  (hcoprime : ∀ sigma, Nat.Coprime (exponent sigma) (Monoid.exponent Gtilde))
  (hroot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent Gtilde = 1 →
    sigma z = z ^ exponent sigma)
  (hSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent Gtilde) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent Gtilde = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate hT sigma (J parameter i) = J (parameter ^ r) (coefficientLabel sigma i))
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)


variable (dualTorus : Subgroup Gdual) (hsTorus : parameter ∈ dualTorus)
  (conjugationLabel : Gdual → Gdual → Triple 3 → Triple 3)
  (hconjugation : ∀ t w, parameter ∈ dualTorus → w ∈ Subgroup.normalizer (dualTorus : Set Gdual) →
    w * parameter * w⁻¹ = t → ∀ i,
    J t (conjugationLabel t w i) = J parameter i)
  (v : Gdual) (hvTorus : v ∈ Subgroup.normalizer (dualTorus : Set Gdual))
  (hvs : v * parameter * v⁻¹ = parameter⁻¹)
  (hflip : ∀ i, conjugationLabel parameter⁻¹ v i = flip i)


variable (phiT gammaT : MulAut Gtilde) (p0 : ℕ)
  (hfieldJ : ∀ i g, J parameter i g = J (parameter ^ p0) i (phiT.symm g))
  (hgraphJ : ∀ i g, J parameter i g = J parameter (flip i) (gammaT.symm g))


variable {N : Type} [Group N] [Fintype N]
  (piN : Gtilde →* N) (hpiN : Function.Surjective piN)
  (rhoFamily : Triple 3 → OrdinaryIrreducibleCharacter N)
  (hinflateN : ∀ i t, J parameter i t = (rhoFamily i).character (piN t))
  (phiN gammaN : MulAut N)
  (hphiN : ∀ t, piN (phiT t) = phiN (piN t))
  (hgammaN : ∀ t, piN (gammaT t) = gammaN (piN t))


include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ hpiN hinflateN hphiN hgammaN in
theorem odd_from_original_jordan_odd_period
    {T C Q : Type} [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (E : MulAut N) (hcomm : Commute gammaN E)
    (hgenerator : (p0 % 3 = 1 ∧ E = phiN) ∨
      (p0 % 3 = 2 ∧ (E = gammaN * phiN ∨ E = phiN ^ 2)))
    (f : ℕ) (hodd : Odd f) (horder : orderOf E = f)
    (hA : BrauerRealisationInput (Ambient E))
    {K L : Type} [Field K] [Field L] [Finite K]
    [CharP L p0] [NeZero p0] (hp : p0.Prime) (hoddp : Odd p0)
    (hp5 : 5 ≤ p0) (hK : Nat.card K = p0 ^ 2) (hcop : Nat.Coprime 24 p0)
    (B : Subgroup N) (jGen : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ z, jGen z = 1 ↔ z = 1 ∨
      (z.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (z.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ z, jGen z ∈ B) (hphiJ : ∀ z, E (jGen z) = jGen z)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentralB : ∀ b ∈ B, ∀ d ∈ Delta, Commute b d)
    (hBdisjoint : B ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, E d ∈ Delta)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S).Normal]
    (hjS : ∀ z, jGen z ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, (rhoFamily label0).character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient E →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient E, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient E →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient E), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * p0) ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨hfield, hdualN, hphi, hother⟩ :=
    E6ZeroOrientedJordanInputsR57.original_rho_inputs
      unipotent hinjective hrational hU coefficientLabel hlabel
      parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta
      dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip
      phiT gammaT p0 hfieldJ hgraphJ piN hpiN rhoFamily hinflateN
      phiN gammaN hphiN hgammaN S.subtype (chi : S → ℂ)
      label0 horiented hrestrict hchiField
  have hinv : ∀ n, (rhoFamily label0).character (E n) =
      (rhoFamily label0).character n := by
    rcases hgenerator with ⟨hp1,hE⟩ | ⟨hp2,hE | hE⟩
    · rw [hE]; exact hphi hp1
    · rw [hE]; exact (hother hp2).1
    · rw [hE]; exact (hother hp2).2
  have hdualS : ∀ x : S, chi (gamma x) = star (chi x) := by
    intro x
    rw [← hrestrict (gamma x), hgammaS, hdualN, hrestrict x]
  exact E6ZeroOrientedRawOddMatchedR57.odd_from_original_odd_period
    E gammaN hcomm (rhoFamily label0) hfield hinv hdualN f hodd horder hA
    p0 hp hoddp hp5 hK hcop B jGen hker hjB hphiJ
    Delta hcentralB hBdisjoint hstable S hjS
    boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
    hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
    piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ hpiN hinflateN hphiN hgammaN in
theorem two_from_original_jordan_odd_period
    {T C Q : Type} [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (E : MulAut N) (hcomm : Commute gammaN E)
    (hchar2 : p0 = 2)
    (hgenerator : E = gammaN * phiN ∨ E = phiN ^ 2)
    (f : ℕ) (hodd : Odd f) (horder : orderOf E = f)
    (hA : BrauerRealisationInput (Ambient E))
    (B : Subgroup N) (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : u ∈ B) (htB : t ∈ B)
    (hphiu : E u = u) (hphit : E t = t)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentralB : ∀ b ∈ B, ∀ d ∈ Delta, Commute b d)
    (hBdisjoint : B ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, E d ∈ Delta)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S).Normal]
    (huS : u ∈ S) (htS : t ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, (rhoFamily label0).character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient E →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient E, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient E →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient E), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField 24 ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨hfield, hdualN, hphi, hother⟩ :=
    E6ZeroOrientedJordanInputsR57.original_rho_inputs
      unipotent hinjective hrational hU coefficientLabel hlabel
      parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta
      dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip
      phiT gammaT p0 hfieldJ hgraphJ piN hpiN rhoFamily hinflateN
      phiN gammaN hphiN hgammaN S.subtype (chi : S → ℂ)
      label0 horiented hrestrict hchiField
  have hinv : ∀ n, (rhoFamily label0).character (E n) =
      (rhoFamily label0).character n := by
    have hp2 : p0 % 3 = 2 := by rw [hchar2]
    rcases hgenerator with hE | hE
    · rw [hE]; exact (hother hp2).1
    · rw [hE]; exact (hother hp2).2
  have hdualS : ∀ x : S, chi (gamma x) = star (chi x) := by
    intro x
    rw [← hrestrict (gamma x), hgammaS, hdualN, hrestrict x]
  exact E6ZeroOrientedRawOddMatchedR57.two_from_original_odd_period
    E gammaN hcomm (rhoFamily label0) hfield hinv hdualN f hodd horder hA
    B u t hu ht hut huB htB hphiu hphit
    Delta hcentralB hBdisjoint hstable S huS htS
    boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
    hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
    piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

end Feit.E6ZeroOrientedJordanOddMatchedR57
