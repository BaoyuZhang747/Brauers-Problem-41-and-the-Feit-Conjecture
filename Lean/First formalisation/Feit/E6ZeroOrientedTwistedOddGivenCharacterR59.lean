import Feit.E6ZeroOrientedJordanOddMatchedR57
import Feit.E6ZeroOriginalOrientedRestrictionR58
import Feit.E6ZeroOriginalGivenCharacterR58

/-! The original twisted odd-period branches, for either oriented label
and the GIVEN cover character. The SAME original canonical Jordan map,
interpreted through its neutral unitary centralizer, supplies the actual
matrix restriction, its cubic field and the prescribed Step3 trace.
The actual generator is phi squared. Each passed odd-period endpoint
retains ONE upper X and one phase-zero line/Y. Actual root/Frobenius,
unitary-label, component, regular-image, finite-subgroup, torus and
full cover-actor interpretations remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedTwistedOddGivenCharacterR59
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


variable {Gtilde : Type} {Gdual : Type*} [Group Gtilde] [Finite Gtilde] [Group Gdual]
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
theorem odd_from_prescribed_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ i, J parameter i ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J parameter) hfamily unipotent)
    {T C Q : Type} [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (E : MulAut N) (hcomm : Commute gammaN E)
    (hpmod3 : p0 % 3 = 2) (hE : E = phiN ^ 2)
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
    (S : Subgroup N) (himage : S = M.map piN)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S).Normal]
    (hjS : ∀ z, jGen z ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S))
    (jAut : Ambient E →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient E, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (eQM : Q ≃* M)
    (hCoverSquare : ∀ q, piN (eQM q : Gtilde) = ((piQ q : S) : N))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullback eQM.symm.toMonoidHom
          eQM.symm.surjective)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J parameter label0, hfamily label0⟩))
    (lift : Ambient E →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient E), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * p0) ∧ pair.pair.alpha.degree = 1 := by
  letI : S.Normal := by
    rw [hSkernel]
    infer_instance
  have hirred := E6ZeroOriginalOrientedRestrictionR58.original_restriction_irreducible
    M Eset (J parameter) hfamily unipotent uniform hinjective piN S himage
    label0 horiented (rhoFamily label0) (hinflateN label0)
  let chiOrd : OrdinaryIrreducibleCharacter S :=
    ⟨(rhoFamily label0).dimension, (rhoFamily label0).representation.comp S.subtype, hirred⟩
  let chi : Irr S := Irr.ofOrdinary chiOrd
  have hrestrict : ∀ s : S, (rhoFamily label0).character (s : N) = chi s := by
    intro s
    rfl
  have htoS : M ≤ S.comap piN := by
    intro t ht
    change piN t ∈ S
    rw [himage]
    exact Subgroup.mem_map.mpr ⟨t, ht, rfl⟩
  have hupper := E6ZeroOrientedJordanInputsR57.cubic_field_bound
    unipotent hinjective hrational hU coefficientLabel hlabel
    parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta label0
  have hconjugate := E6ZeroOrientedJordanInputsR57.conjugate_value
    unipotent hinjective hrational hU coefficientLabel hlabel
    parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta
    dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip label0
  have hchiField : chi.field = cyclotomicField 3 :=
    E6ZeroOrientedClassicalRestrictionR58.original_restriction_field
      (M := M) (E := Eset) (family := J parameter) (hfamily := hfamily)
      (unipotent := unipotent) (D := uniform) (pi := piN) (S := S)
      (himage := htoS) (rho := rhoFamily) (hinflate := hinflateN)
      (hinjective := hinjective) (hpi := hpiN) (i := label0)
      (horiented := horiented) (chi := chi) (hrestrict := hrestrict)
      (hupper := hupper) (hconjugate := hconjugate)
  have hCoverTrace := E6ZeroOriginalGivenCharacterR58.prescribed_cover_trace
    M Eset (J parameter) hfamily unipotent uniform hinjective label0 horiented
    piN S piQ eQM hCoverSquare (rhoFamily label0) (hinflateN label0) chiQ hStep3
  have hinflate : ∀ q, chiQ.character q = chi (piQ q) := by
    intro q
    exact (hCoverTrace q).trans (hrestrict (piQ q))
  have hgenerator : (p0 % 3 = 1 ∧ E = phiN) ∨
      (p0 % 3 = 2 ∧ (E = gammaN * phiN ∨ E = phiN ^ 2)) :=
    Or.inr ⟨hpmod3, Or.inr hE⟩
  exact E6ZeroOrientedJordanOddMatchedR57.odd_from_original_jordan_odd_period
    (unipotent := unipotent) (hinjective := hinjective) (hrational := hrational) (hU := hU)
    (coefficientLabel := coefficientLabel) (hlabel := hlabel) (parameter := parameter) (hs := hs)
    (hcommon := hcommon) (J := J) (hT := hT) (exponent := exponent)
    (hcoprime := hcoprime) (hroot := hroot) (hSV := hSV) (zeta := zeta)
    (hzeta := hzeta) (dualTorus := dualTorus) (hsTorus := hsTorus) (conjugationLabel := conjugationLabel)
    (hconjugation := hconjugation) (v := v) (hvTorus := hvTorus) (hvs := hvs)
    (hflip := hflip) (phiT := phiT) (gammaT := gammaT) (p0 := p0)
    (hfieldJ := hfieldJ) (hgraphJ := hgraphJ) (piN := piN) (hpiN := hpiN)
    (rhoFamily := rhoFamily) (hinflateN := hinflateN) (phiN := phiN) (gammaN := gammaN)
    (hphiN := hphiN) (hgammaN := hgammaN) (label0 := label0) (horiented := horiented)
    (E := E) (hcomm := hcomm) (hgenerator := hgenerator) (f := f)
    (hodd := hodd) (horder := horder) (hA := hA) (hp := hp)
    (hoddp := hoddp) (hp5 := hp5) (hK := hK) (hcop := hcop)
    (B := B) (jGen := jGen) (hker := hker) (hjB := hjB)
    (hphiJ := hphiJ) (Delta := Delta) (hcentralB := hcentralB) (hBdisjoint := hBdisjoint)
    (hstable := hstable) (S := S) (hjS := hjS) (boundary := boundary)
    (torus := torus) (connecting := connecting) (hnaturality := hnaturality) (honto := honto)
    (hcard := hcard) (P := P) (hSkernel := hSkernel) (hDeltaModel := hDeltaModel)
    (hnoncomm := hnoncomm) (chi := chi) (hrestrict := hrestrict) (hchiField := hchiField)
    (jAut := jAut) (hjAut := hjAut) (hconj := hconj) (gamma := gamma)
    (hgammaS := hgammaS) (hform := hform) (piQ := piQ) (hpiQ := hpiQ)
    (hkerQ := hkerQ) (chiQ := chiQ) (hinflate := hinflate) (lift := lift)
    (hlift := hlift) (hSub := hSub) (hBB := hBB) (hBU := hBU)

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ hpiN hinflateN hphiN hgammaN in
theorem two_from_prescribed_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ i, J parameter i ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J parameter) hfamily unipotent)
    {T C Q : Type} [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (E : MulAut N) (hcomm : Commute gammaN E)
    (hchar2 : p0 = 2)
    (hE : E = phiN ^ 2)
    (f : ℕ) (hodd : Odd f) (horder : orderOf E = f)
    (hA : BrauerRealisationInput (Ambient E))
    (B : Subgroup N) (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : u ∈ B) (htB : t ∈ B)
    (hphiu : E u = u) (hphit : E t = t)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentralB : ∀ b ∈ B, ∀ d ∈ Delta, Commute b d)
    (hBdisjoint : B ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, E d ∈ Delta)
    (S : Subgroup N) (himage : S = M.map piN)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S).Normal]
    (huS : u ∈ S) (htS : t ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers E).subtype S))
    (jAut : Ambient E →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient E, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (eQM : Q ≃* M)
    (hCoverSquare : ∀ q, piN (eQM q : Gtilde) = ((piQ q : S) : N))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullback eQM.symm.toMonoidHom
          eQM.symm.surjective)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J parameter label0, hfamily label0⟩))
    (lift : Ambient E →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient E), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField 24 ∧ pair.pair.alpha.degree = 1 := by
  letI : S.Normal := by
    rw [hSkernel]
    infer_instance
  have hirred := E6ZeroOriginalOrientedRestrictionR58.original_restriction_irreducible
    M Eset (J parameter) hfamily unipotent uniform hinjective piN S himage
    label0 horiented (rhoFamily label0) (hinflateN label0)
  let chiOrd : OrdinaryIrreducibleCharacter S :=
    ⟨(rhoFamily label0).dimension, (rhoFamily label0).representation.comp S.subtype, hirred⟩
  let chi : Irr S := Irr.ofOrdinary chiOrd
  have hrestrict : ∀ s : S, (rhoFamily label0).character (s : N) = chi s := by
    intro s
    rfl
  have htoS : M ≤ S.comap piN := by
    intro t ht
    change piN t ∈ S
    rw [himage]
    exact Subgroup.mem_map.mpr ⟨t, ht, rfl⟩
  have hupper := E6ZeroOrientedJordanInputsR57.cubic_field_bound
    unipotent hinjective hrational hU coefficientLabel hlabel
    parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta label0
  have hconjugate := E6ZeroOrientedJordanInputsR57.conjugate_value
    unipotent hinjective hrational hU coefficientLabel hlabel
    parameter hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta
    dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip label0
  have hchiField : chi.field = cyclotomicField 3 :=
    E6ZeroOrientedClassicalRestrictionR58.original_restriction_field
      (M := M) (E := Eset) (family := J parameter) (hfamily := hfamily)
      (unipotent := unipotent) (D := uniform) (pi := piN) (S := S)
      (himage := htoS) (rho := rhoFamily) (hinflate := hinflateN)
      (hinjective := hinjective) (hpi := hpiN) (i := label0)
      (horiented := horiented) (chi := chi) (hrestrict := hrestrict)
      (hupper := hupper) (hconjugate := hconjugate)
  have hCoverTrace := E6ZeroOriginalGivenCharacterR58.prescribed_cover_trace
    M Eset (J parameter) hfamily unipotent uniform hinjective label0 horiented
    piN S piQ eQM hCoverSquare (rhoFamily label0) (hinflateN label0) chiQ hStep3
  have hinflate : ∀ q, chiQ.character q = chi (piQ q) := by
    intro q
    exact (hCoverTrace q).trans (hrestrict (piQ q))
  have hgenerator : E = gammaN * phiN ∨ E = phiN ^ 2 :=
    Or.inr hE
  exact E6ZeroOrientedJordanOddMatchedR57.two_from_original_jordan_odd_period
    (unipotent := unipotent) (hinjective := hinjective) (hrational := hrational) (hU := hU)
    (coefficientLabel := coefficientLabel) (hlabel := hlabel) (parameter := parameter) (hs := hs)
    (hcommon := hcommon) (J := J) (hT := hT) (exponent := exponent)
    (hcoprime := hcoprime) (hroot := hroot) (hSV := hSV) (zeta := zeta)
    (hzeta := hzeta) (dualTorus := dualTorus) (hsTorus := hsTorus) (conjugationLabel := conjugationLabel)
    (hconjugation := hconjugation) (v := v) (hvTorus := hvTorus) (hvs := hvs)
    (hflip := hflip) (phiT := phiT) (gammaT := gammaT) (p0 := p0)
    (hfieldJ := hfieldJ) (hgraphJ := hgraphJ) (piN := piN) (hpiN := hpiN)
    (rhoFamily := rhoFamily) (hinflateN := hinflateN) (phiN := phiN) (gammaN := gammaN)
    (hphiN := hphiN) (hgammaN := hgammaN) (label0 := label0) (horiented := horiented)
    (E := E) (hcomm := hcomm) (hchar2 := hchar2) (hgenerator := hgenerator)
    (f := f) (hodd := hodd) (horder := horder) (hA := hA)
    (B := B) (u := u) (t := t) (hu := hu)
    (ht := ht) (hut := hut) (huB := huB) (htB := htB)
    (hphiu := hphiu) (hphit := hphit) (Delta := Delta) (hcentralB := hcentralB)
    (hBdisjoint := hBdisjoint) (hstable := hstable) (S := S) (huS := huS)
    (htS := htS) (boundary := boundary) (torus := torus) (connecting := connecting)
    (hnaturality := hnaturality) (honto := honto) (hcard := hcard) (P := P)
    (hSkernel := hSkernel) (hDeltaModel := hDeltaModel) (hnoncomm := hnoncomm) (chi := chi)
    (hrestrict := hrestrict) (hchiField := hchiField) (jAut := jAut) (hjAut := hjAut)
    (hconj := hconj) (gamma := gamma) (hgammaS := hgammaS) (hform := hform)
    (piQ := piQ) (hpiQ := hpiQ) (hkerQ := hkerQ) (chiQ := chiQ)
    (hinflate := hinflate) (lift := lift) (hlift := hlift) (hSub := hSub)
    (hBB := hBB) (hBU := hBU)

end Feit.E6ZeroOrientedTwistedOddGivenCharacterR59
