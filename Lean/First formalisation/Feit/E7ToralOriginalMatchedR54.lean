import Feit.E7OriginalProductCarrierFamilyR54
import Feit.E7ToralBrauerCarrierR54
import Feit.E7ToralTwoPrimeUpperR54

/-! Original toral composition on one actual normal group. The intermediate
lemma consumes the selected upper character, but the final theorem constructs
that character from the selective middle action and precise basic-set inputs.
Both construct the product line, Lang lifts, Brauer matrices, phase and common
returns internally. Actual E7 geometry and cyclotomic coordinates remain raw
application data; no exhaustive family or full-actor claim is made here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralOriginalMatchedR54
open E7ToralRawCarrierR54 FiniteTorusCharacterFourierR3
open CyclicSemidirectDetectorGeometry CharacterExtensions SourceCyclicConductorR2

variable {A F L T : Type} [Group A] [Finite A]
  [Field F] [Field L] [Algebra F L] [CommGroup T]
  (N : Subgroup A) [N.Normal] (theta : OrdinaryIrreducibleCharacter N)
  (phi : A) (hsplit : N.IsComplement' (Subgroup.zpowers phi))
  (a b m : ℕ) (ho : orderOf phi = (2^a * 3^b) * m)
  (iota : Matrix.SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)
  (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
  (hnoncomm : ¬ IsMulCommutative N)
  (hcenter2 : ∀ z : Subgroup.center N, z ^ 2 = 1)
  (hCN : Subgroup.centralizer (N : Set A) ≤ N)
  (c : Lˣ) (B p : ℕ) [CharP F p] (hc : orderOf c = B)
  (hBpos : 0 < B) (hp : 0 < p) (hcoprime : B.Coprime p)
  (zetaB zetap : ℂˣ) (hzetaB : IsPrimitiveRoot (zetaB : ℂ) B)
  (hzetap : IsPrimitiveRoot (zetap : ℂ) p)
  (E : IntermediateField ℚ ℂ) [Normal ℚ E]
  (hKE : cyclotomicField (B*p) ≤ E) (hE : E ≤ cyclotomicClosure)
  (tauU tauV : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
  (hgenerate :
    Subgroup.zpowers (CyclicNormGaloisRestriction.restriction
      (cyclotomicField (B*p)) E hKE hE tauU) ⊔
    Subgroup.zpowers (CyclicNormGaloisRestriction.restriction
      (cyclotomicField (B*p)) E hKE hE tauV) = ⊤)
  (hperiodU : (CyclicNormGaloisRestriction.restriction
    (cyclotomicField (B*p)) E hKE hE tauU) ^ (2^a) = 1)
  (hperiodV : (CyclicNormGaloisRestriction.restriction
    (cyclotomicField (B*p)) E hKE hE tauV) ^ (3^b) = 1)
  (hfixU : ∀ x : cyclotomicClosure, x ^ (3^b) = 1 → tauU.val x = x)
  (hfixV : ∀ x : cyclotomicClosure, x ^ (2^a) = 1 → tauV.val x = x)
  (z : cyclotomicClosureˣ) (hzE : (z : ℂ) ∈ E)
  (hzbase : (((z : cyclotomicClosure) ^ (2^a * 3^b)) : ℂ) ∈ cyclotomicField (B*p))
  (hrU : IsPrimitiveRoot
    (CyclotomicKummerCocycle.ratio z tauU.val : cyclotomicClosure) (2^a))
  (hrV : IsPrimitiveRoot
    (CyclotomicKummerCocycle.ratio z tauV.val : cyclotomicClosure) (3^b))
  (hphase : (zetaB : ℂ) * (zetap : ℂ) = (z : ℂ) ^ (2^a * 3^b))
  (psi : MulAut T)
  (hLang : ∀ t : T, ∃ x : T, x⁻¹ * (psi ^ ((2^a * 3^b) * m)) x = t)
  (torusMap : fixedTorus psi ((2^a * 3^b) * m) →* A)
  (hF : ∀ t, phi * torusMap t =
    torusMap (torusAutomorphism psi ((2^a * 3^b) * m) t) * phi)
  (hTN : ∀ t, torusMap t ∈ N)
  (hphiZ : ∀ z : Subgroup.center N, Commute phi ((z : N) : A))
  (dT uT : fixedTorus psi ((2^a * 3^b) * m))
  (hdT : torusAutomorphism psi ((2^a * 3^b) * m) dT = dT)
  (huT : torusAutomorphism psi ((2^a * 3^b) * m) uT = uT)
  (hdMap : torusMap dT = ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A))
  (huMap : torusMap uT = ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A))
  (hA : BrauerRealisationInput A)

include hsplit ho hker h2 hnoncomm hcenter2 hCN hc hBpos hp hcoprime hzetaB hzetap
  hgenerate hperiodU hperiodV hfixU hfixV hzE hzbase hrU hrV hphase
  hLang hF hTN hphiZ hdT huT hdMap huMap in
theorem exists_pair_of_upper
    (X : CharacterExtensions N (Irr.ofOrdinary theta))
    (hX : X.val.field ≤ E)
    (hvalues : ∀ x : (N ⊔ Subgroup.zpowers (phi ^ (2^a * 3^b)) : Subgroup A),
      X (x : A) ∈ cyclotomicField (B*p)) :
    ∃ H : Subgroup A, ∃ P : CyclotomicMatchedPairData N H theta (conjugationImage N),
      P.alpha.field = cyclotomicField (B*p) ∧
      P.upperDimension = X.val.realization.degree ∧
      HEq P.upper (hA.realise X.val.realization).representation ∧
      P.lowerDimension = 1 := by
  have hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N phi) := by
    intro q
    rw [CyclicNormCarrier.split_quotient_generator N phi hsplit]
    trivial
  have hcard : Nat.card (A ⧸ N) = (2^a * 3^b) * m := by
    rw [← Nat.card_congr (ComplementQuotientLines.quotientEquiv N
      (Subgroup.zpowers phi) hsplit).toEquiv, Nat.card_zpowers, ho]
  have hperiod : phi ^ ((2^a * 3^b) * m) = 1 := by
    rw [← ho]
    exact pow_orderOf_eq_one phi
  have hcop : (2^a).Coprime (3^b) := (by decide : Nat.Coprime 2 3).pow a b
  obtain ⟨family, htrace⟩ :=
    E7OriginalProductCarrierFamilyR54.exists_original_family_with_trace
      N theta iota basis hker h2 hnoncomm hcenter2 hCN c B p hc hBpos hp hcoprime
      zetaB zetap hzetaB hzetap phi (2^a * 3^b) m z hphase psi hLang torusMap
      hF hTN hphiZ hperiod dT uT hdT huT hdMap huMap
  obtain ⟨j, P, hfield, hdim, hupper, hlower, _, _⟩ :=
    E7ToralBrauerCarrierR54.exists_pair_from_central_trace
      N theta X hA (cyclotomicField (B*p)) E hKE hE phi hgen
      (2^a) (3^b) m (by positivity) (by positivity) hcop hcard hX hvalues
      tauU tauV hgenerate hperiodU hperiodV hfixU hfixV z hzE hzbase hrU hrV family htrace
  exact ⟨_, P, hfield, hdim, hupper, hlower⟩

variable (hm : m.Coprime 6)
  (hMiddle : BrauerRealisationInput (overgroup N phi (2^a * 3^b)))
  (hN : BrauerRealisationInput N)
  (hinv : ∀ g : A, ∀ n : N,
    (Irr.ofOrdinary theta) (MulAut.conjNormal g n) = (Irr.ofOrdinary theta) n)
  (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (htau : Function.Involutive tau)
  (hroots : ∀ z : cyclotomicClosure, z^m = 1 → tau z = z⁻¹)
  (j : MulAut (overgroup N phi (2^a * 3^b)))
  (hj : (N.subgroupOf (overgroup N phi (2^a * 3^b))).map j.toMonoidHom =
    N.subgroupOf (overgroup N phi (2^a * 3^b)))
  (hrho : ∀ n : N.subgroupOf (overgroup N phi (2^a * 3^b)),
    (normalCharacter N (Irr.ofOrdinary theta) (overgroup N phi (2^a * 3^b)) le_sup_left).closureValue
      (subgroupAut (N.subgroupOf (overgroup N phi (2^a * 3^b))) j hj n) =
      tau ((normalCharacter N (Irr.ofOrdinary theta)
        (overgroup N phi (2^a * 3^b)) le_sup_left).closureValue n))
  (hquot : ∀ x : overgroup N phi (2^a * 3^b),
    QuotientGroup.mk' (N.subgroupOf (overgroup N phi (2^a * 3^b))) (j x) =
      QuotientGroup.mk' (N.subgroupOf (overgroup N phi (2^a * 3^b))) x)
  (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)

/- The alternatives are the precise normal-character field and published
basic-set data. Neither alternative contains an upper extension or its bound.
For the actual E7 branches B*p is 24 (B=8,p=3) or B=24,p>=5. -/
include hsplit ho hker h2 hnoncomm hcenter2 hCN hc hBpos hp hcoprime hzetaB hzetap
  hgenerate hperiodU hperiodV hfixU hfixV hzE hzbase hrU hrV hphase
  hLang hF hTN hphiZ hdT huT hdMap huMap hA hm hMiddle hN hinv htau hroots hj hrho hquot in
theorem exists_pair
    (hEexact : E = cyclotomicField (B*p*(2^a * 3^b)))
    (hcase :
      (B*p = 24 ∧ (Irr.ofOrdinary theta).field ≤ cyclotomicField 24 ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
          letI : Fact ell.Prime := ⟨hell⟩
          (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
          letI : Fact ell.Prime := ⟨hell⟩
          Nonempty (BlockBasisAt N (complement phi m) (Irr.ofOrdinary theta) ell (C ell hell)))) ∨
      (B = 24 ∧ p.Prime ∧ 5 ≤ p ∧
        (Irr.ofOrdinary theta).field ≤ cyclotomicField (24*p) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
          letI : Fact ell.Prime := ⟨hell⟩
          (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
          letI : Fact ell.Prime := ⟨hell⟩
          Nonempty (BlockBasisAt N (complement phi m) (Irr.ofOrdinary theta) ell (C ell hell))))) :
    ∃ X : CharacterExtensions N (Irr.ofOrdinary theta),
      ∃ H : Subgroup A, ∃ P : CyclotomicMatchedPairData N H theta (conjugationImage N),
        X.val.field ≤ E ∧ X.val.conductor ∣ B*p*(2^a * 3^b) ∧
        P.alpha.field = cyclotomicField (B*p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧
        P.lowerDimension = 1 := by
  have hupper : ∃ X : CharacterExtensions N (Irr.ofOrdinary theta),
      (∀ x : overgroup N phi (2^a * 3^b), X (x : A) ∈ cyclotomicField (B*p)) ∧
      X.val.field ≤ E ∧ X.val.conductor ∣ B*p*(2^a * 3^b) := by
    rcases hcase with ⟨hbase, hfield, hpublished, hsets⟩ |
      ⟨hbase, hprime, hp5, hfield, hpublished, hsets⟩
    · obtain ⟨X, _, hvalues, hbound, hcond⟩ :=
        E7ToralTwoPrimeUpperR54.exists_upper_twentyFour
          N phi hsplit a b m ho hm (Irr.ofOrdinary theta) hMiddle hinv
          tau htau hroots j hj hrho hquot hA hN C hfield hpublished hsets
      refine ⟨X, ?_, ?_, ?_⟩
      · simpa only [hbase] using hvalues
      · simpa only [hEexact, hbase] using hbound
      · simpa only [hbase] using hcond
    · obtain ⟨X, _, hvalues, hbound, hcond⟩ :=
        E7ToralTwoPrimeUpperR54.exists_upper_twentyFour_prime
          N phi hsplit a b m ho hm (Irr.ofOrdinary theta) hMiddle hinv
          tau htau hroots j hj hrho hquot hA hN C p hprime hp5 hfield hpublished hsets
      refine ⟨X, ?_, ?_, ?_⟩
      · simpa only [hbase] using hvalues
      · simpa only [hEexact, hbase] using hbound
      · simpa only [hbase] using hcond
  obtain ⟨X, hvalues, hX, hcond⟩ := hupper
  obtain ⟨H, P, hfield, hdim, hmodel, hlower⟩ := exists_pair_of_upper
    N theta phi hsplit a b m ho iota basis hker h2 hnoncomm hcenter2 hCN c B p hc
    hBpos hp hcoprime zetaB zetap hzetaB hzetap E hKE hE tauU tauV
    hgenerate hperiodU hperiodV hfixU hfixV z hzE hzbase hrU hrV hphase psi hLang
    torusMap hF hTN hphiZ dT uT hdT huT hdMap huMap hA X hX hvalues
  exact ⟨X, H, P, hX, hcond, hfield, hdim, hmodel, hlower⟩

end Feit.E7ToralOriginalMatchedR54
