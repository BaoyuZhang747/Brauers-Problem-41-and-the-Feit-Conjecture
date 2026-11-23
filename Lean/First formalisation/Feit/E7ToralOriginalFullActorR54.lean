import Feit.E7ToralOriginalMatchedR54
import Feit.E7DiagonalPairFieldActorR44
import Feit.B3FaithfulSemidirectR44

/-! The original toral pair on the literal inner-field semidirect ambient,
with the full character stabilizer attached. The complement, generator order,
normal centralizer containment and field invariance are derived. No selected
upper, lower carrier, matched pair or full-action-image equality is an input.
Actual E7 geometric/arithmetic/basic-set population remains internal. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralOriginalFullActorR54
open FiniteTorusCharacterFourierR3
open CyclicSemidirectDetectorGeometry CharacterExtensions SourceCyclicConductorR2

variable {S F L T : Type} [Group S] [Fintype S]
  [Field F] [Field L] [Algebra F L] [CommGroup T]
  (sigma delta : MulAut S) (rho : OrdinaryIrreducibleCharacter S)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm sigma delta)
  (hfactor : E7DiagonalPairFieldActorR44.DiagonalFieldFactorization sigma delta rho)
  (hsquare : ∃ x : S, delta * delta = MulAut.conj x)
  (hne : ¬ ∀ x, rho.character (delta x) = rho.character x)
  (hsum : ∀ x, rho.character (sigma x) + rho.character (delta (sigma x)) =
    rho.character x + rho.character (delta x))
  (houter : ∀ q : Subgroup.zpowers sigma,
    q.val ∈ (MulAut.conj : S →* MulAut S).range → q = 1)
  (a b m : ℕ) (horder : orderOf sigma = (2^a * 3^b) * m)
  (iota : Matrix.SpecialLinearGroup MatrixSignQuotient.I F →* (CyclicAutomorphismAmbient.normal sigma))
  (basis : Module.Basis (Fin 2) F L)
  (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
  (hnoncomm : ¬ IsMulCommutative (CyclicAutomorphismAmbient.normal sigma))
  (hcenter2 : ∀ z : Subgroup.center (CyclicAutomorphismAmbient.normal sigma), z ^ 2 = 1)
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
  (torusMap : fixedTorus psi ((2^a * 3^b) * m) →* (CyclicAutomorphismAmbient.Ambient sigma))
  (hF : ∀ t, (CyclicAutomorphismRepresentationR14.generatorElement sigma) * torusMap t =
    torusMap (torusAutomorphism psi ((2^a * 3^b) * m) t) * (CyclicAutomorphismRepresentationR14.generatorElement sigma))
  (hTN : ∀ t, torusMap t ∈ (CyclicAutomorphismAmbient.normal sigma))
  (hphiZ : ∀ z : Subgroup.center (CyclicAutomorphismAmbient.normal sigma), Commute (CyclicAutomorphismRepresentationR14.generatorElement sigma) ((z : (CyclicAutomorphismAmbient.normal sigma)) : (CyclicAutomorphismAmbient.Ambient sigma)))
  (dT uT : fixedTorus psi ((2^a * 3^b) * m))
  (hdT : torusAutomorphism psi ((2^a * 3^b) * m) dT = dT)
  (huT : torusAutomorphism psi ((2^a * 3^b) * m) uT = uT)
  (hdMap : torusMap dT = ((iota (FiniteFieldMatrixCarrier.torus basis c) : (CyclicAutomorphismAmbient.normal sigma)) : (CyclicAutomorphismAmbient.Ambient sigma)))
  (huMap : torusMap uT = ((iota (FiniteFieldMatrixCarrier.unipotent basis) : (CyclicAutomorphismAmbient.normal sigma)) : (CyclicAutomorphismAmbient.Ambient sigma)))
  (hA : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient sigma))

  (hm : m.Coprime 6)
  (hMiddle : BrauerRealisationInput (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)))
  (hN : BrauerRealisationInput (CyclicAutomorphismAmbient.normal sigma))
  (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (htau : Function.Involutive tau)
  (hroots : ∀ z : cyclotomicClosure, z^m = 1 → tau z = z⁻¹)
  (j : MulAut (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)))
  (hj : ((CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b))).map j.toMonoidHom =
    (CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)))
  (hrho : ∀ n : (CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)),
    (normalCharacter (CyclicAutomorphismAmbient.normal sigma) (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)) (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)) le_sup_left).closureValue
      (subgroupAut ((CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b))) j hj n) =
      tau ((normalCharacter (CyclicAutomorphismAmbient.normal sigma) (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm))
        (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b)) le_sup_left).closureValue n))
  (hquot : ∀ x : overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b),
    QuotientGroup.mk' ((CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b))) (j x) =
      QuotientGroup.mk' ((CyclicAutomorphismAmbient.normal sigma).subgroupOf (overgroup (CyclicAutomorphismAmbient.normal sigma) (CyclicAutomorphismRepresentationR14.generatorElement sigma) (2^a * 3^b))) x)
  (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)


/- These are raw structural, source and cyclotomic coordinates on the actual
normal subgroup. The same original rho and full stabilizer are the output. -/
include hform hfactor hsquare hne hsum houter horder
  hker h2 hnoncomm hcenter2 hc hBpos hp hcoprime hzetaB hzetap
  hgenerate hperiodU hperiodV hfixU hfixV hzE hzbase hrU hrV hphase
  hLang hF hTN hphiZ hdT huT hdMap huMap hA hm hMiddle hN htau hroots hj hrho hquot in
theorem original_realization
    (hEexact : E = cyclotomicField (B*p*(2^a * 3^b)))
    (hcase :
      (B*p = 24 ∧ (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)).field ≤ cyclotomicField 24 ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
          letI : Fact ell.Prime := ⟨hell⟩
          (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput (CyclicAutomorphismAmbient.normal sigma)) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
          letI : Fact ell.Prime := ⟨hell⟩
          Nonempty (BlockBasisAt (CyclicAutomorphismAmbient.normal sigma) (complement (CyclicAutomorphismRepresentationR14.generatorElement sigma) m) (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)) ell (C ell hell)))) ∨
      (B = 24 ∧ p.Prime ∧ 5 ≤ p ∧
        (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)).field ≤ cyclotomicField (24*p) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
          letI : Fact ell.Prime := ⟨hell⟩
          (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput (CyclicAutomorphismAmbient.normal sigma)) ∧
        (∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
          letI : Fact ell.Prime := ⟨hell⟩
          Nonempty (BlockBasisAt (CyclicAutomorphismAmbient.normal sigma) (complement (CyclicAutomorphismRepresentationR14.generatorElement sigma) m) (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)) ell (C ell hell))))) :
    ∃ X : CharacterExtensions (CyclicAutomorphismAmbient.normal sigma)
        (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)),
      ∃ Q : CyclotomicMatchedPairRealization S rho
        (CyclicAutomorphismAmbient.characterStabilizer (Irr.ofOrdinary rho)),
        X.val.field ≤ E ∧ X.val.conductor ∣ B*p*(2^a * 3^b) ∧
        Q.pair.alpha.field = cyclotomicField (B*p) ∧
        Q.pair.upperDimension = X.val.realization.degree ∧
        HEq Q.pair.upper (hA.realise X.val.realization).representation ∧
        Q.pair.lowerDimension = 1 := by
  have hf := E7DiagonalPairFieldActorR44.field_fixed sigma delta rho hfactor hsquare hne hsum
  have hinv : ∀ g : CyclicAutomorphismAmbient.Ambient sigma,
      ∀ n : CyclicAutomorphismAmbient.normal sigma,
      (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm))
        (MulAut.conjNormal g n) =
      (Irr.ofOrdinary (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)) n := by
    intro g n
    obtain ⟨x, rfl⟩ := (CyclicAutomorphismAmbient.normalEquiv sigma).surjective n
    change rho.character ((CyclicAutomorphismAmbient.normalEquiv sigma).symm
      (conjugationAction (CyclicAutomorphismAmbient.normal sigma) g
        (CyclicAutomorphismAmbient.normalEquiv sigma x))) = rho.character x
    rw [CyclicAutomorphismAmbient.normalEquiv_conjugation, rho.character_conj]
    exact CyclicAutomorphismAmbient.character_zpowers_invariant sigma (Irr.ofOrdinary rho) hf g.right x
  have hCN : Subgroup.centralizer
      ((CyclicAutomorphismAmbient.normal sigma : Subgroup (CyclicAutomorphismAmbient.Ambient sigma)) :
        Set (CyclicAutomorphismAmbient.Ambient sigma)) ≤ CyclicAutomorphismAmbient.normal sigma := by
    have he := OuterSemidirectCentralizerR38.centralizer_normal (Subgroup.zpowers sigma).subtype houter
    rw [SemidirectProduct.range_inl_eq_ker_rightHom] at he
    change Subgroup.centralizer
      ((CyclicAutomorphismAmbient.normal sigma : Subgroup (CyclicAutomorphismAmbient.Ambient sigma)) :
        Set (CyclicAutomorphismAmbient.Ambient sigma)) = _ at he
    rw [he]
    rintro _ ⟨x, _, rfl⟩
    simp [CyclicAutomorphismAmbient.normal]
  obtain ⟨X, H, P, hX, hcond, hfield, hdim, hmodel, hlower⟩ :=
    E7ToralOriginalMatchedR54.exists_pair
      (CyclicAutomorphismAmbient.normal sigma)
      (rho.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv sigma).symm)
      (CyclicAutomorphismRepresentationR14.generatorElement sigma)
      (B3FaithfulSemidirectR44.complement sigma) a b m
      ((B3FaithfulSemidirectR44.generator_order sigma).trans horder)
      iota basis hker h2 hnoncomm hcenter2 hCN c B p hc hBpos hp hcoprime
      zetaB zetap hzetaB hzetap E hKE hE tauU tauV hgenerate hperiodU hperiodV
      hfixU hfixV z hzE hzbase hrU hrV hphase psi hLang torusMap hF hTN hphiZ
      dT uT hdT huT hdMap huMap hA hm hMiddle hN hinv tau htau hroots j hj hrho hquot C hEexact hcase
  let Q := B3PairedStabilizerR44.preserve_pair sigma delta rho hform hf hne P
  exact ⟨X, Q, hX, hcond, hfield, hdim, hmodel, hlower⟩

end Feit.E7ToralOriginalFullActorR54
