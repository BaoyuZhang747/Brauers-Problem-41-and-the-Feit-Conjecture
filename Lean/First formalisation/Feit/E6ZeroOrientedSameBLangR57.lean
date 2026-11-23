import Feit.E6ZeroOrientedCanonicalPhaseR57
import Feit.E6ZeroNeutralCyclicR55

/-! Original oriented ZERO SAME-j Lang attachment in the actual cyclic actor.
E models the chosen e (field or graph-field); its f-th iterate is the actual
rational structure. No graph involution is placed inside the cyclic stabilizer:
the retained general Lang theorem is used with its auxiliary automorphism equal
to identity. The upper selects j first, then the SAME B supplies one inverse-
power Lang witness and the original standard-root line is transported by it.
The resulting lift has h^f=cprime, not h^f=1. Actual generator/finite-point/B,
series and cover interpretation remain internal application data. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedSameBLangR57
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

/-- Apply the retained Lang transport to the already selected phase. The
cyclic actor has order f, but the same nonpure lift retains cprime upstairs. -/
theorem same_phase_lang
    {N Z : Type} [Group N] [Finite N] [Group Z]
    (phi : MulAut N) (a m kappa : ℕ) [NeZero kappa]
    (horder : orderOf phi = 2 ^ a * m) (j : Fin (2 ^ a))
    (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    (a0 : N) (haB : i a0 ∈ B) (hEa : E (i a0) = i a0)
    (horder0 : orderOf a0 = 24 * kappa)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa)) :
    ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * j.val))))⁻¹ ∧
      ∃ x g : N,
        i x = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift E b ∧
        orderOf x = 24 * kappa ∧
        (let h : Ambient phi := ⟨g,generatorAut phi⟩
         h ^ (2 ^ a * m) = SemidirectProduct.inl ((x ^ kappa) ^ (m * j.val)) ∧
         Commute h (SemidirectProduct.inl x)) ∧
        ∃ lambda : Subgroup.zpowers x →* ℂˣ,
          lambda ⟨x, Subgroup.mem_zpowers x⟩ = CyclicComplexPairingR3.complexRoot (24 * kappa) ∧
          characterField (fun y => (lambda y : ℂ)) = cyclotomicField (24 * kappa) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase a j)) ^ (2 ^ a * m) =
            lambda ((⟨x, Subgroup.mem_zpowers x⟩ ^ kappa) ^ (m * j.val)) ∧
          ∀ (y0 : Subgroup.zpowers a0) (y : Subgroup.zpowers x),
            i (y : N) = b * i (y0 : N) * b⁻¹ → lambda y = lambda0 y0 := by
  obtain ⟨b,hb,hLang,x,g,hx,hg,hord,_,_,hgeom,lambda,hvalue,hfield,hvalues⟩ :=
    E6ZeroNeutralCyclicR55.same_B_lang_line E (MonoidHom.id Z)
      (Subgroup.zpowers phi).subtype i hi (generatorAut phi) 1 hcompat
      (by intro n; simp) (Commute.one_right _) (2 ^ a * m)
      (by intro x hx _; exact hfixed x hx) B (by intro x hx; rfl) hLangB
      (by intro x; rfl) a0 haB hEa (kappa * (m * j.val)) (24 * kappa)
      (Nat.mul_pos (by decide) (NeZero.pos kappa)) horder0 lambda0 hvalue0
  have hphi : phi ^ (2 ^ a * m) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one phi
  have hgen : generatorAut phi ^ (2 ^ a * m) = 1 := by
    apply Subtype.ext
    exact hphi
  refine ⟨b,hb,hLang,x,g,hx,hg,hord.trans horder0,?_,lambda,hvalue,hfield,?_,hvalues⟩
  · refine ⟨?_,hgeom.2.1⟩
    simpa only [hgen,map_one,mul_one,pow_mul] using hgeom.1
  · exact E6ZeroNeutralPhaseCallersR55.standardPhase_power
      ⟨x, Subgroup.mem_zpowers x⟩ lambda a m kappa (2 ^ a * m) j
      (Nat.mul_comm _ _) hvalue

/-- One original upper selection and one phase determine the one B-Lang
witness and transported line. Actual geometric population remains explicit. -/
theorem from_original_neutral_series
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : rho.field = cyclotomicField 3)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal phi))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series label)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (kappa : ℕ) [NeZero kappa] (hkappa : 0 < kappa)
    (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (p componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal phi), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal phi)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal phi), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal phi) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal phi))
          (CEblocks ell hell t) => psi.val.val))
    {Z : Type} [Group Z] (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    (a0 : N) (haB : i a0 ∈ B) (hEa : E (i a0) = i a0)
    (horder0 : orderOf a0 = 24 * kappa)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), X (b : Ambient phi) ∈ rho.field) ∧
      (CharacterExtensions.restriction (normal phi) (embedded phi rho)
        (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left X).val.field = rho.field ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * (3 * kappa)) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        X (b : Ambient phi) ∈ cyclotomicField (8 * (3 * kappa))) ∧
      X.val.conductor ∣ 8 * 2 ^ a * (3 * kappa) ∧
      ∃ j : Fin (2 ^ a),
        CyclicNormExtensionReturns.returnLine (normal phi) (embedded phi rho) X
          (cyclotomicField (24 * kappa))
          ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
          (cubic_base_bound phi rho hfield kappa) hA
          (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
          (QuotientGroup.mk' (normal phi) (generatorElement phi)) =
        CyclotomicKummerCocycle.complexRatio
          (E6ZeroNeutralPhaseCallersR55.standardPhase a j)
          (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop).val ∧
    ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * j.val))))⁻¹ ∧
      ∃ x g : N,
        i x = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift E b ∧
        orderOf x = 24 * kappa ∧
        (let h : Ambient phi := ⟨g,generatorAut phi⟩
         h ^ (2 ^ a * m) = SemidirectProduct.inl ((x ^ kappa) ^ (m * j.val)) ∧
         Commute h (SemidirectProduct.inl x)) ∧
        ∃ lambda : Subgroup.zpowers x →* ℂˣ,
          lambda ⟨x, Subgroup.mem_zpowers x⟩ = CyclicComplexPairingR3.complexRoot (24 * kappa) ∧
          characterField (fun y => (lambda y : ℂ)) = cyclotomicField (24 * kappa) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase a j)) ^ (2 ^ a * m) =
            lambda ((⟨x, Subgroup.mem_zpowers x⟩ ^ kappa) ^ (m * j.val)) ∧
          ∀ (y0 : Subgroup.zpowers a0) (y : Subgroup.zpowers x),
            i (y : N) = b * i (y0 : N) * b⁻¹ → lambda y = lambda0 y0 := by
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,j,hj⟩ :=
    E6ZeroOrientedCanonicalPhaseR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa hk hcop residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 p componentOrder hchar
      hcomponent hmodels CEblocks hblocks hCEpublished
  exact ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,j,hj,
    same_phase_lang phi a m kappa horder j E i hi hcompat hfixed B hLangB
      a0 haB hEa horder0 lambda0 hvalue0⟩

end Feit.E6ZeroOrientedSameBLangR57
