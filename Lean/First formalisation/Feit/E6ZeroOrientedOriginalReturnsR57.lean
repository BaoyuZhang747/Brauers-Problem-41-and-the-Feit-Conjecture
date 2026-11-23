import Feit.E6ZeroOrientedAmbientReturnsR57
import Feit.E6ZeroOrientedSameBDiagonalR57

/-! Original oriented ZERO series-to-common-return application. Select the
original upper, canonical phase and SAME B Lang data once. The literal signed
diagonal action supplies the lower geometry; Brauer's retained input realizes
that very upper, and the one prescribed lower line has all common returns.
Actual class/CE/model and B/Delta geometry remain explicit. The later simple
intersection, scalar/full actor and perfect-cover attachment remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedOriginalReturnsR57
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

/-- One original series selection produces the common-return representations;
no independent upper, phase, Lang solution, beta or Y is supplied. -/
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
      CyclicComplexPairingR3.complexRoot (24 * kappa))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ p ∨ phi d = (d ^ p)⁻¹) :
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
          (∀ (y0 : Subgroup.zpowers a0) (y : Subgroup.zpowers x),
            i (y : N) = b * i (y0 : N) * b⁻¹ → lambda y = lambda0 y0) ∧
          ∃ r : ℕ, ∃ R : Representation cyclotomicClosure (Ambient phi) (Fin r → cyclotomicClosure),
            (∀ z : Ambient phi, (R.character z : ℂ) = X z) ∧
            let L := E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x
            let DeltaA : Subgroup (Ambient phi) := Delta.map SemidirectProduct.inl
            let h : Ambient phi := ⟨g,generatorAut phi⟩
            CyclicNormCarrier.carrier (L ⊔ DeltaA) h ⊓ normal phi = L ⊔ DeltaA ∧
              ∃ beta : (L ⊔ DeltaA : Subgroup (Ambient phi)) →* ℂˣ,
                (∀ l : L, beta (Subgroup.inclusion le_sup_left l) =
                  E6ZeroAmbientCyclicLineR55.line (Subgroup.zpowers phi).subtype x lambda l) ∧
                (∀ d : DeltaA, beta (Subgroup.inclusion le_sup_right d) = 1) ∧
                characterField (fun z => (beta z : ℂ)) = cyclotomicField (24 * kappa) ∧
                ∃ Y : CyclicNormCarrier.carrier (L ⊔ DeltaA) h →* ℂˣ,
                  (∀ c : (L ⊔ DeltaA : Subgroup (Ambient phi)),
                    Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier (L ⊔ DeltaA) h) c) = beta c) ∧
                  Y (CyclicNormCarrier.generator (L ⊔ DeltaA) h) =
                    Units.map cyclotomicClosure.subtype.toMonoidHom (E6ZeroNeutralPhaseCallersR55.standardPhase a j) ∧
                  ∀ sigma : (IntermediateField.restrict
                    ((CyclicNormGeneratorLift.base_le a (B := 24) (p := kappa)).trans
                      (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
                    Nonempty (CyclotomicCommonReturn (normal phi)
                      (CyclicNormCarrier.carrier (L ⊔ DeltaA) h)
                      R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,j,hj,
    bL,hbL,hLang,x,g,hx,hg,horderx,hgeom,lambda,hvalue,hfieldL,htpower,htransport⟩ :=
    E6ZeroOrientedSameBLangR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa hk hcop residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 p componentOrder hchar
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      a0 haB hEa horder0 lambda0 hvalue0
  obtain ⟨hc,hd,hn⟩ := E6ZeroOrientedSameBDiagonalR57.same_B_diagonal_data
    phi E i hi B hEB Delta hcentral hinter a0 x g bL haB hbL hx hg p hdiagonal
  let RB := hA.realise X.val.realization
  have hR : ∀ z : Ambient phi, (RB.representation.character z : ℂ) = X z := by
    intro z
    exact (RB.affords z).trans (congrFun X.val.realization_character z)
  have hDelta : (Delta.map SemidirectProduct.inl : Subgroup (Ambient phi)) ≤ normal phi := by
    intro z hz
    obtain ⟨n,hn0,rfl⟩ := Subgroup.mem_map.mp hz
    exact (normalEquiv phi n).property
  have hreturns := E6ZeroOrientedAmbientReturnsR57.from_same_lang_data
    phi rho hfield a m kappa hk hcop horder hA X hX RB.representation hR j hj
    x g hgeom.1 hgeom.2 lambda hfieldL htpower
    (Delta.map SemidirectProduct.inl) hDelta hc hd hn
  exact ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,j,hj,
    bL,hbL,hLang,x,g,hx,hg,horderx,hgeom,lambda,hvalue,hfieldL,htpower,htransport,
    X.val.realization.degree,RB.representation,hR,hreturns⟩

end Feit.E6ZeroOrientedOriginalReturnsR57
