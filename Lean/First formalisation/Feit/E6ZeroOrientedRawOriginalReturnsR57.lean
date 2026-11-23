import Feit.E6ZeroOrientedOriginalReturnsR57

/-! The original oriented series caller with its actual finite cyclic source.
The odd branch uses the literal SL2-pair image; characteristic two uses the
same commuting order-eight/order-three elements. Their prescribed standard
line is constructed before the one upper-selected Lang target is formed.
Actual CE/class/model, B geometry and combined actor interpretation remain
explicit; no full simple intersection, scalar or cover conclusion is added. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedRawOriginalReturnsR57
open scoped MatrixGroups
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

/-- Literal odd-characteristic source; the standard line is constructed. -/
theorem odd_from_original_neutral_series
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
    (componentOrder : ℕ)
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
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ kappa →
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
    {K L : Type} [Field K] [Field L] [Finite K] [CharP L kappa]
    (hp : kappa.Prime) (hp5 : 5 ≤ kappa) (hK : Nat.card K = kappa ^ 2)
    (j0 : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ y, j0 y = 1 ↔ y = 1 ∨
      (y.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (y.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ y, i (j0 y) ∈ B)
    (hEj : ∀ y, E (i (j0 y)) = i (j0 y))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ kappa ∨ phi d = (d ^ kappa)⁻¹) :
    ∃ d0 : Kˣ, orderOf d0 = 24 ∧ ∃ a0 : N,
      a0 = j0 (E6CyclicSubgroupR38.diagonalHom d0, SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
        lambda0 ⟨a0,Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (24 * kappa) ∧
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
  obtain ⟨d0,hd0,a0,ha0,haB,hEa,_,horder0,lambda0,hvalue0,_⟩ :=
    E6ZeroNeutralCyclicR55.odd_generator_line kappa hp hk hp5 hK
      i E (MonoidHom.id Z) B (fun z hz => rfl) j0 hker hjB hEj
  refine ⟨d0,hd0,a0,ha0,lambda0,hvalue0,?_⟩
  exact
    E6ZeroOrientedOriginalReturnsR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa hk hcop residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 kappa componentOrder (Or.inr rfl)
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      a0 haB hEa horder0 lambda0 hvalue0 hEB Delta hcentral hinter hdiagonal

/-- Actual characteristic two and phase exponent one remain distinct. -/
theorem two_from_original_neutral_series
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
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * 1 →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (componentOrder : ℕ)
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
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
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
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hEu : E (i u) = i u) (hEt : E (i t) = i t)
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ 2 ∨ phi d = (d ^ 2)⁻¹) :
    ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t,Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), X (b : Ambient phi) ∈ rho.field) ∧
      (CharacterExtensions.restriction (normal phi) (embedded phi rho)
        (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left X).val.field = rho.field ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * (3 * 1)) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        X (b : Ambient phi) ∈ cyclotomicField (8 * (3 * 1))) ∧
      X.val.conductor ∣ 8 * 2 ^ a * (3 * 1) ∧
      ∃ j : Fin (2 ^ a),
        CyclicNormExtensionReturns.returnLine (normal phi) (embedded phi rho) X
          (cyclotomicField (24 * 1))
          ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
          (cubic_base_bound phi rho hfield 1) hA
          (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) (by decide : Odd 1) (by decide : Nat.Coprime 24 1))
          (QuotientGroup.mk' (normal phi) (generatorElement phi)) =
        CyclotomicKummerCocycle.complexRatio
          (E6ZeroNeutralPhaseCallersR55.standardPhase a j)
          (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) (by decide : Odd 1) (by decide : Nat.Coprime 24 1)).val ∧
    ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = (i ((u * t) ^ (1 * (m * j.val))))⁻¹ ∧
      ∃ x g : N,
        i x = b * i (u * t) * b⁻¹ ∧ i g = LangNormCarrier.lift E b ∧
        orderOf x = 24 * 1 ∧
        (let h : Ambient phi := ⟨g,generatorAut phi⟩
         h ^ (2 ^ a * m) = SemidirectProduct.inl ((x ^ 1) ^ (m * j.val)) ∧
         Commute h (SemidirectProduct.inl x)) ∧
        ∃ lambda : Subgroup.zpowers x →* ℂˣ,
          lambda ⟨x, Subgroup.mem_zpowers x⟩ = CyclicComplexPairingR3.complexRoot (24 * 1) ∧
          characterField (fun y => (lambda y : ℂ)) = cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase a j)) ^ (2 ^ a * m) =
            lambda ((⟨x, Subgroup.mem_zpowers x⟩ ^ 1) ^ (m * j.val)) ∧
          (∀ (y0 : Subgroup.zpowers (u * t)) (y : Subgroup.zpowers x),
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
                characterField (fun z => (beta z : ℂ)) = cyclotomicField (24 * 1) ∧
                ∃ Y : CyclicNormCarrier.carrier (L ⊔ DeltaA) h →* ℂˣ,
                  (∀ c : (L ⊔ DeltaA : Subgroup (Ambient phi)),
                    Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier (L ⊔ DeltaA) h) c) = beta c) ∧
                  Y (CyclicNormCarrier.generator (L ⊔ DeltaA) h) =
                    Units.map cyclotomicClosure.subtype.toMonoidHom (E6ZeroNeutralPhaseCallersR55.standardPhase a j) ∧
                  ∀ sigma : (IntermediateField.restrict
                    ((CyclicNormGeneratorLift.base_le a (B := 24) (p := 1)).trans
                      (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
                    Nonempty (CyclotomicCommonReturn (normal phi)
                      (CyclicNormCarrier.carrier (L ⊔ DeltaA) h)
                      R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  obtain ⟨haB,hEa,_,ho,lambda0,hv,_⟩ :=
    E6ZeroNeutralCyclicR55.two_generator_line i E (MonoidHom.id Z) B
      (fun z hz => rfl) u t hu ht hut huB htB hEu hEt
  have horder0 : orderOf (u * t) = 24 * 1 := by simpa only [Nat.mul_one] using ho
  have hvalue0 : lambda0 ⟨u * t,Subgroup.mem_zpowers (u * t)⟩ =
      CyclicComplexPairingR3.complexRoot (24 * 1) := by simpa only [Nat.mul_one] using hv
  refine ⟨lambda0,hv,?_⟩
  exact
    E6ZeroOrientedOriginalReturnsR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis 1 (by decide : 0 < 1) (by decide : Odd 1) (by decide : Nat.Coprime 24 1) residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 2 componentOrder (Or.inl rfl)
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      (u * t) haB hEa horder0 lambda0 hvalue0 hEB Delta hcentral hinter hdiagonal

end Feit.E6ZeroOrientedRawOriginalReturnsR57
