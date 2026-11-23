import Feit.E6ZeroOrientedNeutralUpperR57
import Feit.E6ZeroGeneratorPhaseR54
import Feit.E6ZeroNeutralPhaseCallersR55

/-! Original oriented ZERO phase selected from the SAME upper character.
The cubic odd-middle values kill the canonical return there, and the literal
generator power lies in that middle subgroup. The retained root-ratio theorem
then selects one j for the exact standard root. The original caller selects X
once and retains all of its field/conductor conclusions with that j. No phase,
return-kernel or generator-power outcome is supplied. The later SAME B/Lang,
lower line, actual group/series/cover interpretation remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedCanonicalPhaseR57
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)

/-- The same cubic normal character lies in the literal phase base. -/
theorem cubic_base_bound {N : Type} [Group N] [Finite N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfield : rho.field = cyclotomicField 3) (kappa : ℕ) :
    (embedded phi rho).field ≤ cyclotomicField (24 * kappa) := by
  letI := Fintype.ofFinite N
  rw [embedded_field,hfield]
  exact cyclotomicField_le_of_dvd (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) kappa)

/-- The canonical return of this very X determines the standard-root phase.
The return power is derived from its actual odd-middle values and membership. -/
theorem phase_for_same_upper {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfield : rho.field = cyclotomicField 3) (a kappa : ℕ) [NeZero kappa]
    (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (hA : BrauerRealisationInput (Ambient phi))
    (X : CharacterExtensions (normal phi) (embedded phi rho))
    (hmiddle : ∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
      X (b : Ambient phi) ∈ rho.field) :
    ∃ j : Fin (2 ^ a),
      CyclicNormExtensionReturns.returnLine (normal phi) (embedded phi rho) X
        (cyclotomicField (24 * kappa))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        (cubic_base_bound phi rho hfield kappa) hA
        (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' (normal phi) (generatorElement phi)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase a j)
        (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop).val := by
  have hvalues (b : B3OddMiddleDualityR44.middle phi (2 ^ a)) :
      X (b : Ambient phi) ∈ cyclotomicField (24 * kappa) := by
    have hb := hmiddle b
    rw [hfield] at hb
    exact (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) kappa)) hb
  have hg : generatorElement phi ^ (2 ^ a) ∈
      B3OddMiddleDualityR44.middle phi (2 ^ a) :=
    (show Subgroup.zpowers (generatorElement phi ^ (2 ^ a)) ≤
      B3OddMiddleDualityR44.middle phi (2 ^ a) from le_sup_right)
      (Subgroup.mem_zpowers _)
  have hp := CyclicNormExtensionReturns.returnLine_generator_pow
    (normal phi) (embedded phi rho) X (cyclotomicField (24 * kappa))
    ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
    (cubic_base_bound phi rho hfield kappa) hA
    (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left hvalues
    (generatorElement phi) (2 ^ a) hg
    (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
  exact E6ZeroGeneratorPhaseR54.phase_of_power a
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a))
    (by decide : 4 ∣ 24) hk hcop _ hp

/-- One original class-labelled series selection, followed by the phase of
that SAME upper. kappa is one in characteristic two, the prime otherwise. -/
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
    (hsemisimple : semisimple s) (hfixed : Fdual s = s)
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
          (CEblocks ell hell t) => psi.val.val)) :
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
          (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop).val := by
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor⟩ :=
    E6ZeroOrientedNeutralUpperR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed p componentOrder hchar
      hcomponent hmodels CEblocks hblocks hCEpublished
  exact ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,
    phase_for_same_upper phi rho hfield a kappa hk hcop hA X hmiddle⟩

end Feit.E6ZeroOrientedCanonicalPhaseR57
