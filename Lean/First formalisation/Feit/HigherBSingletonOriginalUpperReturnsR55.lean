import Feit.HigherBSingletonOriginalReturnsR55
import Feit.E7RationalSeriesBasicSetR44
import Feit.CyclicComplementPowerR4

/-! Construct the singleton upper extension once from the actual rational
theta and precise ordinary-series basic sets, retype that identical upper
on the original S/rho, and call the original lower/return factory once.
No upper extension, upper field bound, selected lower line or return is an
input. Theta rationality/fixation, actual semidirect and original series
interpretation remain INTERNAL application obligations. This even-field
branch does not populate the original family or establish its full actor. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalUpperReturnsR55
open NumberField CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

/-- The one original upper character retains its theta restriction and its
rational odd-middle values when viewed as an extension of the same rho. -/
theorem exists_original_upper
    {A : Type} [Group A] [Finite A]
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (phi : A) (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (a r : ℕ) (horder : orderOf phi = 2 ^ a * r) (hr : Odd r)
    (rho : Irr S) (theta : Irr D)
    (hrestriction : ∀ s : S, theta (Subgroup.inclusion hSD s) = rho s)
    (hrational : theta.field = ⊥)
    (hfixed : ∀ d : D, theta (MulAut.conjNormal phi d) = theta d)
    {T : Type} (series : T → Set (Irr D))
    (hpartition : ∀ i j (chi : Irr D), chi ∈ series i → chi ∈ series j → i = j)
    (perm : A → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hocc : theta ∈ series s)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (p : ℕ) (hp : p.Prime)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hMiddle : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D (residue ell hell) Fbasis (series s)) :
    ∃ X : CharacterExtensions S rho,
      (∀ d : D, X (d : A) = theta d) ∧
      (∀ z : overgroup D phi (2 ^ a), X (z : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
      (∀ z : overgroup D phi (2 ^ a), X (z : A) ∈ cyclotomicField (8 * p)) ∧
      X.val.conductor ∣ 8 * 2 ^ a * p := by
  obtain ⟨XD, hmiddle, hbound, hconductor⟩ :=
    E7RationalSeriesBasicSetR44.exists_same_extension_from_series D series hpartition
      perm hperm s theta hocc Fbasis phi hsplit a r horder hr hA hD hMiddle
      hrational hfixed p hp.pos residue hpublished hCE
  let X : CharacterExtensions S rho :=
    ⟨XD.val, fun z => (XD.property (Subgroup.inclusion hSD z)).trans (hrestriction z)⟩
  refine ⟨X, XD.property, hmiddle, hbound, ?_, hconductor⟩
  intro z
  exact (show (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField (8 * p) from bot_le)
    (hmiddle z)

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
  [Algebra F k] [Algebra.IsAlgebraic F k]
  {A : Type} [Group A] [Finite A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

/-- The actual upper factory precedes the one same-phase lower construction.
All upper and lower returns refer to this identical X and the single h/Y. -/
theorem exists_original_upper_lower_return
    (hiota : Function.Injective iota)
    (d : (field F L 2)ˣ) (hd8 : orderOf d = 8)
    (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (phi : A)
    (hfield : ∀ g : GL (Fin 3) k,
      phi * iota (g, 1) =
        iota (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) * phi)
    (hroot : ∀ t : k,
      phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
        iota (1, (shortHom (F := k)).rangeRestrict
          (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi)
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ S)
    (hBD : base (coefficient F L k m hcard) (basis F L 2 (by decide)) iota d ≤ D)
    (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = 2 * m)
    (a r : ℕ) (hsr : 2 * m = 2 ^ a * r)
    (hr : Odd r) (rho : Irr S) (theta : Irr D)
    (hrestriction : ∀ z : S, theta (Subgroup.inclusion hSD z) = rho z)
    (hrational : theta.field = ⊥)
    (hfixed : ∀ z : D, theta (MulAut.conjNormal phi z) = theta z)
    {T : Type} (series : T → Set (Irr D))
    (hpartition : ∀ i j (chi : Irr D), chi ∈ series i → chi ∈ series j → i = j)
    (perm : A → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hocc : theta ∈ series s)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hMiddle : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D (residue ell hell) Fbasis (series s)) :
    ∃ X : CharacterExtensions S rho,
      (∀ z : D, X (z : A) = theta z) ∧
      (∀ z : overgroup D phi (2 ^ a), X (z : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
    ∃ j : Fin (2 ^ a), ∃ x : kˣ,
      let h := ambientTorus F L k m hcard iota (x, 1) * phi
      let f := coefficient F L k m hcard
      let b := basis F L 2 (by decide)
      h * phi⁻¹ ∈ S ∧
      QuotientGroup.mk' D h = QuotientGroup.mk' D phi ∧
      h ^ (2 ^ a * r) = primeTorus F L k m hcard iota d ^ (r * (j : ℕ)) ∧
      carrier (base f b iota d) h ⊓ D = base f b iota d ∧
      ∃ betaM : (lowerMap f b iota d).range →* ℂˣ,
        characterField (fun z => (betaM z : ℂ)) = cyclotomicField (8 * p) ∧
        ∃ Y : carrier (base f b iota d) h →* ℂˣ,
          (∀ z, Y (Subgroup.inclusion
            ((lower_le_base f b iota d).trans (le_carrier _ _)) z) = betaM z) ∧
          Y (generator (base f b iota d) h) = complexRoot (8 * 2 ^ a) ^ (j : ℕ) ∧
          (∀ t, Y ⟨torusMap f b iota d t,
            le_carrier _ _
              ((show (torusMap f b iota d).range ≤ base f b iota d from le_sup_right)
                ⟨t,rfl⟩)⟩ = 1) ∧
          (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure (cyclotomicField (8 * p)) sigma →
            ∃ ellS : A ⧸ S →* ℂˣ,
              Irr.galoisConjugate hA sigma X.val =
                X.val.twist (ellS.comp (QuotientGroup.mk' S)) ∧
              LinearCharacterGalois.coefficient sigma Y =
                (ellS.comp ((QuotientGroup.mk' S).comp
                  (carrier (base f b iota d) h).subtype)) * Y) := by
  obtain ⟨X, htheta, hmiddle, hX, hvalues, hconductor⟩ :=
    exists_original_upper S D hSD phi hsplit a r (horder.trans hsr) hr
      rho theta hrestriction hrational hfixed series hpartition perm hperm s hocc
      Fbasis p hp hA hD hMiddle residue hpublished hCE
  have hphi : phi ^ (2 * m) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one phi
  have hperiod : period D phi = 2 * m :=
    (CyclicComplementPowerR4.quotient_order D phi hsplit).trans horder
  have hgen (q : A ⧸ D) : q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi) := by
    obtain ⟨z, hz⟩ :=
      (ComplementQuotientLines.quotientEquiv D (Subgroup.zpowers phi) hsplit).surjective q
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp z.property
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨i, ?_⟩
    rw [← map_zpow, hi]
    exact hz
  refine ⟨X, htheta, hmiddle, hX, ?_⟩
  exact HigherBSingletonOriginalReturnsR55.exists_original_common_return
    F L k m hcard iota hiota d hd8 p hp hodd phi hfield hroot hphi
    S D hSD hSL hBD hperiod hgen a r hsr rho X hA hX hvalues

end Feit.HigherBSingletonOriginalUpperReturnsR55
