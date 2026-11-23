import Feit.E7OrderThreeOriginalJordanR44
import Feit.E7OrderThreeParentExtensionsR43
import Feit.E7RationalOriginalCoverR44

/-! The original all33 parent extension, with its Jordan fields and actual
stable block-basis derived. The same full labels feed restriction/exhaustion,
central triviality, and one rational-middle parent with modulus 24*f2*p.
Exact central-twist/isotypy, CE fixed-convention and group dictionaries remain
cited source inputs. This is not yet the all33 full-actor matched-pair union. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderThreeOriginalParentsR44
open NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7RationalOriginalCoverR44 E7OrderThreeOriginalJordanR44
open scoped BigOperators

theorem original_all33_parents
    {A D N U W : Type} [Group A] [Finite A] [Group D] [Group N] [Finite N]
    [Group W] [Fintype W] (G : Subgroup A) [G.Normal] (phi : A)
    (hsplit : G.IsComplement' (Subgroup.zpowers phi))
    (s : D) (hs : orderOf s = 3)
    (factorDegrees : Labels → ℕ × ℕ)
    (J : F4IsolatedJordanAdapterR34.JordanSource s (MulAut.conjNormal phi : MulAut G)
      3 factorDegrees)
    (n : D) (hn : n * s * n⁻¹ = s⁻¹)
    (unipotent : Labels → Irr (Subgroup.centralizer ({s} : Set D)))
    (hunipotentRat : ∀ i x, ∃ q : ℚ, unipotent i x = (q : ℂ))
    (cover : U → Subgroup.centralizer ({s} : Set D))
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rhoW : Labels → Irr W) (R : W → U → ℂ) (scale : Labels → ℂ) (z : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rhoW i (w * z) * R w x)
    (wop : W) (hwop : Commute wop z) (opposition field : U → U)
    (hopposition : ∀ i x,
      unipotent (J.conjugationLabel s⁻¹ n i) (cover x) =
        unipotent i (cover (opposition x)))
    (hoppositionR : ∀ w x, R w (opposition x) = R (wop * w * wop⁻¹) x)
    (hfield : ∀ i x, unipotent (J.fieldLabel i) (cover x) =
      unipotent i (cover (field x)))
    (hfieldR : ∀ w x, R w (field x) = R w x)
    (hcoefficient : ∀ tau i x,
      unipotent (J.coefficientLabel tau i) x = tau (unipotent i x))
    (hidentity : ∀ i, J.conjugationLabel s 1 i = i)
    (hchoice : ∀ t w v, w * s * w⁻¹ = t → v * s * v⁻¹ = t →
      J.conjugationLabel t w = J.conjugationLabel t v)
    (power : ℕ) (hpower : power.Coprime 3)
    (hparameter : J.fieldParameter = s ^ power)
    (series : D → Set (Irr G)) (labelsD : Labels ≃ series s)
    (hcharacters : ∀ i, (labelsD i).val = J.character s i)
    (zdual : D) (hzdual : orderOf zdual = 2) (hzcentral : zdual ∈ Subgroup.center D)
    (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (series t) (series u))
    (S : Subgroup G) [S.Normal] (epsilon : G ⧸ S →* ℂˣ)
    (hindex : Nat.card (G ⧸ S) = 2) (hne : epsilon ≠ 1)
    (htwist : ∀ chi ∈ series s,
      chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ series (zdual * s))
    (pi : N →* S) (hpi : Function.Surjective pi) (Z : Subgroup N) (hker : pi.ker = Z)
    (EN : Set (Irr N)) (labelsN : Labels ≃ EN)
    (hSFTV : ∀ chi ∈ series s, ∀ theta : Irr N,
      Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN)
    (a m : ℕ) (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
    (hA : BrauerRealisationInput A) (hG : BrauerRealisationInput G)
    (hB : BrauerRealisationInput (overgroup G phi (2 ^ a)))
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (Kchar : IntermediateField ℚ ℂ) [NumberField Kchar]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput G)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis G (C ell hell) Kchar (series s)) :
    Nat.card EN = 33 ∧
      (∀ theta : EN, ∀ x : N, x ∈ Z → theta.val x = theta.val 1) ∧
      ∀ theta : EN, ∃ X : Irr A,
        (∀ x : N, X (G.subtype (S.subtype (pi x))) = theta.val x) ∧
        (∀ b : overgroup G phi (2 ^ a), X (b : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
        X.field ≤ cyclotomicField (24 * 2 ^ a * p) ∧
        X.conductor ∣ 24 * 2 ^ a * p := by
  have hf := original_series_fields s hs (MulAut.conjNormal phi : MulAut G) factorDegrees J n hn
    unipotent hunipotentRat cover hres rhoW R scale z hformula wop hwop opposition field
    hopposition hoppositionR hfield hfieldR hcoefficient hidentity hchoice power hpower
    hparameter (series s) labelsD hcharacters
  have hdisjoint := hpartition s (zdual * s)
    (E7OrderThreeTwistedSeriesR43.not_isConj s zdual hs hzdual hzcentral)
  have hstable : OrdinaryCharacterAction.IsStable
      (MulAut.conjNormal : A →* MulAut G) (series s) := by
    intro g chi hchi
    have hinv := E7RationalParentInvarianceR43.ambient_fixed G phi hsplit chi
      (hf.2 ⟨chi,hchi⟩).2
    rw [(Irr.automorphism_eq_self_iff _ chi).mpr (hinv g)]
    exact hchi
  have hpub : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 →
      ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧
        (C ell hell).NavarroStableTraceInput G := by
    intro ell hell h2 hnr
    exact hpublished ell hell (outside_radius p ell hell h2 hnr).1
      (outside_radius p ell hell h2 hnr).2
  have hsets : ∀ chi : series s, ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 →
      ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt G (complement phi m) chi.val ell (C ell hell)) := by
    intro chi ell hell h2 hnr
    letI : Fact ell.Prime := ⟨hell⟩
    have hadm := outside_radius p ell hell h2 hnr
    exact ⟨{
      ordinary := series s
      blocks := seriesBlocks G (C ell hell) Kchar (series s)
      ordinary_stable := fun g psi hpsi => hstable g.val psi hpsi
      blocks_stable := fun g b hb => seriesBlocks_stable G (C ell hell) Kchar
        (hpub ell hell h2 hnr).1 (series s) hstable g.val b hb
      basis := hCE ell hell hadm.1 hadm.2
      contains := chi.property }⟩
  have hparents := E7OrderThreeParentExtensionsR43.all33_parent_extensions G phi hsplit
    S (series s) (series (zdual * s)) epsilon hindex hne hdisjoint htwist
    pi hpi Z hker EN labelsD labelsN hSFTV (fun chi => (hf.2 chi).1)
    (fun chi => (hf.2 chi).2) a m ho hm hA hG hB (conductorRadius p)
    (conductorRadius_pos p hp) C hpub hsets
  have hcentral := (E7OrderThreeTwistedSeriesR43.original_all33 s zdual hs hzdual hzcentral
    series hpartition S epsilon hindex hne htwist pi hpi Z hker EN labelsD labelsN hSFTV).2
  obtain ⟨lift, htrace, hcentral⟩ := hcentral
  have hnumber : 8 * 2 ^ a * conductorRadius p = 24 * 2 ^ a * p := by
    have hp3 : p ≠ 3 := by omega
    simp only [conductorRadius, if_neg hp3]
    ring
  refine ⟨hparents.1, hcentral, ?_⟩
  simpa only [hnumber] using hparents.2

end Feit.E7OrderThreeOriginalParentsR44
