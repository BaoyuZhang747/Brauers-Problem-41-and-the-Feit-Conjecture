import Feit.E7OrderThreeJordanRationalityR43
import Feit.E7OrderThreeIdentityFieldR43
import Feit.E7OrderThreeTwistedSeriesR43

/-! Bind the checked Jordan deductions to the SAME full original A5 A2
partition family in e7_order_three.tex. The source character labels are
literally the canonical SV Jordan source, with the full rational centralizer.
Its finite covering image need not be surjective: only injectivity of the
restricted unipotent FAMILY is used. The shifted uniform formula retains
the unitary longest-element shift and preferred-extension scale.
The Frobenius parameter is an actual prime-to-three power; both identity
and inverse cases are handled. Original parent-character rationality and
field fixation are conclusions, not source inputs. No all-N matched pair
or source/model inhabitation claim is made here. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OrderThreeOriginalJordanR44
open PartitionJordanStringsR3
open scoped BigOperators

abbrev Labels := PartitionOf 6 × PartitionOf 3

/-- The original prime-field power is prime to the parameter order. -/
theorem prime_coprime_three (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : p.Coprime 3 :=
  (Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)

/-- The same full Jordan labels supply all33 original parent fields, with
neither an original rationality nor a field-invariance premise. -/
theorem original_series_fields
    {G D U W : Type} [Group G] [Finite G] [Group D] [Group W] [Fintype W]
    (s : D) (hs : orderOf s = 3) (phi : MulAut G)
    (factorDegrees : Labels → ℕ × ℕ)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3 factorDegrees)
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
    (ED : Set (Irr G)) (labelsD : Labels ≃ ED)
    (hcharacters : ∀ i, (labelsD i).val = J.character s i) :
    Nat.card ED = 33 ∧
      ∀ chi : ED, chi.val.field = ⊥ ∧ ∀ g, chi.val (phi g) = chi.val g := by
  have hrat := E7OrderThreeJordanRationalityR43.field_le_bot s hs phi factorDegrees J
    n hn unipotent hunipotentRat cover hres rhoW R scale z hformula wop hwop
    opposition hopposition hoppositionR hcoefficient hidentity hchoice
  have hfixedLabel (i : Labels) : J.fieldLabel i = i := by
    apply E7IsolatedJordanTransportR36.uniform_label_fixed unipotent cover hres
      rhoW R scale z hformula J.fieldLabel field 1 (Commute.one_left z) hfield
    intro w x
    simpa only [one_mul, inv_one, mul_one] using hfieldR w x
  have hfixed : ∀ i g, J.character s i (phi g) = J.character s i g := by
    rcases G2IsolatedRationalInversionR30.order_three_power s hs power hpower with h | h
    · exact E7OrderThreeIdentityFieldR43.field_fixed s phi factorDegrees J
        (hparameter.trans h) hfixedLabel
    · exact (E7IsolatedJordanTransportR36.rational_and_field_invariant s hs phi
        factorDegrees J n hn unipotent hunipotentRat cover hres rhoW R scale z
        hformula wop hwop opposition field hopposition hoppositionR hfield hfieldR
        hcoefficient hidentity hchoice (hparameter.trans h)).2
  refine ⟨E7IsolatedPartitionCensusR36.series_card ED labelsD, ?_⟩
  intro chi
  obtain ⟨i, rfl⟩ := labelsD.surjective chi
  rw [hcharacters i]
  exact ⟨le_antisymm (hrat i) bot_le, hfixed i⟩

end Feit.E7OrderThreeOriginalJordanR44
