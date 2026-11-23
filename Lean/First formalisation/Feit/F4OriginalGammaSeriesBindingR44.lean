import Feit.F4EqualIsolatedArithmeticR34
import Feit.F4IsolatedUnequalLabelInertiaR34
import Feit.F4IsolatedJordanAdapterR34
import Feit.G2NonsplitOriginalSeriesBindingR43

/-! Bind the original exceptional F4 isotypy to its actual ordered Jordan
labels. The source is SFTV covariance with the positive paired dual isotypy,
its root-factor degree swap and geometric preservation of the order-three
class. Centralizer Lang and the retained factor-degree arithmetic derive
the literal character swap. The unchanged original character's full inertia
then follows from the retained native unequal-label theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4OriginalGammaSeriesBindingR44
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedFieldParameterR30 EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient

private theorem degrees_injective (q : ℕ) (hq : 2 ≤ q) (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q) :
    Function.Injective (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)) := by
  have hd : ∀ i j t, degree i * degree j = degree t * degree t → i = t ∧ j = t := by
    rcases hshape with h | h
    · subst degree
      exact F4EqualIsolatedArithmeticR34.split_diagonal_degree_unique q hq
    · subst degree
      exact F4EqualIsolatedArithmeticR34.unitary_diagonal_degree_unique q hq
  have hi : Function.Injective degree := by
    intro i j hij
    exact (hd i j i (congrArg (fun z => degree i * z) hij.symm)).2.symm
  intro a b hab
  exact Prod.ext (hi (congrArg Prod.fst hab)) (hi (congrArg Prod.snd hab))

/-- The raw paired-isotypy identity yields the character swap on the SAME
original parameter, rather than assuming that final swap. -/
theorem original_gamma_swap {S D : Type*} [Group S] [Group D]
    (q : ℕ) (hq : 2 ≤ q) (F delta : MulAut D)
    (hcomm : ∀ x, F (delta x) = delta (F x)) (t : fixedSubgroup F)
    (phi gamma : MulAut S) (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
    (J : F4IsolatedJordanAdapterR34.JordanSource t phi 3
      (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)))
    (geometric : D) (hgeometric : geometric * (t : D) * geometric⁻¹ = delta (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius F t)))
    (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
    (hdegree : ∀ j, (degree (gammaLabel j).1,degree (gammaLabel j).2) =
      (degree j.2,degree j.1))
    (hcovariance : ∀ j x, J.character t j x =
      J.character (fieldParameter F delta hcomm t) (gammaLabel j) ((gamma).symm x)) :
    ∀ a b : Fin 3, ∀ x : S,
      J.character t (b,a) (gamma x) = J.character t (a,b) x := by
  let u := fieldParameter F delta hcomm t
  obtain ⟨v,hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    F t u geometric hgeometric hLang
  have hinj := degrees_injective q hq degree hshape
  have hlabel : ∀ j, gammaLabel j = (j.2,j.1) := fun j => hinj (hdegree j)
  have hc : ∀ j, J.character u j = J.character t j := by
    intro j
    have he := J.conjugation_character u v hv j
    have hl : J.conjugationLabel u v j = j := hinj (J.conjugation_degree u v hv j)
    simpa only [hl] using he
  intro a b x
  calc
    J.character t (b,a) (gamma x) =
        J.character u (gammaLabel (b,a)) (gamma.symm (gamma x)) :=
      hcovariance (b,a) (gamma x)
    _ = J.character t (a,b) x := by rw [gamma.symm_apply_apply,hlabel,hc]

/-- Nine characters, six unequal and three equal, in the SAME original
series. This uses its full canonical bijection, not only its label count. -/
theorem original_series_census {S : Type} [Group S]
    (series : Set (Irr S)) (jordan : (Fin 3 × Fin 3) ≃ series) :
    Nat.card series = 9 ∧
      Nat.card (Set.range (fun j : {z : Fin 3 × Fin 3 // z.1 ≠ z.2} =>
        (jordan j.val).val)) = 6 ∧
      Nat.card (Set.range (fun j : {z : Fin 3 × Fin 3 // z.1 = z.2} =>
        (jordan j.val).val)) = 3 := by
  have hi : Function.Injective (fun j => (jordan j).val) :=
    Subtype.val_injective.comp jordan.injective
  have hne : Function.Injective (fun j : {z : Fin 3 × Fin 3 // z.1 ≠ z.2} =>
      (jordan j.val).val) := hi.comp Subtype.val_injective
  have heq : Function.Injective (fun j : {z : Fin 3 × Fin 3 // z.1 = z.2} =>
      (jordan j.val).val) := hi.comp Subtype.val_injective
  constructor
  · rw [← Nat.card_congr jordan]
    simp
  constructor
  · rw [Nat.card_range_of_injective hne]
    simpa only [Nat.card_eq_fintype_card] using
      F4IsolatedUnequalLabelInertiaR34.label_census.2.1
  · rw [Nat.card_range_of_injective heq]
    simpa only [Nat.card_eq_fintype_card] using
      F4IsolatedUnequalLabelInertiaR34.label_census.2.2

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr

/-- The manuscript's original unequal character has precisely the ordinary
field subgroup as its full automorphism stabilizer. -/
theorem original_unequal_stabilizer
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type*} [Group D] (q : ℕ) (hq : 2 ≤ q)
    (F delta : MulAut D) (hcomm : ∀ x, F (delta x) = delta (F x))
    (t : fixedSubgroup F) (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
    (J : F4IsolatedJordanAdapterR34.JordanSource t (gamma ^ 2) 3
      (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)))
    (geometric : D) (hgeometric : geometric * (t : D) * geometric⁻¹ = delta (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius F t)))
    (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
    (hdegree : ∀ j, (degree (gammaLabel j).1,degree (gammaLabel j).2) =
      (degree j.2,degree j.1))
    (hcovariance : ∀ j x, J.character t j x =
      J.character (fieldParameter F delta hcomm t) (gammaLabel j) ((gamma).symm x))
    (series : Set (Irr S)) (jordan : (Fin 3 × Fin 3) ≃ series)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (chi : Irr S) (hchi : chi ∈ series)
    (hunequal : (jordan.symm ⟨chi,hchi⟩).1 ≠ (jordan.symm ⟨chi,hchi⟩).2) :
    characterStabilizer chi =
      (CyclicSquareAmbientR19.squareSubgroup gamma).map A.equivalence.toMonoidHom ∧
    (conjugationImage (normal (gamma ^ 2))).map
      (MulAut.congr (normalEquiv (gamma ^ 2)).symm).toMonoidHom =
        characterStabilizer chi := by
  have hswap := original_gamma_swap q hq F delta hcomm t (gamma ^ 2) gamma
    degree hshape J geometric hgeometric hLang gammaLabel hdegree hcovariance
  let j := jordan.symm ⟨chi,hchi⟩
  have he : J.character t j = chi := by
    have hj := congrArg Subtype.val (jordan.apply_symm_apply ⟨chi,hchi⟩)
    apply Irr.ext
    intro x
    exact (htrace j x).symm.trans (congrArg (fun z : Irr S => z x) hj)
  have h := F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image
    sigma f hr A (J.character t) J.injective hswap j.1 j.2 hunequal
  simpa only [← he] using h

end Feit.F4OriginalGammaSeriesBindingR44
