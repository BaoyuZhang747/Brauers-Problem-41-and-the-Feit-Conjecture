import Feit.ReeEasyOriginalR37
import Feit.UniqueSelectedIrrR2
import Feit.F4OriginalSourceConditionR54

/-! The original nonidentity large-Ree series, on the SAME prescribed Irr.
The table has eighteen parameter-family labels in total. Removing g1 and g5
leaves sixteen proper-Levi families, with their parameter types retained.
For g5 only the three actual rows, degree formula and series covariance are
inputs. Individual fixedness and rationality are proved here.

The generic ProperLevi.Input is reused from its existing F4-named packaging;
its telescope has no F4 hypothesis. It contains primitive original data, not
a pair or source outcome. Populating those geometric/model contexts and the
actual table/group/cover dictionary remains an INTERNAL application task. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeNonidentityPopulationR55
open CyclicAutomorphismAmbient

/-- The literal three table degrees, with the positive common index retained. -/
def g5Degree (Q index : ℕ) (i : Fin 3) : ℕ :=
  (if i = 0 then 1 else if i = 1 then Q * (Q - 1) else Q ^ 3) * index

/-- Distinctness is a deduction from the table formula, not a source premise. -/
theorem g5_degree_injective (Q index : ℕ) (hQ : 8 ≤ Q) (hi : 0 < index) :
    Function.Injective (g5Degree Q index) := by
  have hmid : 1 < Q * (Q - 1) := by
    have h := Nat.mul_le_mul_left Q (show 1 ≤ Q - 1 by omega)
    simp only [mul_one] at h
    omega
  have hsquare : Q - 1 < Q * Q := by
    have h := Nat.mul_le_mul_left Q (show 2 ≤ Q by omega)
    omega
  have htop : Q * (Q - 1) < Q ^ 3 := by
    have h := Nat.mul_lt_mul_of_pos_left hsquare (show 0 < Q by omega)
    simpa only [pow_succ, pow_two, pow_zero, one_mul, mul_assoc] using h
  have hmidI := Nat.mul_lt_mul_of_pos_right hmid hi
  have htopI := Nat.mul_lt_mul_of_pos_right htop hi
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [g5Degree] at hij ⊢ <;> omega

section ThreeRows
variable {S : Type} [Group S] [Finite S]

/-- Exact table and covariance laws. The predicates must be instantiated by
the actual order-three series. No rationality or fixed-row law is included. -/
structure G5Dictionary (phi : MulAut S) (Q index : ℕ)
    (hB : BrauerRealisationInput S) where
  inSeries : Irr S → Prop
  row : Fin 3 → Irr S
  row_mem : ∀ i, inSeries (row i)
  exhaustive : ∀ chi, inSeries chi → ∃ i, row i = chi
  degree : ∀ i, (row i).degree = g5Degree Q index i
  coefficient_series : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) i,
    inSeries (Irr.galoisConjugate hB sigma (row i))
  domain_series : ∀ i, inSeries (Irr.domainConjugate phi (row i))

theorem g5_unique_by_degree {phi : MulAut S} {Q index : ℕ}
    {hB : BrauerRealisationInput S} (D : G5Dictionary phi Q index hB)
    (hQ : 8 ≤ Q) (hi : 0 < index) (i : Fin 3) (chi : Irr S)
    (hchi : D.inSeries chi) (hdegree : chi.degree = (D.row i).degree) :
    chi = D.row i := by
  obtain ⟨j, rfl⟩ := D.exhaustive chi hchi
  have hji : j = i := g5_degree_injective Q index hQ hi (by
    simpa only [D.degree] using hdegree)
  exact congrArg D.row hji

theorem g5_coefficient_fixed {phi : MulAut S} {Q index : ℕ}
    {hB : BrauerRealisationInput S} (D : G5Dictionary phi Q index hB)
    (hQ : 8 ≤ Q) (hi : 0 < index)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (i : Fin 3) :
    Irr.galoisConjugate hB sigma (D.row i) = D.row i :=
  g5_unique_by_degree D hQ hi i _ (D.coefficient_series sigma i)
    (Irr.degree_galoisConjugate_r2 hB sigma (D.row i))

theorem g5_domain_fixed {phi : MulAut S} {Q index : ℕ}
    {hB : BrauerRealisationInput S} (D : G5Dictionary phi Q index hB)
    (hQ : 8 ≤ Q) (hi : 0 < index) (i : Fin 3) :
    Irr.domainConjugate phi (D.row i) = D.row i :=
  g5_unique_by_degree D hQ hi i _ (D.domain_series i)
    (Irr.degree_domainConjugate_r2 phi (D.row i))

theorem g5_values_fixed {phi : MulAut S} {Q index : ℕ}
    {hB : BrauerRealisationInput S} (D : G5Dictionary phi Q index hB)
    (hQ : 8 ≤ Q) (hi : 0 < index) (i : Fin 3) (g : S) :
    D.row i (phi g) = D.row i g := by
  have h := congrArg (fun chi : Irr S => chi g) (g5_domain_fixed D hQ hi i)
  simpa only [Irr.domainConjugate_apply] using h

theorem g5_rational {phi : MulAut S} {Q index : ℕ}
    {hB : BrauerRealisationInput S} (D : G5Dictionary phi Q index hB)
    (hQ : 8 ≤ Q) (hi : 0 < index) (i : Fin 3) : (D.row i).field = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hB (D.row i) ⊥ bot_le).mpr
  intro sigma
  exact g5_coefficient_fixed D hQ hi sigma.val i

end ThreeRows

section ActualGroup
variable {S : Type} [Group S] [Fintype S] [Nontrivial S]

/-- The rational upper and trivial lower are constructed on this same row;
the existing actual automorphism dictionary then gives its full stabilizer. -/
theorem g5_row_relation (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (Q index : ℕ) (hQ : 8 ≤ Q) (hi : 0 < index)
    (hB : BrauerRealisationInput S) (D : G5Dictionary phi Q index hB)
    (hAmbient : BrauerRealisationInput (Ambient phi)) (i : Fin 3) :
    Nonempty (CyclotomicMatchedPairRealization S (D.row i).realization
      (D.row i).realization.automorphismStabilizer) := by
  have hinv := g5_values_fixed D hQ hi i
  have hrat := g5_rational D hQ hi i
  have haction := (G2OriginalIsolatedOddR29.action_image phi r A).trans
    (G2OriginalIsolatedOddR29.stabilizer_eq_top phi r A (D.row i) hinv).symm
  obtain ⟨Z, hfield, hZ, P, hcard, hPa, hdim, hupper, hlower⟩ :=
    ReeEasyOriginalR37.rational_same_pair phi r hr A (D.row i) hinv hrat hAmbient
  let W : CyclotomicMatchedPairRealization S (D.row i).realization
      (characterStabilizer (D.row i)) :=
    { ambient := Ambient phi
      normal := normal phi
      lower := G2OriginalScalarComplementR28.outer phi
      normalEquiv := (normalEquiv phi).symm
      actionGroup := conjugationImage (normal phi)
      pair := P
      action_image := haction }
  exact ⟨G2OriginalSourceConditionR54.onTrace (D.row i) (D.row i)
    (MulEquiv.refl S) (fun _ => rfl) W⟩

theorem g5_prescribed_relation (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (Q index : ℕ) (hQ : 8 ≤ Q) (hi : 0 < index)
    (hB : BrauerRealisationInput S) (D : G5Dictionary phi Q index hB)
    (hAmbient : BrauerRealisationInput (Ambient phi))
    (chi : Irr S) (hchi : D.inSeries chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) := by
  obtain ⟨i, rfl⟩ := D.exhaustive chi hchi
  exact g5_row_relation phi r hr A Q index hQ hi hB D hAmbient i

end ActualGroup

/-- Zero-based g2..g18 with g5 removed: sixteen families, not sixteen rows. -/
def ProperFamily := {i : Fin 18 // i.val ≠ 0 ∧ i.val ≠ 4}

instance : Fintype ProperFamily := inferInstanceAs (Fintype {i : Fin 18 //
  i.val ≠ 0 ∧ i.val ≠ 4})

theorem proper_family_card : Fintype.card ProperFamily = 16 := by decide

/-- The exact family parameter types (including table restrictions) and
same-character series classification. It does not contain any source outcome. -/
structure SeriesDictionary (S : Type) [Group S] (g5 : Irr S → Prop) where
  Parameter : ProperFamily → Type
  properSeries : (family : ProperFamily) → Parameter family → Irr S → Prop
  nonidentity : Irr S → Prop
  exhaustive : ∀ chi, nonidentity chi →
    g5 chi ∨ ∃ family parameter, properSeries family parameter chi

/-- Only the original primitive inputs for the SAME chosen chi are stored.
The generic parent constructs its pair. Populating these contexts from the
actual Lang/model/cohomology geometry is an INTERNAL application obligation. -/
def ProperData {S : Type} [Group S] {g5 : Irr S → Prop}
    (E : SeriesDictionary S g5) (chi : Irr S) : Type 1 :=
  ∀ family parameter, E.properSeries family parameter chi →
    F4OriginalSourceConditionR54.ProperLevi.Input S chi

/-- The actual nonidentity classification selects a route for the given chi.
The table Q is literally 2^r; phi, its recognition and all covariance use the
same chosen generator. No g1/unipotent, cover or all-character claim is added. -/
theorem original_nonidentity_relation {S : Type} [Group S] [Fintype S] [Nontrivial S]
    (phi : MulAut S) (r : ℕ) (hr : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (index : ℕ) (hQ : 8 ≤ 2 ^ r) (hi : 0 < index)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (D : G5Dictionary phi (2 ^ r) index (hB S))
    (E : SeriesDictionary S D.inSeries) (chi : Irr S)
    (hchi : E.nonidentity chi) (levi : ProperData E chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) := by
  rcases E.exhaustive chi hchi with hg5 | ⟨family, parameter, hproper⟩
  · exact g5_prescribed_relation phi r hr A (2 ^ r) index hQ hi (hB S) D
      (hB (Ambient phi)) chi hg5
  · exact F4OriginalSourceConditionR54.ProperLevi.relation chi
      (levi family parameter hproper)

end Feit.ReeNonidentityPopulationR55
