import Feit.ReeG5OriginalTaylorApplicationR57
import Feit.FiniteBimoduleMultiplicityR8
import Feit.FiniteAlternatingCharacterR8
import Feit.ClassicalCompactSupportInterfaceR8
import Feit.LinearCharacterGalois
import Feit.VirtualDeterminantGalois

/-! The original toral argument for coefficient stability of the Ree g5 series.
The actual inverse-right action contracts with beta, and its multiplicity is
the coefficient of chi tensor dual(beta). The dual is used exactly once.

One designated published compact-support construction and the SAME actual
toral duality, injection, variety/action and ordinary induction are retained.
The rational-series definition is literal nonzero signed occurrence in that
induction. It is not a coefficient-covariance or matched-pair source premise.
No inhabitant of these data for arbitrary carriers is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeG5OriginalCoefficientApplicationR57
open ClassicalCompactSupportInterfaceR8 FiniteBimoduleMultiplicityR8
open ReeG5OriginalTaylorApplicationR57 ReeNonidentityPopulationR55
open CyclicAutomorphismAmbient

private def line {T : Type} [Group T] [Finite T] (l : T →* ℂˣ) : Irr T :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter l)

private theorem line_values {T : Type} [Group T] [Finite T]
    (l : T →* ℂˣ) (t : T) : line l t = (l t : ℂ) := by
  simp only [line, Irr.coe_ofOrdinary,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character]

private theorem line_galois {T : Type} [Group T] [Finite T]
    (hT : BrauerRealisationInput T)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (l : T →* ℂˣ) :
    Irr.galoisConjugate hT sigma (line l) =
      line (LinearCharacterGalois.coefficient sigma l) := by
  have hc (t : T) : (line l).closureValue t =
      (LinearCharacterGalois.closure l t : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, LinearCharacterGalois.closure_coe, line_values]
  ext t
  rw [Irr.galoisConjugate_apply, hc, line_values,
    LinearCharacterGalois.coefficient_coe]

private theorem constituent_closure {S T : Type} [Group S] [Group T]
    [Finite S] [Finite T] (chi : Irr S) (beta : Irr T) (n : S) (t : T) :
    (constituent chi beta).closureValue (n,t) =
      chi.closureValue n * beta.closureValue t⁻¹ := by
  apply Subtype.ext
  simp [constituent_apply, VirtualFiberProduct.irr_inv]

private theorem constituent_galois {S T : Type} [Group S] [Group T]
    [Finite S] [Finite T] (hS : BrauerRealisationInput S)
    (hT : BrauerRealisationInput T) (hST : BrauerRealisationInput (S × T))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (chi : Irr S) (beta : Irr T) :
    Irr.galoisConjugate hST sigma (constituent chi beta) =
      constituent (Irr.galoisConjugate hS sigma chi)
        (Irr.galoisConjugate hT sigma beta) := by
  ext x
  rw [Irr.galoisConjugate_apply, constituent_closure, map_mul,
    constituent_apply,
    ← VirtualFiberProduct.irr_inv (Irr.galoisConjugate hT sigma beta) x.2]
  simp only [Irr.galoisConjugate_apply, IntermediateField.coe_mul]

/-- Integer values preserve the exact signed constituent coefficient. -/
theorem integer_constituent_coefficient {S T : Type} [Group S] [Group T]
    [Finite S] [Finite T] (hS : BrauerRealisationInput S)
    (hT : BrauerRealisationInput T) (hST : BrauerRealisationInput (S × T))
    (v : VirtualCharacter (S × T))
    (hint : ∀ x, ∃ z : ℤ, VirtualCharacter.character v x = (z : ℂ))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (chi : Irr S) (beta : Irr T) :
    v (constituent (Irr.galoisConjugate hS sigma chi)
      (Irr.galoisConjugate hT sigma beta)) = v (constituent chi beta) := by
  have hv : VirtualCharacter.galois hST sigma v = v := by
    apply VirtualCharacter.galois_eq_self
    intro x
    obtain ⟨z,hz⟩ := hint x
    have hc : VirtualCharacter.closureCharacter v x = (z : cyclotomicClosure) := by
      apply Subtype.ext
      simpa using hz
    rw [hc]
    simp only [map_intCast]
  have he := Finsupp.mapDomain_apply (Irr.galoisEquiv hST sigma).injective
    v (constituent chi beta)
  change VirtualCharacter.galois hST sigma v
    (Irr.galoisConjugate hST sigma (constituent chi beta)) = _ at he
  rw [hv, constituent_galois hS hT hST] at he
  exact he

private theorem coefficient_order {T : Type} [Group T] [Finite T]
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (l : T →* ℂˣ) :
    orderOf (LinearCharacterGalois.coefficientAut (G := T) sigma l) = orderOf l :=
  @MulEquiv.orderOf_eq (T →* ℂˣ) (inferInstance : Monoid (T →* ℂˣ))
    (T →* ℂˣ) (inferInstance : Monoid (T →* ℂˣ))
    (LinearCharacterGalois.coefficientAut (G := T) sigma) l

section Toral
variable {S Dual k : Type} [Group S] [Finite S] [Group Dual] [Field k]
  (C : PublishedCompactSupport k 2) (ell : CoefficientPrime 2)
  (I : Type) (T TD : I → Type)
  [∀ i, CommGroup (T i)] [∀ i, Finite (T i)] [∀ i, CommGroup (TD i)]

/-- Fixed original toral objects. The ordinary identity concerns the SAME
published induction, actual geometry/action and coefficient realization.
These are designated source data, not arbitrary records with an inhabitant. -/
structure ToralData where
  duality : ∀ i, TD i ≃* (T i →* ℂˣ)
  inclusion : ∀ i, TD i →* Dual
  injective : ∀ i, Function.Injective (inclusion i)
  variety : I → Geometry k
  action : ∀ i, S × T i →* CategoryTheory.Aut (variety i).obj
  induction : ∀ i, (T i →* ℂˣ) → S → ℂ
  ordinary : ∀ i l, induction i l =
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (variety i) ell (action i)) (fun t => (l t : ℂ))

/-- No virtuality input: use the existing expansion of actual cohomology
representations, in the fixed construction and basis. -/
def toralVirtual (J : ToralData (S := S) (Dual := Dual) C ell I T TD)
    (i : I) : VirtualCharacter (S × T i) :=
  FiniteAlternatingCharacterR8.virtualCharacter (C.dimension (J.variety i) ell)
    (representation C (J.variety i) ell (J.action i)) (C.lastDegree (J.variety i) ell)

private theorem toral_values (J : ToralData (S := S) (Dual := Dual) C ell I T TD)
    (i : I) (x : S × T i) :
    VirtualCharacter.character (toralVirtual C ell I T TD J i) x =
      eulerTrace C (J.variety i) ell (J.action i) x :=
  FiniteAlternatingCharacterR8.character_values _ _ _ x

private theorem toral_coefficient (J : ToralData (S := S) (Dual := Dual) C ell I T TD) (i : I)
    (l : T i →* ℂˣ) (chi : Irr S) :
    (toralVirtual C ell I T TD J i (constituent chi (line l)) : ℂ) =
      characterInnerProduct (chi : S → ℂ) (J.induction i l) := by
  rw [coefficient_pairing, J.ordinary]
  have hv : VirtualCharacter.character (toralVirtual C ell I T TD J i) =
      eulerTrace C (J.variety i) ell (J.action i) := funext (toral_values C ell I T TD J i)
  rw [hv]
  have hl : (line l : T i → ℂ) = fun t => (l t : ℂ) := funext (line_values l)
  rw [hl]

/-- The literal rational-series definition plus integral toral trace derives
coefficient stability for this actual order-three rational class. -/
theorem coefficient_series [IsAlgClosed k] [CharP k 2]
    (hInt : IntegerTraceInput C) (J : ToralData (S := S) (Dual := Dual) C ell I T TD)
    (s : Dual) (hs : orderOf s = 3)
    (hclass : ∀ t : Dual, orderOf t = 3 → IsConj t s)
    (series : Irr S → Prop)
    (hseries : ∀ chi, series chi ↔ ∃ i t,
      IsConj (J.inclusion i t) s ∧
      characterInnerProduct (chi : S → ℂ) (J.induction i (J.duality i t)) ≠ 0)
    (hS : BrauerRealisationInput S) (hT : ∀ i, BrauerRealisationInput (T i))
    (hST : ∀ i, BrauerRealisationInput (S × T i))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (chi : Irr S) (hchi : series chi) : series (Irr.galoisConjugate hS sigma chi) := by
  obtain ⟨i,t,hc,hocc⟩ := (hseries chi).mp hchi
  let tp := (J.duality i).symm
    (LinearCharacterGalois.coefficientAut sigma (J.duality i t))
  have htp : J.duality i tp =
      LinearCharacterGalois.coefficient sigma (J.duality i t) :=
    (J.duality i).apply_symm_apply _
  have hot : orderOf t = 3 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    have hg' : MulAut.conj g (J.inclusion i t) = s := hg
    calc
      orderOf t = orderOf (J.inclusion i t) :=
        (orderOf_injective (J.inclusion i) (J.injective i) t).symm
      _ = orderOf (MulAut.conj g (J.inclusion i t)) :=
        ((MulAut.conj g).orderOf_eq _).symm
      _ = 3 := by rw [hg',hs]
  have hotp : orderOf tp = 3 := by
    calc
      orderOf tp = orderOf (LinearCharacterGalois.coefficientAut sigma (J.duality i t)) :=
        @MulEquiv.orderOf_eq (T i →* ℂˣ) (inferInstance : Monoid (T i →* ℂˣ))
          (TD i) (inferInstance : Monoid (TD i)) (J.duality i).symm
          (LinearCharacterGalois.coefficientAut (G := T i) sigma (J.duality i t))
      _ = orderOf (J.duality i t) := coefficient_order sigma (J.duality i t)
      _ = orderOf t :=
        @MulEquiv.orderOf_eq (TD i) (inferInstance : Monoid (TD i))
          (T i →* ℂˣ) (inferInstance : Monoid (T i →* ℂˣ)) (J.duality i) t
      _ = 3 := hot
  have hip : orderOf (J.inclusion i tp) = 3 :=
    (orderOf_injective (J.inclusion i) (J.injective i) tp).trans hotp
  have hint : ∀ x, ∃ z : ℤ,
      VirtualCharacter.character (toralVirtual C ell I T TD J i) x = (z : ℂ) := by
    intro x
    rw [toral_values]
    exact hInt inferInstance (by decide : Nat.Prime 2) inferInstance
      (J.variety i) ell (S × T i) (J.action i) x
  have he := integer_constituent_coefficient hS (hT i) (hST i)
    (toralVirtual C ell I T TD J i) hint sigma chi (line (J.duality i t))
  rw [line_galois, ← htp] at he
  have hec := congrArg (fun z : ℤ => (z : ℂ)) he
  rw [toral_coefficient, toral_coefficient] at hec
  exact (hseries _).mpr ⟨i,tp,hclass _ hip,fun hz => hocc (hec.symm.trans hz)⟩

end Toral

section Original
variable {S Dual k : Type} [Group S] [Fintype S] [Nontrivial S] [Group Dual]
  [Field k] [IsAlgClosed k] [CharP k 2]

/-- Apply both derived series actions to the SAME prescribed original chi.
The table, field-action recognition and finite Brauer inputs remain explicit. -/
theorem original_g5 (C : PublishedCompactSupport k 2) (ell : CoefficientPrime 2)
    (I : Type) (T TD : I → Type)
    [∀ i, CommGroup (T i)] [∀ i, Finite (T i)] [∀ i, CommGroup (TD i)]
    (hInt : IntegerTraceInput C) (J : ToralData (S := S) (Dual := Dual) C ell I T TD)
    (phi : MulAut S) (dualPhi : MulAut Dual)
    (series : Dual → Irr S → Prop) (s : Dual)
    (H : OrderThreeSeriesInput phi dualPhi series s)
    (hseries : ∀ chi, series s chi ↔ ∃ i t,
      IsConj (J.inclusion i t) s ∧
      characterInnerProduct (chi : S → ℂ) (J.induction i (J.duality i t)) ≠ 0)
    (r : ℕ) (hr : Odd r) (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (Q index : ℕ) (hQ : 8 ≤ Q) (hi : 0 < index)
    (hB : BrauerRealisationInput S) (hT : ∀ i, BrauerRealisationInput (T i))
    (hST : ∀ i, BrauerRealisationInput (S × T i))
    (row : Fin 3 → Irr S) (hrow : ∀ i, series s (row i))
    (hexhaustive : ∀ chi, series s chi → ∃ i, row i = chi)
    (hdegree : ∀ i, (row i).degree = g5Degree Q index i)
    (hAmbient : BrauerRealisationInput (Ambient phi))
    (chi : Irr S) (hchi : series s chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) :=
  ReeG5OriginalTaylorApplicationR57.original_g5 phi dualPhi series s H
    r hr A Q index hQ hi hB row hrow hexhaustive hdegree
    (fun sigma i => coefficient_series C ell I T TD hInt J s H.order H.unique_class
      (series s) hseries hB hT hST sigma (row i) (hrow i)) hAmbient chi hchi

end Original
end Feit.ReeG5OriginalCoefficientApplicationR57
