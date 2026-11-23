import Feit.StandardLinearRegularWordR8
import Feit.GraphFieldPresentSubgroupR7

/-! Actual field projection of the scalar-preserving regular GL extension.
All graph/power/commutation relations are for its literal right coordinates;
no such relation is asserted for the full corrected regular words. -/
noncomputable section
namespace Feit.StandardLinearRegularPreferredR8
open Matrix StandardLinearRegularExtensionR8 StandardLinearRegularWordR8
variable (F : Type) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def right : Extension F n p →* Multiplicative (ZMod 2)×(F≃ₐ[ZMod p]F) :=
  SemidirectProduct.rightHom

def fieldProjection : Extension F n p →* (F≃ₐ[ZMod p]F) :=
  (MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)).comp (right F n p)

theorem right_regular (g : GeneralLinearGroup (Fin n) F) :
    right F n p (regular F n p g)=1 := rfl

theorem right_word (g : GeneralLinearGroup (Fin n) F) (b k : ℕ) :
    right F n p (word F n p g b k)=preferred F p b k := rfl

theorem field_word (g : GeneralLinearGroup (Fin n) F) (b k : ℕ) :
    fieldProjection F n p (word F n p g b k)=
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k := rfl

theorem field_kernel (x : Extension F n p) :
    fieldProjection F n p x=1 ↔ right F n p x∈Subgroup.zpowers (preferred F p 1 0) := by
  constructor
  · intro hx
    change (right F n p x).2=1 at hx
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases (right F n p x).1 with hg | hg
    · have he : right F n p x=1 := Prod.ext hg hx
      rw [he]
      exact Subgroup.one_mem _
    · have he : right F n p x=preferred F p 1 0 := by
        apply Prod.ext
        · simpa only [preferred,pow_one] using hg
        · simpa only [preferred,pow_zero] using hx
      rw [he]
      exact Subgroup.mem_zpowers _
  · intro hx
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hx
    change (right F n p x).2=1
    rw [←hz]
    simp [preferred]

theorem fieldProjection_kernel : (fieldProjection F n p).ker=
    (Subgroup.zpowers (preferred F p 1 0)).comap (right F n p) := by
  ext x
  exact field_kernel F n p x

theorem right_graph_square (z : GeneralLinearGroup (Fin n) F) :
    (right F n p (word F n p z 1 0))^2=1 := by
  change (preferred F p 1 0)^2=1
  apply Prod.ext
  · change ((Multiplicative.ofAdd (1:ZMod 2))^1)^2=1
    decide
  · simp [preferred]

theorem right_commute (g z : GeneralLinearGroup (Fin n) F) (k : ℕ) :
    Commute (right F n p (word F n p g 0 k)) (right F n p (word F n p z 1 0)) := by
  change preferred F p 0 k*preferred F p 1 0=preferred F p 1 0*preferred F p 0 k
  apply Prod.ext <;> simp [preferred]

theorem frobenius_order (f : ℕ) (hq : Nat.card F=p^f) :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)=f :=
  (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) F).trans
    (StandardLinearNoGraphArithmeticR7.prime_degree F p f hq)

theorem right_field_power (f : ℕ) (hq : Nat.card F=p^f) (r : ℕ) (hr : r∣f)
    (g : GeneralLinearGroup (Fin n) F) :
    (right F n p (word F n p g 0 (f/r)))^r=1 := by
  change (preferred F p 0 (f/r))^r=1
  apply Prod.ext
  · simp [preferred]
  · change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^(f/r))^r=1
    rw [←pow_mul,Nat.div_mul_cancel hr,←frobenius_order F p f hq]
    exact pow_orderOf_eq_one _

theorem canonical_field_order (f : ℕ) (hq : Nat.card F=p^f)
    (E : Subgroup (F≃ₐ[ZMod p]F)) (g : GeneralLinearGroup (Fin n) F) :
    orderOf (fieldProjection F n p (word F n p g 0 (f/Nat.card E)))=Nat.card E := by
  letI : CommGroup (F≃ₐ[ZMod p]F) := IsCyclic.commGroup
  have hc : Nat.card (F≃ₐ[ZMod p]F)=f :=
    (IsGalois.card_aut_eq_finrank (ZMod p) F).trans
      (StandardLinearNoGraphArithmeticR7.prime_degree F p f hq)
  have ho : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)=Nat.card (F≃ₐ[ZMod p]F) :=
    (frobenius_order F p f hq).trans hc.symm
  rw [field_word]
  simpa only [hc] using CyclicSubgroupCanonicalGeneratorR6.canonical_generator_order
    (F≃ₐ[ZMod p]F) (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) ho E
end Feit.StandardLinearRegularPreferredR8
