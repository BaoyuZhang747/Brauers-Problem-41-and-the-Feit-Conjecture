import Feit.WeightedGraphSupportClassificationR6
import Feit.StaircaseDimensionR3

/-! Exact staircase and Frobenius joins for the finite support classification
in typea_assembly.tex 26--34 and 55--61. No geometric character is postulated. -/

noncomputable section
namespace Feit.WeightedStaircaseSupportR6
open WeightedScalarStabilizerR6 WeightedGraphSupportClassificationR6
open ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

theorem staircase_card_injective : Function.Injective (fun a => (staircase a).card) := by
  intro a b h
  have ha := StaircaseDimensionR3.twice_dimension a
  have hb := StaircaseDimensionR3.twice_dimension b
  rw [← StaircaseInductionRestrictionR3.staircase_card] at ha hb
  nlinarith

theorem staircase_eq_of_card_eq {A B : YoungDiagram}
    (hA : ∃ a, A=staircase a) (hB : ∃ b, B=staircase b) (h : A.card=B.card) : A=B := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  rw [staircase_card_injective h]

variable {L : Type*} [Field L]

theorem finite_stabilizer_card_coprime (w : Lˣ → ℕ) [Finite (support w)]
    {lam : Lˣ} (hlam : lam ∈ support w) (p : ℕ) [Fact p.Prime] [CharP L p] :
    (Nat.card (stabilizer w)).Coprime p := by
  letI : Finite (stabilizer w) := finite_stabilizer w hlam
  letI : Fintype (stabilizer w) := Fintype.ofFinite _
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hp
  have hn := FiniteField.card_cast_subgroup_card_ne_zero (K := L) (stabilizer w)
  apply hn
  rw [← Nat.card_eq_fintype_card]
  exact (CharP.cast_eq_zero_iff L p _).mpr hp

theorem staircase_labels_constant_on_one_orbit (label : Lˣ → YoungDiagram)
    {lam : Lˣ} (hlam : lam ∈ support (fun x => (label x).card))
    (hstairs : ∀ x ∈ support (fun x => (label x).card), ∃ a, label x=staircase a)
    (horbit : ∀ x ∈ support (fun x => (label x).card),
      lam⁻¹*x ∈ stabilizer (fun y => (label y).card)) :
    ∀ x ∈ support (fun x => (label x).card), label x=label lam := by
  intro x hx
  exact staircase_eq_of_card_eq (hstairs x hx) (hstairs lam hlam)
    (weight_eq_of_same_coset (fun y => (label y).card) (horbit x hx))

theorem larger_coset_stable (w : Lˣ → ℕ) (k : ℕ)
    (hH : stabilizer w=rootsOfUnity k L) (z lam mu : Lˣ)
    (hlam : lam ∈ support w) (hmu : mu ∈ support w)
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam)
    (hgraph : ∀ x ∈ support w, graphFixed (stabilizer w) z x)
    (phi : MulAut Lˣ) (hphi : ∀ x, w (phi x)=w x) :
    OrdinaryUniformRootCosetR6.Stable phi k lam := by
  have hs := support_eq_double_coset w k hH z lam mu hlam hmu hnot hgraph
  have hne := two_coset_weights_unequal w k hH z lam mu hlam hmu hnot hgraph
  have hm : mu ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam := hs ▸ hmu
  have hu := large_coset_eq_small_union k lam mu hm hnot
  intro x hx
  have hxl : w x=w lam := weight_eq_of_same_coset w (by rw [hH]; exact hx)
  have hx' : phi x ∈ support w := by
    change w (phi x) ≠ 0
    rw [hphi, hxl]
    exact hlam
  have hx'' : phi x ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam := hs ▸ hx'
  rw [hu] at hx''
  rcases hx'' with hsmall | hother
  · exact hsmall
  · have hw : w (phi x)=w mu := weight_eq_of_same_coset w (by rw [hH]; exact hother)
    exact (hne (hxl.symm.trans ((hphi x).symm.trans hw))).elim

end Feit.WeightedStaircaseSupportR6
