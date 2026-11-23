import Feit.E7ToralSelectiveMiddleR54
import Feit.SourceCyclicConductorR2

/-! Select one actual upper extension, then derive its two-prime field bound.
The original selective automorphism and stable block/basic sets precede X.
The lower character's known field containment is an explicit classification
input; no middle field, ambient extension or ambient conductor is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralTwoPrimeUpperR54
open NumberField CyclicSemidirectDetectorGeometry CharacterExtensions SourceCyclicConductorR2

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (phi : A)
  (hsplit : N.IsComplement' (Subgroup.zpowers phi))
  (a b m : ℕ) (ho : orderOf phi = (2^a * 3^b) * m) (hm : m.Coprime 6)

include hsplit ho hm in
theorem middle_quotient_card :
    Nat.card (overgroup N phi (2^a * 3^b) ⧸
      N.subgroupOf (overgroup N phi (2^a * 3^b))) = m := by
  let B := overgroup N phi (2^a * 3^b)
  letI := overgroup_normal N phi hsplit (2^a * 3^b)
  have hb : Nat.card (A ⧸ B) = 2^a * 3^b :=
    SourceCyclicDetectorGroups.quotient_card N phi hsplit ho
      (SourceCyclicIntegralDetector.two_prime_coprime hm)
  have hn : Nat.card (A ⧸ N) = orderOf phi := by
    rw [← Nat.card_congr (ComplementQuotientLines.quotientEquiv N
      (Subgroup.zpowers phi) hsplit).toEquiv, Nat.card_zpowers]
  have h := N.relIndex_mul_index (show N ≤ B from le_sup_left)
  change Nat.card (B ⧸ N.subgroupOf B) * Nat.card (A ⧸ B) = Nat.card (A ⧸ N) at h
  rw [hb, hn, ho] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^a * 3^b)
  simpa only [Nat.mul_comm] using h

variable (rho : Irr N)
  (hB : BrauerRealisationInput (overgroup N phi (2^a * 3^b)))
  (hinv : ∀ g : A, ∀ n : N, rho (MulAut.conjNormal g n) = rho n)
  (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (htau : Function.Involutive tau)
  (hroots : ∀ z : cyclotomicClosure, z^m = 1 → tau z = z⁻¹)
  (j : MulAut (overgroup N phi (2^a * 3^b))) (hj : (N.subgroupOf (overgroup N phi (2^a * 3^b))).map j.toMonoidHom = N.subgroupOf (overgroup N phi (2^a * 3^b)))
  (hrho : ∀ n : N.subgroupOf (overgroup N phi (2^a * 3^b)),
    (normalCharacter N rho (overgroup N phi (2^a * 3^b)) le_sup_left).closureValue (subgroupAut (N.subgroupOf (overgroup N phi (2^a * 3^b))) j hj n) =
      tau ((normalCharacter N rho (overgroup N phi (2^a * 3^b)) le_sup_left).closureValue n))
  (hquot : ∀ x : (overgroup N phi (2^a * 3^b)), QuotientGroup.mk' (N.subgroupOf (overgroup N phi (2^a * 3^b))) (j x) =
    QuotientGroup.mk' (N.subgroupOf (overgroup N phi (2^a * 3^b))) x)

include hsplit ho hm hB hinv htau hroots hj hrho hquot in
theorem exists_selected_upper :
    ∃ X : CharacterExtensions N rho,
      (restriction N rho (overgroup N phi (2^a * 3^b)) le_sup_left X).val.field = rho.field := by
  letI := overgroup_normal N phi hsplit (2^a * 3^b)
  letI : IsCyclic (A ⧸ N) := quotient_cyclic N phi hsplit
  letI : IsCyclic ((overgroup N phi (2^a * 3^b)) ⧸ N.subgroupOf (overgroup N phi (2^a * 3^b))) := overgroup_quotient_cyclic N phi hsplit _
  have hc := middle_quotient_card N phi hsplit a b m ho hm
  have hodd : Odd (Nat.card ((overgroup N phi (2^a * 3^b)) ⧸ N.subgroupOf (overgroup N phi (2^a * 3^b)))) := by
    rw [hc]
    exact Nat.coprime_two_left.mp ((hm.of_dvd_right (by decide : 2 ∣ 6)).symm)
  have hroots' (z : cyclotomicClosure)
      (hz : z ^ Nat.card ((overgroup N phi (2^a * 3^b)) ⧸ N.subgroupOf (overgroup N phi (2^a * 3^b))) = 1) : tau z = z⁻¹ := by
    apply hroots z
    simpa only [hc] using hz
  exact E7ToralSelectiveMiddleR54.exists_extension_same_field_on_middle
    N rho (overgroup N phi (2^a * 3^b)) le_sup_left hodd hB hinv tau htau hroots' j hj hrho hquot

variable (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
  (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)

include hsplit ho hm hB hinv htau hroots hj hrho hquot hA hN in
theorem exists_upper_twentyFour
    (hfield : rho.field ≤ cyclotomicField 24)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt N (complement phi m) rho ell (C ell hell))) :
    ∃ X : CharacterExtensions N rho,
      (restriction N rho (overgroup N phi (2^a * 3^b)) le_sup_left X).val.field = rho.field ∧
      (∀ x : (overgroup N phi (2^a * 3^b)), X (x : A) ∈ cyclotomicField 24) ∧
      X.val.field ≤ cyclotomicField (24 * (2^a * 3^b)) ∧
      X.val.conductor ∣ 24 * (2^a * 3^b) := by
  letI := overgroup_normal N phi hsplit (2^a * 3^b)
  obtain ⟨X,hX⟩ := exists_selected_upper N phi hsplit a b m ho hm
    rho hB hinv tau htau hroots j hj hrho hquot
  let alpha := (restriction N rho (overgroup N phi (2^a * 3^b)) le_sup_left X).val
  have halpha (x : (overgroup N phi (2^a * 3^b))) : alpha x = X (x : A) := restriction_apply N rho (overgroup N phi (2^a * 3^b)) le_sup_left X x
  have hext (n : N) : alpha ⟨n.val,(show N ≤ (overgroup N phi (2^a * 3^b)) from le_sup_left) n.property⟩ = rho n := by
    rw [halpha]
    exact X.property n
  let Y : CharacterExtensions (overgroup N phi (2^a * 3^b)) alpha := ⟨X.val,fun x => (halpha x).symm⟩
  have hbound := two_prime_twentyFour_field_and_conductor N phi hsplit a b m ho hm
    hA hN rho hinv hfield C hpublished hsets alpha hext hX Y
  refine ⟨X,hX,?_,hbound⟩
  intro x
  rw [← halpha]
  exact hfield ((le_of_eq hX) (mem_characterField (fun y => alpha y) x))

include hsplit ho hm hB hinv htau hroots hj hrho hquot hA hN in
theorem exists_upper_twentyFour_prime
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hfield : rho.field ≤ cyclotomicField (24*p))
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt N (complement phi m) rho ell (C ell hell))) :
    ∃ X : CharacterExtensions N rho,
      (restriction N rho (overgroup N phi (2^a * 3^b)) le_sup_left X).val.field = rho.field ∧
      (∀ x : (overgroup N phi (2^a * 3^b)), X (x : A) ∈ cyclotomicField (24*p)) ∧
      X.val.field ≤ cyclotomicField (24*p*(2^a * 3^b)) ∧
      X.val.conductor ∣ 24*p*(2^a * 3^b) := by
  letI := overgroup_normal N phi hsplit (2^a * 3^b)
  obtain ⟨X,hX⟩ := exists_selected_upper N phi hsplit a b m ho hm
    rho hB hinv tau htau hroots j hj hrho hquot
  let alpha := (restriction N rho (overgroup N phi (2^a * 3^b)) le_sup_left X).val
  have halpha (x : (overgroup N phi (2^a * 3^b))) : alpha x = X (x : A) := restriction_apply N rho (overgroup N phi (2^a * 3^b)) le_sup_left X x
  have hext (n : N) : alpha ⟨n.val,(show N ≤ (overgroup N phi (2^a * 3^b)) from le_sup_left) n.property⟩ = rho n := by
    rw [halpha]
    exact X.property n
  let Y : CharacterExtensions (overgroup N phi (2^a * 3^b)) alpha := ⟨X.val,fun x => (halpha x).symm⟩
  have hbound := two_prime_twentyFour_prime_field_and_conductor N phi hsplit a b m ho hm
    hA hN p hp hp5 rho hinv hfield C hpublished hsets alpha hext hX Y
  refine ⟨X,hX,?_,hbound⟩
  intro x
  rw [← halpha]
  exact hfield ((le_of_eq hX) (mem_characterField (fun y => alpha y) x))

end Feit.E7ToralTwoPrimeUpperR54
