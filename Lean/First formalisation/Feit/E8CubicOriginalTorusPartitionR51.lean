import Feit.CubicCosetNormR12
import Feit.E8CubicOriginalGeneratorPartitionR51

/-! The original integral torus partition. The same character norm is
transported by the actual Shintani class equivalence. Nonzero classes have
the same centralizer order, and the literal disjoint union of selected
torus point groups has thirty points above each support class. The total
30*N is derived from the existing coset norm theorem, not assumed.
The source application must supply these actual geometric maps and fibres;
an abstract partition merely of the right total size is insufficient. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalTorusPartitionR51
open scoped BigOperators
open CosetConjugacyAverageR12

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (X : Irr A) (hX : ∃ theta : Irr N, ∀ n : N, X n.val = theta n) (g : A)
  {Q : Type*} [Fintype Q]

local instance : Fintype (MulAction.orbitRel.Quotient N (Coset N g)) :=
  Fintype.ofFinite _

include hX in
theorem original_class_norm_total
    (e : MulAction.orbitRel.Quotient N (Coset N g) ≃ Q)
    (eta : Q → ℕ) (D : ℕ) (hD : 0 < D)
    (hvalue : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      X q.out.val * star (X q.out.val) = (eta (e q) : ℂ))
    (hcentralizer : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      eta (e q) ≠ 0 → Nat.card (centralizer N q.out.val) = D) :
    ∑ q : Q, eta q = D := by
  classical
  have hs : (∑ q : MulAction.orbitRel.Quotient N (Coset N g),
      (eta (e q) : ℂ) / (D : ℂ)) = 1 := by
    calc
      _ = ∑ q : MulAction.orbitRel.Quotient N (Coset N g),
          X q.out.val * star (X q.out.val) /
            (Nat.card (centralizer N q.out.val) : ℂ) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hvalue q]
        by_cases hz : eta (e q) = 0
        · simp only [hz, Nat.cast_zero, zero_div]
        · rw [hcentralizer q hz]
      _ = 1 := CubicCosetNormR12.sum_on_classes N X hX g
  have hsQ : (∑ q : Q, (eta q : ℂ) / (D : ℂ)) = 1 :=
    (e.sum_comp (fun q : Q => (eta q : ℂ) / (D : ℂ))).symm.trans hs
  rw [← Finset.sum_div] at hsQ
  have h := (div_eq_iff (Nat.cast_ne_zero.mpr hD.ne' : (D : ℂ) ≠ 0)).mp hsQ
  simp only [one_mul] at h
  exact_mod_cast h

theorem original_torus_support_fibre_sum
    {I : Type*} [Fintype I] (T : I → Type*) [∀ i, Fintype (T i)]
    (kappa : (Σ i, T i) → Q) (eta : Q → ℕ)
    (hfibre : ∀ q : Q, eta q ≠ 0 → Nat.card {x : (Σ i, T i) // kappa x = q} = 30) :
    (∑ i, ∑ t : T i, eta (kappa ⟨i,t⟩)) = 30 * ∑ q : Q, eta q := by
  classical
  calc
    _ = ∑ t : (Σ i, T i), eta (kappa t) :=
      (Fintype.sum_sigma (fun t : (Σ i, T i) => eta (kappa t))).symm
    _ = ∑ q : Q, ∑ t : {x : (Σ i, T i) // kappa x = q}, eta (kappa t.val) :=
      (Fintype.sum_fiberwise kappa (fun t => eta (kappa t))).symm
    _ = ∑ q : Q, 30 * eta q := by
      apply Finset.sum_congr rfl
      intro q _
      have hv (t : {x : (Σ i, T i) // kappa x = q}) :
          eta (kappa t.val) = eta q := congrArg eta t.property
      simp only [hv, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      by_cases hz : eta q = 0
      · simp only [hz, mul_zero]
      · rw [← Nat.card_eq_fintype_card, hfibre q hz]
    _ = _ := (Finset.mul_sum _ _ _).symm

include hX in
theorem original_integral_partition
    (e : MulAction.orbitRel.Quotient N (Coset N g) ≃ Q)
    (eta : Q → ℕ) (D : ℕ) (hD : 0 < D)
    (hvalue : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      X q.out.val * star (X q.out.val) = (eta (e q) : ℂ))
    (hcentralizer : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      eta (e q) ≠ 0 → Nat.card (centralizer N q.out.val) = D)
    {I : Type*} [Fintype I] (T : I → Type*) [∀ i, Fintype (T i)]
    (kappa : (Σ i, T i) → Q)
    (hfibre : ∀ q : Q, eta q ≠ 0 → Nat.card {x : (Σ i, T i) // kappa x = q} = 30) :
    (∑ i, ∑ t : T i, eta (kappa ⟨i,t⟩)) = 30 * D := by
  rw [original_torus_support_fibre_sum T kappa eta hfibre,
    original_class_norm_total N X hX g e eta D hD hvalue hcentralizer]

include hX in
theorem original_totient_divides_thirty_norm
    (e : MulAction.orbitRel.Quotient N (Coset N g) ≃ Q)
    (eta : Q → ℕ) (D : ℕ) (hD : 0 < D)
    (hvalue : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      X q.out.val * star (X q.out.val) = (eta (e q) : ℂ))
    (hcentralizer : ∀ q : MulAction.orbitRel.Quotient N (Coset N g),
      eta (e q) ≠ 0 → Nat.card (centralizer N q.out.val) = D)
    {I : Type*} [Fintype I] (T : I → Type*) [∀ i, Group (T i)] [∀ i, Fintype (T i)]
    (kappa : (Σ i, T i) → Q)
    (hfibre : ∀ q : Q, eta q ≠ 0 → Nat.card {x : (Σ i, T i) // kappa x = q} = 30)
    (m : ℕ)
    (hconstant : ∀ i (x y : T i), Subgroup.zpowers x = Subgroup.zpowers y →
      eta (kappa ⟨i,x⟩) = eta (kappa ⟨i,y⟩))
    (hvalues : ∀ i (x : T i), m ∣ eta (kappa ⟨i,x⟩))
    (hsupport : ∀ i (x : T i), eta (kappa ⟨i,x⟩) ≠ 0 → m ∣ orderOf x) :
    m * m.totient ∣ 30 * D := by
  classical
  rw [← original_integral_partition N X hX g e eta D hD hvalue hcentralizer T kappa hfibre]
  apply Finset.dvd_sum
  intro i _
  exact E8CubicOriginalGeneratorPartitionR51.original_generator_partition_divisibility
    m (fun x : T i => eta (kappa ⟨i,x⟩)) (hconstant i) (hvalues i) (hsupport i)

end Feit.E8CubicOriginalTorusPartitionR51
