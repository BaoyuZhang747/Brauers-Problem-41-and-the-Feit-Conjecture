import Feit.ScalarCosetStabilizerR3

/-! The full scalar stabilizer of a literal multiplicity function, as used in
typea_assembly.tex 24--60. It preserves weights, not just the underlying set.
No geometric centralizer or quasi-isolation assertion is made here. -/

noncomputable section
open scoped Classical
namespace Feit.WeightedScalarStabilizerR6

variable {G : Type*} [CommGroup G]

def stabilizer (w : G → ℕ) : Subgroup G where
  carrier := {c | ∀ x, w (c*x)=w x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹*x)
    simpa using h.symm

@[simp] theorem mem_stabilizer (w : G → ℕ) (c : G) :
    c ∈ stabilizer w ↔ ∀ x, w (c*x)=w x := Iff.rfl

def support (w : G → ℕ) : Set G := {x | w x ≠ 0}

theorem mul_mem_support_iff (w : G → ℕ) {c : G} (hc : c ∈ stabilizer w) (x : G) :
    c*x ∈ support w ↔ x ∈ support w := by
  change w (c*x) ≠ 0 ↔ w x ≠ 0
  rw [hc x]

theorem weight_eq_of_same_coset (w : G → ℕ) {lam x : G}
    (hx : lam⁻¹*x ∈ stabilizer w) : w x = w lam := by
  have h := hx lam
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

theorem coset_subset_support (w : G → ℕ) {lam : G} (hlam : lam ∈ support w) :
    ScalarCosetStabilizerR3.support (stabilizer w) lam ⊆ support w := by
  intro x hx
  change w x ≠ 0
  rw [weight_eq_of_same_coset w hx]
  exact hlam

/-- With finite nonempty weighted support, the full scalar stabilizer is
finite: evaluation at any one supported point is injective into that support. -/
theorem finite_stabilizer (w : G → ℕ) [Finite (support w)]
    {lam : G} (hlam : lam ∈ support w) : Finite (stabilizer w) := by
  let f : stabilizer w → support w := fun c =>
    ⟨c.val*lam, (mul_mem_support_iff w c.property lam).mpr hlam⟩
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  exact mul_right_cancel (congrArg Subtype.val h)

theorem support_eq_coset_of_one_orbit (w : G → ℕ) {lam : G}
    (hlam : lam ∈ support w)
    (h : ∀ x ∈ support w, lam⁻¹*x ∈ stabilizer w) :
    support w = ScalarCosetStabilizerR3.support (stabilizer w) lam := by
  apply Set.Subset.antisymm
  · exact h
  · exact coset_subset_support w hlam

theorem equal_weight_on_one_orbit (w : G → ℕ) {lam : G}
    (h : ∀ x ∈ support w, lam⁻¹*x ∈ stabilizer w) :
    ∀ x ∈ support w, w x = w lam := fun x hx => weight_eq_of_same_coset w (h x hx)

/-- If the weight is a single positive constant on a subgroup coset and zero
off it, its FULL weighted scalar stabilizer is precisely that subgroup. -/
theorem stabilizer_constant_coset (H : Subgroup G) (lam : G) (m : ℕ) (hm : m ≠ 0) :
    stabilizer (fun x => if x ∈ ScalarCosetStabilizerR3.support H lam then m else 0) = H := by
  classical
  ext c
  constructor
  · intro hc
    have h := hc lam
    have hl := ScalarCosetStabilizerR3.self_mem_support H lam
    simp only [if_pos hl] at h
    have hc' : c*lam ∈ ScalarCosetStabilizerR3.support H lam := by
      by_contra hn
      rw [if_neg hn] at h
      exact hm h.symm
    simpa [ScalarCosetStabilizerR3.support, mul_comm, mul_left_comm, mul_assoc] using hc'
  · intro hc x
    have hi : c*x ∈ ScalarCosetStabilizerR3.support H lam ↔
        x ∈ ScalarCosetStabilizerR3.support H lam := by
      change lam⁻¹*(c*x) ∈ H ↔ lam⁻¹*x ∈ H
      constructor
      · intro hx
        have hh := H.mul_mem (H.inv_mem hc) hx
        have he : c⁻¹*(lam⁻¹*(c*x)) = lam⁻¹*x := by
          calc
            _ = lam⁻¹*(c⁻¹*(c*x)) := by ac_rfl
            _ = lam⁻¹*x := by rw [inv_mul_cancel_left]
        exact he ▸ hh
      · intro hx
        simpa [mul_comm, mul_left_comm, mul_assoc] using H.mul_mem hc hx
    simp only [hi]

end Feit.WeightedScalarStabilizerR6
