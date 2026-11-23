import Feit.OddDOriginalFixedVolumeCentreR59

/-! The determinant-sign component of the SAME original distinct-part wavefront.
The projection is the original geometric centralizer component map for the
regular connected-centre group, with 2*s distinct odd block sizes. Its kernel
is exactly the central all-ones sign. These are the retained TCM/ECT structural
coordinates, not a supplied component cardinality or Taylor total.

The Frobenius square is attached to the actual rational representative. A later
all-class Taylor use must instantiate this SAME presentation at every rational
representative, or bind the actual rational-twist identification. This module
does not infer that uniformity from one basepoint. No degree/Jordan theory or
projector/opposition/packet conclusion is asserted here. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalDistinctComponentR59

/-- Sum of the literal 2*s determinant signs. -/
def signSum (s : ℕ) : (Fin (2*s) → ZMod 2) →+ ZMod 2 where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- The actual determinant-one sign coordinates. -/
abbrev evenSigns (s : ℕ) := (signSum s).ker

/-- The central all-ones sign, present because the number of odd blocks is even. -/
def oneEven (s : ℕ) : evenSigns s := ⟨fun _ => 1, by
  simp [signSum, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]⟩

/-- Exact original component coordinates; no cardinality/index outcome. -/
structure OriginalComponentInput {s : ℕ} {A : Type*} [Group A]
    (projection : Multiplicative (evenSigns s) →* A) (FA : A →* A) : Prop where
  onto : Function.Surjective projection
  kernel : ∀ v : evenSigns s,
    projection (Multiplicative.ofAdd v) = 1 ↔ v = 0 ∨ v = oneEven s
  frobenius : ∀ v, FA (projection v) = projection v

private theorem kernel_card_two {G : Type*} [AddGroup G]
    (f : G →+ ZMod 2) (hf : Function.Surjective f) :
    Nat.card f.ker * 2 = Nat.card G := by
  have hr : Nat.card f.range = 2 := by
    rw [f.range_eq_top_of_surjective hf]
    calc
      Nat.card (⊤ : AddSubgroup (ZMod 2)) = Nat.card (ZMod 2) :=
        Nat.card_congr (Equiv.Set.univ _)
      _ = 2 := Nat.card_zmod _
  simpa only [AddSubgroup.index_ker, hr] using f.ker.card_mul_index

private theorem even_card_factor {s : ℕ} (hs : 0 < s) :
    Nat.card (evenSigns s) * 2 = 2^(2*s) := by
  have hf : Function.Surjective (signSum s) := by
    intro a
    let i : Fin (2*s) := ⟨0, by omega⟩
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    simp [signSum]
  have he := kernel_card_two (signSum s) hf
  simpa [Nat.card_fun, Nat.card_zmod] using he

variable {s : ℕ} {A : Type*} [Group A]
  (projection : Multiplicative (evenSigns s) →* A) (FA : A →* A)
  (h : OriginalComponentInput projection FA)

include h in
private theorem projection_kernel_card (hs : 0 < s) : Nat.card projection.ker = 2 := by
  let x : projection.ker := ⟨1, by simp⟩
  let y : projection.ker := ⟨Multiplicative.ofAdd (oneEven s),
    (h.kernel _).mpr (Or.inr rfl)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨x, y, ?_, ?_⟩
  · intro he
    let i : Fin (2*s) := ⟨0, by omega⟩
    have hi := congrArg (fun v : projection.ker => (Multiplicative.toAdd v.val).val i) he
    have hz : (0 : ZMod 2) = 1 := by simpa [x,y,oneEven] using hi
    exact zero_ne_one hz
  · ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (h.kernel (Multiplicative.toAdd v.val)).mp v.property with hv | hv
    · left
      apply Subtype.ext
      exact congrArg Multiplicative.ofAdd hv
    · right
      apply Subtype.ext
      exact congrArg Multiplicative.ofAdd hv

include h in
/-- Native cardinality of the actual geometric component in the distinct case. -/
theorem component_card (hs : 0 < s) : Nat.card A = 2^(2*s-2) := by
  have hr : Nat.card projection.range = Nat.card A := by
    rw [projection.range_eq_top_of_surjective h.onto]
    exact Nat.card_congr (Equiv.Set.univ _)
  have hk : 2 * Nat.card A = Nat.card (evenSigns s) := by
    have hk := projection.ker.card_mul_index
    rw [Subgroup.index_ker, hr, projection_kernel_card projection FA h hs] at hk
    calc
      2 * Nat.card A = Nat.card (Multiplicative (evenSigns s)) := hk
      _ = Nat.card (evenSigns s) := Nat.card_congr Multiplicative.ofAdd.symm
  have he := even_card_factor hs
  have hp : 2^(2*s) = 2^(2*s-2)*4 := by
    conv_lhs => rw [show 2*s = (2*s-2)+2 by omega]
    rw [pow_add]
    norm_num
  omega

include h in
/-- The component is abelian because its actual sign projection is onto. -/
theorem component_comm (a b : A) : a*b=b*a := by
  obtain ⟨v,rfl⟩ := h.onto a
  obtain ⟨w,rfl⟩ := h.onto b
  rw [← map_mul, mul_comm v w, map_mul]

include h in
/-- Actual Frobenius fixes every component, by the coordinate square, not counting. -/
theorem component_frobenius (a : A) : FA a = a := by
  obtain ⟨v,rfl⟩ := h.onto a
  exact h.frobenius v

/-- Uniform version requires the actual same structural input at every rational
representative. The index type is O^F/G, not the irreducible packet. -/
theorem all_class_frobenius {C : Type*} {Ac : C → Type*} [∀ c, Group (Ac c)]
    (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
    (Fc : ∀ c, Ac c →* Ac c) (hc : ∀ c, OriginalComponentInput (pc c) (Fc c)) :
    ∀ c a, Fc c a = a := by
  intro c a
  exact component_frobenius (pc c) (Fc c) (hc c) a

end Feit.OddDOriginalDistinctComponentR59
