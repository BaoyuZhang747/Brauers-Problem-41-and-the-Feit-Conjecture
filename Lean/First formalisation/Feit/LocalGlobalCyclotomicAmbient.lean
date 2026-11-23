import Feit.CharacterExponent
import Feit.CharacterTypes
import Feit.CyclotomicClosure

/-! The finite cyclotomic ambient in the first step of
`exc:local-global-extension`, parts/local_global.tex. The actual group exponent
uniformly bounds every irreducible character value. No character-value
containment or representation-realization premise is supplied.

The condition t^m ∈ K is not needed for this containment step. Divisibility by
m is asserted for the positive cyclotomic index, not the least conductor. -/

noncomputable section
namespace Feit.LocalGlobalCyclotomicAmbient

variable (A : Type*) [Group A]
variable (K : IntermediateField ℚ ℂ) (t : cyclotomicClosure) (m : ℕ)

/-- A common ambient specified by its actual positive cyclotomic index. -/
structure Ambient where
  index : ℕ
  index_pos : 0 < index
  quotient_order_dvd : m ∣ index
  exponent_dvd : Monoid.exponent A ∣ index
  base_le : K ≤ cyclotomicField index
  parameter_mem : (t : ℂ) ∈ cyclotomicField index

/-- The common field is constructed from K's conductor, a finite cyclotomic
index for t, m, and the actual exponent of A. -/
def chooseAmbient [Finite A] (hK : HasCyclotomicConductor K) (hm : 0 < m) :
    Ambient A K t m := by
  let hex := mem_cyclotomicClosure_iff.mp t.property
  let b := hex.choose
  have hb : 0 < b := hex.choose_spec.1
  have htb : (t : ℂ) ∈ cyclotomicField b := hex.choose_spec.2
  let n := Nat.lcm (Nat.lcm (conductor K) b) (Nat.lcm m (Monoid.exponent A))
  have hcn : conductor K ∣ n :=
    (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hbn : b ∣ n :=
    (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  exact {
    index := n
    index_pos := Nat.lcm_pos (Nat.lcm_pos (conductor_pos hK) hb)
      (Nat.lcm_pos hm (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite))
    quotient_order_dvd := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
    exponent_dvd := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
    base_le := (le_cyclotomicField_conductor hK).trans (cyclotomicField_le_of_dvd hcn)
    parameter_mem := cyclotomicField_le_of_dvd hbn htb }

namespace Ambient

variable {A K t m} (D : Ambient A K t m)

/-- The literal finite cyclotomic subfield of ℂ. -/
abbrev field : IntermediateField ℚ ℂ := cyclotomicField D.index

instance field_finiteDimensional : FiniteDimensional ℚ D.field := by
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  exact cyclotomicField_finiteDimensional D.index

instance field_isGalois : IsGalois ℚ D.field := by
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  exact cyclotomicField_isGalois D.index

theorem field_le_closure : D.field ≤ cyclotomicClosure :=
  cyclotomicField_le_closure D.index_pos

theorem roots_field_le : cyclotomicField m ≤ D.field :=
  cyclotomicField_le_of_dvd D.quotient_order_dvd

theorem root_mem {z : ℂ} (hz : z ^ m = 1) : z ∈ D.field :=
  D.roots_field_le (mem_cyclotomicField_of_pow_eq_one hz)

/-- Simultaneous containment for every actual irreducible ordinary character,
derived from the group exponent and valid independently of realization choices. -/
theorem character_field_le [Finite A] (X : Irr A) : X.field ≤ D.field := by
  rw [← X.realization_field]
  exact X.realization.field_le_cyclotomic_exponent.trans
    (cyclotomicField_le_of_dvd D.exponent_dvd)

theorem character_value_mem [Finite A] (X : Irr A) (a : A) : X a ∈ D.field :=
  D.character_field_le X (mem_characterField (X : A → ℂ) a)

theorem field_hasConductor : HasCyclotomicConductor D.field :=
  ⟨D.index, D.index_pos, le_rfl⟩

theorem field_conductor_pos : 0 < conductor D.field :=
  conductor_pos D.field_hasConductor

theorem field_conductor_dvd_index : conductor D.field ∣ D.index :=
  conductor_dvd_cyclotomic_index D.index_pos le_rfl

/-- K is an actual intermediate field of the finite ambient, suitable for
forming the relative Galois group. -/
def baseField : IntermediateField ℚ D.field := K.comap D.field.val

theorem baseField_mem (x : D.field) : x ∈ D.baseField ↔ (x : ℂ) ∈ K := Iff.rfl

/-- The copy of K inside the ambient is canonically the original field. -/
def baseFieldEquiv : D.baseField ≃ₐ[ℚ] K where
  toFun x := ⟨((x : D.field) : ℂ), x.property⟩
  invFun x := ⟨⟨(x : ℂ), D.base_le x.property⟩, x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  map_mul' x y := by rfl
  map_add' x y := by rfl
  commutes' q := by rfl

@[simp] theorem baseFieldEquiv_coe (x : D.baseField) :
    (D.baseFieldEquiv x : ℂ) = ((x : D.field) : ℂ) := rfl

/-- The power condition transports to any literal representative of t in the
finite ambient; membership of t is already a field of the constructed packet. -/
theorem power_mem_baseField (x : D.field) (hx : (x : ℂ) = (t : ℂ))
    (htm : (t : ℂ) ^ m ∈ K) : x ^ m ∈ D.baseField := by
  change (x : ℂ) ^ m ∈ K
  rw [hx]
  exact htm

end Ambient

/-- Existential form of the source's common finite cyclotomic-field choice. -/
theorem exists_common_cyclotomic_index [Finite A]
    (hK : HasCyclotomicConductor K) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ K ≤ cyclotomicField n ∧
      (t : ℂ) ∈ cyclotomicField n ∧ cyclotomicField m ≤ cyclotomicField n ∧
      (∀ X : Irr A, X.field ≤ cyclotomicField n) ∧
      0 < conductor (cyclotomicField n) := by
  let D := chooseAmbient A K t m hK hm
  exact ⟨D.index, D.index_pos, D.quotient_order_dvd, D.base_le, D.parameter_mem,
    D.roots_field_le, D.character_field_le, D.field_conductor_pos⟩

end Feit.LocalGlobalCyclotomicAmbient
