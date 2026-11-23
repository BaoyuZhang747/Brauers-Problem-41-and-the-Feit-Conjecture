import Feit.E7CoordinateLattice

/-! The actual integer dual of the checked A7-to-E7 cocharacter inclusion.
Characters here are Z-linear maps into Z. Restriction is injective, and an
A7 character extends exactly when its value on the half-root representative
is even. Thus the character cokernel, like the cocharacter cokernel, is Z/2.
This constructs no algebraic E7 group and assumes no group realization. -/

noncomputable section
namespace Feit.E7CoordinateLattice

abbrev ACharacter := a7 →ₗ[ℤ] ℤ
abbrev ECharacter := e7 →ₗ[ℤ] ℤ

/-- Forget the common-parity condition, retaining the actual integer vector. -/
def underlyingA7 : e7 →ₗ[ℤ] a7 :=
  (show e7 →+ a7 from
    { toFun := fun v => ⟨v.1, v.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).toIntLinearMap

def inclusionLinear : a7 →ₗ[ℤ] e7 := inclusion.toIntLinearMap

@[simp] theorem underlying_inclusion (v : a7) :
    underlyingA7 (inclusion v) = (2 : ℤ) • v := by
  ext i
  rfl

theorem inclusion_underlying (v : e7) :
    inclusion (underlyingA7 v) = (2 : ℤ) • v := by
  ext i
  rfl

/-- The A7 vector whose inclusion is twice the distinguished half-root. -/
def halfRepresentative : a7 := underlyingA7 halfRoot

theorem inclusion_halfRepresentative :
    inclusion halfRepresentative = (2 : ℤ) • halfRoot :=
  inclusion_underlying halfRoot

/-- The literal integer-dual map, contravariant to cocharacter inclusion. -/
def characterRestriction : ECharacter →ₗ[ℤ] ACharacter where
  toFun f := f.comp inclusionLinear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem characterRestriction_apply (f : ECharacter) (v : a7) :
    characterRestriction f v = f (inclusion v) := rfl

theorem characterRestriction_injective : Function.Injective characterRestriction := by
  intro f g h
  ext v
  have hv := congrArg (fun q : ACharacter => q (underlyingA7 v)) h
  simp only [characterRestriction_apply, inclusion_underlying, map_smul,
    zsmul_eq_mul] at hv
  change 2 * f v = 2 * g v at hv
  omega

def characterParity : ACharacter →+ ZMod 2 where
  toFun f := f halfRepresentative
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Every E7 lattice vector differs from an integral half-root multiple by
an included A7 vector; no choice of a basis is needed. -/
theorem halfRoot_decomposition (v : e7) :
    ∃ w : a7, v = inclusion w + v.1 0 • halfRoot := by
  have hp : parity (v - v.1 0 • halfRoot) = 0 := by
    simp only [map_sub, map_zsmul, parity_halfRoot, zsmul_eq_mul, mul_one]
    exact sub_self _
  have hr : v - v.1 0 • halfRoot ∈ inclusion.range := by
    rw [range_eq_kernel]
    exact hp
  obtain ⟨w, hw⟩ := hr
  exact ⟨w, by rw [hw]; abel⟩

theorem characterParity_restriction (f : ECharacter) :
    characterParity (characterRestriction f) = 0 := by
  change ((f (inclusion halfRepresentative) : ℤ) : ZMod 2) = 0
  rw [inclusion_halfRepresentative, map_smul]
  change ((2 * f halfRoot : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  change (2 : ZMod 2) * (f halfRoot : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem even_underlying_of_parity_zero (f : ACharacter)
    (hf : characterParity f = 0) (v : e7) :
    (2 : ℤ) ∣ f (underlyingA7 v) := by
  have he : (2 : ℤ) ∣ f halfRepresentative :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hf
  obtain ⟨k, hk⟩ := he
  obtain ⟨w, hw⟩ := halfRoot_decomposition v
  rw [hw, map_add, map_smul, underlying_inclusion, map_add, map_smul, map_smul]
  change 2 ∣ 2 * f w + v.1 0 * f halfRepresentative
  rw [hk]
  exact ⟨f w + v.1 0 * k, by ring⟩

/-- An explicit integral extension: divide evaluation on the underlying
integer vector by two; the parity condition proves that division is exact. -/
def extendCharacter (f : ACharacter) (hf : characterParity f = 0) : ECharacter :=
  (show e7 →+ ℤ from
    { toFun := fun v => f (underlyingA7 v) / 2
      map_zero' := by simp
      map_add' := by
        intro v w
        obtain ⟨a, ha⟩ := even_underlying_of_parity_zero f hf v
        obtain ⟨b, hb⟩ := even_underlying_of_parity_zero f hf w
        simp only [map_add, ha, hb]
        omega }).toIntLinearMap

@[simp] theorem restrict_extendCharacter (f : ACharacter)
    (hf : characterParity f = 0) :
    characterRestriction (extendCharacter f hf) = f := by
  ext v
  change f (underlyingA7 (inclusion v)) / 2 = f v
  rw [underlying_inclusion, map_smul]
  change (2 * f v) / 2 = f v
  omega

theorem character_range_eq_kernel :
    characterRestriction.toAddMonoidHom.range = characterParity.ker := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact characterParity_restriction g
  · intro hf
    exact ⟨extendCharacter f hf, restrict_extendCharacter f hf⟩

/-- Literal coordinate characters of the sum-zero A7 cocharacter lattice. -/
def coordinateCharacter (i : Fin 8) : ACharacter where
  toFun v := v.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem characterParity_coordinate (i : Fin 8) :
    characterParity (coordinateCharacter i) = 1 := by
  change (halfVector i : ZMod 2) = 1
  fin_cases i <;> decide

theorem characterParity_surjective : Function.Surjective characterParity := by
  intro z
  fin_cases z
  · exact ⟨0, map_zero _⟩
  · exact ⟨coordinateCharacter 0, characterParity_coordinate 0⟩

def characterCokernelEquiv :
    ACharacter ⧸ characterRestriction.toAddMonoidHom.range ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq character_range_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective characterParity
      characterParity_surjective)

theorem character_index_two : characterRestriction.toAddMonoidHom.range.index = 2 := by
  rw [character_range_eq_kernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr characterParity_surjective]
  simp

theorem character_extends_iff (f : ACharacter) :
    (∃ g : ECharacter, characterRestriction g = f) ↔
      (2 : ℤ) ∣ f halfRepresentative := by
  change f ∈ characterRestriction.toAddMonoidHom.range ↔ _
  rw [character_range_eq_kernel]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

end Feit.E7CoordinateLattice
