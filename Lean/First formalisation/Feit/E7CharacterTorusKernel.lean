import Feit.E7CharacterLattice

/-! The kernel on the point functors attached to the proved integer character
lattices. For any abelian group A, restriction induces Hom(X_A,A) to
Hom(X_E,A); its kernel consists exactly of evaluation against A[2]. Taking
A = Additive Kˣ gives actual units-valued lattice torus points. The eight
coordinate characters all evaluate to the same order-at-most-two unit.
No comparison with an algebraic E7 group is asserted. -/

noncomputable section
namespace Feit.E7CoordinateLattice

variable {A : Type*} [AddCommGroup A]

def characterPointMap : (ACharacter →+ A) →+ (ECharacter →+ A) where
  toFun t := t.comp characterRestriction.toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem characterPointMap_apply (t : ACharacter →+ A) (f : ECharacter) :
    characterPointMap t f = t (characterRestriction f) := rfl

def halfEvaluationPoint (u : A) : ACharacter →+ A where
  toFun f := f halfRepresentative • u
  map_zero' := by simp
  map_add' f g := by simp [add_zsmul]

@[simp] theorem coordinate_zero_halfRepresentative :
    coordinateCharacter 0 halfRepresentative = 1 := rfl

@[simp] theorem halfEvaluationPoint_coordinate_zero (u : A) :
    halfEvaluationPoint u (coordinateCharacter 0) = u := by
  change (1 : ℤ) • u = u
  exact one_zsmul _

theorem adjusted_character_in_range (f : ACharacter) :
    f - f halfRepresentative • coordinateCharacter 0 ∈
      characterRestriction.toAddMonoidHom.range := by
  rw [character_range_eq_kernel]
  change characterParity (f - f halfRepresentative • coordinateCharacter 0) = 0
  rw [map_sub, map_zsmul, characterParity_coordinate]
  change (f halfRepresentative : ZMod 2) -
    f halfRepresentative • (1 : ZMod 2) = 0
  simp [zsmul_eq_mul]

theorem twice_coordinate_in_range :
    (2 : ℤ) • coordinateCharacter 0 ∈ characterRestriction.toAddMonoidHom.range := by
  apply (character_extends_iff _).mpr
  simp

theorem point_kernel_formula (t : ACharacter →+ A)
    (ht : characterPointMap t = 0) (f : ACharacter) :
    t f = f halfRepresentative • t (coordinateCharacter 0) := by
  obtain ⟨g, hg⟩ := adjusted_character_in_range f
  change characterRestriction g = _ at hg
  have hz := congrArg (fun q : ECharacter →+ A => q g) ht
  change t (characterRestriction g) = 0 at hz
  rw [hg, map_sub, map_zsmul] at hz
  exact sub_eq_zero.mp hz

theorem point_kernel_parameter_twice (t : ACharacter →+ A)
    (ht : characterPointMap t = 0) :
    (2 : ℤ) • t (coordinateCharacter 0) = 0 := by
  obtain ⟨g, hg⟩ := twice_coordinate_in_range
  change characterRestriction g = _ at hg
  have hz := congrArg (fun q : ECharacter →+ A => q g) ht
  change t (characterRestriction g) = 0 at hz
  rw [hg, map_zsmul] at hz
  exact hz

theorem halfEvaluationPoint_in_kernel (u : A) (hu : (2 : ℤ) • u = 0) :
    characterPointMap (halfEvaluationPoint u) = 0 := by
  ext f
  obtain ⟨k, hk⟩ := (character_extends_iff (characterRestriction f)).mp ⟨f, rfl⟩
  change characterRestriction f halfRepresentative • u = 0
  rw [hk, mul_comm (2 : ℤ) k, mul_zsmul, hu, zsmul_zero]

theorem point_kernel_iff (t : ACharacter →+ A) :
    characterPointMap t = 0 ↔
      ∃ u : A, (2 : ℤ) • u = 0 ∧ t = halfEvaluationPoint u := by
  constructor
  · intro ht
    refine ⟨t (coordinateCharacter 0), point_kernel_parameter_twice t ht, ?_⟩
    ext f
    exact point_kernel_formula t ht f
  · rintro ⟨u, hu, rfl⟩
    exact halfEvaluationPoint_in_kernel u hu

theorem point_kernel_parameter_unique (t : ACharacter →+ A)
    (u : A) (h : t = halfEvaluationPoint u) :
    u = t (coordinateCharacter 0) := by
  rw [h, halfEvaluationPoint_coordinate_zero]

theorem point_kernel_coordinate_constant (t : ACharacter →+ A)
    (ht : characterPointMap t = 0) (i : Fin 8) :
    t (coordinateCharacter i) = t (coordinateCharacter 0) := by
  have he := point_kernel_formula t ht (coordinateCharacter i)
  have hu := point_kernel_parameter_twice t ht
  have hn : -t (coordinateCharacter 0) = t (coordinateCharacter 0) := by
    have hs : t (coordinateCharacter 0) + t (coordinateCharacter 0) = 0 := by
      simpa only [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul] using hu
    exact (eq_neg_of_add_eq_zero_left hs).symm
  change t (coordinateCharacter i) = halfVector i • t (coordinateCharacter 0) at he
  rw [he]
  fin_cases i <;> simp [halfVector, hn]

/-- Additive notation for the literal units-valued point functors. -/
abbrev ACharacterTorus (K : Type*) [CommRing K] := ACharacter →+ Additive Kˣ
abbrev ECharacterTorus (K : Type*) [CommRing K] := ECharacter →+ Additive Kˣ

theorem units_point_kernel_iff {K : Type*} [CommRing K] (t : ACharacterTorus K) :
    characterPointMap t = 0 ↔
      ∃ u : Kˣ, u ^ 2 = 1 ∧
        ∀ f : ACharacter, (t f).toMul = u ^ (f halfRepresentative) := by
  constructor
  · intro ht
    refine ⟨(t (coordinateCharacter 0)).toMul, ?_, ?_⟩
    · have h := congrArg Additive.toMul (point_kernel_parameter_twice t ht)
      simpa only [toMul_zsmul, zpow_ofNat, toMul_zero] using h
    · intro f
      rw [point_kernel_formula t ht f, toMul_zsmul]
  · rintro ⟨u, hu, h⟩
    have hu' : (2 : ℤ) • Additive.ofMul u = 0 := by
      apply Additive.toMul.injective
      simpa only [toMul_zsmul, toMul_ofMul, zpow_ofNat, toMul_zero] using hu
    have ht : t = halfEvaluationPoint (Additive.ofMul u) := by
      apply AddMonoidHom.ext
      intro f
      apply Additive.toMul.injective
      exact h f
    rw [ht]
    exact halfEvaluationPoint_in_kernel _ hu'

theorem field_point_kernel_scalar_sign {K : Type*} [Field K]
    (t : ACharacterTorus K) (ht : characterPointMap t = 0) :
    (∀ i : Fin 8, ((t (coordinateCharacter i)).toMul : K) = 1) ∨
      (∀ i : Fin 8, ((t (coordinateCharacter i)).toMul : K) = -1) := by
  have hu := point_kernel_parameter_twice t ht
  have hsq : (((t (coordinateCharacter 0)).toMul : K) ^ 2) = 1 := by
    have h := congrArg (fun a : Additive Kˣ => (a.toMul : K)) hu
    simpa only [toMul_zsmul, zpow_ofNat, Units.val_pow_eq_pow_val,
      toMul_zero, Units.val_one] using h
  rcases sq_eq_one_iff.mp hsq with hp | hn
  · exact Or.inl (fun i => by rw [point_kernel_coordinate_constant t ht i]; exact hp)
  · exact Or.inr (fun i => by rw [point_kernel_coordinate_constant t ht i]; exact hn)

def signCharacterPoint (K : Type*) [CommRing K] : ACharacterTorus K :=
  halfEvaluationPoint (Additive.ofMul (-1 : Kˣ))

theorem signCharacterPoint_in_kernel (K : Type*) [CommRing K] :
    characterPointMap (signCharacterPoint K) = 0 := by
  apply halfEvaluationPoint_in_kernel
  apply Additive.toMul.injective
  simp only [toMul_zsmul, toMul_ofMul, zpow_ofNat, toMul_zero]
  ext
  simp

/-- The complete field-valued kernel is the identity point and the sign point.
They coincide in characteristic two; no odd-characteristic assumption is hidden. -/
theorem field_point_kernel_iff {K : Type*} [Field K] (t : ACharacterTorus K) :
    characterPointMap t = 0 ↔ t = 0 ∨ t = signCharacterPoint K := by
  constructor
  · intro ht
    have h := field_point_kernel_scalar_sign t ht
    rcases h with hp | hn
    · have hu : t (coordinateCharacter 0) = 0 := by
        apply Additive.toMul.injective
        apply Units.ext
        exact hp 0
      left
      apply AddMonoidHom.ext
      intro f
      rw [point_kernel_formula t ht f, hu, zsmul_zero]
      rfl
    · have hu : t (coordinateCharacter 0) = Additive.ofMul (-1 : Kˣ) := by
        apply Additive.toMul.injective
        apply Units.ext
        exact hn 0
      right
      apply AddMonoidHom.ext
      intro f
      change t f = f halfRepresentative • Additive.ofMul (-1 : Kˣ)
      rw [point_kernel_formula t ht f, hu]
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact signCharacterPoint_in_kernel K

theorem signCharacterPoint_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    signCharacterPoint K ≠ 0 := by
  intro h
  have he := congrArg (fun t : ACharacterTorus K =>
    ((t (coordinateCharacter 0)).toMul : K)) h
  have he' : (-1 : K) = 1 := by
    simpa [signCharacterPoint] using he
  have hs : (1 : K) + 1 = 0 := calc
    (1 : K) + 1 = -1 + 1 := by rw [he']
    _ = 0 := neg_add_cancel _
  exact h2 (by simpa only [one_add_one_eq_two] using hs)

end Feit.E7CoordinateLattice
