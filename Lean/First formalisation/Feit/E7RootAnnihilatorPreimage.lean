import Feit.E7SimpleRootCharacters

/-! The pullback of the annihilator of the actual E7 simple-root characters
is the scalar fourth-root subgroup in the literal diagonal SL8 torus.
This is a root-lattice computation. Identifying that root annihilator with
the center of an actual algebraic E7 group is a separate, open comparison. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

theorem rootAnnihilator_coordinate_iff {A : Type*} [AddCommGroup A]
    (t : ACharacter →+ A) :
    (∀ i : Fin 7, characterPointMap t (simpleECharacter i) = 0) ↔
      ∃ u : A, (4 : ℤ) • u = 0 ∧ ∀ i : Fin 8, t (coordinateCharacter i) = u := by
  constructor
  · intro h
    have hh (i : Fin 7) : t (restrictedSimpleCharacter i) = 0 := by
      simpa only [characterPointMap_apply, simpleECharacter_restrict] using h i
    have heq (i j : Fin 8) (he : t (coordinateCharacter i - coordinateCharacter j) = 0) :
        t (coordinateCharacter i) = t (coordinateCharacter j) := by
      simpa only [map_sub, sub_eq_zero] using he
    have h56 := heq 5 6 (hh 0)
    have h45 := heq 4 5 (hh 2)
    have h34 := heq 3 4 (hh 3)
    have h23 := heq 2 3 (hh 4)
    have h12 := heq 1 2 (hh 5)
    have h01 := heq 0 1 (hh 6)
    have hc (i : Fin 7) : t (coordinateCharacter i.castSucc) = t (coordinateCharacter 0) := by
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).symm
    have hh1 := hh 1
    change t (-(coordinateCharacter 0 + coordinateCharacter 1 +
      coordinateCharacter 2 + coordinateCharacter 3)) = 0 at hh1
    simp only [map_neg, map_add, ← h01, ← h12, ← h23] at hh1
    have h4 : (4 : ℤ) • t (coordinateCharacter 0) = 0 := calc
      _ = t (coordinateCharacter 0) + t (coordinateCharacter 0) +
          t (coordinateCharacter 0) + t (coordinateCharacter 0) := by abel
      _ = 0 := neg_eq_zero.mp hh1
    have htotal := congrArg t sum_coordinateCharacters
    simp only [map_sum, map_zero] at htotal
    rw [Fin.sum_univ_castSucc] at htotal
    simp_rw [hc] at htotal
    have ht : (7 : ℤ) • t (coordinateCharacter 0) + t (coordinateCharacter 7) = 0 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ofNat_zsmul, show (Fin.last 7 : Fin 8) = (7 : Fin 8) by decide] using htotal
    have h8 : (7 : ℤ) • t (coordinateCharacter 0) + t (coordinateCharacter 0) = 0 := calc
      _ = (2 : ℤ) • ((4 : ℤ) • t (coordinateCharacter 0)) := by abel
      _ = 0 := by rw [h4, zsmul_zero]
    have hlast : t (coordinateCharacter 7) = t (coordinateCharacter 0) :=
      add_left_cancel (ht.trans h8.symm)
    refine ⟨t (coordinateCharacter 0), h4, ?_⟩
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hc j
    · exact hlast
  · rintro ⟨u, hu, hc⟩ i
    have hsum : u + u + u + u = 0 := calc
      _ = (4 : ℤ) • u := by abel
      _ = 0 := hu
    rw [characterPointMap_apply, simpleECharacter_restrict]
    fin_cases i <;>
      simp [restrictedSimpleCharacter, map_sub, map_neg, map_add, hc]
    calc
      _ = -(u + u + u + u) := by abel
      _ = 0 := by rw [hsum, neg_zero]

variable (K : Type*) [Field K]

/-- The annihilator of the full simple-root lattice inside its actual
units-valued dual point group. It is not an assumed algebraic-group center. -/
def e7RootAnnihilator : Subgroup (Multiplicative (ECharacterTorus K)) where
  carrier := {t | ∀ i : Fin 7, t.toAdd (simpleECharacter i) = 0}
  one_mem' := by intro i; rfl
  mul_mem' := by
    intro s t hs ht i
    change s.toAdd (simpleECharacter i) + t.toAdd (simpleECharacter i) = 0
    rw [hs, ht, zero_add]
  inv_mem' := by
    intro t ht i
    change -(t.toAdd (simpleECharacter i)) = 0
    rw [ht, neg_zero]

/-- The root-lattice preimage is precisely scalar mu4 in actual matrices. -/
theorem e7RootAnnihilator_matrix_preimage (g : diagonalSL K) :
    diagonalCharacterMap K g ∈ e7RootAnnihilator K ↔
      ∃ u : Kˣ, u ^ 4 = 1 ∧
        (g.1 : Matrix (Fin 8) (Fin 8) K) = Matrix.scalar (Fin 8) (u : K) := by
  change (∀ i : Fin 7,
    characterPointMap ((characterDiagonalEquiv K).symm g).toAdd (simpleECharacter i) = 0) ↔ _
  rw [rootAnnihilator_coordinate_iff]
  have hm := characterDiagonalEquiv_matrix K ((characterDiagonalEquiv K).symm g)
  rw [MulEquiv.apply_symm_apply] at hm
  constructor
  · rintro ⟨u, hu, hc⟩
    refine ⟨u.toMul, ?_, ?_⟩
    · simpa only [toMul_zsmul, zpow_ofNat, toMul_zero] using congrArg Additive.toMul hu
    · rw [hm, Matrix.scalar_apply]
      congr 1
      funext i
      rw [hc]
  · rintro ⟨u, hu, hg⟩
    refine ⟨Additive.ofMul u, ?_, ?_⟩
    · apply Additive.toMul.injective
      simpa only [toMul_zsmul, toMul_ofMul, zpow_ofNat, toMul_zero] using hu
    · intro i
      apply Additive.toMul.injective
      apply Units.ext
      have hi := congrArg (fun M : Matrix (Fin 8) (Fin 8) K => M i i) (hm.symm.trans hg)
      simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, toMul_ofMul] using hi

end Feit.E7CoordinateLattice
