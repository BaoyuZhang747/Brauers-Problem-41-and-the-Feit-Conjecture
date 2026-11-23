import Feit.FiniteFieldMuTwoDescent

/-! The genuine scalar sign subgroup of the standard Fin 8-indexed SL8.
It is central, and diagonal entry zero identifies it with the literal
square-one unit group. This is a matrix group, not an E7 carrier. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice
open Matrix

variable (K : Type*) [Field K]

def sl8Signs : Subgroup (SpecialLinearGroup (Fin 8) K) where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro x (rfl | rfl) <;> simp

theorem sl8Signs_le_center : sl8Signs K ≤ Subgroup.center (SpecialLinearGroup (Fin 8) K) := by
  rintro g (rfl | rfl)
  · exact Subgroup.one_mem _
  · apply Subgroup.mem_center_iff.mpr
    intro g
    simp

instance sl8Signs_normal : (sl8Signs K).Normal :=
  ⟨fun a ha b => by simpa [Subgroup.mem_center_iff.mp (sl8Signs_le_center K ha) b] using ha⟩

theorem sl8Signs_entry_ne_zero (g : sl8Signs K) : g.1 0 0 ≠ 0 := by
  rcases g.2 with h | h <;> rw [h] <;> simp

theorem sl8Signs_scalar_entry (g : sl8Signs K) :
    (g.1 : Matrix (Fin 8) (Fin 8) K) = scalar (Fin 8) (g.1 0 0) := by
  rcases g.2 with h | h <;> rw [h] <;> ext i j <;>
    simp [scalar_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

def sl8SignUnitMap : sl8Signs K →* muTwoUnits K where
  toFun g := ⟨Units.mk0 (g.1 0 0) (sl8Signs_entry_ne_zero K g), by
    change (Units.mk0 (g.1 0 0) _) ^ 2 = 1
    apply Units.ext
    change (g.1 0 0) ^ 2 = 1
    rcases g.2 with h | h <;> rw [h] <;> simp⟩
  map_one' := by apply Subtype.ext; apply Units.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change (g.1 * h.1) 0 0 = (g.1 0 0) * (h.1 0 0)
    rcases g.2 with hg | hg <;> rcases h.2 with hh | hh <;> rw [hg, hh] <;> simp

theorem sl8SignUnitMap_injective : Function.Injective (sl8SignUnitMap K) := by
  intro g h he
  have hv : g.1 0 0 = h.1 0 0 :=
    congrArg (fun u : muTwoUnits K => (u.1 : K)) he
  apply Subtype.ext
  apply Subtype.ext
  rw [sl8Signs_scalar_entry K g, sl8Signs_scalar_entry K h, hv]

theorem sl8SignUnitMap_surjective : Function.Surjective (sl8SignUnitMap K) := by
  intro u
  have hs : (u.1 : K) ^ 2 = 1 :=
    congrArg (fun v : Kˣ => (v : K)) (show u.1 ^ 2 = 1 from u.2)
  rcases sq_eq_one_iff.mp hs with hp | hn
  · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (1 : SpecialLinearGroup (Fin 8) K) 0 0 = (u.1 : K)
    simpa using hp.symm
  · refine ⟨⟨-1, Or.inr rfl⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (-1 : SpecialLinearGroup (Fin 8) K) 0 0 = (u.1 : K)
    simpa using hn.symm

def sl8SignsMuTwoEquiv : sl8Signs K ≃* muTwoUnits K :=
  MulEquiv.ofBijective (sl8SignUnitMap K)
    ⟨sl8SignUnitMap_injective K, sl8SignUnitMap_surjective K⟩

theorem sl8Signs_fixed (f : K →+* K) (g : SpecialLinearGroup (Fin 8) K)
    (hg : g ∈ sl8Signs K) : SpecialLinearGroup.map f g = g := by
  rcases hg with rfl | rfl
  · exact map_one _
  · apply SpecialLinearGroup.ext
    intro i j
    change f (-(1 : Matrix (Fin 8) (Fin 8) K) i j) =
      -(1 : Matrix (Fin 8) (Fin 8) K) i j
    simp [Matrix.one_apply]

end Feit.E7CoordinateLattice
