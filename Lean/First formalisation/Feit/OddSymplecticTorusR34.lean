import Feit.OddSymplecticRotation2R34
import Mathlib.FieldTheory.Finite.GaloisField

/-! The actual simultaneous quadratic-algebra torus. Surjectivity is derived
from the split product or the finite-field norm; no norm solution is cited. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticTorusR34
open Matrix
open scoped MatrixGroups

variable {k C D : Type*} [Field k] [CommGroup C] [Group D]

abbrev SquareClasses (k : Type*) [Field k] := kˣ ⧸ (powMonoidHom (α := kˣ) 2).range

def torus (b : GL (Fin 2) k →* D) (q : C →* GL (Fin 2) k) : Subgroup D :=
  (b.comp q).range

theorem split_det_surjective (q : C →* GL (Fin 2) k)
    (e : (kˣ × kˣ) ≃* C)
    (he : ∀ a b, GeneralLinearGroup.det (q (e (a, b))) = a * b) :
    Function.Surjective (GeneralLinearGroup.det.comp q) := by
  intro a
  exact ⟨e (a, 1), by simpa only [MonoidHom.comp_apply, mul_one] using he a 1⟩

theorem nonsplit_det_surjective {E : Type*} [Field E] [Finite E] [Algebra k E]
    (q : C →* GL (Fin 2) k) (e : Eˣ ≃* C)
    (he : ∀ z, GeneralLinearGroup.det (q (e z)) = Units.map (Algebra.norm k (S := E)) z) :
    Function.Surjective (GeneralLinearGroup.det.comp q) := by
  intro a
  obtain ⟨z, hz⟩ := FiniteField.unitsMap_norm_surjective k E a
  exact ⟨e z, (he z).trans hz⟩

theorem kernel_torus_cover (b : GL (Fin 2) k →* D) (q : C →* GL (Fin 2) k)
    (theta : D →* SquareClasses k)
    (htheta : ∀ B, theta (b B) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det B))
    (hdet : Function.Surjective (GeneralLinearGroup.det.comp q)) :
    theta.ker ⊔ torus b q = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) 2).range (theta x)
  obtain ⟨z, hz⟩ := hdet a
  change GeneralLinearGroup.det (q z) = a at hz
  have ht : theta (b (q z)) = theta x := by rw [htheta, hz]; exact ha
  have hm : x * (b (q z))⁻¹ ∈ theta.ker := by
    change theta (x * (b (q z))⁻¹) = 1
    rw [map_mul, map_inv, ht, mul_inv_cancel]
  have hx : x = (x * (b (q z))⁻¹) * b (q z) := by simp
  rw [hx]
  exact Subgroup.mul_mem_sup hm ⟨z, rfl⟩

theorem torus_abelian (b : GL (Fin 2) k →* D) (q : C →* GL (Fin 2) k) :
    ∀ a d : torus b q, a * d = d * a := by
  intro a d
  obtain ⟨z, hz⟩ := a.property
  obtain ⟨w, hw⟩ := d.property
  apply Subtype.ext
  change (a : D) * (d : D) = (d : D) * (a : D)
  rw [← hz, ← hw, ← map_mul, ← map_mul, mul_comm z w]

theorem torus_field_stable (b : GL (Fin 2) k →* D) (q : C →* GL (Fin 2) k)
    (phi : MulAut D) (sigma : k ≃+* k) (tau : MulAut C)
    (hb : ∀ B, phi (b B) = b (GeneralLinearGroup.map sigma.toRingHom B))
    (hq : ∀ z, GeneralLinearGroup.map sigma.toRingHom (q z) = q (tau z)) :
    (torus b q).map phi.toMonoidHom = torus b q := by
  have ht (z : C) : phi ((b.comp q) z) = (b.comp q) (tau z) := by
    change phi (b (q z)) = b (q (tau z))
    rw [hb, hq]
  apply le_antisymm
  · rintro x ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨tau z, (ht z).symm⟩
  · rintro x ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := tau.surjective z
    exact ⟨(b.comp q) w, ⟨w, rfl⟩, ht w⟩

theorem rotation_matrices_commute (a b c d : k) :
    Commute (!![a, -b; b, a] : Matrix (Fin 2) (Fin 2) k) !![c, -d; d, c] := by
  change !![a, -b; b, a] * !![c, -d; d, c] = !![c, -d; d, c] * !![a, -b; b, a]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

end Feit.OddSymplecticTorusR34
