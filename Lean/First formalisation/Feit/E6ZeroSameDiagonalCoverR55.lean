import Feit.E6ZeroSimpleImageFromRawR55
import Mathlib.GroupTheory.Sylow

/-! The SAME diagonal torus supplies the normal cover in the neutral E6 caller.
Use its actual connecting homomorphism and its naturality square with the
ambient central sequence. Existing Sylow.mapSurjective gives the image of the
chosen Sylow three subgroup; no Sylow theory or torus exactness is re-proved.
The actual connecting-sequence application, kernel identification with S and
point-group model remain original structural inputs. This proves the cover
S sup Delta = D, not the separate cube-intersection identification. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameDiagonalCoverR55

variable {T C D A : Type*} [Group T] [Finite T] [Group C] [Group D] [Group A]

/-- The chosen Sylow three subgroup maps onto the same central obstruction
group, whose actual order divides three. -/
theorem sylow_maps_onto_obstruction
    (connecting : T →* C) (honto : Function.Surjective connecting)
    (hcard : Nat.card C ∣ 3) (P : Sylow 3 T) :
    (P : Subgroup T).map connecting = ⊤ := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hC : IsPGroup 3 C :=
    IsPGroup.of_card_dvd_pow (n := 1) (by simpa only [pow_one] using hcard)
  have htop := (P.mapSurjective honto).is_maximal' (hC.to_subgroup ⊤) le_top
  exact htop.symm

/-- Naturality of the SAME torus connecting map gives the actual kernel cover
by the image of that SAME Sylow three subgroup. -/
theorem same_diagonal_covers
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) :
    boundary.ker ⊔ (P : Subgroup T).map torus = ⊤ := by
  have himage : (P : Subgroup T).map (boundary.comp torus) = ⊤ := by
    rw [hnaturality]
    exact sylow_maps_onto_obstruction connecting honto hcard P
  apply top_unique
  intro d _hd
  have hmem : boundary d ∈ (P : Subgroup T).map (boundary.comp torus) := by
    rw [himage]
    exact Subgroup.mem_top _
  obtain ⟨t,ht,he⟩ := Subgroup.mem_map.mp hmem
  have he' : boundary (torus t) = boundary d := he
  have hk : d * (torus t)⁻¹ ∈ boundary.ker := by
    change boundary (d * (torus t)⁻¹) = 1
    rw [map_mul, map_inv, he', mul_inv_cancel]
  have ht' : torus t ∈ (P : Subgroup T).map torus :=
    Subgroup.mem_map.mpr ⟨t,ht,rfl⟩
  have hp : (d * (torus t)⁻¹) * torus t ∈
      boundary.ker ⊔ (P : Subgroup T).map torus :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right ht')
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hp

/-- Transport the exact kernel and SAME diagonal subgroup into the actual
ambient group. Their supremum is the literal image of D. -/
theorem same_ambient_diagonal_covers
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (i : D →* A) :
    boundary.ker.map i ⊔ ((P : Subgroup T).map torus).map i = i.range := by
  rw [← Subgroup.map_sup,
    same_diagonal_covers boundary torus connecting hnaturality honto hcard P]
  exact i.range_eq_map.symm

end Feit.E6ZeroSameDiagonalCoverR55
