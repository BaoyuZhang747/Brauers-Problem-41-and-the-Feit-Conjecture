import Feit.CarterCoefficientSchurR15
import Feit.CyclicLiftInflatedSourceR14

/-! The SAME chosen extension transports the actual lower coefficient.
Its covariance is derived, then lower Schur compares it with an actual
normalized target coefficient. No support-line scalar is an input. -/
noncomputable section
namespace Feit.CyclicLiftCoefficientComparisonR15
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action lowerHom sourceUnit)
open CyclicLiftInflatedSourceR14 (action_lower lowerAction source_lower_covariance)
open CarterCoefficientIntertwinerR15 CyclicIrreducibleExtension

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (Ξ : Representation ℂ (carrier phi L n) V) (ρ : Representation ℂ L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (t : G) (ht : t ∈ Subgroup.normalizer (L : Set G))

local notation "act" => action phi (lift phi n)
local notation "A" => sourceUnit phi L n Ξ
local notation "e" => lowerAction phi L n hL hn

include hL hn ht in
theorem moved_normalizer : (act) t ∈ Subgroup.normalizer (L : Set G) := by
  have hm := (Subgroup.le_normalizer_map (H := L) (act).toMonoidHom)
    (show (act) t ∈ (Subgroup.normalizer (L : Set G)).map (act).toMonoidHom from
      ⟨t, ht, rfl⟩)
  rw [action_lower phi L n hL hn] at hm
  exact hm

theorem lower_inverse_conjugacy (l : L) :
    (e) (inverseLeviAction L t ht l) =
      inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) ((e) l) := by
  apply Subtype.ext
  change (act) (inverseLeviAction L t ht l : G) =
    (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) ((e) l) : G)
  simp only [inverseLeviAction_val]
  change (act) (t⁻¹ * (l : G) * t) = ((act) t)⁻¹ * (act) (l : G) * (act) t
  simp only [map_mul, map_inv]

def movedUnit (T : (Module.End ℂ V)ˣ) : (Module.End ℂ V)ˣ := (A) * T * (A)⁻¹

theorem movedUnit_val (T : (Module.End ℂ V)ˣ) :
    (movedUnit phi L n Ξ T).val = (A).val * T.val * (A).inv := rfl

variable (T : (Module.End ℂ V)ˣ)
  (hT : ∀ (l : L) (v : V), T.val (ρ (inverseLeviAction L t ht l) v) = ρ l (T.val v))

include hext hT in
theorem moved_covariance (l : L) (v : V) :
    (movedUnit phi L n Ξ T).val
      (ρ (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) l) v) =
      ρ l ((movedUnit phi L n Ξ T).val v) := by
  have hAu (x : L) : ρ.asGroupHom ((e) x) = (A) * ρ.asGroupHom x * (A)⁻¹ := by
    have hh : (A) * ρ.asGroupHom x = ρ.asGroupHom ((e) x) * (A) := by
      apply Units.ext
      exact source_lower_covariance phi L n hL hn Ξ ρ hext x
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  have hTu (x : L) : T * ρ.asGroupHom (inverseLeviAction L t ht x) = ρ.asGroupHom x * T := by
    apply Units.ext
    apply LinearMap.ext
    intro w
    exact hT x w
  obtain ⟨x, rfl⟩ := (e).surjective l
  have hc : movedUnit phi L n Ξ T *
      ρ.asGroupHom (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) ((e) x)) =
        ρ.asGroupHom ((e) x) * movedUnit phi L n Ξ T := by
    rw [← lower_inverse_conjugacy phi L n hL hn t ht x]
    unfold movedUnit
    simp only [hAu]
    calc
      _ = (A) * (T * ρ.asGroupHom (inverseLeviAction L t ht x)) * (A)⁻¹ := by group
      _ = (A) * (ρ.asGroupHom x * T) * (A)⁻¹ := by rw [hTu]
      _ = _ := by group
  exact LinearMap.congr_fun (congrArg Units.val hc) v

include hext hT in
theorem moved_character_fixed (l : L) :
    ρ.character (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) l) =
      ρ.character l :=
  CarterCoefficientSchurR15.character_fixed L ρ ((act) t)
    (moved_normalizer phi L n hL hn t ht) (movedUnit phi L n Ξ T)
    (moved_covariance phi L n hL hn Ξ ρ hext t ht T hT) l

variable [Representation.IsIrreducible ρ]

include hext hT in
theorem exists_normalized_comparison (m : ℕ) (hm : t ^ m ∈ L) :
    ∃ S : (Module.End ℂ V)ˣ, ∃ c : ℂˣ,
      (∀ (l : L) (v : V),
        S.val (ρ (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) l) v) =
          ρ l (S.val v)) ∧
      S ^ m = ρ.asGroupHom ((e) ⟨t ^ m, hm⟩) ∧
      movedUnit phi L n Ξ T = scalarUnit c * S := by
  have hpow : ((act) t) ^ m ∈ L := by
    rw [← map_pow]
    exact ((e) ⟨t ^ m, hm⟩).property
  obtain ⟨S, hS, hSm⟩ := CarterCoefficientNormalizationR15.exists_normalized_unit_power
    L ((act) t) (moved_normalizer phi L n hL hn t ht) ρ
    (moved_character_fixed phi L n hL hn Ξ ρ hext t ht T hT) m hpow
  have hp : (⟨((act) t) ^ m, hpow⟩ : L) = (e) ⟨t ^ m, hm⟩ := by
    apply Subtype.ext
    exact (map_pow (act) t m).symm
  rw [hp] at hSm
  obtain ⟨c, hc⟩ := CarterCoefficientSchurR15.exists_scalar L ρ ((act) t)
    (moved_normalizer phi L n hL hn t ht) (movedUnit phi L n Ξ T)
    (moved_covariance phi L n hL hn Ξ ρ hext t ht T hT) S hS
  exact ⟨S, c, hS, hSm, hc⟩

end Feit.CyclicLiftCoefficientComparisonR15
