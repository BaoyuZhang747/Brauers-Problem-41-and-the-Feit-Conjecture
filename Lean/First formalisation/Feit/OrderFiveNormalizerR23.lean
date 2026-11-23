import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index

/-! A literal squaring conjugation generates the entire automorphism group
of an order-five cyclic subgroup. The conclusion concerns the normalizer
modulo the point centralizer, not the structure of the whole normalizer. -/
noncomputable section
namespace Feit.OrderFiveNormalizerR23
open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem normalizer_surjective_index (s u : G) (hs : orderOf s = 5)
    (hu : u ^ 4 = 1) (hconj : u⁻¹ * s * u = s ^ 2) :
    Function.Surjective (zpowers s).normalizerMonoidHom ∧
      ((centralizer ({s} : Set G)).subgroupOf (normalizer (zpowers s : Set G))).index = 4 := by
  classical
  let K := zpowers s
  let j := MulAut.conj u⁻¹
  have hK : zpowers (s ^ 2) = K := by
    apply le_antisymm
    · exact zpowers_le.mpr (npow_mem_zpowers s 2)
    · exact zpowers_le.mpr (mem_zpowers_pow_iff.mpr (by rw [hs]; decide))
  have hj : j s = s ^ 2 := by
    simpa only [j, MulAut.conj_apply, inv_inv] using hconj
  have hmap : K.map j.toMonoidHom = K := by
    change (zpowers s).map j.toMonoidHom = K
    rw [MonoidHom.map_zpowers]
    change zpowers (j s) = K
    rw [hj]
    exact hK
  have hnorm : u⁻¹ ∈ normalizer (K : Set G) := by
    apply mem_normalizer_iff.mpr
    intro x
    have hx := (mem_map_iff_mem (f := j.toMonoidHom) j.injective (K := K) (x := x))
    rw [hmap] at hx
    exact hx.symm
  let v : normalizer (K : Set G) := ⟨u⁻¹, hnorm⟩
  let f := K.normalizerMonoidHom
  let a := f v
  let t : K := ⟨s, mem_zpowers s⟩
  have hv : v ^ 4 = 1 := by
    apply Subtype.ext
    change (u⁻¹) ^ 4 = 1
    rw [inv_pow, hu, inv_one]
  have ha : a ^ 4 = 1 := by
    change f v ^ 4 = 1
    rw [← map_pow, hv, map_one]
  have ht : a t = t ^ 2 := by
    apply Subtype.ext
    change u⁻¹ * s * (u⁻¹)⁻¹ = s ^ 2
    simpa only [inv_inv] using hconj
  have ht2 : (a ^ 2) t = t ^ 4 := by
    calc
      (a ^ 2) t = a (a t) := by rw [pow_two, MulAut.mul_apply]
      _ = a (t ^ 2) := congrArg a ht
      _ = (a t) ^ 2 := map_pow a t 2
      _ = (t ^ 2) ^ 2 := congrArg (fun x : K => x ^ 2) ht
      _ = t ^ 4 := by rw [← pow_mul]
  have hne : a ^ 2 ≠ 1 := by
    intro h
    rw [h, MulAut.one_apply] at ht2
    have he : s ^ 1 = s ^ 4 := by
      simpa only [pow_one, Subgroup.coe_pow, t] using congrArg (fun x : K => x.val) ht2
    have hm := (pow_inj_mod (x := s) (n := 1) (m := 4)).mp he
    rw [hs] at hm
    norm_num at hm
  have horder : orderOf a = 4 := by
    have ho : orderOf a = (2 : ℕ) ^ (1 + 1) := orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using hne) (by simpa using ha)
    simpa using ho
  letI : Fintype G := Fintype.ofFinite G
  have hcardK : Nat.card K = 5 := by
    change Nat.card (zpowers s) = 5
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hs]
  have hcardAut : Nat.card (MulAut K) = 4 := by
    rw [IsCyclic.card_mulAut K, hcardK]
    decide
  have hdvd : 4 ∣ Nat.card f.range := by
    rw [← horder]
    exact f.range.orderOf_dvd_natCard ⟨v, rfl⟩
  have hrange : Nat.card f.range = 4 :=
    Nat.dvd_antisymm (hcardAut ▸ card_subgroup_dvd_card f.range) hdvd
  have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (hrange.trans hcardAut.symm)
  refine ⟨MonoidHom.range_eq_top.mp htop, ?_⟩
  have hcentral : centralizer (K : Set G) = centralizer ({s} : Set G) := by
    change centralizer ((zpowers s : Subgroup G) : Set G) = centralizer ({s} : Set G)
    rw [zpowers_eq_closure, centralizer_closure]
  rw [← hcentral, ← normalizerMonoidHom_ker]
  exact (index_ker f).trans hrange

end Feit.OrderFiveNormalizerR23
