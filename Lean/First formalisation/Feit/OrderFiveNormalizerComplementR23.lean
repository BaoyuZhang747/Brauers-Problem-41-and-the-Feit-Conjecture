import Feit.KernelComplementR23
import Feit.OrderFiveNormalizerR23

/-! The original squaring conjugator supplies a cyclic-four complement to
the full point centralizer. No assertion identifies that centralizer with C5. -/
noncomputable section
namespace Feit.OrderFiveNormalizerComplementR23
open Subgroup

variable {G : Type*} [Group G]

def pointNormalizer (s : G) : Subgroup G := normalizer (zpowers s : Set G)

def pointCentralizer (s : G) : Subgroup (pointNormalizer s) :=
  (centralizer ({s} : Set G)).subgroupOf (pointNormalizer s)

theorem pointCentralizer_eq_ker (s : G) :
    pointCentralizer s = (zpowers s).normalizerMonoidHom.ker := by
  have hc : centralizer (zpowers s : Set G) = centralizer ({s} : Set G) := by
    rw [zpowers_eq_closure, centralizer_closure]
  rw [normalizerMonoidHom_ker, hc]
  rfl

theorem pointCentralizer_normal (s : G) : (pointCentralizer s).Normal := by
  rw [pointCentralizer_eq_ker]
  exact MonoidHom.normal_ker (zpowers s).normalizerMonoidHom

def centralizerAction (s : G) (V : Subgroup (pointNormalizer s)) :
    V →* MulAut (pointCentralizer s) := by
  letI := pointCentralizer_normal s
  exact (pointCentralizer s).normalizerMonoidHom.comp
    (inclusion ((pointCentralizer s).normalizer_eq_top ▸ le_top))

theorem centralizerAction_apply (s : G) (V : Subgroup (pointNormalizer s))
    (v : V) (c : pointCentralizer s) :
    (centralizerAction s V v c : pointNormalizer s) =
      (v : pointNormalizer s) * (c : pointNormalizer s) * (v : pointNormalizer s)⁻¹ := rfl

theorem normalizer_complement [Finite G] (s u : G)
    (hs : orderOf s = 5) (hu : orderOf u = 4) (hconj : u⁻¹ * s * u = s ^ 2) :
    ∃ v : pointNormalizer s, (v : G) = u⁻¹ ∧ orderOf v = 4 ∧
      (pointCentralizer s).IsComplement' (zpowers v) ∧
      ∃ e : (pointCentralizer s) ⋊[centralizerAction s (zpowers v)] (zpowers v) ≃*
          pointNormalizer s,
        (∀ x, e x = (x.left : pointNormalizer s) * (x.right : pointNormalizer s)) ∧
        (zpowers s).normalizerMonoidHom v ⟨s, mem_zpowers s⟩ =
          (⟨s, mem_zpowers s⟩ : zpowers s) ^ 2 := by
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
  have hnorm : u⁻¹ ∈ pointNormalizer s := by
    apply mem_normalizer_iff.mpr
    intro x
    have hx := mem_map_iff_mem (f := j.toMonoidHom) j.injective (K := K) (x := x)
    rw [hmap] at hx
    exact hx.symm
  let v : pointNormalizer s := ⟨u⁻¹, hnorm⟩
  let f : pointNormalizer s →* MulAut K := K.normalizerMonoidHom
  let a := f v
  let t : K := ⟨s, mem_zpowers s⟩
  have hvorder : orderOf v = 4 := by
    rw [← Subgroup.orderOf_coe v]
    change orderOf u⁻¹ = 4
    rw [orderOf_inv, hu]
  have hv : v ^ 4 = 1 := by rw [← hvorder]; exact pow_orderOf_eq_one v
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
  have hcardAut : Nat.card (MulAut K) = 4 := by
    rw [IsCyclic.card_mulAut K]
    change (Nat.card (zpowers s)).totient = 4
    rw [Nat.card_zpowers, hs]
    decide
  have hcardV : Nat.card (zpowers v) = 4 := by rw [Nat.card_zpowers, hvorder]
  have hrange : Nat.card (f.domRestrict (zpowers v)).range = 4 := by
    rw [MonoidHom.domRestrict_range, MonoidHom.map_zpowers, Nat.card_zpowers]
    exact horder
  have hsurj : Function.Surjective (f.domRestrict (zpowers v)) := by
    apply MonoidHom.range_eq_top.mp
    exact ((f.domRestrict (zpowers v)).range).eq_top_of_card_eq (hrange.trans hcardAut.symm)
  have hbij : Function.Bijective (f.domRestrict (zpowers v)) :=
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcardV.trans hcardAut.symm⟩
  have hcomp : (pointCentralizer s).IsComplement' (zpowers v) := by
    rw [pointCentralizer_eq_ker]
    exact KernelComplementR23.kernel_isComplement f (zpowers v) hbij
  letI := pointCentralizer_normal s
  let e : (pointCentralizer s) ⋊[centralizerAction s (zpowers v)] (zpowers v) ≃*
      pointNormalizer s := SemidirectProduct.mulEquivSubgroup hcomp
  exact ⟨v, rfl, hvorder, hcomp, e, (fun _ => rfl), ht⟩

end Feit.OrderFiveNormalizerComplementR23
