import Feit.CarterCoefficientIntertwinerR15
import Feit.CoinductionSupport

/-! A literal supported inducing vector detects the SAME coefficient-average
operator. The geometric overlap condition says that the conjugated radical
meets the original parabolic inside its original radical. The positive overlap
cardinality, operator value and nonvanishing are derived, not assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterCoefficientSupportR15
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open RadicalAverageTranslationR14 CoinductionSupport

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem supportedUnit_apply (P : Subgroup G) (X : Representation K P V)
    (v : V) (x : G) :
    (supportedUnit P X v).val x = if h : x ∈ P then X ⟨x, h⟩ v else 0 := by
  by_cases hx : x ∈ P
  · rw [dif_pos hx]
    have h := (supportedUnit P X v).property (⟨x, hx⟩ : P) 1
    simpa only [Subgroup.subtype_apply, mul_one, supportedUnit_one] using h
  · rw [dif_neg hx]
    change Rep.indToCoindAux (Rep.of X) 1 v x = 0
    apply Rep.indToCoindAux_of_not_rel
    simpa only [QuotientGroup.rightRel_apply, one_mul, Subgroup.inv_mem_iff] using hx

def overlap (P U : Subgroup G) (n : G) : Finset U :=
  Finset.univ.filter fun u : U => n⁻¹ * (u : G) * n ∈ P

theorem overlap_card_pos (P U : Subgroup G) (n : G) :
    0 < (overlap P U n).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [overlap, Finset.mem_filter, Finset.mem_univ, Subgroup.coe_one,
    mul_one, inv_mul_cancel, Subgroup.one_mem, and_self]

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L V) (n : G)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "RP" => Representation.coind P.subtype ρP

theorem theta_supportedUnit_value
    (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U) (v : V) :
    theta (K := K) U n (supportedUnit P ρP v).val n =
      ((Nat.card U : K)⁻¹ * ((overlap P U n).card : K)) • v := by
  have hterm (u : U) :
      (supportedUnit P ρP v).val (n⁻¹ * (u : G) * n) =
        if n⁻¹ * (u : G) * n ∈ P then v else 0 := by
    by_cases hp : n⁻¹ * (u : G) * n ∈ P
    · have hm : n⁻¹ * (u : G) * n ∈ U.map (MulAut.conj n⁻¹).toMonoidHom := by
        refine ⟨(u : G), u.property, ?_⟩
        change n⁻¹ * (u : G) * (n⁻¹)⁻¹ = _
        rw [inv_inv]
      have hu : n⁻¹ * (u : G) * n ∈ U := hinter ⟨hm, hp⟩
      rw [supportedUnit_apply, dif_pos hp, if_pos hp]
      have he : (⟨n⁻¹ * (u : G) * n, hp⟩ : P) =
          Subgroup.inclusion hUP ⟨n⁻¹ * (u : G) * n, hu⟩ := Subtype.ext rfl
      rw [he, inflate_radical]
      rfl
    · rw [supportedUnit_apply, dif_neg hp, if_neg hp]
  rw [theta_apply]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  rfl

variable (hn : n ∈ Subgroup.normalizer (L : Set G)) (T : Module.End K V)
  (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

theorem coefficientThetaMap_supportedUnit
    (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U) (v : V) :
    (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT
      (supportedUnit P ρP v)).val n =
      ((Nat.card U : K)⁻¹ * ((overlap P U n).card : K)) • T v := by
  rw [coefficientThetaMap_apply,
    theta_supportedUnit_value P L U hLP hUP hdis hfactor ρ n hinter, map_smul]

theorem coefficientThetaMap_ne_zero [CharZero K] [Nontrivial V]
    (S : (Module.End K V)ˣ)
    (hS : ∀ (l : L) (v : V), (S : Module.End K V)
      (ρ (inverseLeviAction L n hn l) v) = ρ l ((S : Module.End K V) v))
    (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U) :
    coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn
      (S : Module.End K V) hS ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hSv : (S : Module.End K V) v ≠ 0 := by
    intro h
    apply hv
    apply (LinearMap.GeneralLinearGroup.toLinearEquiv S).injective
    change (S : Module.End K V) v = (S : Module.End K V) 0
    simpa only [map_zero] using h
  have hc : (Nat.card U : K)⁻¹ * ((overlap P U n).card : K) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := U)).ne'))
      (Nat.cast_ne_zero.mpr (overlap_card_pos P U n).ne')
  intro hzero
  have hz := congrArg (fun F : Representation.IntertwiningMap RP RP =>
    (F (supportedUnit P ρP v)).val n) hzero
  change (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn
    (S : Module.End K V) hS (supportedUnit P ρP v)).val n = 0 at hz
  have heval := coefficientThetaMap_supportedUnit P L U hLP hUP hdis hfactor ρ n hn
    (S : Module.End K V) hS hinter v
  exact (smul_ne_zero hc hSv) (heval.symm.trans hz)

end Feit.CarterCoefficientSupportR15
