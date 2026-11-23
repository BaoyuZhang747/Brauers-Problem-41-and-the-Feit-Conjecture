import Feit.CarterCoefficientIntertwinerR15

/-! Literal inverse conjugation commutes with the canonical subgroup carrier
equivalence. The original coefficient covariance then restricts by a named
equality, without comparing expanded proofs of ambient normalizer membership. -/
noncomputable section
namespace Feit.SubgroupCoefficientCovarianceR16
open CarterCoefficientIntertwinerR15

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]
  (L H : Subgroup G) (hLH : L ≤ H) (n : H)
  (hn : (n : G) ∈ Subgroup.normalizer (L : Set G))
  (hnH : n ∈ Subgroup.normalizer ((L.subgroupOf H) : Set H))

local instance subgroupFintype (Q : Subgroup G) : Fintype Q := Fintype.ofFinite _

theorem inverse_action_compat (l : L.subgroupOf H) :
    Subgroup.subgroupOfEquivOfLe hLH (inverseLeviAction (L.subgroupOf H) n hnH l) =
      inverseLeviAction L (n : G) hn (Subgroup.subgroupOfEquivOfLe hLH l) := by
  apply Subtype.ext
  calc
    _ = ((n⁻¹ * (l : H) * n : H) : G) :=
      congrArg (fun z : H => (z : G)) (inverseLeviAction_val (L.subgroupOf H) n hnH l)
    _ = (n : G)⁻¹ * (Subgroup.subgroupOfEquivOfLe hLH l : G) * (n : G) := rfl
    _ = _ := (inverseLeviAction_val L (n : G) hn (Subgroup.subgroupOfEquivOfLe hLH l)).symm

theorem covariance (ρ : Representation K L V) (T : Module.End K V)
    (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L (n : G) hn l) v) = ρ l (T v))
    (l : L.subgroupOf H) (v : V) :
    T ((ρ.comp (Subgroup.subgroupOfEquivOfLe hLH).toMonoidHom)
      (inverseLeviAction (L.subgroupOf H) n hnH l) v) =
      (ρ.comp (Subgroup.subgroupOfEquivOfLe hLH).toMonoidHom) l (T v) := by
  calc
    _ = T (ρ (inverseLeviAction L (n : G) hn (Subgroup.subgroupOfEquivOfLe hLH l)) v) :=
      congrArg (fun z : L => T (ρ z v)) (inverse_action_compat L H hLH n hn hnH l)
    _ = _ := hT (Subgroup.subgroupOfEquivOfLe hLH l) v

end Feit.SubgroupCoefficientCovarianceR16
