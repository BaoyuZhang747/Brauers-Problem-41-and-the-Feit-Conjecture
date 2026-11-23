import Feit.ParabolicLeviProjectionR13

/-! The same Levi/radical decomposition, projection and inflated action
inside a containing subgroup. No local decomposition or projection is
supplied independently of the original ambient one. -/
noncomputable section
namespace Feit.ParabolicSubgroupRestrictionR16
open ParabolicLeviProjectionR13

variable {G : Type*} [Group G]
variable (P L U H : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  (hPH : P ≤ H)

include hdis in
theorem restricted_disjoint : L.subgroupOf H ⊓ U.subgroupOf H = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  apply Subtype.ext
  have hx' : (x : G) ∈ L ⊓ U := hx
  rw [hdis] at hx'
  exact hx'

include hLP hUP hfactor hPH in
theorem restricted_factor (p : P.subgroupOf H) :
    ∃ l : L.subgroupOf H, ∃ u : U.subgroupOf H, (p : H) = l * u := by
  obtain ⟨l, u, hp⟩ := hfactor ⟨(p : H), p.property⟩
  refine ⟨⟨⟨l, hPH (hLP l.property)⟩, l.property⟩,
    ⟨⟨u, hPH (hUP u.property)⟩, u.property⟩, ?_⟩
  exact Subtype.ext hp

variable [(U.subgroupOf P).Normal]

include hUP in
theorem restricted_normal :
    ((U.subgroupOf H).subgroupOf (P.subgroupOf H)).Normal := by
  apply (Subgroup.normal_subgroupOf_iff (Subgroup.subgroupOf_mono H hUP)).mpr
  intro u p hu hp
  exact (Subgroup.normal_subgroupOf_iff hUP).mp inferInstance (u : G) (p : G) hu hp

theorem projection_compat (p : P.subgroupOf H) :
  letI : ((U.subgroupOf H).subgroupOf (P.subgroupOf H)).Normal :=
    restricted_normal P U H hUP
  Subgroup.subgroupOfEquivOfLe (hLP.trans hPH)
      (projection (P.subgroupOf H) (L.subgroupOf H) (U.subgroupOf H)
        (Subgroup.subgroupOf_mono H hLP) (Subgroup.subgroupOf_mono H hUP)
        (restricted_disjoint L U H hdis)
        (restricted_factor P L U H hLP hUP hfactor hPH) p) =
      projection P L U hLP hUP hdis hfactor
        (Subgroup.subgroupOfEquivOfLe hPH p) := by
  letI : ((U.subgroupOf H).subgroupOf (P.subgroupOf H)).Normal :=
    restricted_normal P U H hUP
  exact (projection_natural (P.subgroupOf H) (L.subgroupOf H) (U.subgroupOf H)
    (Subgroup.subgroupOf_mono H hLP) (Subgroup.subgroupOf_mono H hUP)
    (restricted_disjoint L U H hdis)
    (restricted_factor P L U H hLP hUP hfactor hPH)
    P L U hLP hUP hdis hfactor H.subtype
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) p).symm

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

theorem inflate_compat (ρ : Representation K L V) (p : P.subgroupOf H) :
  letI : ((U.subgroupOf H).subgroupOf (P.subgroupOf H)).Normal :=
    restricted_normal P U H hUP
  inflate (P.subgroupOf H) (L.subgroupOf H) (U.subgroupOf H)
      (Subgroup.subgroupOf_mono H hLP) (Subgroup.subgroupOf_mono H hUP)
      (restricted_disjoint L U H hdis)
      (restricted_factor P L U H hLP hUP hfactor hPH)
      (ρ.comp (Subgroup.subgroupOfEquivOfLe (hLP.trans hPH)).toMonoidHom) p =
      inflate P L U hLP hUP hdis hfactor ρ (Subgroup.subgroupOfEquivOfLe hPH p) := by
  letI : ((U.subgroupOf H).subgroupOf (P.subgroupOf H)).Normal :=
    restricted_normal P U H hUP
  change ρ (Subgroup.subgroupOfEquivOfLe (hLP.trans hPH)
    (projection _ _ _ _ _ _ _ p)) = ρ (projection _ _ _ _ _ _ _ _)
  rw [projection_compat]

end Feit.ParabolicSubgroupRestrictionR16
