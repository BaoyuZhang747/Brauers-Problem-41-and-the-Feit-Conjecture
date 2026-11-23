import Feit.AbelianCharacterExtensionRestriction
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! A line on an abelian subgroup extends across a normalized subgroup
precisely under the retained intersection-kernel condition. The quotient
commutativity and the extension are constructed on the actual subgroup join. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.TorusGeneratedLineExtensionR19

theorem exists_line {G : Type*} [Group G] [Finite G]
    (T N : Subgroup G) (hn : T ≤ Subgroup.normalizer (N : Set G))
    (hcomm : ∀ t u : T, t * u = u * t) (lam : T →* ℂˣ)
    (hkill : ∀ t : T, (t : G) ∈ N → lam t = 1) :
    ∃ psi : ↥(T ⊔ N) →* ℂˣ,
      (∀ x : ↥(T ⊔ N), (x : G) ∈ N → psi x = 1) ∧
      ∀ t : T, psi ⟨t, (show T ≤ T ⊔ N from le_sup_left) t.property⟩ = lam t := by
  let L := T ⊔ N
  let N' := N.subgroupOf L
  letI : N'.Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  let q := QuotientGroup.mk' N'
  have hT : T ≤ L := le_sup_left
  let B := T.subgroupOf L
  have hsurj : ∀ z : L ⧸ N', ∃ t : T, q ⟨t, hT t.property⟩ = z := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' z
    have hx : (x : G) ∈ (T : Set G) * (N : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right T N hn]
      exact x.property
    obtain ⟨t, ht, n, hn', he⟩ := hx
    let t' : L := ⟨t, hT ht⟩
    let n' : L := ⟨n, (show N ≤ L from le_sup_right) hn'⟩
    have hxn : x = t' * n' := Subtype.ext he.symm
    have hqn : q n' = 1 := (QuotientGroup.eq_one_iff n').mpr hn'
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [hxn, map_mul, hqn, mul_one]
  letI : IsMulCommutative (L ⧸ N') := .of_comm (fun x y => by
    obtain ⟨t, rfl⟩ := hsurj x
    obtain ⟨u, rfl⟩ := hsurj y
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    exact congrArg (fun v : T => (v : G)) (hcomm t u))
  let chi : B →* ℂˣ := lam.comp (Subgroup.subgroupOfEquivOfLe hT).toMonoidHom
  have hchi : N'.subgroupOf B ≤ chi.ker := by
    intro t ht
    exact hkill (Subgroup.subgroupOfEquivOfLe hT t) ht
  obtain ⟨psi, hpsiN, hpsiB⟩ :=
    AbelianCharacterExtensionRestriction.exists_line_extension_killing_normal N' B chi hchi
  refine ⟨psi, ?_, ?_⟩
  · intro x hx
    exact hpsiN hx
  · intro t
    exact DFunLike.congr_fun hpsiB ⟨⟨t, hT t.property⟩, t.property⟩

end Feit.TorusGeneratedLineExtensionR19
