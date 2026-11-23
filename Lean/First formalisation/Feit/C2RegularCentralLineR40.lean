import Feit.CentralCharacter
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Commute

/-! The literal central enlargement of the odd-C2 unipotent line.
The product map is multiplication in the original group. The central sign
comes from the same ordinary character and has square one; adjoining it
therefore does not enlarge the field of the supplied trace line. -/
noncomputable section
namespace Feit.C2RegularCentralLineR40

/-- Construct the line on the actual subgroup `Z(N) U`, with its exact field. -/
theorem exists_central_line {N : Type*} [Group N]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (hU : Odd (Nat.card U))
    (lambda : U →* ℂˣ) :
    ∃ e : (Subgroup.center N × U) ≃* (Subgroup.center N ⊔ U : Subgroup N),
      (∀ z : Subgroup.center N, ∀ u : U, (e (z, u) : N) = (z : N) * (u : N)) ∧
      ∃ beta : (Subgroup.center N ⊔ U : Subgroup N) →* ℂˣ,
        (∀ z : Subgroup.center N, ∀ u : U,
          beta (e (z, u)) = rho.centralCharacter z * lambda u) ∧
        characterField (fun m => (beta m : ℂ)) =
          characterField (fun u => (lambda u : ℂ)) := by
  classical
  have hd : Disjoint (Subgroup.center N) U := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hZ]
    exact Nat.coprime_two_left.mpr hU
  let m : (Subgroup.center N × U) →* (Subgroup.center N ⊔ U : Subgroup N) :=
    { toFun := fun t => ⟨(t.1 : N) * (t.2 : N),
        Subgroup.mul_mem_sup t.1.property t.2.property⟩
      map_one' := by
        apply Subtype.ext
        exact one_mul 1
      map_mul' := by
        intro x y
        apply Subtype.ext
        change ((x.1 : N) * (y.1 : N)) * ((x.2 : N) * (y.2 : N)) =
          ((x.1 : N) * (x.2 : N)) * ((y.1 : N) * (y.2 : N))
        have hc : (y.1 : N) * (x.2 : N) = (x.2 : N) * (y.1 : N) :=
          (Subgroup.mem_center_iff.mp y.1.property (x.2 : N)).symm
        calc
          _ = (x.1 : N) * ((y.1 : N) * (x.2 : N)) * (y.2 : N) := by
            simp only [mul_assoc]
          _ = (x.1 : N) * ((x.2 : N) * (y.1 : N)) * (y.2 : N) := by rw [hc]
          _ = _ := by simp only [mul_assoc] }
  have hm_inj : Function.Injective m := by
    intro x y hxy
    apply Subgroup.mul_injective_of_disjoint hd
    exact congrArg (fun v : (Subgroup.center N ⊔ U : Subgroup N) => (v : N)) hxy
  have hm_surj : Function.Surjective m := by
    rintro ⟨v, hv⟩
    obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup_of_normal_left.mp hv
    refine ⟨(⟨z, hz⟩, ⟨u, hu⟩), ?_⟩
    exact Subtype.ext hzu
  let e : (Subgroup.center N × U) ≃* (Subgroup.center N ⊔ U : Subgroup N) :=
    MulEquiv.ofBijective m ⟨hm_inj, hm_surj⟩
  let productLine : (Subgroup.center N × U) →* ℂˣ :=
    (rho.centralCharacter.comp (MonoidHom.fst _ _)) *
      (lambda.comp (MonoidHom.snd _ _))
  let beta : (Subgroup.center N ⊔ U : Subgroup N) →* ℂˣ :=
    productLine.comp e.symm.toMonoidHom
  have hb (z : Subgroup.center N) (u : U) :
      beta (e (z, u)) = rho.centralCharacter z * lambda u := by
    exact congrArg productLine (e.symm_apply_apply (z, u))
  refine ⟨e, (fun _ _ => rfl), beta, hb, ?_⟩
  let K : IntermediateField ℚ ℂ := characterField (fun u => (lambda u : ℂ))
  have hzK (z : Subgroup.center N) : (rho.centralCharacter z : ℂ) ∈ K := by
    have hzpow : z ^ 2 = 1 := by
      simpa only [hZ] using (pow_card_eq_one' (x := z))
    have hunit : rho.centralCharacter z ^ 2 = 1 := by
      rw [← map_pow, hzpow, map_one]
    have hpow : (rho.centralCharacter z : ℂ) ^ 2 = 1 := by
      simpa using congrArg (fun w : ℂˣ => (w : ℂ)) hunit
    rcases sq_eq_one_iff.mp hpow with hz | hz
    · rw [hz]
      exact K.one_mem
    · rw [hz]
      exact K.neg_mem K.one_mem
  change characterField (fun m => (beta m : ℂ)) = K
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro v
    obtain ⟨⟨z, u⟩, rfl⟩ := e.surjective v
    rw [hb, Units.val_mul]
    exact K.mul_mem (hzK z) (mem_characterField (fun u => (lambda u : ℂ)) u)
  · apply characterField_le_iff.mpr
    intro u
    have hval := mem_characterField (fun m => (beta m : ℂ)) (e (1, u))
    simpa only [hb, map_one, one_mul] using hval

end Feit.C2RegularCentralLineR40
