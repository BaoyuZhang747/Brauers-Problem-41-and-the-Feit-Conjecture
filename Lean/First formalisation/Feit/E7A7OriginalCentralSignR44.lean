import Feit.CyclicComplexPairingR3
import Feit.ConstituentCentralCharacterR6

/-! The original A7 central-sign calculation. Exact torus duality preserves
orders; an actual scalar label with the full nontrivial 2-part gives -1 at
the scalar involution. The same regular character and actual constituent
then inherit this value. No desired constituent sign is an input. The
regular central-character/torus duality dictionary is the precise published
GM 2.2.20/2.5 source input; the dual scalar coordinate t^2, source allocation,
and actual split/unitary Frobenius defect still require their bindings. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalCentralSignR44

section Scalar
variable {F : Type*} [Field F] [Finite F]

theorem square_label_order {T : Type*} [Group T] (t : T) (v : ℕ)
    (ht : orderOf t = 2 ^ (v + 2)) : orderOf (t ^ 2) = 2 ^ (v + 1) := by
  have hd : 2 ∣ orderOf t := by
    rw [ht, show v + 2 = (v + 1) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) hd, ht,
    show v + 2 = (v + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel]
  norm_num

/-- Evaluation at a genuine cyclic generator retains the order of the
same linear character; no new choice of the dual label is made. -/
theorem evaluation_order (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (line : Fˣ →* ℂˣ) : orderOf (line g) = orderOf line := by
  let ev : (Fˣ →* ℂˣ) →* ℂˣ :=
    { toFun := fun l => l g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro l k h
    exact (MonoidHom.eq_iff_eq_on_generator hg l k).mpr h
  exact orderOf_injective ev hinj line

theorem full_two_part_value (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card Fˣ = 2 ^ (v + 1) * m)
    (line : Fˣ →* ℂˣ) (hline : orderOf line = 2 ^ (v + 1)) :
    line (-1) = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgorder : orderOf g = 2 ^ (v + 1) * m :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
  have hmpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hhalfpos : 0 < 2 ^ v * m := Nat.mul_pos (by positivity) hmpos
  have hhalf : 2 ^ (v + 1) * m = (2 ^ v * m) * 2 := by rw [pow_succ]; ac_rfl
  have hgsq : (g ^ (2 ^ v * m) : Fˣ) ^ 2 = 1 := by
    rw [← pow_mul, ← hhalf, ← hgorder, pow_orderOf_eq_one]
  have hgne : (g ^ (2 ^ v * m) : Fˣ) ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by omega) (by rw [hgorder, hhalf]; omega)
  have hgminus : g ^ (2 ^ v * m) = -1 := by
    apply Units.ext
    have hs : ((g ^ (2 ^ v * m) : Fˣ) : F) ^ 2 = 1 :=
      congrArg (fun x : Fˣ => (x : F)) hgsq
    rcases sq_eq_one_iff.mp hs with he | he
    · exact (hgne (Units.ext he)).elim
    · exact he
  have ho : orderOf (line g) = 2 ^ (v + 1) :=
    (evaluation_order g hg line).trans hline
  have hne : line (-1) ≠ 1 := by
    intro he
    have hp : line g ^ (2 ^ v * m) = 1 := by rw [← map_pow, hgminus, he]
    have hd : 2 ^ (v + 1) ∣ 2 ^ v * m := by
      rw [← ho]
      exact orderOf_dvd_of_pow_eq_one hp
    rw [pow_succ] at hd
    exact hm.not_two_dvd_nat ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp hd)
  apply Units.ext
  have hs : ((line (-1) : ℂˣ) : ℂ) ^ 2 = 1 := by
    have he : (line (-1)) ^ 2 = 1 := by rw [← map_pow]; simp
    exact congrArg (fun x : ℂˣ => (x : ℂ)) he
  exact (sq_eq_one_iff.mp hs).resolve_left (fun he => hne (Units.ext he))

theorem dual_full_two_part_value (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card Fˣ = 2 ^ (v + 1) * m)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ)) (u : Fˣ)
    (hu : orderOf u = 2 ^ (v + 1)) : duality u (-1) = -1 := by
  apply full_two_part_value v m hm hcard
  let mu : Fˣ →* (Fˣ →* ℂˣ) := duality.toMonoidHom
  have hinj : Function.Injective mu := duality.injective
  exact (orderOf_injective mu hinj u).trans hu

end Scalar

section OriginalConstituent
variable {F : Type*} [Field F] [Finite F]
variable {N H : Type} [Group N] [Finite N] [Group H]

/-- The selected actual regular-character central input is transported
through the same constituent intertwiner, then the original scalar-torus
calculation determines its value. -/
theorem original_constituent_negative (q : N →* H) (chi : Irr N) (Theta : Irr H)
    (hocc : Irr.LiesAbove q chi Theta)
    (z : Subgroup.center N) (w : Subgroup.center H) (hzw : q z.val = w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card Fˣ = 2 ^ (v + 1) * m)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ)) (u : Fˣ) (hu : orderOf u = 2 ^ (v + 1))
    (hcentral : Theta.realization.centralCharacter.comp scalar = duality u) :
    chi.realization.centralCharacter z = -1 ∧
      chi z.val / chi 1 = -1 := by
  have hs := DFunLike.congr_fun hcentral (-1)
  change Theta.realization.centralCharacter (scalar (-1)) = duality u (-1) at hs
  rw [hscalar, dual_full_two_part_value v m hm hcard duality u hu] at hs
  have hz := ConstituentCentralCharacterR6.centralCharacter_eq q chi Theta hocc z w hzw
  have he : chi.realization.centralCharacter z = -1 := hz.trans hs
  refine ⟨he, ?_⟩
  have hc := congrArg (fun x : ℂˣ => (x : ℂ)) he
  rw [chi.realization.centralCharacter_coe_eq_character_div_degree,
    chi.realization_character] at hc
  simpa only [Irr.apply_one, Irr.degree, Units.coe_neg_one, Units.val_one] using hc

theorem original_constituent_positive (q : N →* H) (chi : Irr N) (Theta : Irr H)
    (hocc : Irr.LiesAbove q chi Theta)
    (z : Subgroup.center N) (w : Subgroup.center H) (hzw : q z.val = w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ))
    (hcentral : Theta.realization.centralCharacter.comp scalar = duality 1) :
    chi.realization.centralCharacter z = 1 ∧ chi z.val / chi 1 = 1 := by
  have hs := DFunLike.congr_fun hcentral (-1)
  change Theta.realization.centralCharacter (scalar (-1)) = duality 1 (-1) at hs
  rw [hscalar, map_one] at hs
  have hz := ConstituentCentralCharacterR6.centralCharacter_eq q chi Theta hocc z w hzw
  have he : chi.realization.centralCharacter z = 1 := hz.trans hs
  refine ⟨he, ?_⟩
  have hc := congrArg (fun x : ℂˣ => (x : ℂ)) he
  rw [chi.realization.centralCharacter_coe_eq_character_div_degree,
    chi.realization_character] at hc
  simpa only [Irr.apply_one, Irr.degree, Units.coe_neg_one, Units.val_one] using hc

end OriginalConstituent
end Feit.E7A7OriginalCentralSignR44
