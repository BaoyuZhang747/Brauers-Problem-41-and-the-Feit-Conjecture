import Feit.E7A7OriginalCentralSignR44

/-! The original B3 q = 3 mod 4 central sign, reusing the checked
constituent central-character theorem. The same finite scalar torus,
regular character and constituent are retained. Cardinality derives the
full 2-part and the order of -1; the desired constituent sign is not an
input. Applying the GM central-character dictionary to the actual GSpin
dual scalar label is a separate precise original source application. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalCentralSignR49

theorem original_constituent_sign
    {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3)
    {N H : Type} [Group N] [Finite N] [Group H]
    (embedding : N →* H) (rho : OrdinaryIrreducibleCharacter N) (Theta : Irr H)
    (hocc : Irr.LiesAbove embedding (Irr.ofOrdinary rho) Theta)
    (z : Subgroup.center N) (w : Subgroup.center H)
    (hzw : embedding z.val = w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ))
    (hcentral : Theta.realization.centralCharacter.comp scalar = duality (-1)) :
    rho.character z.val = -rho.character 1 := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  have hq4 : Fintype.card F % 4 = 3 := by
    simpa only [Nat.card_eq_fintype_card] using hq
  have hchar : ringChar F ≠ 2 := by
    intro h
    have heven := FiniteField.even_card_of_char_two h
    omega
  have hu : orderOf (-1 : Fˣ) = 2 ^ (0 + 1) := by
    rw [← orderOf_units, Units.coe_neg_one, orderOf_neg_one, if_neg hchar]
    norm_num
  have hm : Odd (2 * (Nat.card F / 4) + 1) := ⟨Nat.card F / 4, by omega⟩
  have hcard : Nat.card Fˣ = 2 ^ (0 + 1) * (2 * (Nat.card F / 4) + 1) := by
    rw [Nat.card_units]
    norm_num
    omega
  have hratio := (E7A7OriginalCentralSignR44.original_constituent_negative
    embedding (Irr.ofOrdinary rho) Theta hocc z w hzw scalar hscalar
    0 (2 * (Nat.card F / 4) + 1) hm hcard duality (-1) hu hcentral).2
  change rho.character z.val / rho.character 1 = -1 at hratio
  have h1 : rho.character 1 ≠ 0 := by
    rw [rho.character_one]
    exact_mod_cast rho.degree_pos.ne'
  simpa only [neg_one_mul] using (div_eq_iff h1).mp hratio

theorem original_square_label_sign
    {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3)
    {N H : Type} [Group N] [Finite N] [Group H]
    (embedding : N →* H) (rho : OrdinaryIrreducibleCharacter N) (Theta : Irr H)
    (hocc : Irr.LiesAbove embedding (Irr.ofOrdinary rho) Theta)
    (z : Subgroup.center N) (w : Subgroup.center H)
    (hzw : embedding z.val = w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ))
    {Tdual : Type*} [Group Tdual] (scalarLabel : Tdual → Fˣ)
    (t : Tdual) (ht : scalarLabel (t ^ 2) = -1)
    (hcentral : Theta.realization.centralCharacter.comp scalar =
      duality (scalarLabel (t ^ 2))) :
    rho.character z.val = -rho.character 1 := by
  apply original_constituent_sign hq embedding rho Theta hocc z w hzw
    scalar hscalar duality
  simpa only [ht] using hcentral

#check original_constituent_sign
#check original_square_label_sign
end Feit.B3OriginalCentralSignR49
