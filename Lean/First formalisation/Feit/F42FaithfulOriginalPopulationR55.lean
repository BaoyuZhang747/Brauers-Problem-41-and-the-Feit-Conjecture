import Feit.F42FaithfulTableFieldsR55
import Feit.CoverTwoG24MovedOriginalR36
import Feit.CoverTwoG24FixedOriginalApplicationR37
import Feit.DoubleCoverOuterOriginalR37
import Feit.TypeASourceTransportR43

/-! Executable original faithful 2.F4(2) composition. The exact Fin75 table
dictionary contains only faithful indexing, one specified outer action,
literal fields and ordinary extensions on the printed overgroup. All field
bounds, carriers, full stabilizers and matched pairs are constructed below.
The structural dictionary must refer to the actual printed cover/overgroup
and embedded Tits subgroup. It is not a supplied family source condition. -/
noncomputable section
set_option Elab.async false
namespace Feit.F42FaithfulOriginalPopulationR55
open F42FaithfulTableFieldsR55 CyclicAutomorphismAmbient

variable (N E : Type) [Group N] [Group E]

/-- The precise original structural/table-element data on the same groups. -/
structure Geometry where
  j : N →* E
  injective : Function.Injective j
  normal : j.range.Normal
  index : letI := normal; Nat.card (E ⧸ j.range) = 2
  t : E
  t_square : t ^ 2 = 1
  t_outside : t ∉ j.range
  gamma : MulAut N
  covariance : ∀ g, j (gamma g) = t * j g * t⁻¹
  center_order : Nat.card (Subgroup.center N) = 2
  quotient_outer_index : (innerAutomorphisms (N ⧸ Subgroup.center N)).index = 2
  quotient_noninner : CenterQuotientAutomorphisms.automorphismHom
    (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _) gamma ∉ innerAutomorphisms (N ⧸ Subgroup.center N)
  z : Subgroup.center N
  z_spans : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z
  z_order : orderOf z = 2
  U : Subgroup (N ⧸ Subgroup.center N)
  U_perfect : Group.IsPerfect U
  U_multiplier : FixedCoverDerivedR36.TrivialMultiplierInput U
  U_fixed : ∀ g : N, QuotientGroup.mk' (Subgroup.center N) g ∈ U →
    QuotientGroup.mk' (Subgroup.center N) (gamma g) = QuotientGroup.mk' (Subgroup.center N) g
  u8 : U
  u8_order : orderOf u8 = 8
  u13 : U
  u13_order : orderOf u13 = 13
  u16 : U
  u16_order : orderOf u16 = 16
  u17 : N ⧸ Subgroup.center N
  u17_order : orderOf u17 = 17
  center_image_normal : ((Subgroup.center N).map j).Normal
  h24 : E
  h24_order : orderOf h24 = 24
  h24_quotient_order : letI := center_image_normal;
    orderOf (QuotientGroup.mk' ((Subgroup.center N).map j) h24) = 24
  h24_outside : h24 ∉ j.range
  h40 : E
  h40_order : orderOf h40 = 40
  h40_quotient_order : letI := center_image_normal;
    orderOf (QuotientGroup.mk' ((Subgroup.center N).map j) h40) = 40
  h40_outside : h40 ∉ j.range

variable {N E}

/-- The exact table's actual characters, not their degree labels. The two
action clauses are the moved/fixed consequences of its specified fusion.
No arbitrary branch factory or native conclusion occurs in this dictionary. -/
structure TableData (G : Geometry N E) where
  row : Fin 75 → OrdinaryIrreducibleCharacter N
  faithful : ∀ i, Function.Injective (row i).representation
  exhaustive : ∀ rho : OrdinaryIrreducibleCharacter N,
    Function.Injective rho.representation → ∃ i, ∀ g, (row i).character g = rho.character g
  field : ∀ i, (row i).field = originalField (rowKind i)
  moved : ∀ i, (rowKind i).moved = true →
    ∃ g, (row i).character (G.gamma g) ≠ (row i).character g
  fixed : ∀ i, (rowKind i).moved = false →
    ∀ g, (row i).character (G.gamma g) = (row i).character g
  extension : ∀ i, (rowKind i).moved = false →
    ∃ X : OrdinaryIrreducibleCharacter E,
      (∀ g, X.character (G.j g) = (row i).character g) ∧
      X.field = extensionField (rowKind i)

variable [Finite N] [Nontrivial N] [Group.IsPerfect N] [Finite E]
  (G : Geometry N E) (T : TableData G)

/-- The literal fixed-subgroup element is selected by the table field tag. -/
def fixedElement (k : Kind) : G.U :=
  match k with
  | .fixedNegativeTwo | .fixedPositiveTwo => G.u8
  | .fixedRealSixteen => G.u16
  | .fixedThirteen => G.u13
  | _ => 1

theorem fixedElement_order (k : Kind) (h : k.fixedCarrier = true) :
    orderOf (fixedElement G k) = k.order := by
  cases k <;> simp_all [Kind.fixedCarrier, Kind.order, fixedElement,
    G.u8_order, G.u13_order, G.u16_order]

/-- All sixty moved rows, with the same quotient element and character. -/
theorem moved_row (periods : PeriodInputs) (i : Fin 75)
    (hm : (rowKind i).moved = true) (hB : BrauerRealisationInput N) :
    Nonempty (CyclotomicMatchedPairRealization N (T.row i)
      (T.row i).automorphismStabilizer) := by
  let k := rowKind i
  let u : N ⧸ Subgroup.center N := if k = .movedSeventeen then G.u17 else 1
  have hu : orderOf u = k.order := by
    cases hk : k <;> simp_all [k, u, Kind.moved, Kind.order, G.u17_order]
  have hodd : Odd (orderOf u) := hu.symm ▸ moved_odd k hm
  have hfield : (T.row i).field ≤ cyclotomicField (orderOf u) := by
    rw [T.field i, hu]
    exact moved_field_le periods k hm
  have hcard : Nat.card (QuotientGroup.mk' (Subgroup.center N)).ker = 2 := by
    simpa only [QuotientGroup.ker_mk'] using G.center_order
  obtain ⟨x, hx, ho, P, _⟩ := CoverTwoG24MovedOriginalR36.original_moved
    (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _) hcard G.quotient_outer_index G.gamma G.quotient_noninner
    (T.row i) (T.faithful i) (T.moved i hm) u hodd hfield hB
  exact ⟨P⟩

/-- The twelve fixed-carrier rows retain their actual chosen extension X. -/
theorem fixed_row (periods : PeriodInputs) (i : Fin 75)
    (hk : (rowKind i).fixedCarrier = true)
    (hB : BrauerRealisationInput (Ambient G.gamma)) :
    Nonempty (CyclotomicMatchedPairRealization N (T.row i)
      (T.row i).automorphismStabilizer) := by
  letI : G.j.range.Normal := G.normal
  letI : Group.IsPerfect G.U := G.U_perfect
  have hm : (rowKind i).moved = false := by
    cases h : rowKind i <;> simp_all [Kind.fixedCarrier, Kind.moved]
  obtain ⟨X, hext, hf⟩ := T.extension i hm
  have hfield : X.field ≤ cyclotomicField (rowKind i).order := by
    rw [hf]
    exact fixed_field_le periods _ hk
  obtain ⟨x, P, e, _⟩ := CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n
    G.j G.injective G.index G.t G.t_square G.t_outside G.gamma G.covariance
    G.quotient_outer_index G.quotient_noninner G.z G.z_spans G.z_order
    G.U G.U_multiplier G.U_fixed (rowKind i).order (order_pos _)
    (fixedElement G _) (fixedElement_order G _ hk)
    (T.row i) (T.faithful i) (T.fixed i hm) X hext hfield hB
  exact ⟨P⟩

/-- The three outer rows derive their compositum from the literal table field,
then use the very same selected ordinary extension and Brauer realization. -/
theorem outer_row (i : Fin 75) (hk : (rowKind i).outer = true)
    (hB : BrauerRealisationInput E) :
    Nonempty (CyclotomicMatchedPairRealization N (T.row i)
      (T.row i).automorphismStabilizer) := by
  letI : G.j.range.Normal := G.normal
  letI : ((Subgroup.center N).map G.j).Normal := G.center_image_normal
  have hm : (rowKind i).moved = false := by
    cases h : rowKind i <;> simp_all [Kind.outer, Kind.moved]
  have hrat : (T.row i).field = ⊥ := by
    rw [T.field i]
    cases h : rowKind i <;> simp_all [Kind.outer, originalField]
  obtain ⟨X, hext, hf⟩ := T.extension i hm
  let e : N ≃* G.j.range := MonoidHom.ofInjective G.injective
  let Xc : CharacterExtensions G.j.range
      (Irr.ofOrdinary ((T.row i).pullbackOfEquiv e.symm)) :=
    ⟨Irr.ofOrdinary X, fun y => by
      change X.character (y : E) = (T.row i).character (e.symm y)
      rw [← hext (e.symm y)]
      exact congrArg X.character (congrArg Subtype.val (e.apply_symm_apply y)).symm⟩
  let R := hB.realise X
  have hR : ∀ y : E, (R.representation.character y : ℂ) = Xc y := R.affords
  let n := (rowKind i).order
  let h : E := if rowKind i = .outerSix then G.h24 else G.h40
  have hh : orderOf h = 2 * n := by
    cases he : rowKind i <;> simp_all [Kind.outer, Kind.order, h, n,
      G.h24_order, G.h40_order]
  have hq : orderOf (QuotientGroup.mk' ((Subgroup.center N).map G.j) h) = 2 * n := by
    cases he : rowKind i <;> simp only [he, Kind.outer, Bool.false_eq_true] at hk
    · simpa [h, n, he, Kind.order] using G.h24_quotient_order
    · simpa [h, n, he, Kind.order] using G.h40_quotient_order
  have hout : h ∉ G.j.range := by
    cases he : rowKind i <;> simp_all [Kind.outer, h, G.h24_outside, G.h40_outside]
  let c : ℂˣ := Units.mk0 (zeta (2 * n)) (Complex.exp_ne_zero _)
  have hc : IsPrimitiveRoot (c : ℂ) (2 * n) :=
    Complex.isPrimitiveRoot_exp (2 * n) (Nat.mul_pos (by decide) (order_pos _)).ne'
  have hjoin : cyclotomicField n ⊔ Xc.val.field = cyclotomicField (2 * n) := by
    change cyclotomicField n ⊔ X.field = cyclotomicField (2 * n)
    rw [hf]
    exact outer_field_join _ hk
  obtain ⟨hcentral, hZT, hquot, P, ha, hfield, hdim, hupper, hldim, hlower,
      hmeet, D, ed, _⟩ := DoubleCoverOuterOriginalR37.original_outer
    G.j G.injective (QuotientGroup.mk' (Subgroup.center N))
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) G.quotient_outer_index
    G.gamma (CenterQuotientAutomorphisms.automorphismHom
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) G.gamma) G.t G.covariance
    (fun g => (CenterQuotientAutomorphisms.automorphismHom_projection
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) G.gamma g).symm) G.quotient_noninner G.index
    ((Subgroup.center N).map G.j) rfl (T.row i) hrat (T.fixed i hm)
    Xc R.representation hR n (order_pos _) h hh hq hout c hc hjoin hB
  exact ⟨D⟩

/-- Every one of the 75 literal rows selects a derived original construction. -/
theorem row_relation (periods : PeriodInputs)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) (i : Fin 75) :
    Nonempty (CyclotomicMatchedPairRealization N (T.row i)
      (T.row i).automorphismStabilizer) := by
  by_cases hm : (rowKind i).moved = true
  · exact moved_row G T periods i hm (hB N)
  by_cases ho : (rowKind i).outer = true
  · exact outer_row G T i ho (hB E)
  have hf : (rowKind i).fixedCarrier = true := by
    cases he : rowKind i <;> simp_all [Kind.moved, Kind.outer, Kind.fixedCarrier]
  exact fixed_row G T periods i hf (hB (Ambient G.gamma))

include G T in
/-- Exact table exhaustiveness populates the faithful input on the prescribed
character; trace transport keeps the same pair matrices and full stabilizer. -/
theorem original_faithful_relation (periods : PeriodInputs)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (rho : OrdinaryIrreducibleCharacter N)
    (hf : Function.Injective rho.representation) :
    Nonempty (CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer) := by
  obtain ⟨i, htrace⟩ := T.exhaustive rho hf
  obtain ⟨P⟩ := row_relation G T periods hB i
  exact ⟨TypeASourceTransportR43.onEquiv P rho (MulEquiv.refl N) htrace _
    (TypeASourceTransportR43.stabilizer_map_of_trace rho (MulEquiv.refl N) htrace)⟩

end Feit.F42FaithfulOriginalPopulationR55
