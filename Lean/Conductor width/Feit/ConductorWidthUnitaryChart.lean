import Feit.ConductorWidthUnitaryHEmbed
import Feit.QuadraticFrobeniusDescentR2

/-! The affine isotropic chart for the actual reversing Hermitian form.
Its cardinality is proved by identifying its points with the original
Heisenberg coordinates; no order formula for a unitary group is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def AffineChart := {p : QuadraticField q × QuadraticField q //
  p.2 + frob q p.2 = -p.1 * frob q p.1}

theorem scalar_coordinates (hq : Admissible q) (a : QuadraticField q) :
    ∃ x y : ZMod q, castF q x + anti q / 2 * castF q y = a := by
  have hx : frob q ((a + frob q a) / 2) = (a + frob q a) / 2 := by
    simp only [map_div₀, map_add, frob_frob, map_ofNat]
    ring
  have hy : frob q ((a - frob q a) / anti q) = (a - frob q a) / anti q := by
    simp only [map_div₀, map_sub, frob_frob, frob_anti]
    ring
  obtain ⟨x, hx⟩ := QuadraticFrobeniusDescentR2.fixed_mem_range
    (ZMod q) (QuadraticField q) (quadratic_degree q) _ hx
  obtain ⟨y, hy⟩ := QuadraticFrobeniusDescentR2.fixed_mem_range
    (ZMod q) (QuadraticField q) (quadratic_degree q) _ hy
  refine ⟨x, y, ?_⟩
  change castF q x = _ at hx
  change castF q y = _ at hy
  rw [hx, hy]
  field_simp [anti_ne_zero q, two_ne_zero q hq]
  ring

theorem chart_coordinates (hq : Admissible q) (p : AffineChart q) :
    ∃ u : H q, entryA q u = p.val.1 ∧ entryB q u = p.val.2 := by
  obtain ⟨x, y, ha⟩ := scalar_coordinates q hq p.val.1
  have ht : frob q ((p.val.2 + p.val.1 * frob q p.val.1 / 2) / anti q) =
      (p.val.2 + p.val.1 * frob q p.val.1 / 2) / anti q := by
    simp only [map_div₀, map_add, map_mul, frob_frob, map_ofNat, frob_anti]
    have hp := p.property
    field_simp [anti_ne_zero q, two_ne_zero q hq]
    linear_combination -2 * hp
  obtain ⟨t, ht⟩ := QuadraticFrobeniusDescentR2.fixed_mem_range
    (ZMod q) (QuadraticField q) (quadratic_degree q) _ ht
  refine ⟨⟨x, y, t + x * y / 2⟩, ha, ?_⟩
  change castF q t = _ at ht
  have hau : entryA q (⟨x, y, t + x * y / 2⟩ : H q) = p.val.1 := ha
  simp only [entryB, hau, map_add, map_div₀, map_mul, map_ofNat]
  rw [show (algebraMap (ZMod q) (QuadraticField q)) t =
    (p.val.2 + p.val.1 * frob q p.val.1 / 2) / anti q from ht]
  field_simp [anti_ne_zero q, two_ne_zero q hq]
  ring

def chartMap (hq : Admissible q) (u : H q) : AffineChart q :=
  ⟨(entryA q u, entryB q u), entryB_hermitian q hq u⟩

theorem chartMap_bijective (hq : Admissible q) : Function.Bijective (chartMap q hq) := by
  constructor
  · intro u v h
    have ha : entryA q u = entryA q v := congrArg (fun p : AffineChart q => p.val.1) h
    have hb : entryB q u = entryB q v := congrArg (fun p : AffineChart q => p.val.2) h
    apply matrixUnit_injective q hq
    apply Units.ext
    change rawMatrix q u = rawMatrix q v
    simp only [rawMatrix, ha, hb]
  · intro p
    obtain ⟨u, ha, hb⟩ := chart_coordinates q hq p
    exact ⟨u, Subtype.ext (Prod.ext ha hb)⟩

def chartEquiv (hq : Admissible q) : H q ≃ AffineChart q :=
  Equiv.ofBijective (chartMap q hq) (chartMap_bijective q hq)

theorem affineChart_card (hq : Admissible q) : Nat.card (AffineChart q) = q ^ 3 := by
  rw [← Nat.card_congr (chartEquiv q hq)]
  exact card_H q

end Feit.ConductorWidthUnitaryHeisenberg
