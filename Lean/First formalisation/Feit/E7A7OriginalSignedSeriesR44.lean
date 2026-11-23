import Feit.E7A7OriginalSeriesR44
import Feit.E7A7OriginalFormSignR44

/-! The actual whole A7 series has its original 44 constituents and one
computed central sign. The SAME Jordan family and exact occurrence source
supply both conclusions. The original regular parameter is iota(t)*y; the
dual scalar map kills y, so its value t² is derived. The GM central-scalar
input is stated for the actual dual scalar coordinate, not for the desired
sign. Both forms remain separate actual applications. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalSignedSeriesR44
open B3OriginalJordanTwistR44 EndomorphismFixedPeriodR11
open PartitionJordanStringsR3

variable {K D U W : Type*} {H : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U := U) (W := W) (I := PartitionOf 8) iota sigma F s M)
  (hJ : Function.Injective (J.character s))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1,
    J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : PartitionOf 8,
    (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s)
  (n0 : D) (hn0 : F n0 = n0) (hswap : n0 * s * n0⁻¹ = iota (-1) * s)


include hJ hminus hline hnorm hclass hn0 hswap in
theorem original_signed_series (hodd : (-1 : K) ≠ 1) (EN : Set (Irr M))
    (hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (J.character s i) → rho ∈ EN)
    (hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (J.character s i))
    {Fscalar : Type*} [Field Fscalar] [Finite Fscalar]
    (z : Subgroup.center M) (w : Subgroup.center H) (hzw : M.subtype z.val = w.val)
    (scalar : Fscalarˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card Fscalarˣ = 2 ^ (v + 1) * m)
    (duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ))
    (inc : Fscalarˣ →* Kˣ) (hinc : Function.Injective inc) (t : Kˣ) (u : Fscalarˣ)
    (hcoordinate : inc u = t ^ 2) (y : D) (hparameter : s = iota t * y)
    (hy : norm y = 1) (e : ℕ)
    (hzero : Even e → t = 1) (hone : Odd e → orderOf t = 2 ^ (v + 2))
    (hcentral : ∀ i c, inc c = norm s →
      (J.character s i).realization.centralCharacter.comp scalar = duality c) :
    Nat.card EN = 44 ∧ (∃ labels : (PartitionOf 8 × Fin 2) ≃ EN,
      ∀ ij, Irr.LiesAbove M.subtype (labels ij).val (J.character s ij.1)) ∧
      ∀ chi ∈ EN, chi.realization.centralCharacter z = (-1) ^ e ∧
        chi z.val / chi 1 = (-1 : ℂ) ^ e := by
  obtain ⟨hc, labels, hlabels⟩ := E7A7OriginalSeriesR44.original_series
    iota sigma F s M J hJ hminus lineEquiv hline norm hnorm hclass n0 hn0 hswap
    hodd EN hocc hcover
  have hn : norm s = t ^ 2 := by rw [hparameter, map_mul, hnorm, hy, mul_one]
  have hu : inc u = norm s := hcoordinate.trans hn.symm
  refine ⟨hc, ⟨labels, hlabels⟩, ?_⟩
  intro chi hchi
  obtain ⟨i, hi⟩ := hcover chi hchi
  exact E7A7OriginalFormSignR44.original_form_sign M.subtype chi (J.character s i)
    hi z w hzw scalar hscalar v m hm hcard duality inc hinc t u hcoordinate e
    hzero hone (hcentral i u hu)

end Feit.E7A7OriginalSignedSeriesR44
