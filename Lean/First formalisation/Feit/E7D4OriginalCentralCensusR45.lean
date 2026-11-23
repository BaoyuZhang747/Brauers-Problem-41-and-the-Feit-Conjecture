import Feit.E7D4OriginalSeriesCensusR45
import Feit.E7A7OriginalCentralSignR44
import Feit.E7A7OriginalFamilyR44

/-! The two actual D4-toral series on the SAME original group:58 positive-sign
and40 negative-sign characters at the displayed central element. Identifying
these with trivial/faithful central characters requires the actual E7 centre
of order two and its nonidentity generator. The scalar coordinate is derived
as t² from the actual parameter. Precise GM central-character duality then
gives opposite signs and hence disjointness of the actual character sets.
This module is a census/sign conclusion, not the matched80+18 union. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalCentralCensusR45
open E7D4OriginalSeriesCensusR45 E7D4OriginalLabelActionR45 E7A7OriginalFamilyR44

structure SignSource (N : Type) [Group N] (zN : Subgroup.center N)
    (I : Type) (tau : I → I) where
  base : ComponentSource I tau
  Fscalar : Type
  [fieldScalar : Field Fscalar]
  [finiteScalar : Finite Fscalar]
  embedding : N ≃* base.M
  z : Subgroup.center base.M
  hzmap : embedding zN.val = z.val
  w : Subgroup.center base.H
  hzw : base.M.subtype z.val = w.val
  scalar : Fscalarˣ →* Subgroup.center base.H
  hscalar : scalar (-1) = w
  duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ)
  inc : Fscalarˣ →* base.Kˣ
  hinc : Function.Injective inc
  t : base.Kˣ
  u : Fscalarˣ
  hcoordinate : inc u = t ^ 2
  y : base.D
  hparameter : base.s = base.iota t * y
  hy : base.norm y = 1
  hcentral : ∀ i c, inc c = base.norm base.s →
    (base.character base.s i).realization.centralCharacter.comp scalar = duality c

attribute [instance] SignSource.fieldScalar SignSource.finiteScalar

namespace SignSource
variable {N : Type} [Group N] {zN : Subgroup.center N} {I : Type} {tau : I → I}

def series (P : SignSource N zN I tau) : Set (Irr N) := originalSeries P.embedding P.base.EN

theorem norm_parameter (P : SignSource N zN I tau) : P.base.norm P.base.s = P.t ^ 2 := by
  rw [P.hparameter, map_mul, P.base.hnorm, P.hy, mul_one]

theorem central_formula (P : SignSource N zN I tau) (i : I) :
    (P.base.character P.base.s i).realization.centralCharacter.comp P.scalar = P.duality P.u :=
  P.hcentral i P.u (P.hcoordinate.trans P.norm_parameter.symm)

theorem original_positive (P : SignSource N zN I tau) (ht : P.t = 1)
    (chi : P.series) : chi.val zN.val / chi.val 1 = 1 := by
  let rho := VirtualFiberProduct.pullbackIrr P.embedding.symm chi.val
  obtain ⟨i,hi⟩ := P.base.hcover rho chi.property
  have hu : P.u = 1 := by
    apply P.hinc
    rw [P.hcoordinate, ht, one_pow, map_one]
  have hc := P.central_formula i
  rw [hu] at hc
  have hh := (E7A7OriginalCentralSignR44.original_constituent_positive
    P.base.M.subtype rho (P.base.character P.base.s i) hi P.z P.w P.hzw
    P.scalar P.hscalar P.duality hc).2
  have hzval : rho P.z.val = chi.val zN.val := by
    dsimp only [rho]
    rw [VirtualFiberProduct.pullbackIrr_apply, ← P.hzmap, P.embedding.symm_apply_apply]
  have hone : rho 1 = chi.val 1 := by
    simp only [rho, VirtualFiberProduct.pullbackIrr_apply, map_one]
  simpa only [hzval, hone] using hh

theorem original_negative (P : SignSource N zN I tau)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card P.Fscalarˣ = 2 ^ (v + 1) * m)
    (ht : orderOf P.t = 2 ^ (v + 2)) (chi : P.series) :
    chi.val zN.val / chi.val 1 = -1 := by
  let rho := VirtualFiberProduct.pullbackIrr P.embedding.symm chi.val
  obtain ⟨i,hi⟩ := P.base.hcover rho chi.property
  have hu : orderOf P.u = 2 ^ (v + 1) := by
    calc
      orderOf P.u = orderOf (P.inc P.u) := (orderOf_injective P.inc P.hinc P.u).symm
      _ = orderOf (P.t ^ 2) := congrArg orderOf P.hcoordinate
      _ = 2 ^ (v + 1) := E7A7OriginalCentralSignR44.square_label_order P.t v ht
  have hh := (E7A7OriginalCentralSignR44.original_constituent_negative
    P.base.M.subtype rho (P.base.character P.base.s i) hi P.z P.w P.hzw
    P.scalar P.hscalar v m hm hcard P.duality P.u hu (P.central_formula i)).2
  have hzval : rho P.z.val = chi.val zN.val := by
    dsimp only [rho]
    rw [VirtualFiberProduct.pullbackIrr_apply, ← P.hzmap, P.embedding.symm_apply_apply]
  have hone : rho 1 = chi.val 1 := by
    simp only [rho, VirtualFiberProduct.pullbackIrr_apply, map_one]
  simpa only [hzval, hone] using hh

end SignSource

theorem original_census98 {N : Type} [Group N] (zN : Subgroup.center N)
    (split : SignSource N zN SplitLabel component)
    (twisted : SignSource N zN TwistedLabel id)
    (hsplit : split.t = 1) (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (htwisted : orderOf twisted.t = 2 ^ (v + 2)) :
    Nat.card split.series = 58 ∧ Nat.card twisted.series = 40 ∧
    Disjoint split.series twisted.series ∧
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = 98 ∧
    (∀ chi : split.series, chi.val zN.val / chi.val 1 = 1) ∧
    (∀ chi : twisted.series, chi.val zN.val / chi.val 1 = -1) := by
  classical
  have hs : Nat.card split.series = 58 :=
    (Nat.card_congr (seriesEquiv split.embedding split.base.EN)).trans (original_split58 split.base).1
  have ht : Nat.card twisted.series = 40 :=
    (Nat.card_congr (seriesEquiv twisted.embedding twisted.base.EN)).trans (original_twisted40 twisted.base).1
  have hpositive := split.original_positive hsplit
  have hnegative := twisted.original_negative v m hm hcard htwisted
  have hd : Disjoint split.series twisted.series := by
    apply Set.disjoint_left.mpr
    intro chi hchi hchi'
    have h1 := hpositive ⟨chi,hchi⟩
    have hn := hnegative ⟨chi,hchi'⟩
    have bad : (1 : ℂ) = -1 := h1.symm.trans hn
    norm_num at bad
  letI : Finite split.series := Nat.finite_of_card_ne_zero (by omega)
  letI : Finite twisted.series := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨hs, ht, hd, ?_, hpositive, hnegative⟩
  calc
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = Nat.card (split.series ⊕ twisted.series) :=
      Nat.card_congr (Equiv.Set.union hd)
    _ = Nat.card split.series + Nat.card twisted.series := Nat.card_sum
    _ = 98 := by omega

end Feit.E7D4OriginalCentralCensusR45
