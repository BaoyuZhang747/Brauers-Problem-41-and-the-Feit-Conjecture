import Feit.E7A7OriginalSignedCharactersR44
import Feit.E7A7OriginalFrobeniusDefectR44

/-! Both original A7 rational forms on the SAME normal group.
The two records contain raw Jordan, Clifford and central-coordinate source
data, not a census, a sign, an extension or a matched conclusion. Their
actual character sets are disjoint because the derived central signs are
opposite. Thus the union has 88 actual characters, with 44 trivial and 44
faithful on the centre. Concrete E7 source/model applicability remains an
explicit binding; this is not a construction of E7 from its root datum. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalTwoFormsR45
open B3OriginalJordanTwistR44 EndomorphismFixedPeriodR11
open PartitionJordanStringsR3 E7A7OriginalFamilyR44

/-- The precise source inputs for one original rational form. -/
structure FormSource (N : Type) [Group N] (zN : Subgroup.center N) (e : ℕ) where
  K : Type
  D : Type
  H : Type
  U : Type
  W : Type
  Fscalar : Type
  [fieldK : Field K]
  [groupD : Group D]
  [groupH : Group H]
  [finiteH : Finite H]
  [groupU : Group U]
  [finiteU : Finite U]
  [groupW : Group W]
  [fieldScalar : Field Fscalar]
  [finiteScalar : Finite Fscalar]
  iota : Kˣ →* D
  sigma : MulAut Kˣ
  F : MulAut D
  s : D
  M : Subgroup H
  [normalM : M.Normal]
  [cyclicQuotient : IsCyclic (H ⧸ M)]
  J : JordanSource (U := U) (W := W) (I := PartitionOf 8) iota sigma F s M
  hJ : Function.Injective (J.character s)
  hminus : sigma (-1) = -1
  lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ)
  hline : ∀ c : fixed sigma.toMonoidHom 1, J.quotientLine c.val c.property = lineEquiv c
  norm : D →* Kˣ
  hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2
  hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : PartitionOf 8,
    (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s
  n0 : D
  hn0 : F n0 = n0
  hswap : n0 * s * n0⁻¹ = iota (-1) * s
  hodd : (-1 : K) ≠ 1
  EN : Set (Irr M)
  hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (J.character s i) → rho ∈ EN
  hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (J.character s i)
  z : Subgroup.center M
  w : Subgroup.center H
  hzw : M.subtype z.val = w.val
  scalar : Fscalarˣ →* Subgroup.center H
  hscalar : scalar (-1) = w
  v : ℕ
  m : ℕ
  hm : Odd m
  hcard : Nat.card Fscalarˣ = 2 ^ (v + 1) * m
  duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ)
  inc : Fscalarˣ →* Kˣ
  hinc : Function.Injective inc
  t : Kˣ
  u : Fscalarˣ
  hcoordinate : inc u = t ^ 2
  y : D
  hparameter : s = iota t * y
  hy : norm y = 1
  hzero : Even e → t = 1
  hone : Odd e → orderOf t = 2 ^ (v + 2)
  hcentral : ∀ i c, inc c = norm s →
    (J.character s i).realization.centralCharacter.comp scalar = duality c
  embedding : N ≃* M
  hzmap : embedding zN.val = z.val

attribute [instance] FormSource.fieldK FormSource.groupD FormSource.groupH
  FormSource.finiteH FormSource.groupU FormSource.finiteU FormSource.groupW
  FormSource.fieldScalar FormSource.finiteScalar FormSource.normalM FormSource.cyclicQuotient

namespace FormSource
variable {N : Type} [Group N] {zN : Subgroup.center N} {e : ℕ}

def series (P : FormSource N zN e) : Set (Irr N) := originalSeries P.embedding P.EN

theorem signed (P : FormSource N zN e) (hzN : zN ≠ 1)
    (hZ : Nat.card (Subgroup.center N) = 2) :
    Nat.card P.series = 44 ∧ ∀ chi : P.series,
      chi.val zN.val / chi.val 1 = (-1 : ℂ) ^ e ∧
      (Even e → chi.val.realization.centralCharacter = 1) ∧
      (Odd e → Function.Injective
        (chi.val.realization.representation.comp (Subgroup.center N).subtype)) := by
  exact E7A7OriginalSignedCharactersR44.original_signed_characters
    P.iota P.sigma P.F P.s P.M P.J P.hJ P.hminus P.lineEquiv P.hline
    P.norm P.hnorm P.hclass P.n0 P.hn0 P.hswap P.hodd P.EN P.hocc P.hcover
    P.z P.w P.hzw P.scalar P.hscalar P.v P.m P.hm P.hcard P.duality
    P.inc P.hinc P.t P.u P.hcoordinate P.y P.hparameter P.hy e P.hzero P.hone
    P.hcentral P.embedding zN hzN hZ P.hzmap

end FormSource

variable {N : Type} [Group N] (q : ℕ) (hq : Odd q)
  (zN : Subgroup.center N) (hzN : zN ≠ 1) (hZ : Nat.card (Subgroup.center N) = 2)
  (split : FormSource N zN ((q - 1) / 2))
  (unitary : FormSource N zN ((q + 1) / 2))

include hq hzN hZ in
theorem original_forms_disjoint : Disjoint split.series unitary.series := by
  apply Set.disjoint_left.mpr
  intro chi hs hu
  have hsplit := ((split.signed hzN hZ).2 ⟨chi, hs⟩).1
  have hunitary := ((unitary.signed hzN hZ).2 ⟨chi, hu⟩).1
  have he : (-1 : ℂ) ^ ((q - 1) / 2) = -((-1 : ℂ) ^ ((q - 1) / 2)) := by
    rw [← E7A7OriginalFrobeniusDefectR44.signs_opposite q hq]
    exact hsplit.symm.trans hunitary
  have hz : (-1 : ℂ) ^ ((q - 1) / 2) = 0 := by
    linear_combination (1 / 2 : ℂ) * he
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hz

include hq hzN hZ in
theorem original_union_card : Nat.card (split.series ∪ unitary.series : Set (Irr N)) = 88 := by
  classical
  have hs := (split.signed hzN hZ).1
  have hu := (unitary.signed hzN hZ).1
  letI : Finite split.series := Nat.finite_of_card_ne_zero (by omega)
  letI : Finite unitary.series := Nat.finite_of_card_ne_zero (by omega)
  calc
    Nat.card (split.series ∪ unitary.series : Set (Irr N)) =
        Nat.card (split.series ⊕ unitary.series) :=
      Nat.card_congr (Equiv.Set.union (original_forms_disjoint q hq zN hzN hZ split unitary))
    _ = Nat.card split.series + Nat.card unitary.series := Nat.card_sum
    _ = 88 := by omega

include hq hzN hZ in
/-- Exactly one of the actual 44-character forms is trivial on the centre;
the other is faithful on the centre. This does not assert whole-group
faithfulness, which needs the original quasisimple-group source. -/
theorem original_central_partition :
    ∃ positive negative : Set (Irr N),
      positive ∪ negative = split.series ∪ unitary.series ∧
      Disjoint positive negative ∧ Nat.card positive = 44 ∧ Nat.card negative = 44 ∧
      (∀ chi ∈ positive, chi.realization.centralCharacter = 1) ∧
      (∀ chi ∈ negative, Function.Injective
        (chi.realization.representation.comp (Subgroup.center N).subtype)) := by
  have hhalf : (q + 1) / 2 = (q - 1) / 2 + 1 := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hd := original_forms_disjoint q hq zN hzN hZ split unitary
  obtain ⟨hs, hssign⟩ := split.signed hzN hZ
  obtain ⟨hu, husign⟩ := unitary.signed hzN hZ
  rcases Nat.even_or_odd ((q - 1) / 2) with he | ho
  · have hou : Odd ((q + 1) / 2) := by
      rw [hhalf]
      exact he.add_odd (by decide : Odd 1)
    exact ⟨split.series, unitary.series, rfl, hd, hs, hu,
      fun chi hc => (hssign ⟨chi, hc⟩).2.1 he,
      fun chi hc => (husign ⟨chi, hc⟩).2.2 hou⟩
  · have heu : Even ((q + 1) / 2) := by
      rw [hhalf]
      exact ho.add_odd (by decide : Odd 1)
    exact ⟨unitary.series, split.series, Set.union_comm _ _, hd.symm, hu, hs,
      fun chi hc => (husign ⟨chi, hc⟩).2.1 heu,
      fun chi hc => (hssign ⟨chi, hc⟩).2.2 ho⟩

end Feit.E7A7OriginalTwoFormsR45
