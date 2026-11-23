import Feit.E7A7OriginalFamilyInputsR45
import Feit.E7A7OriginalTwoFormsR45

/-! Both original A7 forms, with the SAME source data for census, central
sign and full-stabilizer matched realization. The sign source is constructed
from the full-family source; there is no independently supplied series,
Jordan map, character or matched output to reconcile. Actual q and the
ambient field period are linked explicitly. The two original source/model
applications remain required at the precise cited-input boundary. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalBothMatchedR45
open E7A7OriginalFamilyInputsR45 E7A7OriginalTwoFormsR45
open E7A7OriginalFamilyR44 CyclicAutomorphismAmbient
open E7DiagonalPairOriginalUpperR44

structure SignedSource (N : Type) [Group N] [Fintype N]
    (zN : Subgroup.center N) (q e : ℕ) where
  family : FamilySource N
  hq : q = family.p ^ (2 ^ family.a * family.m)
  Fscalar : Type
  [fieldScalar : Field Fscalar]
  [finiteScalar : Finite Fscalar]
  z : Subgroup.center family.M
  w : Subgroup.center family.H
  hzw : family.M.subtype z.val = w.val
  scalar : Fscalarˣ →* Subgroup.center family.H
  hscalar : scalar (-1) = w
  v : ℕ
  m : ℕ
  hm : Odd m
  hcard : Nat.card Fscalarˣ = 2 ^ (v + 1) * m
  duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ)
  inc : Fscalarˣ →* family.Kdualˣ
  hinc : Function.Injective inc
  u : Fscalarˣ
  hcoordinate : inc u = family.tauDual ^ 2
  hy : family.normDual family.y = 1
  hzero : Even e → family.tauDual = 1
  hone : Odd e → orderOf family.tauDual = 2 ^ (v + 2)
  hcentral : ∀ i c, inc c = family.normDual (family.iotaDual family.tauDual * family.y) →
    (family.J.character (family.iotaDual family.tauDual * family.y) i).realization.centralCharacter.comp scalar = duality c
  hzmap : family.embedding zN.val = z.val

attribute [instance] SignedSource.fieldScalar SignedSource.finiteScalar

namespace SignedSource
variable {N : Type} [Group N] [Fintype N] {zN : Subgroup.center N} {q e : ℕ}

/-- One literal raw source supplies both the signed census and the matched
conclusion. In particular J, EN, the actual parameter and embedding agree. -/
def signSource (P : SignedSource N zN q e) : FormSource N zN e where
  K := P.family.Kdual
  D := P.family.Ddual
  H := P.family.H
  U := P.family.U
  W := P.family.W
  Fscalar := P.Fscalar
  iota := P.family.iotaDual
  sigma := P.family.sigmaDual
  F := P.family.Fdual
  s := P.family.iotaDual P.family.tauDual * P.family.y
  M := P.family.M
  J := P.family.J
  hJ := P.family.hJ
  hminus := P.family.hminusDual
  lineEquiv := P.family.lineEquiv
  hline := P.family.hline
  norm := P.family.normDual
  hnorm := P.family.hnormDual
  hclass := P.family.hclass
  n0 := P.family.inverter
  hn0 := P.family.hinverterF
  hswap := P.family.hswap
  hodd := P.family.hscalarOdd
  EN := P.family.EN
  hocc := P.family.hocc
  hcover := P.family.hcover
  z := P.z
  w := P.w
  hzw := P.hzw
  scalar := P.scalar
  hscalar := P.hscalar
  v := P.v
  m := P.m
  hm := P.hm
  hcard := P.hcard
  duality := P.duality
  inc := P.inc
  hinc := P.hinc
  t := P.family.tauDual
  u := P.u
  hcoordinate := P.hcoordinate
  y := P.family.y
  hparameter := rfl
  hy := P.hy
  hzero := P.hzero
  hone := P.hone
  hcentral := P.hcentral
  embedding := P.family.embedding
  hzmap := P.hzmap

def series (P : SignedSource N zN q e) : Set (Irr N) :=
  originalSeries P.family.embedding P.family.EN

/-- The same upper model and the exact full actor, retained branch by branch. -/
def Matched (P : SignedSource N zN q e) (chi : Irr N) : Prop :=
  ∃ X : CharacterExtensions (normal P.family.phi) (embedded P.family.phi chi.realization),
  ∃ Q : CyclotomicMatchedPairRealization N chi.realization (characterStabilizer chi),
    Q.pair.alpha.field = cyclotomicField
      (PrimeFieldMatrixCarrier.torusOrder P.family.p * P.family.p) ∧
    Q.pair.upperDimension = X.val.realization.degree ∧
    HEq Q.pair.upper ((P.family.hA.realise X.val.realization).representation) ∧
    Q.pair.lowerDimension = 1 ∧
    X.val.field ≤ cyclotomicField
      (PrimeFieldMatrixCarrier.torusOrder P.family.p * 2 ^ P.family.a * P.family.p)

theorem matched (P : SignedSource N zN q e) (chi : Irr N) (hchi : chi ∈ P.series) :
    P.Matched chi := (P.family.all).2 ⟨chi, hchi⟩

end SignedSource

/-- The two actual rational forms are disjoint, have 88 characters in total,
and EACH original character has the full-actor matched conclusion from its
own original source. The same upper X and its literal model are retained. -/
theorem original_all88 {N : Type} [Group N] [Fintype N]
    (q : ℕ) (hq : Odd q) (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (split : SignedSource N zN q ((q - 1) / 2))
    (unitary : SignedSource N zN q ((q + 1) / 2)) :
    Disjoint split.series unitary.series ∧
    Nat.card (split.series ∪ unitary.series : Set (Irr N)) = 88 ∧
    ∀ chi ∈ split.series ∪ unitary.series,
      (chi ∈ split.series ∧ split.Matched chi) ∨
      (chi ∈ unitary.series ∧ unitary.Matched chi) := by
  have hd := original_forms_disjoint q hq zN hzN split.family.hZ
    split.signSource unitary.signSource
  have hc := original_union_card q hq zN hzN split.family.hZ
    split.signSource unitary.signSource
  refine ⟨hd, hc, ?_⟩
  intro chi hchi
  rcases hchi with hs | hu
  · exact Or.inl ⟨hs, split.matched chi hs⟩
  · exact Or.inr ⟨hu, unitary.matched chi hu⟩

/-- The SAME union and original characters split into the two 44-character
central types; no second census or independently chosen label order is used. -/
theorem original_44_central_types {N : Type} [Group N] [Fintype N]
    (q : ℕ) (hq : Odd q) (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (split : SignedSource N zN q ((q - 1) / 2))
    (unitary : SignedSource N zN q ((q + 1) / 2)) :
    ∃ positive negative : Set (Irr N),
      positive ∪ negative = split.series ∪ unitary.series ∧
      Disjoint positive negative ∧ Nat.card positive = 44 ∧ Nat.card negative = 44 ∧
      (∀ chi ∈ positive, chi.realization.centralCharacter = 1) ∧
      (∀ chi ∈ negative, Function.Injective
        (chi.realization.representation.comp (Subgroup.center N).subtype)) := by
  exact original_central_partition q hq zN hzN split.family.hZ
    split.signSource unitary.signSource

end Feit.E7A7OriginalBothMatchedR45
