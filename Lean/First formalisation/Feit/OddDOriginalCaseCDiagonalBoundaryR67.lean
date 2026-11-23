import Feit.OddDOriginalCaseCCoinvariantsR67
import Feit.OddDOriginalEquivariantSpinEmbeddingR59

/-! SAME original Case C positive-F boundary and diagonal quotient.
C1-C2 is reused, never reproved. GM2020 Lemma1.1.9 (printed9/PDF21) supplies
only the uniform compatible-automorphism central-boundary interface below,
including canonical all-lifts evaluation, fixed-product kernel and image law.
This explicit E2 hypothesis has no Lean inhabitant or original q/card2/packet.
The exact local allocation is independently accepted in ROOT1b84dd38;
central source152/report publication remains separate, not silently upgraded.

FH/FT and the quotient map require authentic point-map bijectivity. The two
Lang laws apply to these SAME connected algebraic-closure Spin/torus point
models and their positive finite-model Frobenius, under the exact R11 Lang
allocation. Algebra.IsAlgebraic alone supplies none of that applicability.
Registered a^-1*F(a) Lang converts to F(a)*a^-1 by inversion of both witness
and target. The GM boundary order converts using CENTRALITY of the difference;
these are distinct arguments, not a universal commutation assertion.

The actual model/hN transport derives the kernel N sup the literal rational
torus image, which is central. Onto and target card2 are derived. Whole-Spin
omega/centre-word and actual point-model applicability remain explicit.
No component-label, selftwist, packet, actor or cover conclusion is claimed.
-/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalCaseCDiagonalBoundaryR67
open OddDOriginalCaseCCoinvariantsR67
open OddDOriginalDiagonalQuotientR57 OddDOriginalEquivariantSpinEmbeddingR59
open OddDOriginalVolumeRelationsR59 OddDOriginalRationalSwapR54

local instance {H : Type} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :
    Group (CentreCoinvariants FZ) :=
  inferInstanceAs (Group (Subgroup.center H ⧸ (centreDifference FZ).range))

section PointModel
variable {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))

abbrev FixedQuotient := (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
  (MonoidHom.id ((H × T) ⧸ diagonalKernel j))

def fixedProduct : (FH.prodMap FT).eqLocus (MonoidHom.id (H × T)) →*
    FixedQuotient j FH FT FZ hFZ hjF where
  toFun a := ⟨QuotientGroup.mk' (diagonalKernel j) a.val, by
    change QuotientGroup.mk' (diagonalKernel j) ((FH.prodMap FT) a.val) = _
    rw [show (FH.prodMap FT) a.val = a.val from a.property]
    rfl⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

def rationalTorus : FT.eqLocus (MonoidHom.id T) →*
    FixedQuotient j FH FT FZ hFZ hjF where
  toFun t := ⟨QuotientGroup.mk' (diagonalKernel j) (1,t.val), by
    change QuotientGroup.mk' (diagonalKernel j) (FH 1, FT t.val) = _
    rw [map_one, show FT t.val = t.val from t.property]
    rfl⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by
    apply Subtype.ext
    change QuotientGroup.mk' (diagonalKernel j) (1,a.val*b.val) =
      QuotientGroup.mk' (diagonalKernel j) (1,a.val) *
        QuotientGroup.mk' (diagonalKernel j) (1,b.val)
    rw [← map_mul]
    congr 1
    exact Prod.ext (one_mul 1).symm rfl

private theorem fixedProduct_range :
    (fixedProduct j FH FT FZ hFZ hjF).range =
      (rationalSpin j FH FT FZ hFZ hjF).range ⊔
        (rationalTorus j FH FT FZ hFZ hjF).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    let h : FH.eqLocus (MonoidHom.id H) := ⟨a.val.1, congrArg Prod.fst a.property⟩
    let t : FT.eqLocus (MonoidHom.id T) := ⟨a.val.2, congrArg Prod.snd a.property⟩
    have he : fixedProduct j FH FT FZ hFZ hjF a =
        rationalSpin j FH FT FZ hFZ hjF h * rationalTorus j FH FT FZ hFZ hjF t := by
      apply Subtype.ext
      change QuotientGroup.mk' (diagonalKernel j) a.val =
        QuotientGroup.mk' (diagonalKernel j) (a.val.1,1) *
          QuotientGroup.mk' (diagonalKernel j) (1,a.val.2)
      rw [← map_mul]
      congr 1
      exact Prod.ext (mul_one _).symm (one_mul _).symm
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨h,rfl⟩)
      (Subgroup.mem_sup_right ⟨t,rfl⟩)
  · apply sup_le
    · rintro _ ⟨h,rfl⟩
      exact ⟨⟨(h.val,1), Prod.ext h.property (map_one FT)⟩, rfl⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨⟨(1,t.val), Prod.ext (map_one FH) t.property⟩, rfl⟩

private theorem rationalTorus_central :
    (rationalTorus j FH FT FZ hFZ hjF).range ≤
      Subgroup.center (FixedQuotient j FH FT FZ hFZ hjF) := by
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (diagonalKernel j) x.val
  change x.val * QuotientGroup.mk' (diagonalKernel j) (1,t.val) =
    QuotientGroup.mk' (diagonalKernel j) (1,t.val) * x.val
  rw [← ha, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (mul_comm _ _)

end PointModel

/-- Exact product-antidiagonal specialization of GM2020 Lemma1.1.9.
This is a precise cited input, not an axiom declaration or an original result.
The three bijectivity premises preserve the printed automorphism hypotheses.
The representative equation fixes the canonical boundary and its orientation.
No Lang hypothesis, original N, centre words, cardinality or character occurs. -/
def CentralFixedBoundaryLaw : Prop :=
  ∀ {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z)),
    Function.Bijective FH → Function.Bijective FT →
    Function.Bijective (quotientFrobenius j FH FT FZ hFZ hjF) →
    ∃ q : FixedQuotient j FH FT FZ hFZ hjF →* CentreCoinvariants FZ,
      (∀ (x : FixedQuotient j FH FT FZ hFZ hjF) (a : H × T)
          (c : Subgroup.center H),
        QuotientGroup.mk' (diagonalKernel j) a = x.val →
        (FH.prodMap FT) a * a⁻¹ = antidiagonal j c →
        q x = QuotientGroup.mk' (centreDifference FZ).range c) ∧
      q.ker = (fixedProduct j FH FT FZ hFZ hjF).range ∧
      (∀ d : CentreCoinvariants FZ,
        d ∈ q.range ↔ ∃ (a : H × T) (c : Subgroup.center H),
          (FH.prodMap FT) a * a⁻¹ = antidiagonal j c ∧
            QuotientGroup.mk' (centreDifference FZ).range c = d)

private theorem boundary_onto_of_positive_lang
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (q : FixedQuotient j FH FT FZ hFZ hjF →* CentreCoinvariants FZ)
    (hImage : ∀ d : CentreCoinvariants FZ,
      d ∈ q.range ↔ ∃ (a : H × T) (c : Subgroup.center H),
        (FH.prodMap FT) a * a⁻¹ = antidiagonal j c ∧
          QuotientGroup.mk' (centreDifference FZ).range c = d)
    (hLangH : ∀ h : H, ∃ a : H, FH a * a⁻¹ = h)
    (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t) :
    Function.Surjective q := by
  intro d
  obtain ⟨c,rfl⟩ := QuotientGroup.mk'_surjective (centreDifference FZ).range d
  obtain ⟨a,ha⟩ := hLangH c.val
  obtain ⟨b,hb⟩ := hLangT ((j c)⁻¹)
  exact (hImage _).mpr ⟨(a,b),c,Prod.ext ha hb,rfl⟩

/-- SAME original Case C boundary, with exact N/central-torus kernel and
cardinality derived. No original q/onto/kernel/cardinality outcome is an input. -/
theorem original_case_C_diagonal_boundary
    (hBoundary : CentralFixedBoundaryLaw)
    {H A T G : Type} [Group H] [Group A] [CommGroup T] [Group G] {s : ℕ}
    (zH omega : Subgroup.center H) (minusOne : Subgroup.center A)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (cliff : H →* A) (generator : Fin (2*s) → A)
    (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
    (hVolume : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
    (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hOmega : (omega : H) = volumeH (fun _ => 1))
    (hCase : (∑ i, delta i) = 1)
    (hwords : Function.Surjective (centreWord zH omega))
    (j : Subgroup.center H →* T) (FT : T →* T)
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (hFH : Function.Bijective FH) (hFT : Function.Bijective FT)
    (hFQ : Function.Bijective (quotientFrobenius j FH FT FZ hFZ hjF))
    (hLangH : ∀ h : H, ∃ a : H, FH a * a⁻¹ = h)
    (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t)
    (N : Subgroup G) (model : G ≃* FixedQuotient j FH FT FZ hFZ hjF)
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom) :
    let T0 := (rationalTorus j FH FT FZ hFZ hjF).range.comap model.toMonoidHom
    ∃ q : G →* CentreCoinvariants FZ,
      (∀ (g : G) (a : H × T) (c : Subgroup.center H),
        QuotientGroup.mk' (diagonalKernel j) a = (model g).val →
        (FH.prodMap FT) a * a⁻¹ = antidiagonal j c →
        q g = QuotientGroup.mk' (centreDifference FZ).range c) ∧
      Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
      Nat.card (CentreCoinvariants FZ) = 2 ∧
      QuotientGroup.mk' (centreDifference FZ).range zH = 1 := by
  intro T0
  have hc := original_case_C_coinvariant_data zH omega minusOne volumeH cliff
    generator FH FA delta hVolume hzH hz FZ hFZ hOmega hCase hwords
  obtain ⟨q,hEval,hKer,hImage⟩ := hBoundary j FH FT FZ hFZ hjF hFH hFT hFQ
  have hq := boundary_onto_of_positive_lang j FH FT FZ hFZ hjF q hImage hLangH hLangT
  refine ⟨q.comp model.toMonoidHom, ?_, hq.comp model.surjective, ?_, ?_,
    hc.2.2.1,hc.2.2.2⟩
  · intro g a c ha hd
    exact hEval (model g) a c ha hd
  · change q.ker.comap model.toMonoidHom = N ⊔ T0
    rw [hKer, fixedProduct_range,
      ← Subgroup.comap_sup_eq _ _ _ model.surjective, ← hN]
  · intro t ht
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply model.injective
    have hcentral := Subgroup.mem_center_iff.mp
      (rationalTorus_central j FH FT FZ hFZ hjF ht) (model g)
    have hmodel : model.toMonoidHom t = model t := rfl
    rw [hmodel] at hcentral
    exact (map_mul model g t).trans (hcentral.trans (map_mul model t g).symm)

end Feit.OddDOriginalCaseCDiagonalBoundaryR67
