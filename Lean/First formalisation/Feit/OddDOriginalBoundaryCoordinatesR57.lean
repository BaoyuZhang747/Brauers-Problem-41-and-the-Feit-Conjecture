import Feit.OddDOriginalDiagonalQuotientR57
import Feit.OddDOriginalRationalSwapR54

/-! Evaluate the SAME original regular-embedding boundary from the actual
centralizer coordinates. The original centralizer maps into the algebraic
product quotient, not into Spin. Its Frobenius square and volume/centre
identities transport the existing volume law to Spin. The central torus
factor need not be rational. The retained obstruction endpoint then gives
the literal sign in the antidiagonal kernel. Actual model and coordinate
population remain explicit; C4 is permitted. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalBoundaryCoordinatesR57
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalRationalSwapR54 (dot)

variable {H T : Type*} [Group H] [CommGroup T]

/-- The actual Spin inclusion in the original antidiagonal quotient. -/
def spin (j : Subgroup.center H →* T) : H →* (H × T) ⧸ diagonalKernel j :=
  (QuotientGroup.mk' (diagonalKernel j)).comp (MonoidHom.inl H T)

/-- The original embedding of the centre into the external torus makes
this specific Spin map injective. -/
theorem spin_injective (j : Subgroup.center H →* T) (hj : Function.Injective j) :
    Function.Injective (spin j) := by
  intro a b he
  have hm : (a, (1 : T)) / (b, 1) ∈ diagonalKernel j :=
    QuotientGroup.eq_iff_div_mem.mp he
  obtain ⟨z, hz⟩ := hm
  have ht := congrArg Prod.snd hz
  change (j z)⁻¹ = 1 / 1 at ht
  have hjz : j z = 1 := inv_eq_one.mp (ht.trans (div_self' 1))
  have hz1 : z = 1 := hj (hjz.trans (map_one j).symm)
  have hh := congrArg Prod.fst hz
  change (z : H) = a / b at hh
  exact div_eq_one.mp (hh.symm.trans (congrArg Subtype.val hz1))

private theorem first_injective (j : Subgroup.center H →* T) :
    Function.Injective (fun x : diagonalKernel j => x.val.1) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ he
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have huv : u = v := Subtype.ext he
  subst v
  rfl

/-- The chosen original central involution gives a nontrivial literal
element of the SAME obstruction target, irrespective of the order of omega. -/
theorem sign_ne_one (j : Subgroup.center H →* T)
    (z : Subgroup.center H) (hz : z ≠ 1) :
    (antidiagonal j).rangeRestrict z ≠ 1 := by
  intro he
  apply hz
  apply Subtype.ext
  exact congrArg (fun x : diagonalKernel j => x.val.1) he

/-- Evaluate the already constructed obstruction at an actual product
representative. No fixedness of the torus representative is assumed. -/
theorem boundary_on_representative (j : Subgroup.center H →* T)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    (x : targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
    (u : H) (t : T)
    (hrep : QuotientGroup.mk' (diagonalKernel j) (u,t) = x.val)
    (z : Subgroup.center H) (n : ℕ) (hFu : FH u = (z : H) ^ n * u) :
    boundary j FH FT hf x = ((antidiagonal j).rangeRestrict z) ^ n := by
  apply first_injective j
  have hb : (boundary j FH FT hf x).val = (FH.prodMap FT) (u,t) * (u,t)⁻¹ := by
    unfold boundary
    exact obstruction_eq_difference _ _ _ _ _ _ hrep
  have hh := congrArg Prod.fst hb
  change (boundary j FH FT hf x).val.1 = FH u * u⁻¹ at hh
  change (boundary j FH FT hf x).val.1 = (z : H) ^ n
  rw [hh, hFu, mul_assoc, mul_inv_cancel, mul_one]

/-- Original separation-centralizer boundary formula. Every coordinate
belongs to the SAME quotient model and original even-volume label. -/
theorem original_centralizer_boundary
    (j : Subgroup.center H →* T) (hj : Function.Injective j)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    {G C : Type*} [Group G] [Group C] {s : ℕ}
    (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
    (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
    (iC : C →* (H × T) ⧸ diagonalKernel j)
    (hmodel : ∀ c : F.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)
    (hcov : ∀ c, iC (F c) = quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (iC c))
    (z : Subgroup.center H) (z0 : C) (hcentre : iC z0 = spin j (z : H))
    (volume : (Fin (2*s) → ZMod 2) → C)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (delta : Fin (2*s) → ZMod 2)
    (hvolume : ∀ v, (∑ k, v k) = 0 → iC (volume v) = spin j (volumeH v))
    (hF : ∀ v, (∑ k, v k) = 0 → F (volume v) = z0 ^ (dot delta v).val * volume v)
    (Z : Subgroup C)
    (hZtorus : ∀ c ∈ Z, ∃ t : T, iC c = QuotientGroup.mk' (diagonalKernel j) (1,t)) :
    ∀ c : F.eqLocus (MonoidHom.id C),
      ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
      ∀ zc ∈ Z, (c : C) = volume v * zc →
        boundary j FH FT hf (model (phi c)) =
          ((antidiagonal j).rangeRestrict z) ^ (dot delta v).val := by
  intro c v hv zc hzc hcz
  have hspinF (a : H) :
      quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (spin j a) =
        spin j (FH a) := by
    change QuotientGroup.mk' (diagonalKernel j) (FH a, FT 1) =
      QuotientGroup.mk' (diagonalKernel j) (FH a, 1)
    rw [map_one]
  have hFH : FH (volumeH v) = (z : H) ^ (dot delta v).val * volumeH v := by
    apply spin_injective j hj
    calc
      spin j (FH (volumeH v)) =
          quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (iC (volume v)) := by
        rw [hvolume v hv, hspinF]
      _ = iC (F (volume v)) := (hcov (volume v)).symm
      _ = iC (z0 ^ (dot delta v).val * volume v) := congrArg iC (hF v hv)
      _ = spin j ((z : H) ^ (dot delta v).val * volumeH v) := by
        rw [map_mul, map_pow, hcentre, hvolume v hv, map_mul, map_pow]
  obtain ⟨t,ht⟩ := hZtorus zc hzc
  have hrep : QuotientGroup.mk' (diagonalKernel j) (volumeH v,t) =
      (model (phi c)).val := by
    rw [hmodel c, hcz, map_mul, hvolume v hv, ht]
    change QuotientGroup.mk' (diagonalKernel j) (volumeH v,t) =
      QuotientGroup.mk' (diagonalKernel j) (volumeH v,1) *
        QuotientGroup.mk' (diagonalKernel j) (1,t)
    rw [← map_mul]
    congr 1
    exact Prod.ext (mul_one _).symm (one_mul _).symm
  exact boundary_on_representative j FH FT hf (model (phi c))
    (volumeH v) t hrep z (dot delta v).val hFH

end Feit.OddDOriginalBoundaryCoordinatesR57
