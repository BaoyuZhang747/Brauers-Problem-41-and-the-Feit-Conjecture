import Feit.OddDOriginalBoundaryCoordinatesR57

/-! The original counting-centralizer boundary in the SAME antidiagonal model.
The actual inclusion and Frobenius square give a map on fixed points; no
isomorphism from the counting centralizer to the ambient fixed group is
assumed. The existing volume-boundary theorem and actual central-kernel
Spin coordinates derive the boundary law used by the retained count.
CCount need not equal the separation centralizer. Actual geometric maps,
volume/centre identities and kernel coordinates remain explicit. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalCountBoundaryR57
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalBoundaryCoordinatesR57
open OddDOriginalRationalSwapR54 (dot)

variable {H T C : Type*} [Group H] [CommGroup T] [Group C]

/-- The actual counting-centralizer inclusion restricted to its fixed points. -/
def countFixedMap (j : Subgroup.center H →* T)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    (F : C →* C) (iC : C →* (H × T) ⧸ diagonalKernel j)
    (hcov : ∀ c, iC (F c) =
      quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (iC c)) :
    F.eqLocus (MonoidHom.id C) →*
      targetFixed (diagonalKernel j) (FH.prodMap FT) hf where
  toFun c := ⟨iC c, (hcov c).symm.trans (congrArg iC c.property)⟩
  map_one' := by apply Subtype.ext; exact map_one iC
  map_mul' a b := by apply Subtype.ext; exact map_mul iC (a : C) (b : C)

/-- The obstruction on the actual central kernel, using its Spin coordinate. -/
def kernelBoundary (j : Subgroup.center H →* T) (K : Subgroup C)
    (kSpin : K →* Subgroup.center H) : K →* diagonalKernel j :=
  (antidiagonal j).rangeRestrict.comp kSpin

/-- The actual kernel difference has the SAME central-volume coordinate. -/
theorem kernel_difference_value (j : Subgroup.center H →* T)
    (hj : Function.Injective j) (F : C →* C)
    (iC : C →* (H × T) ⧸ diagonalKernel j)
    (K : Subgroup C) (kSpin : K →* Subgroup.center H)
    (hKSpin : ∀ a : K, iC (a : C) = spin j (kSpin a : H))
    (z : Subgroup.center H) (z0 : C) (hcentre : iC z0 = spin j (z : H))
    (u : C) (n : ℕ) (hF : F u = z0 ^ n * u)
    (a : K) (ha : (a : C) = F u * u⁻¹) :
    kernelBoundary j K kSpin a = ((antidiagonal j).rangeRestrict z) ^ n := by
  have hdifference : F u * u⁻¹ = z0 ^ n := by
    rw [hF, mul_assoc, mul_inv_cancel, mul_one]
  have hk : kSpin a = z ^ n := by
    apply Subtype.ext
    apply spin_injective j hj
    calc
      spin j (kSpin a : H) = iC (a : C) := (hKSpin a).symm
      _ = iC (z0 ^ n) := congrArg iC (ha.trans hdifference)
      _ = spin j ((z ^ n : Subgroup.center H) : H) := by
        change iC (z0 ^ n) = spin j ((z : H) ^ n)
        rw [map_pow, hcentre, map_pow]
  change (antidiagonal j).rangeRestrict (kSpin a) = _
  rw [hk, map_pow]

/-- Derive the literal hboundary needed by the original enriched count.
The ambient model, fixed inclusion and kernel coordinate all refer to the
SAME product quotient. No count, boundary equality or kernel factorization
outcome is supplied. -/
theorem original_count_boundary
    (j : Subgroup.center H →* T) (hj : Function.Injective j)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    {G : Type*} [Group G] {s : ℕ}
    (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
    (F : C →* C) (i : G →* C) (hfixed : ∀ g, F (i g) = i g)
    (iC : C →* (H × T) ⧸ diagonalKernel j)
    (hmodel : ∀ g, (model g).val = iC (i g))
    (hcov : ∀ c, iC (F c) =
      quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (iC c))
    (z : Subgroup.center H) (z0 : C) (hcentre : iC z0 = spin j (z : H))
    (volume : (Fin (2*s) → ZMod 2) → C)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (delta : Fin (2*s) → ZMod 2)
    (hvolume : ∀ v, (∑ k, v k) = 0 → iC (volume v) = spin j (volumeH v))
    (hF : ∀ v, (∑ k, v k) = 0 → F (volume v) = z0 ^ (dot delta v).val * volume v)
    (Z : Subgroup C)
    (hZtorus : ∀ c ∈ Z, ∃ t : T, iC c = QuotientGroup.mk' (diagonalKernel j) (1,t))
    (K : Subgroup C) (kSpin : K →* Subgroup.center H)
    (hKSpin : ∀ a : K, iC (a : C) = spin j (kSpin a : H))
    (q : G →* diagonalKernel j)
    (hq : q = (boundary j FH FT hf).comp model.toMonoidHom) :
    ∀ g (v : Fin (2*s) → ZMod 2), (∑ k, v k) = 0 →
      ∀ zc ∈ Z, i g = volume v * zc → ∀ a : K,
        (a : C) = F (volume v) * (volume v)⁻¹ →
          q g = kernelBoundary j K kSpin a := by
  intro g v hv zc hzc hgv a ha
  let c : F.eqLocus (MonoidHom.id C) := ⟨i g, hfixed g⟩
  have hc : countFixedMap j FH FT hf F iC hcov c = model g := by
    apply Subtype.ext
    exact (hmodel g).symm
  have hb := original_centralizer_boundary j hj FH FT hf
    (MulEquiv.refl (targetFixed (diagonalKernel j) (FH.prodMap FT) hf))
    F (countFixedMap j FH FT hf F iC hcov) iC (fun _ => rfl) hcov
    z z0 hcentre volume volumeH delta hvolume hF Z hZtorus c v hv zc hzc hgv
  have hk := kernel_difference_value j hj F iC K kSpin hKSpin
    z z0 hcentre (volume v) (dot delta v).val (hF v hv) a ha
  have hb' : boundary j FH FT hf (countFixedMap j FH FT hf F iC hcov c) =
      ((antidiagonal j).rangeRestrict z) ^ (dot delta v).val := hb
  have hqg : q g = boundary j FH FT hf (model g) :=
    congrArg (fun f : G →* diagonalKernel j => f g) hq
  exact hqg.trans ((congrArg (boundary j FH FT hf) hc.symm).trans (hb'.trans hk.symm))

end Feit.OddDOriginalCountBoundaryR57
