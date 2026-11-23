import Feit.TypeA4PairTorusWeylSurjectionR23
import Feit.TypeA4PairWeylCartanActionR21
import Feit.MatrixActionIntertwinerSubgroupR23

/-! Every element of the actual torus-Weyl matrix subgroup intertwines the
original signed Cartan realization with the weight action of its derived Weyl
element. The realization uses the original root basis, without a coweight
identification. Kernel elements fix Cartan vectors and are diagonal on roots;
membership of those diagonal scalars in the torus remains separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylCartanIntertwiningR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairActualWeylR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairSignedWeylActionR21
open TypeA4PairCartanSignsR21 TypeA4PairWeylCartanActionR21
open TypeA4PairTorusMatricesR21 (torusUnit torusHom)
open TypeA4PairWeylTorusConjugationR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairTorusWeylQuotientR23
open TypeA4PairTorusWeylRootActionR23 TypeA4PairTorusWeylSurjectionR23

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN
variable (k : Type*) [CommRing k]

theorem torus_cartanRealization (t : glued →+ Additive kˣ) (x : glued) :
    (torusUnit k t).val.mulVecLin (cartanRealization k x) = cartanRealization k x := by
  let A : (Index → k) →ₗ[ℤ] (Index → k) :=
    (torusUnit k t).val.mulVecLin.restrictScalars ℤ
  have h : A.comp (cartanRealization k) = cartanRealization k := by
    apply rootBasis.ext
    intro j
    change (torusUnit k t).val.mulVecLin (cartanRealization k (rootBasis j)) = _
    rw [cartanRealization_basis, signedCartanVector, map_zsmul, torus_cartanVector]
  exact congrArg (fun f : glued →ₗ[ℤ] (Index → k) => f x) h

variable [Nontrivial k]

def matrixWeylAction : matrixN k →* datum.weylGroup :=
  (quotientToWeyl k).comp
    (QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k)))

theorem matrixWeylAction_permutation (u : matrixN k) :
    datum.weylGroupToPerm (matrixWeylAction k u) = rootLabelAction k u :=
  quotientToWeyl_permutation k _

theorem matrixWeylAction_torus (u : matrixN k) (hu : u.val ∈ matrixTorus k) :
    matrixWeylAction k u = 1 := by
  change quotientToWeyl k
    (QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k)) u) = 1
  have hq : QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k)) u = 1 :=
    (QuotientGroup.eq_one_iff (N := (matrixTorus k).subgroupOf (matrixN k)) u).mpr hu
  rw [hq, (quotientToWeyl k).map_one]

theorem matrixWeylAction_simple (i : Fin 8) :
    matrixWeylAction k (simpleInN k i) = simpleWeyl i :=
  quotientToWeyl_simple k i

def cartanCompatible : Subgroup (matrixN k) :=
  MatrixActionIntertwinerSubgroupR23.compatible (matrixN k).subtype
    (weight.comp (matrixWeylAction k)) (cartanRealization k)

theorem matrixN_cartanRealization (u : matrixN k) (x : glued) :
    u.val.val.mulVecLin (cartanRealization k x) =
      cartanRealization k (weight (matrixWeylAction k u) x) := by
  let H : Subgroup (Matrix Index Index k)ˣ :=
    (cartanCompatible k).map (matrixN k).subtype
  have hT : matrixTorus k ≤ H := by
    rintro a ⟨t, rfl⟩
    let v : matrixN k := ⟨torusHom k t, matrixTorus_le_matrixN k ⟨t, rfl⟩⟩
    refine ⟨v, ?_, rfl⟩
    intro y
    change (torusUnit k t.toAdd).val.mulVecLin (cartanRealization k y) =
      cartanRealization k (weight (matrixWeylAction k v) y)
    rw [matrixWeylAction_torus k v ⟨t, rfl⟩, weight.map_one,
      LinearEquiv.one_eq_refl, LinearEquiv.refl_apply]
    exact torus_cartanRealization k t.toAdd y
  have hW : simpleWeylGenerated k ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨i, rfl⟩
    refine ⟨simpleInN k i, ?_, rfl⟩
    intro y
    change (simpleUnit k i).val.mulVecLin (cartanRealization k y) =
      cartanRealization k (weight (matrixWeylAction k (simpleInN k i)) y)
    rw [matrixWeylAction_simple, weight_simpleWeyl]
    exact simpleUnit_cartanRealization k i y
  have hN : matrixN k ≤ H := sup_le hT hW
  obtain ⟨v, hv, he⟩ := hN u.property
  have he' : v = u := Subtype.ext he
  subst v
  exact hv x

theorem kernel_cartanVector (u : matrixN k) (hu : matrixWeylAction k u = 1)
    (j : Fin 8) :
    u.val.val.mulVecLin (cartanVector k j) = cartanVector k j := by
  have h := matrixN_cartanRealization k u (rootBasis j)
  rw [hu, weight.map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply,
    cartanRealization_basis] at h
  have hs := congrArg (fun v : Index → k => cartanSign j • v) h
  simpa only [← map_zsmul, cartanSign_signedCartanVector] using hs

theorem kernel_rootVector (u : matrixN k) (hu : matrixWeylAction k u = 1) :
    ∃ c : Root → kˣ, ∀ r : Root,
      u.val.val.mulVecLin (rootVector k r) = (c r).val • rootVector k r := by
  have hp : rootLabelAction k u = 1 := by
    rw [← matrixWeylAction_permutation, hu, map_one]
  obtain ⟨c, hc⟩ := rootLabelAction_hasPermutation k u
  refine ⟨c, ?_⟩
  intro r
  simpa only [rootVector, hp, Equiv.Perm.one_apply] using hc r

theorem kernel_offDiagonal (u : matrixN k) (hu : matrixWeylAction k u = 1)
    (a b : Index) (hab : a ≠ b) : u.val.val a b = 0 := by
  rcases b with j | r
  · have h := congrFun (kernel_cartanVector k u hu j) a
    simpa [cartanVector, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Pi.single_apply, hab, Ne.symm hab] using h
  · obtain ⟨c, hc⟩ := kernel_rootVector k u hu
    have h := congrFun (hc r) a
    simpa [rootVector, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Pi.single_apply, hab, Ne.symm hab] using h

end Feit.TypeA4PairTorusWeylCartanIntertwiningR23
