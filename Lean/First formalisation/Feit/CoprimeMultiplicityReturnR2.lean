import Feit.CoprimeMultiplicityNormalizationR2
import Feit.VirtualMultiplicityScalarExtension
import Feit.VirtualMultiplicityNaturality
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!+# Equality of actual coefficient-return lines from coprime multiplicity

The determinant of the genuine Hom representation commutes with coefficient
extension. Simultaneously twisting its source and target introduces their
quotient-line ratio. For a normalized Hom determinant and coprime dimension,
two individually obtained return lines must therefore agree. The individual
returns in this helper are actual representation equivalences; constructing
them from source character-field fixedness is a separate assembly step.
-/

noncomputable section
namespace Feit.CoprimeMultiplicityReturnR2
open VirtualMultiplicity CoprimeMultiplicityNormalizationR2

section Coefficients
variable {K L G m n : Type*} [Field K] [Field L] [Group G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (N : Subgroup G) [N.Normal] [Fintype N]
  (Y : Representation K G (m → K)) (R : Representation K G (n → K))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Determinant naturality is proved through the canonical actual Hom
base-change equivalence, including reducible target representations. -/
theorem hom_det_scalarEmbedding (φ : K →+* L) (q : G ⧸ N) :
    LinearMap.det (representation N (coordinateScalarExtension φ Y)
      (coordinateScalarExtension φ R) q) =
      φ (LinearMap.det (representation N Y R q)) := by
  let : Algebra K L := φ.toAlgebra
  let e := explicitHomScalarExtensionEquiv (L := L) (Y.comp N.subtype) (R.comp N.subtype)
  have he : e.conj ((representation N Y R q).baseChange L) =
      representation N (coordinateScalarExtension φ Y) (coordinateScalarExtension φ R) q := by
    apply LinearMap.ext
    intro x
    change e ((representation N Y R q).baseChange L (e.symm x)) = _
    rw [scalarExtension_intertwines, LinearEquiv.apply_symm_apply]
    rfl
  have hd : LinearMap.det (e.conj ((representation N Y R q).baseChange L)) =
      LinearMap.det ((representation N Y R q).baseChange L) :=
    LinearMap.det_conj ((representation N Y R q).baseChange L) e
  exact (congrArg LinearMap.det he.symm).trans
    (hd.trans (LinearMap.det_baseChange (representation N Y R q)))

end Coefficients

section Twists
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]
  (Y : Representation K G V) (R : Representation K G W)
  (a b : G ⧸ N →* Kˣ)

private theorem line_normal (c : G ⧸ N →* Kˣ) (x : N) :
    c (QuotientGroup.mk' N (x : G)) = 1 := by
  have hx : QuotientGroup.mk' N (x : G) = 1 :=
    (QuotientGroup.eq_one_iff (x : G)).mpr x.property
  rw [hx, map_one]

def simultaneousUntwistMap (f : Space N (twistExtension N Y b) (twistExtension N R a)) :
    Space N Y R where
  toLinearMap := f.toLinearMap
  isIntertwining' x := by
    have h := f.isIntertwining' x
    change f.toLinearMap.comp ((b (QuotientGroup.mk' N (x : G)) : K) • Y x) =
      ((a (QuotientGroup.mk' N (x : G)) : K) • R x).comp f.toLinearMap at h
    change f.toLinearMap.comp (Y (x : G)) = (R (x : G)).comp f.toLinearMap
    simpa only [line_normal, Units.val_one, one_smul] using h

def simultaneousRetwistMap (f : Space N Y R) :
    Space N (twistExtension N Y b) (twistExtension N R a) where
  toLinearMap := f.toLinearMap
  isIntertwining' x := by
    change f.toLinearMap.comp ((b (QuotientGroup.mk' N (x : G)) : K) • Y x) =
      ((a (QuotientGroup.mk' N (x : G)) : K) • R x).comp f.toLinearMap
    have h := f.isIntertwining' x
    change f.toLinearMap.comp (Y (x : G)) = (R (x : G)).comp f.toLinearMap at h
    simpa only [line_normal, Units.val_one, one_smul] using h

def simultaneousUntwistHom :
    Space N (twistExtension N Y b) (twistExtension N R a) ≃ₗ[K] Space N Y R where
  toFun := simultaneousUntwistMap N Y R a b
  invFun := simultaneousRetwistMap N Y R a b
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem simultaneousUntwistHom_intertwines (q : G ⧸ N)
    (f : Space N (twistExtension N Y b) (twistExtension N R a)) :
    simultaneousUntwistHom N Y R a b
      (representation N (twistExtension N Y b) (twistExtension N R a) q f) =
      ((a q / b q : Kˣ) : K) • representation N Y R q
        (simultaneousUntwistHom N Y R a b f) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change representation N (twistExtension N Y b) (twistExtension N R a)
      (QuotientGroup.mk' N g) f v =
    ((a (QuotientGroup.mk' N g) / b (QuotientGroup.mk' N g) : Kˣ) : K) •
      representation N Y R (QuotientGroup.mk' N g)
        (simultaneousUntwistHom N Y R a b f) v
  rw [representation_mk, representation_mk]
  change (a (QuotientGroup.mk' N g) : K) •
      R g (f ((b (QuotientGroup.mk' N g⁻¹) : K) • Y g⁻¹ v)) = _
  rw [map_smul, map_smul, map_inv, map_inv, Units.val_inv_eq_inv_val]
  simp only [div_eq_mul_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, smul_smul]
  rfl

/-- The actual Hom quotient representation acquires exactly the ratio line. -/
def simultaneousTwistEquiv : Representation.Equiv
    (representation N (twistExtension N Y b) (twistExtension N R a))
    (WreathTensor.scalarTwist (a / b) (representation N Y R)) :=
  .mk (simultaneousUntwistHom N Y R a b) (fun q => by
    apply LinearMap.ext
    intro f
    exact simultaneousUntwistHom_intertwines N Y R a b q f)

theorem determinantLine_simultaneousTwist [FiniteDimensional K V] [FiniteDimensional K W] :
    determinantLine (representation N (twistExtension N Y b) (twistExtension N R a)) =
      (a / b) ^ Module.finrank K (Space N Y R) * determinantLine (representation N Y R) := by
  rw [determinantLine_equiv (simultaneousTwistEquiv N Y R a b), determinantLine_scalarTwist]

end Twists

section Returns
variable {K L G m n : Type*} [Field K] [Field L] [Group G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (N : Subgroup G) [N.Normal] [Fintype N]
  (Y : Representation K G (m → K)) (R : Representation K G (n → K))
  (φ ψ : K →+* L) (a b : G ⧸ N →* Lˣ)

/-- For two embeddings of the same coefficient representations, actual
return equivalences and the original normalized multiplicity force equality
of the two quotient lines. The coefficient map is not assumed to preserve
the Hom determinant: that fact is derived from actual base change. -/
theorem compatible_return_lines_eq
    (eY : Representation.Equiv (coordinateScalarExtension ψ Y)
      (twistExtension N (coordinateScalarExtension φ Y) b))
    (eR : Representation.Equiv (coordinateScalarExtension ψ R)
      (twistExtension N (coordinateScalarExtension φ R) a))
    (hm : (Module.finrank L (Space N (coordinateScalarExtension φ Y)
      (coordinateScalarExtension φ R))).Coprime (Nat.card (G ⧸ N)))
    (hdet : determinantLine (representation N (coordinateScalarExtension φ Y)
      (coordinateScalarExtension φ R)) = 1) : a = b := by
  have hbase (q : G ⧸ N) : LinearMap.det (representation N Y R q) = 1 := by
    apply φ.injective
    rw [map_one, ← hom_det_scalarEmbedding N Y R φ]
    exact congrArg Units.val (DFunLike.congr_fun hdet q)
  have hnew : determinantLine (representation N (coordinateScalarExtension ψ Y)
      (coordinateScalarExtension ψ R)) = 1 := by
    ext q
    change LinearMap.det (representation N (coordinateScalarExtension ψ Y)
      (coordinateScalarExtension ψ R) q) = 1
    rw [hom_det_scalarEmbedding, hbase, map_one]
  rw [determinantLine_equiv (representationCongr N eY eR),
    determinantLine_simultaneousTwist, hdet] at hnew
  have hp : (a / b) ^ Module.finrank L (Space N (coordinateScalarExtension φ Y)
      (coordinateScalarExtension φ R)) = 1 := by
    apply MonoidHom.ext
    intro q
    simpa only [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one] using DFunLike.congr_fun hnew q
  apply MonoidHom.ext
  intro q
  apply div_eq_one.mp
  apply (pow_eq_one_iff_of_coprime hm).mp
  exact ⟨DFunLike.congr_fun hp q, DFunLike.congr_fun (line_pow_card (a / b)) q⟩

end Returns
end Feit.CoprimeMultiplicityReturnR2
