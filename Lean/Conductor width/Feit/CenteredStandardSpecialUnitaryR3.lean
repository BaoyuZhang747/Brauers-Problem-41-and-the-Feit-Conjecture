import Feit.CenteredStandardUnitaryGroupR3
import Feit.UnitaryStaircaseInductionR3

/-! Restriction of the constructed signed-to-standard Hermitian isometry to
the genuine determinant-one groups. The same raw U1 character is transported
to its literal standard-SU image. No automorphism or supplement claim is made. -/

noncomputable section
namespace Feit.CenteredStandardSpecialUnitaryR3
open CenteredStandardUnitaryGroupR3 CenteredHermitianStandardIsometryR3
open HermitianIsometryGroupEquivR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryTransvectionsR3 CenteredUnitaryNoncentralR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

def standardSU (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) K)ˣ :=
  standardGU F K hquad n ⊓
    (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) K →* K)).ker

theorem mem_standardSU (n : ℕ) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    u ∈ standardSU F K hquad n ↔ u ∈ standardGU F K hquad n ∧ Matrix.det u.val = 1 := by
  simp only [standardSU, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff,
    Units.coe_map, Matrix.coe_detMonoidHom, Units.val_one]

def toGU (n : ℕ) : standardSU F K hquad n →* standardGU F K hquad n where
  toFun u := ⟨u.val, u.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def sourceToGU : specialUnitarySubgroup F K hquad lengths →* unitarySubgroup F K hquad lengths where
  toFun u := ⟨u.val, u.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual determinant-preserving change of signed Hermitian form. -/
def standardSpecialUnitaryEquiv : specialUnitarySubgroup F K hquad lengths ≃*
    standardSU F K hquad (∑ s, lengths s) where
  toFun u := ⟨(standardUnitaryEquiv F K hquad lengths (sourceToGU F K hquad lengths u)).val,
    (mem_standardSU F K hquad _ _).mpr ⟨(standardUnitaryEquiv F K hquad lengths
      (sourceToGU F K hquad lengths u)).property, by
        rw [standardUnitaryEquiv_det]
        exact ((mem_specialUnitarySubgroup F K hquad lengths u.val).mp u.property).2⟩⟩
  invFun v := ⟨((standardUnitaryEquiv F K hquad lengths).symm (toGU F K hquad _ v)).val,
    (mem_specialUnitarySubgroup F K hquad lengths _).mpr ⟨
      (mem_unitarySubgroup F K hquad lengths _).mp
        ((standardUnitaryEquiv F K hquad lengths).symm (toGU F K hquad _ v)).property, by
      rw [← standardUnitaryEquiv_det F K hquad lengths,
        MulEquiv.apply_symm_apply]
      exact ((mem_standardSU F K hquad _ v.val).mp v.property).2⟩⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (fun x : unitarySubgroup F K hquad lengths => x.val)
      ((standardUnitaryEquiv F K hquad lengths).symm_apply_apply
      (sourceToGU F K hquad lengths u))
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun x : standardGU F K hquad (∑ s, lengths s) => x.val)
      ((standardUnitaryEquiv F K hquad lengths).apply_symm_apply
      (toGU F K hquad _ v))
  map_mul' u v := by
    apply Subtype.ext
    exact congrArg (fun x : standardGU F K hquad (∑ s, lengths s) => x.val)
      ((standardUnitaryEquiv F K hquad lengths).map_mul
      (sourceToGU F K hquad lengths u) (sourceToGU F K hquad lengths v))

@[simp] theorem standardSpecialUnitaryEquiv_toGU (u : specialUnitarySubgroup F K hquad lengths) :
    toGU F K hquad _ (standardSpecialUnitaryEquiv F K hquad lengths u) =
      standardUnitaryEquiv F K hquad lengths (sourceToGU F K hquad lengths u) := rfl

theorem standardSpecialUnitaryEquiv_val (u : specialUnitarySubgroup F K hquad lengths) :
    (standardSpecialUnitaryEquiv F K hquad lengths u).val =
      unitReindex (standardIndexEquiv lengths)
        ((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths) :=
  standardUnitaryEquiv_val F K hquad lengths (sourceToGU F K hquad lengths u)

/-- The same literal raw U1 now included in standard SU. -/
def upperInclusion : upper F K hquad lengths →* standardSU F K hquad (∑ s, lengths s) :=
  (standardSpecialUnitaryEquiv F K hquad lengths).toMonoidHom.comp
    (toSpecialUnitary F K hquad lengths 1 (by decide))

theorem upperInclusion_injective : Function.Injective (upperInclusion F K hquad lengths) :=
  (standardSpecialUnitaryEquiv F K hquad lengths).injective.comp
    (toSpecialUnitary_injective F K hquad lengths 1 (by decide))

abbrev upperImage : Subgroup (standardSU F K hquad (∑ s, lengths s)) :=
  (upperInclusion F K hquad lengths).range

def upperEquiv : upper F K hquad lengths ≃* upperImage F K hquad lengths :=
  EmbeddedHeisenbergInductionR3.upperEquiv (upperInclusion F K hquad lengths)
    (upperInclusion_injective F K hquad lengths)

@[simp] theorem upperEquiv_val (u : upper F K hquad lengths) :
    (upperEquiv F K hquad lengths u).val = upperInclusion F K hquad lengths u := rfl

theorem upperInclusion_toGU (u : upper F K hquad lengths) :
    toGU F K hquad _ (upperInclusion F K hquad lengths u) =
      standardUnitaryEquiv F K hquad lengths
        (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths u) := rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def upperEta : Irr (upperImage F K hquad lengths) :=
  VirtualFiberProduct.pullbackIrr (upperEquiv F K hquad lengths).symm (eta F K hquad lengths p)

@[simp] theorem upperEta_original (u : upper F K hquad lengths) :
    upperEta F K hquad lengths p (upperEquiv F K hquad lengths u) = eta F K hquad lengths p u := by
  rw [upperEta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

theorem upperEta_degree : (upperEta F K hquad lengths p).degree = (eta F K hquad lengths p).degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

theorem upperEta_field : (upperEta F K hquad lengths p).field = (eta F K hquad lengths p).field :=
  VirtualCentralizer.pullbackIrr_field _ _

end Feit.CenteredStandardSpecialUnitaryR3
