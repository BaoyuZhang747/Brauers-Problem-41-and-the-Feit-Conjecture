import Feit.OddDOriginalRepeatedIdentityComponentR67
import Feit.CayleyConjugationR2
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The actual repeated-part natural centralizer and its projective image.

The matrix group, SAME unipotent, half/half Cayley transform, scalar -I and
ambient quotient are literal. LS2012 Lemma2.33(i), printed33/PDF46, is one
uniform cited law at a simple simply connected algebraic source. Its original
application is to Spin -> SO/{I,-I}; SO is never assumed simply connected.

The algebraic interpretations, original Spin covering and common unipotent
lift remain precise applicability inputs. The quotient is identified with the
actual adjoint group only under the original MT scalar-centre dictionary;
the definitions alone do not establish that dictionary. No centralizer onto
map or its desired kernel is an original input. All points are geometric;
no surjectivity on Frobenius-fixed points is claimed. Identity components,
regular-central-torus comparison and all-class Frobenius transport follow in
separate applications. No accepted parent is changed or reproved.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedProjectiveCentralizerR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open AllCharacteristicCayleyR2
universe u v

section Centralizers
variable {G H : Type*} [Group G] [Group H]

/-- Restriction of the literal homomorphism to the literal singleton centralizers. -/
def centralizerMap (f : G →* H) (a : G) :
    Subgroup.centralizer ({a} : Set G) →*
      Subgroup.centralizer ({f a} : Set H) where
  toFun c := ⟨f c.val, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using congrArg f
      (Subgroup.mem_centralizer_singleton_iff.mp c.property)⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' c d := Subtype.ext (map_mul f c.val d.val)
end Centralizers

section Cayley
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
variable (J X : Matrix N N K)

/-- Forget only the commuting-with-X condition, preserving the actual matrix. -/
def naturalToAmbient : naturalSO J X →* naturalSO J 0 where
  toFun c := ⟨⟨c.val.val, ⟨c.val.property.1, by simp⟩⟩, c.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem naturalToAmbient_injective : Function.Injective (naturalToAmbient J X) := by
  intro c d h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : naturalSO J 0 => a.val.val) h

/-- This uses the accepted inverse and equivariance, not a new Cayley proof. -/
theorem commutes_cayley_iff (h2 : (2 : K) ≠ 0)
    (g : (Matrix N N K)ˣ) (a : Matrix N N K) (ha : IsNilpotent (a - 1)) :
    g.val * cayley (1 / 2 : K) (1 / 2 : K) a =
        cayley (1 / 2 : K) (1 / 2 : K) a * g.val ↔
      g.val * a = a * g.val := by
  have hs : (1 / 2 : K) + 1 / 2 = 1 := by field_simp [h2] <;> norm_num
  constructor
  · intro hx
    have hfix : g.val * cayley (1 / 2 : K) (1 / 2 : K) a * (g⁻¹).val =
        cayley (1 / 2 : K) (1 / 2 : K) a := (Units.mul_inv_eq_iff_eq_mul g).mpr hx
    have he := uncayley_conjugate g (1 / 2 : K) (1 / 2 : K)
      (cayley (1 / 2 : K) (1 / 2 : K) a) (cayley_nilpotent _ _ hs a ha)
    simp only [hfix, uncayley_cayley _ _ hs a ha] at he
    exact (Units.mul_inv_eq_iff_eq_mul g).mp he.symm
  · intro ha'
    have hfix : g.val * a * (g⁻¹).val = a := (Units.mul_inv_eq_iff_eq_mul g).mpr ha'
    have he := cayley_conjugate g (1 / 2 : K) (1 / 2 : K) hs a ha
    rw [hfix] at he
    exact (Units.mul_inv_eq_iff_eq_mul g).mp he.symm

variable (h2 : (2 : K) ≠ 0) (uSO : naturalSO J 0)
variable (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)

/-- The SAME matrices give both directions; no centralizer equivalence is supplied. -/
def originalCentralizerEquiv : naturalSO J X ≃*
    Subgroup.centralizer ({uSO} : Set (naturalSO J 0)) where
  toFun c := ⟨naturalToAmbient J X c, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change c.val.val.val * uSO.val.val.val = uSO.val.val.val * c.val.val.val
    apply (commutes_cayley_iff h2 c.val.val uSO.val.val.val hu).mp
    rw [← hX]
    exact c.val.property.2⟩
  invFun c := ⟨⟨c.val.val.val, ⟨c.val.val.property.1, by
    rw [hX]
    apply (commutes_cayley_iff h2 c.val.val.val uSO.val.val.val hu).mpr
    exact congrArg (fun a : naturalSO J 0 => a.val.val.val)
      (Subgroup.mem_centralizer_singleton_iff.mp c.property)⟩⟩, c.val.property⟩
  left_inv c := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv c := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
  map_mul' c d := by apply Subtype.ext; rfl

theorem originalCentralizerEquiv_matrix (c : naturalSO J X) :
    (originalCentralizerEquiv J X h2 uSO hu hX c).val.val.val = c.val.val := rfl
end Cayley

section Scalar
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
variable (J X : Matrix N N K)
variable (hz : negativeIdentity J X ∈ naturalSO J X)

/-- The actual negative identity, now in the actual determinant-one subgroup. -/
def naturalScalar : Subgroup.center (naturalSO J X) :=
  ⟨⟨negativeIdentity J X, hz⟩, by
    apply Subgroup.mem_center_iff.mpr
    intro c
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (negativeIdentity_central J X) c.val⟩

theorem naturalScalar_square :
    (naturalScalar J X hz : naturalSO J X) * naturalScalar J X hz = 1 := by
  apply Subtype.ext
  exact negativeIdentity_square J X

def ambientScalar : Subgroup.center (naturalSO J 0) :=
  naturalScalar J 0 (show negativeIdentity J 0 ∈ naturalSO J 0 from hz)

theorem ambientScalar_square :
    (ambientScalar J X hz : naturalSO J 0) * ambientScalar J X hz = 1 :=
  naturalScalar_square J 0 _

theorem naturalToAmbient_scalar :
    naturalToAmbient J X (naturalScalar J X hz) = ambientScalar J X hz := rfl

abbrev ProjectiveAmbient :=
  (naturalSO J 0) ⧸ scalarKernel (ambientScalar J X hz) (ambientScalar_square J X hz)

def ambientProjection : naturalSO J 0 →* ProjectiveAmbient J X hz :=
  QuotientGroup.mk' (scalarKernel (ambientScalar J X hz) (ambientScalar_square J X hz))

variable (h2 : (2 : K) ≠ 0) (uSO : naturalSO J 0)
variable (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)

abbrev ProjectiveCentralizer :=
  Subgroup.centralizer ({ambientProjection J X hz uSO} : Set (ProjectiveAmbient J X hz))

def projectiveCentralizerMap : naturalSO J X →* ProjectiveCentralizer J X hz uSO :=
  (centralizerMap (ambientProjection J X hz) uSO).comp
    (originalCentralizerEquiv J X h2 uSO hu hX).toMonoidHom

theorem projectiveCentralizerMap_matrix (c : naturalSO J X) :
    (projectiveCentralizerMap J X hz h2 uSO hu hX c).val =
      ambientProjection J X hz (naturalToAmbient J X c) := rfl

/-- Restricted kernel derived from the literal ambient quotient and faithful matrices. -/
theorem projectiveCentralizerMap_kernel :
    (projectiveCentralizerMap J X hz h2 uSO hu hX).ker =
      scalarKernel (naturalScalar J X hz) (naturalScalar_square J X hz) := by
  ext c
  change projectiveCentralizerMap J X hz h2 uSO hu hX c = 1 ↔
    c = 1 ∨ c = (naturalScalar J X hz : naturalSO J X)
  have hfaith := naturalToAmbient_injective J X
  constructor
  · intro hc
    have hq : ambientProjection J X hz (naturalToAmbient J X c) = 1 :=
      congrArg Subtype.val hc
    have hm := (QuotientGroup.eq_one_iff _).mp hq
    rcases hm with hm | hm
    · left
      apply hfaith
      simpa only [map_one] using hm
    · right
      apply hfaith
      exact hm
  · rintro (rfl | rfl)
    · exact map_one _
    · apply Subtype.ext
      exact (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
end Scalar

section SourceLanguage
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Semantic extension of the retained algebraic-point interpretation. These
predicates are actual algebraic simplicity/SC/unipotence and the standard Spin
cover at the given Gram form. They are not inhabited in this file. -/
structure CentralCoverLanguage (A : AlgebraicComponentLanguage.{u,v} K) where
  SimpleSimplyConnected : {G : Type u} → [Group G] → A.Geometry G → Prop
  Unipotent : {G : Type u} → [Group G] → A.Geometry G → G → Prop
  SpinCoverModel : {N : Type} → [Fintype N] → [DecidableEq N] →
    (J : Matrix N N K) → {S : Type u} → [Group S] →
    A.Geometry S → A.Geometry ↥(naturalSO J 0) → (S →* naturalSO J 0) → Prop

/-- LS2012 Lemma2.33(i), uniformly stated with every algebraic hypothesis.
The conclusion concerns geometric centralizers, not rational fixed points. -/
structure PublishedCentralCoverLaw (A : AlgebraicComponentLanguage.{u,v} K)
    (P : CentralCoverLanguage A) : Prop where
  centralizer_image : ∀ {S T : Type u} [Group S] [Group T]
    (s : A.Geometry S) (t : A.Geometry T) (f : S →* T),
    P.SimpleSimplyConnected s → A.Regular s t f → Function.Surjective f →
    f.ker ≤ Subgroup.center S → ∀ a : S, P.Unipotent s a →
    (Subgroup.centralizer ({a} : Set S)).map f =
      Subgroup.centralizer ({f a} : Set T)
end SourceLanguage

section Original
variable {K : Type u} [Field K] [IsAlgClosed K] {s t : ℕ}
variable (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (bits : ∀ i, Factor B i →* Multiplicative (ZMod 2))
variable (D : OrthogonalDeterminantDictionary (fun i => ↥(Factor B i)) (factorMatrix B) bits)
variable (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i))

variable (uSO : naturalSO J 0) (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = cayley (1 / 2 : K) (1 / 2 : K) uSO.val.val.val)
variable (A : AlgebraicComponentLanguage.{u,v} K) (P : CentralCoverLanguage A)
variable (Spin : Type u) [Group Spin]
variable (spinGeometry : A.Geometry Spin) (soGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)

/-- Original geometric applicability, with ambient maps only. The projective
map is literally q composed with piSO; no original centralizer conclusion is
present. SpinCoverModel must be the actual nonsingular even-dimensional form
in the type-D rank range. The scalar-centre/adjoint interpretation remains an
external source-dictionary obligation, not an automatic fact about these names. -/
structure OriginalSpinInput : Prop where
  actual_spin_cover : P.SpinCoverModel J spinGeometry soGeometry piSO
  simple_sc : P.SimpleSimplyConnected spinGeometry
  spin_to_SO_regular : A.Regular spinGeometry soGeometry piSO
  spin_to_SO_onto : Function.Surjective piSO
  spin_to_adjoint_regular : A.Regular spinGeometry adjointGeometry
    ((ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)).comp piSO)
  spin_to_adjoint_central : ((ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)).comp piSO).ker ≤
    Subgroup.center Spin
  unipotent : P.Unipotent spinGeometry uSpin
  lift_eq : piSO uSpin = uSO

variable (law : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd
  uSO A P Spin spinGeometry soGeometry adjointGeometry piSO uSpin)

include law S hu hX in
/-- The cited Spin-to-adjoint centralizer theorem produces the actual SO lift.
The onto statement about the projective centralizer is derived here. -/
theorem original_projective_centralizer_surjective :
    Function.Surjective
      (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) := by
  let q := ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)
  let f := q.comp piSO
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp S.spin_to_SO_onto
  have hcentral := law.centralizer_image spinGeometry adjointGeometry f
    S.simple_sc S.spin_to_adjoint_regular hf S.spin_to_adjoint_central uSpin S.unipotent
  intro y
  have hym : y.val ∈ Subgroup.centralizer ({f uSpin} : Set (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))) := by
    simpa only [f, MonoidHom.comp_apply, S.lift_eq] using y.property
  rw [← hcentral] at hym
  obtain ⟨a, ha, hay⟩ := hym
  have haSO : piSO a ∈ Subgroup.centralizer ({uSO} : Set (naturalSO J 0)) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have he := congrArg piSO (Subgroup.mem_centralizer_singleton_iff.mp ha)
    simpa only [map_mul, S.lift_eq] using he
  let c : Subgroup.centralizer ({uSO} : Set (naturalSO J 0)) := ⟨piSO a, haSO⟩
  refine ⟨(originalCentralizerEquiv J X h2 uSO hu hX).symm c, ?_⟩
  apply Subtype.ext
  change q ((originalCentralizerEquiv J X h2 uSO hu hX)
    ((originalCentralizerEquiv J X h2 uSO hu hX).symm c)).val = y.val
  rw [MulEquiv.apply_symm_apply]
  exact hay

include law S hu hX in
/-- Original SAME-matrix projective centralizer: onto map and literal scalar
kernel, conditional only on precise structural applicability and cited LS law. -/
theorem original_projective_centralizer_and_kernel :
    Function.Surjective
      (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) ∧
    (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX).ker =
      scalarKernel (naturalScalar J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) (naturalScalar_square J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) := by
  exact ⟨original_projective_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd
      uSO hu hX A P Spin spinGeometry soGeometry adjointGeometry piSO uSpin law S,
    projectiveCentralizerMap_kernel J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX⟩
end Original
end Feit.OddDOriginalRepeatedProjectiveCentralizerR67
