import Feit.OddDOriginalRepeatedProjectiveComponentR67
import Feit.OddDOriginalBoundaryCoordinatesR57

/-! The original repeated-part regular centralizer: its literal quotient map.

The external torus is the algebraic Gm² point group, not an F-fixed torus
image. The actual antidiagonal quotient and the SAME original Spin/adjoint
representative square determine the map. The torus kernel and centralizer
surjectivity are deductions, never original conclusion inputs.

LS2012 Lemma2.33(i) is reused through its retained uniform input on the
actual simple simply connected Spin group. The adjoint dictionary is the
standard centre quotient from MT2011 Definition9.14, Proposition9.15 and
Table9.2, with its SAME natural projection square; the actual scalar-centre
identification remains part of that dictionary's applicability. The supplied centre
character pair and its injectivity must be bound to the original terminal-spin
characters; that identification is not constructed by this module.

Concrete source-to-object interpretations and their original rank/partition,
matrix/tensor/root-data bindings remain explicit applicability obligations.
The connected-torus/component comparison is a separate application. No
Frobenius fixed-point surjectivity, all-class transport, or pair orbit result
is asserted here. The operative R57 exclusion/R58 replacement is unchanged;
only the retained literal diagonal quotient and spin inclusion are reused.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedRegularCentralizerR67
open OddDOriginalDiagonalQuotientR57 OddDOriginalBoundaryCoordinatesR57
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 AllCharacteristicCayleyR2
universe u v
variable {K : Type u} [Field K] {Spin : Type u} [Group Spin]

abbrev AlgebraicTorus (K : Type u) [Field K] := Kˣ × Kˣ

def terminalCentreMap (alpha beta : Subgroup.center Spin →* Kˣ) :
    Subgroup.center Spin →* AlgebraicTorus K := alpha.prod beta

abbrev RegularAmbient (alpha beta : Subgroup.center Spin →* Kˣ) :=
  (Spin × AlgebraicTorus K) ⧸ diagonalKernel (terminalCentreMap alpha beta)

def algebraicTorus (alpha beta : Subgroup.center Spin →* Kˣ) :
    AlgebraicTorus K →* RegularAmbient alpha beta :=
  (QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta))).comp
    (MonoidHom.inr Spin (AlgebraicTorus K))

theorem algebraicTorus_central (alpha beta : Subgroup.center Spin →* Kˣ)
    (t : AlgebraicTorus K) :
    algebraicTorus alpha beta t ∈ Subgroup.center (RegularAmbient alpha beta) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨⟨h,s⟩,rfl⟩ := QuotientGroup.mk'_surjective
    (diagonalKernel (terminalCentreMap alpha beta)) g
  change QuotientGroup.mk' _ (h,s) * QuotientGroup.mk' _ (1,t) =
    QuotientGroup.mk' _ (1,t) * QuotientGroup.mk' _ (h,s)
  rw [← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (mul_one h |>.trans (one_mul h).symm) (mul_comm s t)

theorem algebraicTorus_injective (alpha beta : Subgroup.center Spin →* Kˣ) :
    Function.Injective (algebraicTorus alpha beta) := by
  intro a b he
  have hm : (1,a) / (1,b) ∈ diagonalKernel (terminalCentreMap alpha beta) :=
    QuotientGroup.eq_iff_div_mem.mp he
  obtain ⟨z,hz⟩ := hm
  have hzval : (z : Spin) = 1 := by
    have hf := congrArg Prod.fst hz
    change (z : Spin) = 1 / 1 at hf
    exact hf.trans (div_self' 1)
  have hz1 : z = 1 := Subtype.ext hzval
  subst z
  have ht := congrArg Prod.snd hz
  change (terminalCentreMap alpha beta 1)⁻¹ = a / b at ht
  rw [map_one, inv_one] at ht
  exact div_eq_one.mp ht.symm

section Projection
variable {P : Type u} [Group P]

/-- This is the primitive standard adjoint quotient only. Its SAME original
representative square is imposed in the later original application. -/
def adjointProjection (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) : Spin →* P :=
  eAdj.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center Spin))

theorem adjointProjection_eq_one (eAdj : Spin ⧸ Subgroup.center Spin ≃* P)
    (h : Spin) : adjointProjection eAdj h = 1 ↔ h ∈ Subgroup.center Spin := by
  exact eAdj.map_eq_one_iff.trans (QuotientGroup.eq_one_iff h)

def regularProjection (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) : RegularAmbient alpha beta →* P :=
  QuotientGroup.lift (diagonalKernel (terminalCentreMap alpha beta))
    ((adjointProjection eAdj).comp (MonoidHom.fst Spin (AlgebraicTorus K))) (by
      rintro _ ⟨z,rfl⟩
      exact (adjointProjection_eq_one eAdj z.val).mpr z.property)

theorem regularProjection_representative (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) (h : Spin) (t : AlgebraicTorus K) :
    regularProjection alpha beta eAdj (QuotientGroup.mk'
      (diagonalKernel (terminalCentreMap alpha beta)) (h,t)) =
      adjointProjection eAdj h := rfl

theorem regularProjection_spin (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) (h : Spin) :
    regularProjection alpha beta eAdj (spin (terminalCentreMap alpha beta) h) =
      adjointProjection eAdj h := rfl

theorem regularProjection_torus (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) (t : AlgebraicTorus K) :
    regularProjection alpha beta eAdj (algebraicTorus alpha beta t) = 1 := by
  exact map_one (adjointProjection eAdj)

theorem central_representative (alpha beta : Subgroup.center Spin →* Kˣ)
    (z : Subgroup.center Spin) (t : AlgebraicTorus K) :
    QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta)) (z.val,t) =
      algebraicTorus alpha beta (terminalCentreMap alpha beta z * t) := by
  have hz : QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta))
      (antidiagonal (terminalCentreMap alpha beta) z) = 1 :=
    (QuotientGroup.eq_one_iff (antidiagonal (terminalCentreMap alpha beta) z)).mpr ⟨z,rfl⟩
  calc
    QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta)) (z.val,t) =
        QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta))
          ((antidiagonal (terminalCentreMap alpha beta) z) *
            (1,terminalCentreMap alpha beta z * t)) := by
      congr 1
      apply Prod.ext
      · exact (mul_one z.val).symm
      · exact (inv_mul_cancel_left (terminalCentreMap alpha beta z) t).symm
    _ = algebraicTorus alpha beta (terminalCentreMap alpha beta z * t) := by
      rw [map_mul, hz, one_mul]
      rfl

theorem regularProjection_kernel (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) :
    (regularProjection alpha beta eAdj).ker = (algebraicTorus alpha beta).range := by
  apply le_antisymm
  · intro g hg
    obtain ⟨⟨h,t⟩,rfl⟩ := QuotientGroup.mk'_surjective
      (diagonalKernel (terminalCentreMap alpha beta)) g
    have hh : h ∈ Subgroup.center Spin := (adjointProjection_eq_one eAdj h).mp hg
    exact ⟨terminalCentreMap alpha beta ⟨h,hh⟩ * t,
      (central_representative alpha beta ⟨h,hh⟩ t).symm⟩
  · rintro _ ⟨t,rfl⟩
    exact regularProjection_torus alpha beta eAdj t


abbrev RegularCentralizer (alpha beta : Subgroup.center Spin →* Kˣ) (uSpin : Spin) :=
  Subgroup.centralizer ({spin (terminalCentreMap alpha beta) uSpin} :
    Set (RegularAmbient alpha beta))

def torusIntoCentralizer (alpha beta : Subgroup.center Spin →* Kˣ) (uSpin : Spin) :
    AlgebraicTorus K →* RegularCentralizer alpha beta uSpin where
  toFun t := ⟨algebraicTorus alpha beta t, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact (Subgroup.mem_center_iff.mp (algebraicTorus_central alpha beta t)
      (spin (terminalCentreMap alpha beta) uSpin)).symm⟩
  map_one' := Subtype.ext (map_one (algebraicTorus alpha beta))
  map_mul' a b := Subtype.ext (map_mul (algebraicTorus alpha beta) a b)

/-- Restriction to the literal centralizers; the sole point equation identifies
the target element, not a centralizer surjectivity or kernel outcome. -/
def regularCentralizerMap (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) (uSpin : Spin) (u : P)
    (hu : adjointProjection eAdj uSpin = u) :
    RegularCentralizer alpha beta uSpin →* Subgroup.centralizer ({u} : Set P) where
  toFun c := ⟨regularProjection alpha beta eAdj c.val, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have h := congrArg (regularProjection alpha beta eAdj)
      (Subgroup.mem_centralizer_singleton_iff.mp c.property)
    simpa only [map_mul, regularProjection_spin, hu] using h⟩
  map_one' := Subtype.ext (map_one (regularProjection alpha beta eAdj))
  map_mul' a b := Subtype.ext (map_mul (regularProjection alpha beta eAdj) a.val b.val)

theorem regularCentralizerMap_kernel (alpha beta : Subgroup.center Spin →* Kˣ)
    (eAdj : Spin ⧸ Subgroup.center Spin ≃* P) (uSpin : Spin) (u : P)
    (hu : adjointProjection eAdj uSpin = u) :
    (regularCentralizerMap alpha beta eAdj uSpin u hu).ker =
      (torusIntoCentralizer alpha beta uSpin).range := by
  ext c
  constructor
  · intro hc
    have hq : regularProjection alpha beta eAdj c.val = 1 := congrArg Subtype.val hc
    have hr : c.val ∈ (algebraicTorus alpha beta).range := by
      rw [← regularProjection_kernel alpha beta eAdj]
      exact hq
    obtain ⟨t,ht⟩ := hr
    exact ⟨t,Subtype.ext ht⟩
  · rintro ⟨t,rfl⟩
    apply Subtype.ext
    exact regularProjection_torus alpha beta eAdj t

end Projection

section Original
variable [IsAlgClosed K] {s t : ℕ}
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
variable (spinGeometry : A.Geometry Spin) (soGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X
  (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)
variable (law : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd
  uSO A P Spin spinGeometry soGeometry adjointGeometry piSO uSpin)
variable (alpha beta : Subgroup.center Spin →* Kˣ)
variable (hfaith : Function.Injective (terminalCentreMap alpha beta))
variable (eAdj : Spin ⧸ Subgroup.center Spin ≃* ProjectiveAmbient J X
  (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))
variable (hAdj : ∀ a : Spin, eAdj (QuotientGroup.mk' (Subgroup.center Spin) a) =
  ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (piSO a))

include S hAdj in
theorem original_adjoint_unipotent_square : adjointProjection eAdj uSpin =
    ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO := by
  exact (hAdj uSpin).trans (congrArg
    (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)) S.lift_eq)

/-- The codomain is exactly the retained original G2 projective centralizer. -/
def originalRegularCentralizerMap : RegularCentralizer alpha beta uSpin →*
    ProjectiveCentralizer J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO :=
  regularCentralizerMap alpha beta eAdj uSpin
    (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO)
    (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S eAdj hAdj)

include law S hAdj in
theorem original_regular_centralizer_surjective : Function.Surjective
    (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) := by
  let q := ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)
  let f := q.comp piSO
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp S.spin_to_SO_onto
  have hcentral := law.centralizer_image spinGeometry adjointGeometry f
    S.simple_sc S.spin_to_adjoint_regular hf S.spin_to_adjoint_central uSpin S.unipotent
  intro y
  have hym : y.val ∈ Subgroup.centralizer ({f uSpin} : Set (ProjectiveAmbient J X
      (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd))) := by
    simpa only [f, MonoidHom.comp_apply, S.lift_eq] using y.property
  rw [← hcentral] at hym
  obtain ⟨a,ha,hay⟩ := hym
  have haReg : spin (terminalCentreMap alpha beta) a ∈ RegularCentralizer alpha beta uSpin := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using congrArg (spin (terminalCentreMap alpha beta))
      (Subgroup.mem_centralizer_singleton_iff.mp ha)
  refine ⟨⟨spin (terminalCentreMap alpha beta) a, haReg⟩, ?_⟩
  apply Subtype.ext
  change adjointProjection eAdj a = y.val
  exact (hAdj a).trans hay

include S hAdj in
theorem original_regular_centralizer_kernel :
    (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj).ker =
    (torusIntoCentralizer alpha beta uSpin).range := by
  exact regularCentralizerMap_kernel alpha beta eAdj uSpin _ _

include law S hAdj hfaith hu hX in
/-- Original geometric centralizer map, faithful Spin inclusion and algebraic
torus kernel, with the actual matrix/Cayley context retained. No rational
fixed-point or connected-component consequence is asserted in this result. -/
theorem original_regular_centralizer_and_kernel :
    Function.Injective (spin (terminalCentreMap alpha beta)) ∧
    Function.Surjective (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) ∧
    (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj).ker =
      (torusIntoCentralizer alpha beta uSpin).range ∧
    ∀ c : RegularCentralizer alpha beta uSpin,
      (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd
        uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj c).val =
      regularProjection alpha beta eAdj c.val := by
  exact ⟨spin_injective (terminalCentreMap alpha beta) hfaith,
    original_regular_centralizer_surjective lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin law S alpha beta eAdj hAdj,
    original_regular_centralizer_kernel lengths J X B reduce embed L bits D h2 hodd
      uSO A P spinGeometry soGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj,
    fun _ => rfl⟩
end Original
end Feit.OddDOriginalRepeatedRegularCentralizerR67
