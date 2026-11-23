import Feit.OddDOriginalRepeatedRegularCentralizerR67
import Feit.OddDOriginalRepeatedReductionFrobeniusR67

/-! Literal quotient Frobenius maps for the original repeated component.
The Spin and algebraic torus maps describe the SAME rational structure.
Their actual model, natural-cover coefficient square, terminal-pair
equivariance and chosen rational unipotent lift remain explicit applicability.
Only forward stability of the antidiagonal is used. No pointwise kernel
fixedness, rational-fixed surjectivity, regular inverse or component outcome
is assumed. All-class transport and the repeated-pair orbit argument remain
separate. The original two quotient squares below are deductions. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRepeatedQuotientFrobeniusR67
open OddDOriginalDiagonalQuotientR57 OddDOriginalBoundaryCoordinatesR57
open OddDOriginalRepeatedRegularCentralizerR67
universe u v
variable {K : Type u} [Field K] {Spin : Type u} [Group Spin]

theorem spin_frobenius_center (FS : Spin →* Spin) (hFS : Function.Surjective FS)
    (z : Subgroup.center Spin) : FS z.val ∈ Subgroup.center Spin := by
  apply Subgroup.mem_center_iff.mpr
  intro b
  obtain ⟨a,rfl⟩ := hFS b
  simpa only [map_mul] using congrArg FS (Subgroup.mem_center_iff.mp z.property a)

def centerFrobenius (FS : Spin →* Spin) (hFS : Function.Surjective FS) :
    Subgroup.center Spin →* Subgroup.center Spin where
  toFun z := ⟨FS z.val, spin_frobenius_center FS hFS z⟩
  map_one' := Subtype.ext (map_one FS)
  map_mul' a b := Subtype.ext (map_mul FS a.val b.val)

section Quotients
variable {P : Type u} [Group P]
variable (alpha beta : Subgroup.center Spin →* Kˣ)
variable (eAdj : Spin ⧸ Subgroup.center Spin ≃* P)
variable (FS : Spin →* Spin) (hFS : Function.Surjective FS)
variable (FT : AlgebraicTorus K →* AlgebraicTorus K)
variable (hterminal : ∀ z, FT (terminalCentreMap alpha beta z) =
  terminalCentreMap alpha beta (centerFrobenius FS hFS z))

def adjointFrobenius : P →* P :=
  eAdj.toMonoidHom.comp ((QuotientGroup.map (Subgroup.center Spin)
    (Subgroup.center Spin) FS (fun z hz => spin_frobenius_center FS hFS ⟨z,hz⟩)).comp
      eAdj.symm.toMonoidHom)

theorem adjointFrobenius_representative (a : Spin) :
    adjointFrobenius eAdj FS hFS (adjointProjection eAdj a) =
      adjointProjection eAdj (FS a) := by
  change eAdj (QuotientGroup.map (Subgroup.center Spin) (Subgroup.center Spin) FS
    (fun z hz => spin_frobenius_center FS hFS ⟨z,hz⟩)
    (eAdj.symm (eAdj (QuotientGroup.mk' (Subgroup.center Spin) a)))) =
      eAdj (QuotientGroup.mk' (Subgroup.center Spin) (FS a))
  rw [eAdj.symm_apply_apply]
  rfl

include hterminal in
theorem antidiagonal_frobenius_stable :
    diagonalKernel (terminalCentreMap alpha beta) ≤
      (diagonalKernel (terminalCentreMap alpha beta)).comap (FS.prodMap FT) := by
  rintro _ ⟨z,rfl⟩
  refine ⟨centerFrobenius FS hFS z, ?_⟩
  apply Prod.ext
  · rfl
  · change (terminalCentreMap alpha beta (centerFrobenius FS hFS z))⁻¹ =
      FT ((terminalCentreMap alpha beta z)⁻¹)
    rw [map_inv, hterminal]

def regularFrobenius : RegularAmbient alpha beta →* RegularAmbient alpha beta :=
  QuotientGroup.map _ _ (FS.prodMap FT)
    (antidiagonal_frobenius_stable alpha beta FS hFS FT hterminal)

theorem regularFrobenius_representative (a : Spin) (t : AlgebraicTorus K) :
    regularFrobenius alpha beta FS hFS FT hterminal
      (QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta)) (a,t)) =
    QuotientGroup.mk' (diagonalKernel (terminalCentreMap alpha beta)) (FS a,FT t) := rfl

theorem regularFrobenius_projection (r : RegularAmbient alpha beta) :
    adjointFrobenius eAdj FS hFS (regularProjection alpha beta eAdj r) =
      regularProjection alpha beta eAdj
        (regularFrobenius alpha beta FS hFS FT hterminal r) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := QuotientGroup.mk'_surjective
    (diagonalKernel (terminalCentreMap alpha beta)) r
  rw [regularFrobenius_representative, regularProjection_representative,
    regularProjection_representative, adjointFrobenius_representative]

theorem regularFrobenius_spin (a : Spin) :
    regularFrobenius alpha beta FS hFS FT hterminal
      (spin (terminalCentreMap alpha beta) a) =
      spin (terminalCentreMap alpha beta) (FS a) := by
  change QuotientGroup.mk' _ (FS a,FT 1) = QuotientGroup.mk' _ (FS a,1)
  rw [map_one]

def fixedCentralizerMap {H : Type u} [Group H] (F : H →* H)
    (a : H) (ha : F a = a) :
    Subgroup.centralizer ({a} : Set H) →* Subgroup.centralizer ({a} : Set H) where
  toFun c := ⟨F c.val, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul, ha] using congrArg F
      (Subgroup.mem_centralizer_singleton_iff.mp c.property)⟩
  map_one' := Subtype.ext (map_one F)
  map_mul' a b := Subtype.ext (map_mul F a.val b.val)

variable (uSpin : Spin) (huSpin : FS uSpin = uSpin)

def regularCentralizerFrobenius :
    RegularCentralizer alpha beta uSpin →* RegularCentralizer alpha beta uSpin :=
  fixedCentralizerMap (regularFrobenius alpha beta FS hFS FT hterminal)
    (spin (terminalCentreMap alpha beta) uSpin) (by
      rw [regularFrobenius_spin, huSpin])

def adjointCentralizerFrobenius (u : P) (hu : adjointProjection eAdj uSpin = u) :
    Subgroup.centralizer ({u} : Set P) →* Subgroup.centralizer ({u} : Set P) :=
  fixedCentralizerMap (adjointFrobenius eAdj FS hFS) u (by
    rw [← hu, adjointFrobenius_representative, huSpin])

theorem regularCentralizerFrobenius_projection (u : P)
    (hu : adjointProjection eAdj uSpin = u)
    (r : RegularCentralizer alpha beta uSpin) :
    adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin u hu
      (regularCentralizerMap alpha beta eAdj uSpin u hu r) =
    regularCentralizerMap alpha beta eAdj uSpin u hu
      (regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin r) := by
  apply Subtype.ext
  exact regularFrobenius_projection alpha beta eAdj FS hFS FT hterminal r.val

end Quotients

open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedProjectiveCentralizerR67 OddDOriginalRepeatedReductionFrobeniusR67
open AllCharacteristicCayleyR2
section Original
variable [IsAlgClosed K]
variable {s t : ℕ} (lengths : SignIndex s t → ℕ)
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
variable (spinGeometry : A.Geometry Spin) (ambientSOGeometry : A.Geometry ↥(naturalSO J 0))
variable (adjointGeometry : A.Geometry (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (piSO : Spin →* naturalSO J 0) (uSpin : Spin)
variable (coverLaw : PublishedCentralCoverLaw A P)
variable (S : OriginalSpinInput lengths J X B reduce embed L bits D h2 hodd uSO A P Spin spinGeometry ambientSOGeometry adjointGeometry piSO uSpin)
variable (alpha beta : Subgroup.center Spin →* Kˣ)
variable (eAdj : Spin ⧸ Subgroup.center Spin ≃* (ProjectiveAmbient J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd)))
variable (hAdj : ∀ a : Spin, eAdj (QuotientGroup.mk' (Subgroup.center Spin) a) =
  ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (piSO a))


variable (sigma : K →+* K)
variable (FC : orthogonalCentralizer J X →* orthogonalCentralizer J X)
variable (U : RadicalLanguage A)
variable (ambientGeometry : A.Geometry (orthogonalCentralizer J X))
variable (M : OriginalRationalTensorInput lengths J X B reduce sigma FC A U ambientGeometry)
variable (FS : Spin →* Spin) (hFS : Function.Surjective FS)
variable (huSpin : FS uSpin = uSpin)
variable (hpi : ∀ a : Spin, (piSO (FS a)).val.val.val =
  ((piSO a).val.val.val).map sigma)
variable (FT : AlgebraicTorus K →* AlgebraicTorus K)
variable (hterminal : ∀ z, FT (terminalCentreMap alpha beta z) =
  terminalCentreMap alpha beta (centerFrobenius FS hFS z))

include S hAdj M hpi in
/-- The natural-to-adjoint square is derived on the SAME actual matrices.
The cover lift is only a geometric point, not asserted rational or centralizing. -/
theorem original_natural_frobenius_square (x : naturalSO J X) :
    (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) ((matrixFrobeniusSO J X sigma FC M.field_matrix) x) := by
  obtain ⟨a,ha⟩ := S.spin_to_SO_onto (naturalToAmbient J X x)
  apply Subtype.ext
  change adjointFrobenius eAdj FS hFS
    (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (naturalToAmbient J X x)) =
    ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (naturalToAmbient J X ((matrixFrobeniusSO J X sigma FC M.field_matrix) x))
  have hproj (b : Spin) : adjointProjection eAdj b =
      ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) (piSO b) := hAdj b
  rw [← ha, ← hproj a, adjointFrobenius_representative, hproj (FS a)]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (piSO (FS a)).val.val.val = (FC x.val).val.val
  rw [hpi, ha]
  exact (M.field_matrix x.val).symm

include S hAdj in
/-- The regular-to-adjoint square is the literal quotient representative square. -/
theorem original_regular_frobenius_square (r : RegularCentralizer alpha beta uSpin) :
    (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r) = (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) ((regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) r) := by
  exact regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal
    uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj) r

include S hAdj M hpi hterminal in
/-- Both required original squares with constructed quotient Frobenius maps.
No FAdj/FReg or final square is a supplied original input. -/
theorem original_quotient_frobenius_squares :
    (∀ x : naturalSO J X, (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) ((projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) x) = (projectiveCentralizerMap J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) h2 uSO hu hX) ((matrixFrobeniusSO J X sigma FC M.field_matrix) x)) ∧
    (∀ r : RegularCentralizer alpha beta uSpin, (adjointCentralizerFrobenius eAdj FS hFS uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj)) ((originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) r) = (originalRegularCentralizerMap lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S alpha beta eAdj hAdj) ((regularCentralizerFrobenius alpha beta FS hFS FT hterminal uSpin huSpin) r)) := by
  constructor
  · intro x
    exact original_natural_frobenius_square lengths J X B reduce embed L bits D h2 hodd uSO hu hX A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj sigma FC U ambientGeometry M FS hFS huSpin hpi x
  · intro r
    exact regularCentralizerFrobenius_projection alpha beta eAdj FS hFS FT hterminal
      uSpin huSpin (ambientProjection J X (negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd) uSO) (original_adjoint_unipotent_square lengths J X B reduce embed L bits D h2 hodd uSO A P spinGeometry ambientSOGeometry adjointGeometry piSO uSpin S eAdj hAdj) r

end Original
end Feit.OddDOriginalRepeatedQuotientFrobeniusR67
