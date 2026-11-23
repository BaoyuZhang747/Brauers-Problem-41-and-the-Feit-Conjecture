import Feit.CenteredUnitaryCorrectedGroupsR3

/-! The actual inverse-transpose graph map on signed finite unitary groups.
The Gram equation relates graph to quadratic coefficient Frobenius. An
explicit conjugator made from the existing form and norm-lift correction
returns the graph-transformed datum to the original one. No full automorphism
generation theorem or determinant-one assertion about the conjugator is made. -/

noncomputable section
namespace Feit.CenteredUnitaryGraphGroupsR3
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open CenteredUnitaryCorrectedGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredUnitaryCoefficientGroupsR3 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryTransvectionsR3 QuadraticFiniteFieldTraceOneR2
open CenteredUnitaryDatumCorrectionR3 GradedMatrixDatumActionR3
open CenteredJordanSumR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem coefficients_inverseTranspose (τ : K ≃+* K) (u : (SourceMatrix K lengths)ˣ) :
    unitsEquiv K lengths τ (MatrixGraphFrobeniusR3.inverseTranspose u) =
      MatrixGraphFrobeniusR3.inverseTranspose (unitsEquiv K lengths τ u) := by
  apply Units.ext
  rfl

theorem coefficients_sigma_twice (u : (SourceMatrix K lengths)ˣ) :
    unitsEquiv K lengths (sigma F K hquad).toRingEquiv
      (unitsEquiv K lengths (sigma F K hquad).toRingEquiv u) = u := by
  apply Units.ext
  ext i j
  exact sigma_involutive F K hquad (u.val i j)

/-- This identity is derived from the actual unitary equation. It records
the field/graph relation on the actual finite unitary group. -/
theorem coefficient_sigma_eq_graph (u : (SourceMatrix K lengths)ˣ)
    (hu : u ∈ unitarySubgroup F K hquad lengths) :
    unitsEquiv K lengths (sigma F K hquad).toRingEquiv u =
      (unitsEquiv K lengths (sigma F K hquad).toRingEquiv
        (hermitianUnit F K hquad lengths))⁻¹ *
      MatrixGraphFrobeniusR3.inverseTranspose u *
        unitsEquiv K lengths (sigma F K hquad).toRingEquiv
          (hermitianUnit F K hquad lengths) := by
  have hgram := (isHUnitary_iff_gram F K hquad lengths u.val u.isUnit).mp
    ((mem_unitarySubgroup F K hquad lengths u).mp hu)
  have hf := (MatrixGraphFrobeniusR3.twisted_fixed_iff_gram
    (sigma F K hquad).toRingEquiv (hermitianUnit F K hquad lengths) u).mpr hgram
  rw [MatrixGraphFrobeniusR3.twisted_apply] at hf
  have he := congrArg (unitsEquiv K lengths (sigma F K hquad).toRingEquiv) hf
  change unitsEquiv K lengths (sigma F K hquad).toRingEquiv
    ((hermitianUnit F K hquad lengths)⁻¹ *
      MatrixGraphFrobeniusR3.inverseTranspose
        (unitsEquiv K lengths (sigma F K hquad).toRingEquiv u) *
      hermitianUnit F K hquad lengths) = _ at he
  rw [map_mul, map_mul, map_inv, coefficients_inverseTranspose,
    coefficients_sigma_twice] at he
  exact he.symm

/-- The actual conjugator T sigma(H)^-1 = T H^(-t). -/
def graphConjugator : (SourceMatrix K lengths)ˣ :=
  scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv *
    (unitsEquiv K lengths (sigma F K hquad).toRingEquiv
      (hermitianUnit F K hquad lengths))⁻¹

theorem graphConjugator_val :
    (graphConjugator F K hquad lengths).val =
      (scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv).val *
        (hermitianUnit F K hquad lengths).inv.transpose := by
  change _ * ((hermitianUnit F K hquad lengths).inv.map (sigma F K hquad)) = _
  congr 1
  have hh : unitsEquiv K lengths (sigma F K hquad).toRingEquiv
      (hermitianUnit F K hquad lengths) =
        (MatrixGraphFrobeniusR3.inverseTranspose (hermitianUnit F K hquad lengths))⁻¹ := by
    apply Units.ext
    change (CenteredStringHermitianR2.hermitianForm F K hquad lengths).map
      (sigma F K hquad) = (CenteredStringHermitianR2.hermitianForm F K hquad lengths).transpose
    have h := CenteredStringHermitianR2.hermitianForm_hermitian F K hquad lengths
    simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose h
  exact congrArg Units.inv hh

def graphUnits : MulAut (SourceMatrix K lengths)ˣ :=
  MatrixGraphFrobeniusR3.inverseTranspose.trans (MulAut.conj (graphConjugator F K hquad lengths))

@[simp] theorem graphUnits_apply (u : (SourceMatrix K lengths)ˣ) :
    graphUnits F K hquad lengths u = graphConjugator F K hquad lengths *
      MatrixGraphFrobeniusR3.inverseTranspose u * (graphConjugator F K hquad lengths)⁻¹ := rfl

theorem graph_eq_corrected (u : (SourceMatrix K lengths)ˣ)
    (hu : u ∈ unitarySubgroup F K hquad lengths) :
    graphUnits F K hquad lengths u =
      correctedUnits F K hquad lengths (sigma F K hquad).toRingEquiv u := by
  change graphConjugator F K hquad lengths * MatrixGraphFrobeniusR3.inverseTranspose u *
    (graphConjugator F K hquad lengths)⁻¹ =
      scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv *
        unitsEquiv K lengths (sigma F K hquad).toRingEquiv u *
          (scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv)⁻¹
  rw [coefficient_sigma_eq_graph F K hquad lengths u hu, graphConjugator]
  group

def graphUnitary : MulAut (unitarySubgroup F K hquad lengths) :=
  correctedUnitary F K hquad lengths (sigma F K hquad).toRingEquiv

@[simp] theorem graphUnitary_val (u : unitarySubgroup F K hquad lengths) :
    (graphUnitary F K hquad lengths u).val = graphUnits F K hquad lengths u.val :=
  (graph_eq_corrected F K hquad lengths u.val u.property).symm

theorem graph_mem_unitary_iff (u : (SourceMatrix K lengths)ˣ) :
    graphUnits F K hquad lengths u ∈ unitarySubgroup F K hquad lengths ↔
      u ∈ unitarySubgroup F K hquad lengths := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := (graphUnitary F K hquad lengths).surjective ⟨_, hu⟩
    have he := congrArg Subtype.val hv
    rw [graphUnitary_val] at he
    exact (graphUnits F K hquad lengths).injective he ▸ v.property
  · intro hu
    rw [graph_eq_corrected F K hquad lengths u hu]
    exact (corrected_mem_unitary_iff F K hquad lengths (sigma F K hquad).toRingEquiv u).mpr hu

def graphSpecialUnitary : MulAut (specialUnitarySubgroup F K hquad lengths) :=
  correctedSpecialUnitary F K hquad lengths (sigma F K hquad).toRingEquiv

@[simp] theorem graphSpecialUnitary_val (u : specialUnitarySubgroup F K hquad lengths) :
    (graphSpecialUnitary F K hquad lengths u).val = graphUnits F K hquad lengths u.val :=
  (graph_eq_corrected F K hquad lengths u.val u.property.1).symm

def graphFiltration (a : ℤ) (ha : 0 < a) : MulAut (unitaryFiltration F K hquad lengths a ha) :=
  correctedFiltration F K hquad lengths (sigma F K hquad).toRingEquiv a ha

@[simp] theorem graphFiltration_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (graphFiltration F K hquad lengths a ha u).val = graphUnits F K hquad lengths u.val :=
  (graph_eq_corrected F K hquad lengths u.val u.property.1).symm

theorem graph_mem_filtration_iff (a : ℤ) (ha : 0 < a) (u : (SourceMatrix K lengths)ˣ) :
    graphUnits F K hquad lengths u ∈ unitaryFiltration F K hquad lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths a ha := by
  constructor
  · intro hu
    have hgu := (graph_mem_unitary_iff F K hquad lengths u).mp hu.1
    rw [graph_eq_corrected F K hquad lengths u hgu] at hu
    exact (corrected_mem_filtration_iff F K hquad lengths (sigma F K hquad).toRingEquiv a ha u).mp hu
  · intro hu
    rw [graph_eq_corrected F K hquad lengths u hu.1]
    exact (corrected_mem_filtration_iff F K hquad lengths (sigma F K hquad).toRingEquiv a ha u).mpr hu

theorem scale_fixes_sourceDatum :
    scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv • sourceDatum K lengths =
      sourceDatum K lengths := by
  apply (mem_stabilizer_datum_iff K (Index lengths) (weights lengths) (shiftOperator lengths K)
    (scaleUnit F K hquad lengths (sigma F K hquad).toRingEquiv)).mpr
  refine ⟨?_, scaleUnit_commutes_shift F K hquad lengths _⟩
  change CenteredBlockScalarCentralizerR3.blockScalar lengths
    (fun s => (SignedHermitianCoefficientRatiosR3.lengthScale F K hquad
      (sigma F K hquad).toRingEquiv (lengths s) : K)) ∈ _
  exact CenteredBlockScalarCentralizerR3.blockScalar_mem_grade lengths _

/-- The same actual graph conjugator corrects the original graded datum. -/
theorem graph_corrects_sourceDatum :
    graphConjugator F K hquad lengths •
      GradedMatrixDatumGraphR3.graph (sourceDatum K lengths) = sourceDatum K lengths := by
  have h := twisted_sourceDatum F K hquad lengths (sigma F K hquad).toRingHom (RingEquiv.refl K)
  change (unitsEquiv K lengths (sigma F K hquad).toRingEquiv
    (hermitianUnit F K hquad lengths))⁻¹ •
      GradedMatrixDatumGraphR3.graph (sourceDatum K lengths) = sourceDatum K lengths at h
  rw [graphConjugator, mul_smul, h, scale_fixes_sourceDatum]

end Feit.CenteredUnitaryGraphGroupsR3
