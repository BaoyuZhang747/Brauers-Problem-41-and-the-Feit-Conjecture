import Feit.ProjectiveTensorEquivalence

/-!
# Coefficient-field fixedness of actual projective tensor characters

Coefficient automorphisms act in the original field K. A ring homomorphism
K →+* ℂ then embeds the resulting matrices. No extension to an automorphism
of ℂ is assumed. This is the algebraic fixedness step, separate from proving
existence of the matched pair or a full Clifford parametrisation.
-/

namespace Feit.MatchedTensorFixedness

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners Feit.ProjectiveTensor
open Feit.ProjectiveTensorEquivalence
open scoped Kronecker

variable {K L G : Type*} [Field K] [Field L] [Monoid G]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def unitMap (τ : K →+* L) : Kˣ →* Lˣ := Units.map τ.toMonoidHom

def matrixUnitMap (τ : K →+* L) : (Matrix ι ι K)ˣ →* (Matrix ι ι L)ˣ :=
  Units.map τ.mapMatrix.toMonoidHom

@[simp] theorem coe_unitMap (τ : K →+* L) (a : Kˣ) :
    (unitMap τ a : L) = τ (a : K) := rfl

@[simp] theorem coe_matrixUnitMap (τ : K →+* L) (A : (Matrix ι ι K)ˣ) :
    (matrixUnitMap τ A : Matrix ι ι L) = (A : Matrix ι ι K).map τ := rfl

/-- Scalar factors transport through an actual coefficient-field homomorphism. -/
theorem matrixFactor_map (τ : K →+* L) (f : G → G → Kˣ)
    (P : G → Matrix ι ι K) (hP : HasMatrixFactor f P) :
    HasMatrixFactor (fun g h => unitMap τ (f g h)) (fun g => (P g).map τ) := by
  intro g h
  have he := congrArg τ.mapMatrix (hP g h)
  simp only [map_mul, RingHom.mapMatrix_apply] at he
  rw [Matrix.map_smul' τ _ _ (map_mul τ)] at he
  exact he

theorem inverse_matrixFactor_map (τ : K →+* L) (f : G → G → Kˣ)
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) :
    HasMatrixFactor (fun g h => (unitMap τ (f g h))⁻¹)
      (fun g => (matrixUnitMap τ (B g) : Matrix κ κ L)) := by
  simpa only [map_inv, coe_matrixUnitMap] using
    matrixFactor_map τ (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)) hB

/-- The actual tensor representation after mapping its coefficients. -/
noncomputable def mappedTensorRepresentation
    (τ : K →+* L) (f : G → G → Kˣ)
    (P : G → (Matrix ι ι K)ˣ) (B : G → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) :
    Representation L G ((ι × κ) → L) :=
  tensorRepresentationOfUnits (fun g h => unitMap τ (f g h))
    (fun g => matrixUnitMap τ (P g)) (fun g => matrixUnitMap τ (B g))
    (matrixFactor_map τ f (fun g => (P g : Matrix ι ι K)) hP)
    (inverse_matrixFactor_map τ f B hB)

theorem mappedTensorRepresentation_character
    (τ : K →+* L) (f : G → G → Kˣ)
    (P : G → (Matrix ι ι K)ˣ) (B : G → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)))
    (g : G) :
    (mappedTensorRepresentation τ f P B hP hB).character g =
      τ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K)) := by
  change LinearMap.trace L _ (Matrix.toLin' ((P g : Matrix ι ι K).map τ
    ⊗ₖ (B g : Matrix κ κ K).map τ)) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_kronecker]
  simp only [← AddMonoidHom.map_trace, ← map_mul]

/-- A nonzero scalar acts by an actual unit matrix. -/
def scalarMatrixUnit (a : Kˣ) : (Matrix κ κ K)ˣ :=
  Units.map (algebraMap K (Matrix κ κ K)).toMonoidHom a

@[simp] theorem coe_scalarMatrixUnit (a : Kˣ) :
    (scalarMatrixUnit (κ := κ) a : Matrix κ κ K) = (a : K) • 1 :=
  Algebra.algebraMap_eq_smul_one (a : K)

/-- The literal unit-valued projective system `b B^σ`. -/
def twistedUnits (σ : K ≃+* K) (b : G → Kˣ) (B : G → (Matrix κ κ K)ˣ)
    (g : G) : (Matrix κ κ K)ˣ :=
  scalarMatrixUnit (b g) * matrixUnitMap σ.toRingHom (B g)

omit [Monoid G] in
@[simp] theorem coe_twistedUnits (σ : K ≃+* K) (b : G → Kˣ)
    (B : G → (Matrix κ κ K)ˣ) (g : G) :
    (twistedUnits σ b B g : Matrix κ κ K) = (b g : K) • (B g : Matrix κ κ K).map σ := by
  simp only [twistedUnits, Units.val_mul, coe_scalarMatrixUnit, coe_matrixUnitMap,
    Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- The inverse factor of `b B^σ` is derived from the actual upper return. -/
theorem twistedUnits_factor [Nonempty ι]
    (f : G → G → Kˣ) (b : G → Kˣ) (σ : K ≃+* K)
    (P : G → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T) (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) :
    HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (twistedUnits σ b B g : Matrix κ κ K)) := by
  intro g h
  simpa only [coe_twistedUnits, cochainTwist, coefficientTwist] using
    inverse_factor_preserved_of_coefficient_return f b σ P T hP hT
      (fun g => (B g : Matrix κ κ K)) hB g h

/-- The character of the transported tensor is the original tensor trace
acted on in K and then mapped to L. -/
theorem twisted_tensor_character [Nonempty ι]
    (τ : K →+* L) (f : G → G → Kˣ) (b : G → Kˣ) (σ : K ≃+* K)
    (P : G → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T) (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)))
    (g : G) :
    (mappedTensorRepresentation τ f P (twistedUnits σ b B) hP
      (twistedUnits_factor f b σ P T hP hT B hB)).character g =
      τ (σ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K))) := by
  rw [mappedTensorRepresentation_character, coe_twistedUnits, Matrix.trace_smul]
  have ht := trace_return_of_coefficient_return b σ P T hT g
  simp only [smul_eq_mul, ← AddMonoidHom.map_trace, map_mul, ht]
  ac_rfl

/-- A genuine linear equivalence intertwining two matrix operators preserves
their traces. This does not use character irreducibility. -/
theorem trace_eq_of_linear_intertwiner (A B : Matrix κ κ L)
    (u : (κ → L) ≃ₗ[L] (κ → L))
    (hu : u.toLinearMap.comp (Matrix.toLin' A) = (Matrix.toLin' B).comp u.toLinearMap) :
    Matrix.trace A = Matrix.trace B := by
  have hc : u.conj (Matrix.toLin' A) = Matrix.toLin' B := by
    rw [LinearEquiv.conj_apply, hu, LinearMap.comp_assoc, u.comp_symm, LinearMap.comp_id]
  have ht := LinearMap.trace_conj' (Matrix.toLin' A) u
  rw [hc, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq] at ht
  exact ht.symm

/-- The coefficient-field fixedness equivalence in `red:fixedness`.

All coefficient changes occur in K before mapping by τ. The original tensor
is assumed irreducible, while the transformed tensor's irreducibility is not
an input. The normal restriction and trivial multiplicity action are explicit
matrix facts. No injectivity of a character parametrisation is assumed.
-/
theorem fixed_trace_iff_twisted_multiplicity_equiv
    {H : Type*} [Group H] [Finite H] [Nonempty ι] {N : Type*} [Monoid N]
    (τ : K →+* ℂ) (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (j : N →* H) (f : H → H → Kˣ) (b : H → Kˣ) (σ : K ≃+* K)
    (P : H → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T) (B : H → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)))
    (hPN : ∀ n, (matrixUnitMap τ (P (j n)) : Matrix ι ι ℂ) =
      LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, B (j n) = 1) (hbN : ∀ n, b (j n) = 1)
    [Representation.IsIrreducible (mappedTensorRepresentation τ f P B hP hB)] :
    (∀ g, σ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K)) =
      Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K)) ↔
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ), ∀ g,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap τ (B g) : Matrix κ κ ℂ)) =
      (Matrix.toLin' (matrixUnitMap τ (twistedUnits σ b B g) : Matrix κ κ ℂ)).comp
        u.toLinearMap := by
  let C := twistedUnits σ b B
  have hC := twistedUnits_factor f b σ P T hP hT B hB
  have hCN : ∀ n, C (j n) = 1 := by
    intro n
    simp [C, twistedUnits, hbN n, hBN n, scalarMatrixUnit]
  constructor
  · intro hfix
    have hchar : (mappedTensorRepresentation τ f P B hP hB).character =
        (mappedTensorRepresentation τ f P C hP hC).character := by
      funext g
      rw [mappedTensorRepresentation_character]
      exact (congrArg τ (hfix g)).symm.trans
        (twisted_tensor_character τ f b σ P T hP hT B hB g).symm
    let : Representation.IsIrreducible
        (tensorRepresentationOfUnits (fun g h => unitMap τ (f g h))
          (fun g => matrixUnitMap τ (P g)) (fun g => matrixUnitMap τ (B g))
          (matrixFactor_map τ f (fun g => (P g : Matrix ι ι K)) hP)
          (inverse_matrixFactor_map τ f B hB)) := by
      change Representation.IsIrreducible (mappedTensorRepresentation τ f P B hP hB)
      infer_instance
    exact multiplicity_equiv_of_tensor_character_eq ρ j
      (fun g h => unitMap τ (f g h)) (fun g => matrixUnitMap τ (P g))
      (fun g => matrixUnitMap τ (B g)) (fun g => matrixUnitMap τ (C g))
      (matrixFactor_map τ f (fun g => (P g : Matrix ι ι K)) hP)
      (inverse_matrixFactor_map τ f B hB) (inverse_matrixFactor_map τ f C hC)
      hPN (by intro n; simp only [hBN n, map_one, Units.val_one])
      (by intro n; simp only [hCN n, map_one, Units.val_one]) hchar
  · rintro ⟨u, hu⟩ g
    have ht := trace_eq_of_linear_intertwiner
      (matrixUnitMap τ (B g) : Matrix κ κ ℂ)
      (matrixUnitMap τ (C g) : Matrix κ κ ℂ) u (hu g)
    apply τ.injective
    calc
      τ (σ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K))) =
          (mappedTensorRepresentation τ f P C hP hC).character g :=
        (twisted_tensor_character τ f b σ P T hP hT B hB g).symm
      _ = (mappedTensorRepresentation τ f P B hP hB).character g := by
        change LinearMap.trace ℂ _ (Matrix.toLin'
          ((matrixUnitMap τ (P g) : Matrix ι ι ℂ) ⊗ₖ (matrixUnitMap τ (C g) : Matrix κ κ ℂ))) =
          LinearMap.trace ℂ _ (Matrix.toLin'
          ((matrixUnitMap τ (P g) : Matrix ι ι ℂ) ⊗ₖ (matrixUnitMap τ (B g) : Matrix κ κ ℂ)))
        rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq,
          Matrix.trace_kronecker, Matrix.trace_kronecker, ht]
      _ = _ := mappedTensorRepresentation_character τ f P B hP hB g

/-- Surjective quotient pullback preserves exactly the same multiplicity
equivalences. Upper and lower tensor systems can therefore be compared on
their common quotient even when their acting groups are different. -/
theorem multiplicity_equiv_comap_iff {Q H : Type*}
    (τ : K →+* L) (π : H → Q) (hπ : Function.Surjective π)
    (B C : Q → (Matrix κ κ K)ˣ) :
    (∃ u : (κ → L) ≃ₗ[L] (κ → L), ∀ h,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap τ (B (π h)) : Matrix κ κ L)) =
      (Matrix.toLin' (matrixUnitMap τ (C (π h)) : Matrix κ κ L)).comp u.toLinearMap) ↔
    ∃ u : (κ → L) ≃ₗ[L] (κ → L), ∀ q,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap τ (B q) : Matrix κ κ L)) =
      (Matrix.toLin' (matrixUnitMap τ (C q) : Matrix κ κ L)).comp u.toLinearMap := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro q
    obtain ⟨h, rfl⟩ := hπ q
    exact hu h
  · rintro ⟨u, hu⟩
    exact ⟨u, fun h => hu (π h)⟩

end Feit.MatchedTensorFixedness
