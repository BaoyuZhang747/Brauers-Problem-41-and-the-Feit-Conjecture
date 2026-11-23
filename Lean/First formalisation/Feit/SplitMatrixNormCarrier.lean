import Feit.MatrixNormCarrier
import Feit.SwappedFiniteFieldCarrier

/-! The finite-field norm carrier inside an actual determinant-one diagonal
matrix torus. Its cyclic action has the literal swapped-power coordinate law.
This does not identify that action with a Lie-group field automorphism. -/

noncomputable section
namespace Feit.SplitMatrixNormCarrier
open Matrix

variable {E : Type*} [Field E]

def diagonalUnit (z : Eˣ × Eˣ) : Matrix.GeneralLinearGroup (Fin 2) E where
  val := diagonal ![(z.1 : E), (z.2 : E)]
  inv := diagonal ![((z.1⁻¹ : Eˣ) : E), ((z.2⁻¹ : Eˣ) : E)]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def diagonalHom : Eˣ × Eˣ →* Matrix.GeneralLinearGroup (Fin 2) E where
  toFun := diagonalUnit
  map_one' := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalUnit]
  map_mul' x y := by
    apply Units.ext
    change diagonal ![((x.1 * y.1 : Eˣ) : E), ((x.2 * y.2 : Eˣ) : E)] =
      diagonal ![(x.1 : E), (x.2 : E)] * diagonal ![(y.1 : E), (y.2 : E)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem diagonal_injective : Function.Injective (diagonalHom (E := E)) := by
  intro x y h
  have hx := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) E => (A : Matrix (Fin 2) (Fin 2) E) 0 0) h
  have hy := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) E => (A : Matrix (Fin 2) (Fin 2) E) 1 1) h
  exact Prod.ext (Units.ext hx) (Units.ext hy)

def embedding : Eˣ × Eˣ →* SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) E :=
  MatrixNormCarrier.torus.comp diagonalHom

theorem embedding_injective : Function.Injective (embedding (E := E)) := by
  intro x y h
  have he := MatrixNormCarrier.carrier_injective h
  exact diagonal_injective (congrArg Prod.fst he)

abbrev Torus := (embedding (E := E)).range

def coordinates : Eˣ × Eˣ ≃* Torus (E := E) :=
  MulEquiv.ofBijective embedding.rangeRestrict
    ⟨fun _ _ h => embedding_injective (congrArg Subtype.val h), embedding.rangeRestrict_surjective⟩

theorem coordinates_matrix (z : Eˣ × Eˣ) :
    (((coordinates z : Torus (E := E)) : SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) E) :
      Matrix (MatrixNormCarrier.Index (Fin 2)) (MatrixNormCarrier.Index (Fin 2)) E) =
      fromBlocks (fromBlocks (diagonal ![(z.1 : E), (z.2 : E)]) 0 0
        (diagonal (fun _ : Fin 1 => ((z.1 * z.2 : Eˣ)⁻¹ : Eˣ)))) 0 0 1 := by
  change fromBlocks (fromBlocks _ 0 0 (diagonal (fun _ : Fin 1 => _))) 0 0
      (fromBlocks (!![1, (0 : E); 0, 1]) 0 0 (1 : Matrix (Fin 3) (Fin 3) E)) = _
  have hdiag : (diagonalHom z : Matrix (Fin 2) (Fin 2) E) =
      diagonal ![(z.1 : E), (z.2 : E)] := rfl
  have hId : (!![1, (0 : E); 0, 1] : Matrix (Fin 2) (Fin 2) E) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp [Matrix.GeneralLinearGroup.val_det_apply, hdiag, hId, det_diagonal,
    Fin.prod_univ_two]

variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Finite E]
  (p : ℕ) (hcard : Nat.card K = p ^ 2)

def matrixAction : Multiplicative (ZMod (SwappedFiniteFieldCarrier.period K E)) →*
    MulAut (Torus (E := E)) :=
  (MulAut.congr (coordinates (E := E))).toMonoidHom.comp
    (SwappedFiniteFieldCarrier.cyclicAction K E p hcard)

abbrev Extension := Torus (E := E) ⋊[matrixAction K E p hcard]
  Multiplicative (ZMod (SwappedFiniteFieldCarrier.period K E))

def extensionEquiv : SwappedFiniteFieldCarrier.Extension K E p hcard ≃*
    Extension K E p hcard :=
  SemidirectProduct.congr coordinates (MulEquiv.refl _)
    (by intro q; ext z; simp [matrixAction])

theorem generator_action (z : Eˣ × Eˣ) :
    matrixAction K E p hcard (Multiplicative.ofAdd 1) (coordinates z) =
      coordinates (z.2 ^ p, z.1 ^ p) := by
  simp only [matrixAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [SwappedFiniteFieldCarrier.action_generator]
  rfl

/-- Every base-field unit has an actual matrix-torus norm lift, and all
base-field points commute with it in the cyclic semidirect group. -/
theorem exists_lift (a : Kˣ) :
    ∃ h : Extension K E p hcard,
      h.right = Multiplicative.ofAdd (1 : ZMod (SwappedFiniteFieldCarrier.period K E)) ∧
      h ^ SwappedFiniteFieldCarrier.period K E = SemidirectProduct.inl
        (coordinates (SwappedFiniteFieldCarrier.basePair K E p a)) ∧
      ∀ b : Kˣ, Commute h (SemidirectProduct.inl
        (coordinates (SwappedFiniteFieldCarrier.basePair K E p b))) := by
  obtain ⟨h, hr, hp, hc⟩ := SwappedFiniteFieldCarrier.exists_lift K E p hcard a
  refine ⟨extensionEquiv K E p hcard h, hr, ?_, ?_⟩
  · rw [← map_pow, hp]
    rfl
  · intro b
    exact (hc b).map (extensionEquiv K E p hcard).toMonoidHom

end Feit.SplitMatrixNormCarrier
