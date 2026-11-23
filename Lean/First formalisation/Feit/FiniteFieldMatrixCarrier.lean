import Feit.MatrixNormCarrier
import Feit.FiniteFieldNormLine

/-! Concrete eight-coordinate finite-field matrices for the torus/unipotent
step of e7_carriers.tex. The root-system embedding into E7 is separate. -/

noncomputable section
namespace Feit.FiniteFieldMatrixCarrier
open Matrix

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]
  [Fintype ι] [DecidableEq ι]

def regular (b : Module.Basis ι F L) : Lˣ →* Matrix.GeneralLinearGroup ι F :=
  Units.map (Algebra.leftMulMatrix b).toMonoidHom

theorem regular_injective (b : Module.Basis ι F L) : Function.Injective (regular b) := by
  intro a c h
  apply Units.ext
  apply Algebra.leftMulMatrix_injective b
  exact congrArg (fun A : Matrix.GeneralLinearGroup ι F => (A : Matrix ι ι F)) h

theorem regular_det (b : Module.Basis ι F L) (a : Lˣ) :
    (Matrix.GeneralLinearGroup.det (regular b a) : F) = Algebra.norm F (a : L) :=
  (Algebra.norm_eq_matrix_det b (a : L)).symm

def embedding (b : Module.Basis ι F L) : Lˣ × Multiplicative F →*
    SpecialLinearGroup (MatrixNormCarrier.Index ι) F :=
  MatrixNormCarrier.carrier.comp ((regular b).prodMap (MonoidHom.id _))

theorem embedding_injective (b : Module.Basis ι F L) : Function.Injective (embedding b) := by
  intro x y h
  have he := MatrixNormCarrier.carrier_injective h
  have hs : x.2 = y.2 := congrArg (fun z : Matrix.GeneralLinearGroup ι F × Multiplicative F => z.2) he
  exact Prod.ext (regular_injective b (congrArg Prod.fst he)) hs

theorem embedding_scalar (b : Module.Basis ι F L) (x : Lˣ × Multiplicative F) (c : F)
    (h : (embedding b x : Matrix (MatrixNormCarrier.Index ι) (MatrixNormCarrier.Index ι) F) = c • 1) :
    c = 1 ∧ x = 1 := by
  obtain ⟨hc, hx⟩ := MatrixNormCarrier.carrier_scalar (regular b x.1, x.2) c h
  have hs : x.2 = 1 := congrArg (fun z : Matrix.GeneralLinearGroup ι F × Multiplicative F => z.2) hx
  refine ⟨hc, Prod.ext ?_ hs⟩
  apply regular_injective b
  simpa only [Prod.fst_one, map_one] using congrArg Prod.fst hx

def torus (b : Module.Basis ι F L) (d : Lˣ) :
    SpecialLinearGroup (MatrixNormCarrier.Index ι) F := embedding b (d, 1)

def unipotent (b : Module.Basis ι F L) :
    SpecialLinearGroup (MatrixNormCarrier.Index ι) F := embedding b (1, Multiplicative.ofAdd 1)

theorem torus_order (b : Module.Basis ι F L) (d : Lˣ) :
    orderOf (torus b d) = orderOf d := by
  rw [torus, orderOf_injective (embedding b) (embedding_injective b)]
  simp [Prod.orderOf]

theorem unipotent_order (b : Module.Basis ι F L) (p : ℕ) [CharP F p] :
    orderOf (unipotent b) = p := by
  rw [unipotent, orderOf_injective (embedding b) (embedding_injective b)]
  simpa [Prod.orderOf] using CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p)

theorem commute (b : Module.Basis ι F L) (d : Lˣ) : Commute (torus b d) (unipotent b) :=
  (show Commute (d, (1 : Multiplicative F)) (1, Multiplicative.ofAdd 1) by
    apply Prod.ext <;> simp).map (embedding b)

theorem scalar_powers (b : Module.Basis ι F L) (d : Lˣ) (r s : ℕ) (c : F)
    (h : ((torus b d ^ r * unipotent b ^ s : SpecialLinearGroup (MatrixNormCarrier.Index ι) F) :
      Matrix (MatrixNormCarrier.Index ι) (MatrixNormCarrier.Index ι) F) = c • 1) :
    c = 1 ∧ orderOf d ∣ r ∧ addOrderOf (1 : F) ∣ s := by
  have he : embedding b (d ^ r, (Multiplicative.ofAdd (1 : F)) ^ s) =
      torus b d ^ r * unipotent b ^ s := by
    calc
      _ = embedding b ((d, 1) ^ r * (1, Multiplicative.ofAdd (1 : F)) ^ s) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_mul, map_pow, map_pow]; rfl
  have hm : (embedding b (d ^ r, (Multiplicative.ofAdd (1 : F)) ^ s) :
      Matrix (MatrixNormCarrier.Index ι) (MatrixNormCarrier.Index ι) F) = c • 1 := by rw [he]; exact h
  obtain ⟨hc, hx⟩ := embedding_scalar b _ c hm
  refine ⟨hc, orderOf_dvd_of_pow_eq_one (congrArg Prod.fst hx), ?_⟩
  exact orderOf_dvd_of_pow_eq_one (congrArg Prod.snd hx)

section Finite
variable [Finite F] [Finite L]

theorem quadratic_finrank (p : ℕ) (hp : p.Prime)
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) : Module.finrank F L = 2 := by
  apply Nat.pow_right_injective hp.two_le
  change p ^ Module.finrank F L = p ^ 2
  rw [← hF, ← Module.natCard_eq_pow_finrank (K := F), hL, hF]

def quadraticBasis (p : ℕ) (hp : p.Prime)
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) : Module.Basis (Fin 2) F L :=
  Module.finBasisOfFinrankEq F L (quadratic_finrank p hp hF hL)

theorem index_card : Fintype.card (MatrixNormCarrier.Index (Fin 2)) = 8 := by decide

/-- The concrete matrices have the prescribed orders, commute, and their
product has trivial intersection with the entire scalar matrix group. -/
theorem exists_carrier (p : ℕ) (hp : p.Prime) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2)
    (B : ℕ) (hB : B ∣ p ^ 2 - 1) :
    ∃ D U : SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) F,
      orderOf D = B ∧ orderOf U = p ∧ Commute D U ∧
      ∀ r s : ℕ, ∀ c : F,
        ((D ^ r * U ^ s : SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) F) :
          Matrix (MatrixNormCarrier.Index (Fin 2)) (MatrixNormCarrier.Index (Fin 2)) F) = c • 1 →
        c = 1 ∧ B ∣ r ∧ p ∣ s := by
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order L (by simpa only [hL] using hB)
  let b := quadraticBasis p hp hF hL
  refine ⟨torus b d, unipotent b, (torus_order b d).trans hd,
    unipotent_order b p, commute b d, ?_⟩
  intro r s c h
  have he := scalar_powers b d r s c h
  rw [hd, CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p)] at he
  exact he

end Finite
end Feit.FiniteFieldMatrixCarrier
