import Feit.TypeAProjectiveCycleParameterR8
import Feit.MatrixSemilinearBaseChangeR8

/-! Forward charts for the ACTUAL inner-corrected matrix word. Every Y_i
is retained in C_(i+1)=Y_i*A_i(C_i). The wrap has its literal holonomy;
neither diagonal preservation nor trivial holonomy is asserted. The PGL
statements concern geometric field points. The elementary GL identity
also holds over arbitrary commutative rings, without invertible Frobenius.
No scheme-theoretic inverse-image torus or series recognition is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveInnerChartsR8
open Matrix TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open ProjectiveDiagonalCentralizerR6 TypeADiagonalTorusRepresentationR8
variable (I : Type*) [Fintype I] [DecidableEq I]

/-- This identity uses only the forward coefficient endomorphism. -/
theorem all_ring_conjugation (A : Type*) [CommRing A] (f : A→+*A)
    (b : Bool) (e : Equiv.Perm I) (Y C g : GeneralLinearGroup I A) :
    Y*MatrixSemilinearBaseChangeR8.frobenius I A f b e (C*g*C⁻¹)*Y⁻¹=
      (Y*MatrixSemilinearBaseChangeR8.frobenius I A f b e C)*
        MatrixSemilinearBaseChangeR8.frobenius I A f b e g*
          (Y*MatrixSemilinearBaseChangeR8.frobenius I A f b e C)⁻¹ := by
  rw [map_mul,map_mul,map_inv]
  group

variable (L : Type*) [Field L]

def step (e : Equiv.Perm I) (b : Bool) (f : L≃+*L)
    (Y : GeneralLinearGroup I L) : MulAut (ProjGenLinGroup I L) :=
  (ProjectiveMatrixFrobeniusR7.action I L e b f).trans
    (MulAut.conj (ProjGenLinGroup.mk Y))

def chart (C : GeneralLinearGroup I L) : ProjectiveDiagonal I Lˣ→*ProjGenLinGroup I L :=
  (MulAut.conj (ProjGenLinGroup.mk C)).toMonoidHom.comp (embedding I L)

theorem chart_injective (C : GeneralLinearGroup I L) : Function.Injective (chart I L C) :=
  (MulAut.conj (ProjGenLinGroup.mk C)).injective.comp (embedding_injective I L)

@[simp] theorem chart_mk (C : GeneralLinearGroup I L) (t : I→Lˣ) :
    chart I L C (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      ProjGenLinGroup.mk (C*diagonalUnit L I t*C⁻¹) := by
  change ProjGenLinGroup.mk C*embedding I L (QuotientGroup.mk' _ t)*
    (ProjGenLinGroup.mk C)⁻¹=_
  rw [embedding_mk,map_mul,map_mul,map_inv]

theorem step_chart (e : Equiv.Perm I) (b : Bool) (f : L≃+*L)
    (Y C : GeneralLinearGroup I L) (t : ProjectiveDiagonal I Lˣ) :
    step I L e b f Y (chart I L C t)=
      chart I L (Y*WeightCentralizerFrobeniusPowerR6.ambient I L e b f C)
        (quotientAction I L e (ScalarLabelOptionalFieldR7.unitAction L b f) t) := by
  change ProjGenLinGroup.mk Y*
    ProjectiveMatrixFrobeniusR7.action I L e b f
      (ProjGenLinGroup.mk C*embedding I L t*(ProjGenLinGroup.mk C)⁻¹)*
        (ProjGenLinGroup.mk Y)⁻¹=_
  rw [map_mul,map_mul,map_inv,ProjectiveMatrixFrobeniusR7.action_mk,action_embedding]
  change _=ProjGenLinGroup.mk (Y*WeightCentralizerFrobeniusPowerR6.ambient I L e b f C)*
    embedding I L (quotientAction I L e (ScalarLabelOptionalFieldR7.unitAction L b f) t)*
      (ProjGenLinGroup.mk (Y*WeightCentralizerFrobeniusPowerR6.ambient I L e b f C))⁻¹
  rw [map_mul]
  group

def steps (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) : ℕ→MulAut (ProjGenLinGroup I L) :=
  fun i=>step I L (e i) (b i) (f i) (Y i)

/-- The original C is retained at zero; every inner correction is retained. -/
def conjugators (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L) : ℕ→GeneralLinearGroup I L
  | 0 => C
  | i+1 => Y i*WeightCentralizerFrobeniusPowerR6.ambient I L (e i) (b i) (f i)
      (conjugators e b f Y C i)

theorem prefix_chart (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L)
    (i : ℕ) (t : ProjectiveDiagonal I Lˣ) :
    forwardAction I L (steps I L e b f Y) i (chart I L C t)=
      chart I L (conjugators I L e b f Y C i) (diagonalPrefix I L e b f i t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step I L (e i) (b i) (f i) (Y i)
      (forwardAction I L (steps I L e b f Y) i (chart I L C t))=_
    rw [ih,step_chart]
    rfl

theorem forward_semisimple (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L)
    (t : ProjectiveDiagonal I Lˣ) (r : ℕ) (i : Fin (r+1)) :
    ∃u : I→Lˣ,forwardTuple I L (steps I L e b f Y) r (chart I L C t) i=
      ProjGenLinGroup.mk (conjugators I L e b f Y C i.val*diagonalUnit L I u*
        (conjugators I L e b f Y C i.val)⁻¹) := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range
    (diagonalPrefix I L e b f i.val t)
  refine ⟨u,?_⟩
  change forwardAction I L (steps I L e b f Y) i.val (chart I L C t)=_
  rw [prefix_chart,←hu,chart_mk]

/-- This matrix is retained literally; it need not normalize the diagonal. -/
def holonomy (v : Equiv.Perm I) (c : Bool) (g : L≃+*L)
    (Z C Cr : GeneralLinearGroup I L) : GeneralLinearGroup I L :=
  C⁻¹*Z*WeightCentralizerFrobeniusPowerR6.ambient I L v c g Cr

theorem wrap_chart (v : Equiv.Perm I) (c : Bool) (g : L≃+*L)
    (Z C Cr : GeneralLinearGroup I L) (t : ProjectiveDiagonal I Lˣ) :
    step I L v c g Z (chart I L Cr t)=
      MulAut.conj (ProjGenLinGroup.mk C)
        (MulAut.conj (ProjGenLinGroup.mk (holonomy I L v c g Z C Cr))
          (embedding I L (quotientAction I L v (ScalarLabelOptionalFieldR7.unitAction L c g) t))) := by
  rw [step_chart]
  have hh : ProjGenLinGroup.mk (Z*WeightCentralizerFrobeniusPowerR6.ambient I L v c g Cr)=
      ProjGenLinGroup.mk C*ProjGenLinGroup.mk (holonomy I L v c g Z C Cr) := by
    rw [←map_mul]
    congr 1
    dsimp [holonomy]
    group
  change ProjGenLinGroup.mk (Z*WeightCentralizerFrobeniusPowerR6.ambient I L v c g Cr)*
    embedding I L (quotientAction I L v (ScalarLabelOptionalFieldR7.unitAction L c g) t)*
      (ProjGenLinGroup.mk (Z*WeightCentralizerFrobeniusPowerR6.ambient I L v c g Cr))⁻¹=_
  rw [hh]
  change _=ProjGenLinGroup.mk C*(ProjGenLinGroup.mk (holonomy I L v c g Z C Cr)*
    embedding I L (quotientAction I L v (ScalarLabelOptionalFieldR7.unitAction L c g) t)*
      (ProjGenLinGroup.mk (holonomy I L v c g Z C Cr))⁻¹)*(ProjGenLinGroup.mk C)⁻¹
  group

theorem return_chart (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L)
    (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (Z : GeneralLinearGroup I L)
    (r : ℕ) (t : ProjectiveDiagonal I Lˣ) :
    returnAction I L (steps I L e b f Y) (step I L v c g Z) r (chart I L C t)=
      MulAut.conj (ProjGenLinGroup.mk C)
        (MulAut.conj (ProjGenLinGroup.mk
          (holonomy I L v c g Z C (conjugators I L e b f Y C r)))
            (embedding I L (quotientAction I L v
              (ScalarLabelOptionalFieldR7.unitAction L c g) (diagonalPrefix I L e b f r t)))) := by
  change step I L v c g Z (forwardAction I L (steps I L e b f Y) r (chart I L C t))=_
  rw [prefix_chart,wrap_chart]

/-- Fixedness is the actual holonomy equation; no torus-normalizer
or trivial-holonomy premise has been substituted for it. -/
theorem return_fixed_iff (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (Y : ℕ→GeneralLinearGroup I L) (C : GeneralLinearGroup I L)
    (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (Z : GeneralLinearGroup I L)
    (r : ℕ) (t : ProjectiveDiagonal I Lˣ) :
    returnAction I L (steps I L e b f Y) (step I L v c g Z) r (chart I L C t)=chart I L C t ↔
      MulAut.conj (ProjGenLinGroup.mk
        (holonomy I L v c g Z C (conjugators I L e b f Y C r)))
          (embedding I L (quotientAction I L v
            (ScalarLabelOptionalFieldR7.unitAction L c g) (diagonalPrefix I L e b f r t)))=
              embedding I L t := by
  rw [return_chart]
  exact (MulAut.conj (ProjGenLinGroup.mk C)).injective.eq_iff

end Feit.TypeAProjectiveInnerChartsR8
