import Feit.GeneralLinearBlockDeterminantR6
import Feit.WeightedMatrixFiltrationR2

/-! Actual weighted triangular matrices over arbitrary commutative rings,
with their literal diagonal-block projection and strict kernel. Inverse closure
is derived from the matrix block-triangular inverse theorem. The strict kernel
is proved concretely unipotent; no abstract unipotent-radical assertion is made. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearWeightedTriangularR6
open Matrix GeneralLinearWeightCentralizerR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def triangularGroup : Subgroup (GeneralLinearGroup I A) where
  carrier := {g | g.val.BlockTriangular (fun i => -w i)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := Matrix.BlockTriangular.mul
  inv_mem' := by
    intro g hg
    letI := g.invertible
    change (g⁻¹).val.BlockTriangular (fun i => -w i)
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem mem_triangularGroup (g : GeneralLinearGroup I A) :
    g∈triangularGroup I w A ↔ ∀ i j,w i<w j → g.val i j=0 := by
  constructor
  · intro h i j hij
    exact h (neg_lt_neg hij)
  · intro h i j hij
    exact h i j (neg_lt_neg_iff.mp hij)

def diagonalPart (M : Matrix I I A) : Matrix I I A := fun i j => if w i=w j then M i j else 0

theorem diagonalPart_one : diagonalPart I w A 1=1 := by
  ext i j
  by_cases hij:i=j
  · subst j; simp [diagonalPart]
  · simp [diagonalPart,Matrix.one_apply,hij]

theorem diagonalPart_triangular (M : Matrix I I A) :
    (diagonalPart I w A M).BlockTriangular (fun i => -w i) := by
  intro i j hij
  have h : w i≠w j := ne_of_lt (neg_lt_neg_iff.mp hij)
  simp [diagonalPart,h]

theorem diagonalPart_mul (M N : Matrix I I A)
    (hM : ∀ i j,w i<w j → M i j=0) (hN : ∀ i j,w i<w j → N i j=0) :
    diagonalPart I w A (M*N)=diagonalPart I w A M * diagonalPart I w A N := by
  ext i j
  by_cases hij:w i=w j
  · simp only [diagonalPart,hij,if_true,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hik:w i=w k
    · have hkj := hik.symm.trans hij
      simp [hik,hkj]
    · rcases lt_or_gt_of_ne hik with hlt | hgt
      · have hz := hM i k hlt
        simp [hik,hz]
      · have hz := hN k j (hij ▸ hgt)
        simp [hik,hz]
  · simp only [diagonalPart,hij,if_false,Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hik:w i=w k
    · have hkj : w k≠w j := fun h => hij (hik.trans h)
      simp [hkj]
    · simp [hik]

def diagonalMatrixHom : triangularGroup I w A →* Matrix I I A where
  toFun g := diagonalPart I w A g.val.val
  map_one' := diagonalPart_one I w A
  map_mul' g h := diagonalPart_mul I w A g.val.val h.val.val
    ((mem_triangularGroup I w A g.val).mp g.property)
    ((mem_triangularGroup I w A h.val).mp h.property)

def projection : triangularGroup I w A →* centralizer I w A where
  toFun g := ⟨(diagonalMatrixHom I w A).toHomUnits g,by
    apply (mem_centralizer I w A _).mpr
    intro i j hij
    change diagonalPart I w A g.val.val i j=0
    simp [diagonalPart,hij]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

theorem projection_val (g : triangularGroup I w A) :
    (projection I w A g).val.val=diagonalPart I w A g.val.val := rfl

theorem centralizer_le : centralizer I w A≤triangularGroup I w A := by
  intro g hg
  apply (mem_triangularGroup I w A g).mpr
  intro i j hij
  exact (mem_centralizer I w A g).mp hg i j (ne_of_lt hij)

def inclusion : centralizer I w A →* triangularGroup I w A := Subgroup.inclusion (centralizer_le I w A)

theorem projection_inclusion (g : centralizer I w A) : projection I w A (inclusion I w A g)=g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (if w i=w j then g.val.val i j else 0)=g.val.val i j
  by_cases hij:w i=w j
  · simp [hij]
  · simp [hij,(mem_centralizer I w A g.val).mp g.property i j hij]

theorem projection_surjective : Function.Surjective (projection I w A) :=
  fun g => ⟨inclusion I w A g,projection_inclusion I w A g⟩

theorem diagonalPart_det (M : Matrix I I A) (hM : M.BlockTriangular (fun i => -w i)) :
    (diagonalPart I w A M).det=M.det := by
  rw [(diagonalPart_triangular I w A M).det,hM.det]
  apply Finset.prod_congr rfl
  intro a ha
  congr 1
  ext i j
  change (if w i.val=w j.val then M i.val j.val else 0)=M i.val j.val
  have hij : w i.val=w j.val := neg_injective (i.property.trans j.property.symm)
  simp [hij]

theorem projection_det (g : triangularGroup I w A) :
    GeneralLinearGroup.det (projection I w A g).val=GeneralLinearGroup.det g.val := by
  apply Units.ext
  exact diagonalPart_det I w A g.val.val g.property

def strictKernel : Subgroup (triangularGroup I w A) := (projection I w A).ker

instance strictKernel_normal : (strictKernel I w A).Normal := by
  unfold strictKernel
  infer_instance

theorem mem_strictKernel (g : triangularGroup I w A) :
    g∈strictKernel I w A ↔ diagonalPart I w A g.val.val=1 := by
  constructor
  · intro h
    exact congrArg (fun x : centralizer I w A => x.val.val) h
  · intro h
    exact Subtype.ext (Units.ext h)

theorem strict_entries (g : strictKernel I w A) (i j : I) (hij : w i≤w j) :
    (g.val.val.val-1) i j=0 := by
  rcases hij.eq_or_lt with he | hl
  · have h := congrArg (fun M : Matrix I I A => M i j)
      ((mem_strictKernel I w A g.val).mp g.property)
    simpa only [diagonalPart,if_pos he,Matrix.sub_apply,sub_eq_zero] using h
  · have hz := (mem_triangularGroup I w A g.val.val).mp g.val.property i j hl
    have hne : i≠j := fun h => (ne_of_lt hl) (congrArg w h)
    simp [Matrix.sub_apply,hz,Matrix.one_apply,hne]

theorem strict_pow_eq_zero (g : strictKernel I w A) :
    (g.val.val.val-1)^(2*WeightedMatrixFiltrationR2.weightBound w+1)=0 := by
  let M := g.val.val.val-1
  have hp : ∀ m : ℕ,∀ i j,w i-w j<(m:ℤ) → (M^m) i j=0 := by
    intro m
    induction m with
    | zero =>
        intro i j hij
        have hne : i≠j := by intro h; subst j; omega
        simp [Matrix.one_apply,hne]
    | succ m ih =>
        intro i j hij
        rw [pow_succ,Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k hk
        by_cases hik:w i-w k<(m:ℤ)
        · rw [ih i k hik,zero_mul]
        · have hkj : w k≤w j := by omega
          rw [show M k j=0 from strict_entries I w A g k j hkj,mul_zero]
  apply Matrix.ext
  intro i j
  apply hp
  have h := WeightedMatrixFiltrationR2.weight_difference_le w i j
  omega

theorem strict_isNilpotent (g : strictKernel I w A) : IsNilpotent (g.val.val.val-1) :=
  ⟨2*WeightedMatrixFiltrationR2.weightBound w+1,strict_pow_eq_zero I w A g⟩

def strictPart (g : triangularGroup I w A) : strictKernel I w A :=
  ⟨g*(inclusion I w A (projection I w A g))⁻¹,by
    change projection I w A (g*(inclusion I w A (projection I w A g))⁻¹)=1
    rw [map_mul,map_inv,projection_inclusion,mul_inv_cancel]⟩

theorem strict_diagonal_factor (g : triangularGroup I w A) :
    (strictPart I w A g).val * inclusion I w A (projection I w A g)=g := by
  change (g*(inclusion I w A (projection I w A g))⁻¹)*inclusion I w A (projection I w A g)=g
  group

theorem factor_unique (g : triangularGroup I w A) (u : strictKernel I w A)
    (c : centralizer I w A) (h : u.val*inclusion I w A c=g) :
    c=projection I w A g ∧ u=strictPart I w A g := by
  have hc : c=projection I w A g := by
    rw [← h,map_mul,projection_inclusion,u.property,one_mul]
  refine ⟨hc,?_⟩
  apply Subtype.ext
  change u.val=g*(inclusion I w A (projection I w A g))⁻¹
  rw [← hc,← h]
  group

variable {A} {B : Type*} [CommRing B]

def map (f : A →+* B) : triangularGroup I w A →* triangularGroup I w B where
  toFun g := ⟨GeneralLinearGroup.map f g.val,g.property.map f⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem projection_natural (f : A →+* B) (g : triangularGroup I w A) :
    projection I w B (map I w f g)=GeneralLinearWeightCentralizerR6.map I w f (projection I w A g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (if w i=w j then f (g.val.val i j) else 0)=f (if w i=w j then g.val.val i j else 0)
  by_cases hij:w i=w j <;> simp [hij]

theorem inclusion_natural (f : A →+* B) (g : centralizer I w A) :
    map I w f (inclusion I w A g)=inclusion I w B (GeneralLinearWeightCentralizerR6.map I w f g) := rfl

end Feit.GeneralLinearWeightedTriangularR6
