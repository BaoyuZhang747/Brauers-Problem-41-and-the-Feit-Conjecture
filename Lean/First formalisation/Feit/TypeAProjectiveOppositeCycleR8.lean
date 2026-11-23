import Feit.TypeAProjectiveDiagonalEmbeddingR8
import Feit.LangFixedTransporterR3

/-! Actual products of matrix PGL with the opposite cyclic point action.
Coordinate zero wraps from the last coordinate; coordinate i+1 receives
A_i of coordinate i. The fixed tuple is reconstructed only by FORWARD
maps. All centralizer components are retained, using actual automorphisms
of geometric matrix points; no inverse Frobenius scheme morphism occurs.
The final matrix-word specialization is literal, not a supplied comparison. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveOppositeCycleR8
open Matrix TypeAProjectiveDiagonalEmbeddingR8
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

/-- There is one common-scalar quotient separately for each PGL factor. -/
def productEmbedding (J : Type*) :
    (J→TypeADiagonalTorusRepresentationR8.ProjectiveDiagonal I Lˣ)→*
      (J→ProjGenLinGroup I L) where
  toFun t j := embedding I L (t j)
  map_one' := by funext j; exact map_one (embedding I L)
  map_mul' t u := by funext j; exact map_mul (embedding I L) (t j) (u j)

theorem productEmbedding_injective (J : Type*) :
    Function.Injective (productEmbedding I L J) := by
  intro t u h
  funext j
  exact embedding_injective I L (congrFun h j)

theorem productEmbedding_range (J : Type*) (g : J→ProjGenLinGroup I L) :
    g∈Set.range (productEmbedding I L J) ↔ ∀j,g j∈diagonalSubgroup I L := by
  constructor
  · rintro ⟨t,rfl⟩ j
    exact ⟨t j,rfl⟩
  · intro h
    choose t ht using h
    exact ⟨t,funext ht⟩

/-- P_(i+1)=A_i after P_i, the forward order of the opposite point cycle. -/
def forwardAction (A : ℕ→MulAut (ProjGenLinGroup I L)) : ℕ→MulAut (ProjGenLinGroup I L)
  | 0 => 1
  | i+1 => (forwardAction A i).trans (A i)

def forwardTuple (A : ℕ→MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (s : ProjGenLinGroup I L) : Fin (r+1)→ProjGenLinGroup I L :=
  fun i => forwardAction I L A i.val s

@[simp] theorem forwardTuple_zero (A : ℕ→MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (s : ProjGenLinGroup I L) : forwardTuple I L A r s 0=s := rfl

@[simp] theorem forwardTuple_succ (A : ℕ→MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (s : ProjGenLinGroup I L) (i : Fin r) :
    forwardTuple I L A r s i.succ=A i.val (forwardTuple I L A r s i.castSucc) := rfl

def opposite (A : ℕ→MulAut (ProjGenLinGroup I L)) (wrap : MulAut (ProjGenLinGroup I L))
    (r : ℕ) : MulAut (Fin (r+1)→ProjGenLinGroup I L) where
  toFun x := Fin.cases (wrap (x (Fin.last r))) (fun i => A i.val (x i.castSucc))
  invFun x := Fin.lastCases (wrap.symm (x 0)) (fun i => (A i.val).symm (x i.succ))
  left_inv x := by funext i; cases i using Fin.lastCases <;> simp
  right_inv x := by funext i; cases i using Fin.cases <;> simp
  map_mul' x y := by funext i; cases i using Fin.cases <;> simp [map_mul]

@[simp] theorem opposite_zero (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) (x : Fin (r+1)→ProjGenLinGroup I L) :
    opposite I L A wrap r x 0=wrap (x (Fin.last r)) := rfl

@[simp] theorem opposite_succ (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) (x : Fin (r+1)→ProjGenLinGroup I L)
    (i : Fin r) : opposite I L A wrap r x i.succ=A i.val (x i.castSucc) := rfl

/-- B^vee is wrap after A_(r-1) after ... after A_0. -/
def returnAction (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) : MulAut (ProjGenLinGroup I L) :=
  (forwardAction I L A r).trans wrap

theorem forward_fixed_iff (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) (s : ProjGenLinGroup I L) :
    opposite I L A wrap r (forwardTuple I L A r s)=forwardTuple I L A r s ↔
      returnAction I L A wrap r s=s := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => rfl

theorem fixed_coordinates (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) (x : Fin (r+1)→ProjGenLinGroup I L)
    (hx : opposite I L A wrap r x=x) (i : Fin (r+1)) :
    x i=forwardTuple I L A r (x 0) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi := congrFun hx i.succ
    change A i.val (x i.castSucc)=x i.succ at hi
    rw [←hi,ih]
    rfl

def fixedEquiv (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ) :
    LangFixedTransporterR3.fixedSubgroup (opposite I L A wrap r)≃*
      LangFixedTransporterR3.fixedSubgroup (returnAction I L A wrap r) where
  toFun x := ⟨x.val 0,by
    have hx : opposite I L A wrap r x.val=x.val := x.property
    have he : x.val=forwardTuple I L A r (x.val 0) := funext (fixed_coordinates I L A wrap r x.val hx)
    exact (forward_fixed_iff I L A wrap r (x.val 0)).mp (by rw [←he]; exact hx)⟩
  invFun s := ⟨forwardTuple I L A r s.val,(forward_fixed_iff I L A wrap r s.val).mpr s.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (funext (fixed_coordinates I L A wrap r x.val x.property)).symm
  right_inv s := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

@[simp] theorem fixedEquiv_first (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (x : LangFixedTransporterR3.fixedSubgroup (opposite I L A wrap r)) :
    (fixedEquiv I L A wrap r x).val=x.val 0 := rfl

@[simp] theorem fixedEquiv_inverse (A : ℕ→MulAut (ProjGenLinGroup I L))
    (wrap : MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (s : LangFixedTransporterR3.fixedSubgroup (returnAction I L A wrap r)) (i : Fin (r+1)) :
    ((fixedEquiv I L A wrap r).symm s).val i=forwardAction I L A i.val s.val := rfl

theorem product_centralizer_iff (J : Type*) (s g : J→ProjGenLinGroup I L) :
    g∈Subgroup.centralizer {s} ↔ ∀j,g j∈Subgroup.centralizer {s j} := by
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h j; exact congrFun h j
  · intro h; exact funext h

/-- All components, including disconnected ones, are transported. -/
theorem forward_centralizer (A : ℕ→MulAut (ProjGenLinGroup I L)) (r : ℕ)
    (s : ProjGenLinGroup I L) (H : Subgroup (ProjGenLinGroup I L))
    (hH : Subgroup.centralizer {s}≤H) :
    Subgroup.centralizer {forwardTuple I L A r s}≤
      Subgroup.pi Set.univ (fun i : Fin (r+1) => H.map (forwardAction I L A i.val).toMonoidHom) := by
  intro g hg i hi
  have hc := (product_centralizer_iff I L _ _ g).mp hg i
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  have hpre : (forwardAction I L A i.val).symm (g i)∈Subgroup.centralizer {s} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply (forwardAction I L A i.val).injective
    simpa only [map_mul,MulEquiv.apply_symm_apply,forwardTuple] using hc
  exact ⟨(forwardAction I L A i.val).symm (g i),hH hpre,MulEquiv.apply_symm_apply _ _⟩

def matrixSteps (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L) :
    ℕ→MulAut (ProjGenLinGroup I L) := fun i=>ProjectiveMatrixFrobeniusR7.action I L (e i) (b i) (f i)

def diagonalPrefix (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L) :
    ℕ→MulAut (TypeADiagonalTorusRepresentationR8.ProjectiveDiagonal I Lˣ)
  | 0 => 1
  | i+1 => (diagonalPrefix e b f i).trans
      (quotientAction I L (e i) (ScalarLabelOptionalFieldR7.unitAction L (b i) (f i)))

theorem prefix_embedding (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (i : ℕ) (t : TypeADiagonalTorusRepresentationR8.ProjectiveDiagonal I Lˣ) :
    forwardAction I L (matrixSteps I L e b f) i (embedding I L t)=
      embedding I L (diagonalPrefix I L e b f i t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ProjectiveMatrixFrobeniusR7.action I L (e i) (b i) (f i)
      (forwardAction I L (matrixSteps I L e b f) i (embedding I L t))=_
    rw [ih,action_embedding]
    rfl

theorem forwardTuple_diagonal (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (r : ℕ) (t : TypeADiagonalTorusRepresentationR8.ProjectiveDiagonal I Lˣ) :
    forwardTuple I L (matrixSteps I L e b f) r (embedding I L t)=
      productEmbedding I L (Fin (r+1)) (fun i=>diagonalPrefix I L e b f i.val t) :=
  funext (fun i => prefix_embedding I L e b f i.val t)

/-- The actual PGL image of the literal equality-weight matrix block group. -/
def projectiveBlock (w : I→ℤ) : Subgroup (ProjGenLinGroup I L) :=
  (GeneralLinearWeightCentralizerR6.centralizer I w L).map ProjGenLinGroup.mk

theorem block_action (w : I→ℤ) (e : Equiv.Perm I)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) (b : Bool) (f : L≃+*L)
    (g : ProjGenLinGroup I L) (hg : g∈projectiveBlock I L w) :
    ProjectiveMatrixFrobeniusR7.action I L e b f g∈projectiveBlock I L w := by
  obtain ⟨g,hg,rfl⟩ := hg
  exact ⟨WeightCentralizerFrobeniusPowerR6.ambient I L e b f g,
    (WeightCentralizerFrobeniusPowerR6.ambient_mem I L w e he b f g).mpr hg,
    (ProjectiveMatrixFrobeniusR7.action_mk I L e b f g).symm⟩

theorem centralizer_le_block (w : I→ℤ) (s : GeneralLinearGroup I L)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L I s≤
      GeneralLinearWeightCentralizerR6.centralizer I w L) :
    Subgroup.centralizer {ProjGenLinGroup.mk s}≤projectiveBlock I L w := by
  intro g hg
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  exact ⟨g,hs hg,rfl⟩

theorem forward_full_centralizer (w : I→ℤ) (e : ℕ→Equiv.Perm I)
    (b : ℕ→Bool) (f : ℕ→L≃+*L) (r : ℕ)
    (he : ∀k : Fin r,∀i j,w (e k.val i)=w (e k.val j) ↔ w i=w j)
    (s : GeneralLinearGroup I L)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L I s≤
      GeneralLinearWeightCentralizerR6.centralizer I w L) :
    Subgroup.centralizer {forwardTuple I L (matrixSteps I L e b f) r (ProjGenLinGroup.mk s)}≤
      Subgroup.pi Set.univ (fun _ : Fin (r+1) => projectiveBlock I L w) := by
  have hp (i : Fin (r+1)) (g : ProjGenLinGroup I L) (hg : g∈projectiveBlock I L w) :
      forwardAction I L (matrixSteps I L e b f) i.val g∈projectiveBlock I L w := by
    induction i using Fin.induction with
    | zero => exact hg
    | succ i ih => exact block_action I L w (e i.val) (he i) (b i.val) (f i.val) _ ih
  intro g hg i hi
  have hm := forward_centralizer I L (matrixSteps I L e b f) r
    (ProjGenLinGroup.mk s) (projectiveBlock I L w) (centralizer_le_block I L w s hs) hg i hi
  obtain ⟨a,ha,hag⟩ := hm
  exact hag ▸ hp i a ha

end Feit.TypeAProjectiveOppositeCycleR8
