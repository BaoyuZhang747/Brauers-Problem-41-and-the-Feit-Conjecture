import Feit.MatrixSubalgebraBaseChangeR7

/-! Literal scalar spans of matrix families split into the two component
spans under an actual product-ring equivalence. The coordinate idempotents
construct both directions for every commutative ring, including nonreduced
and zero rings. No flatness or comparison premise is supplied. -/

noncomputable section
namespace Feit.MatrixSpanProductSplitR7
open Matrix

variable (I J R A : Type*) [CommRing R] [CommRing A]

theorem map_mem_span (f : R→+*A) (family : J→Matrix I I R) (M : Matrix I I R)
    (hM : M∈Submodule.span R (Set.range family)) :
    M.map f∈Submodule.span A (Set.range (fun j=> (family j).map f)) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨j,rfl⟩ := hM
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero =>
    have he : (0 : Matrix I I R).map f=0 := by ext i j; exact map_zero f
    rw [he]
    exact Submodule.zero_mem _
  | add M N _ _ hM hN =>
    have he : (M+N).map f=M.map f+N.map f := by ext i j; exact map_add f _ _
    rw [he]
    exact Submodule.add_mem _ hM hN
  | smul a M _ hM =>
    have he : (a • M).map f=f a • M.map f := by
      ext i j
      exact map_mul f a (M i j)
    rw [he]
    exact Submodule.smul_mem _ (f a) hM

variable (s : R≃+*A×A)

def component (b : Bool) : R→+*A :=
  (if b then RingHom.snd A A else RingHom.fst A A).comp s.toRingHom

def axis (b : Bool) (a : A) : A×A := if b then (0,a) else (a,0)

def lift (b : Bool) (M : Matrix I I A) : Matrix I I R :=
  fun i j => s.symm (axis A b (M i j))

theorem lift_zero (b : Bool) : lift I R A s b 0=0 := by
  ext i j
  cases b <;> simp [lift,axis]

theorem lift_add (b : Bool) (M N : Matrix I I A) :
    lift I R A s b (M+N)=lift I R A s b M+lift I R A s b N := by
  ext i j
  apply s.injective
  cases b <;> simp [lift,axis]

theorem lift_smul (b : Bool) (a : A) (M : Matrix I I A) :
    lift I R A s b (a • M)=s.symm (axis A b a) • lift I R A s b M := by
  ext i j
  apply s.injective
  cases b <;> simp [lift,axis,smul_eq_mul]

theorem lift_component (b : Bool) (M : Matrix I I R) :
    lift I R A s b (M.map (component R A s b))=s.symm (axis A b 1) • M := by
  ext i j
  apply s.injective
  cases b <;> apply Prod.ext <;> simp [lift,axis,component,smul_eq_mul]

theorem lift_mem_span (b : Bool) (family : J→Matrix I I R) (M : Matrix I I A)
    (hM : M∈Submodule.span A (Set.range (fun j=>(family j).map (component R A s b)))) :
    lift I R A s b M∈Submodule.span R (Set.range family) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨j,rfl⟩ := hM
    rw [lift_component]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  | zero => rw [lift_zero]; exact Submodule.zero_mem _
  | add M N _ _ hM hN => rw [lift_add]; exact Submodule.add_mem _ hM hN
  | smul a M _ hM => rw [lift_smul]; exact Submodule.smul_mem _ _ hM

theorem lift_components_add (M : Matrix I I R) :
    lift I R A s false (M.map (component R A s false))+
      lift I R A s true (M.map (component R A s true))=M := by
  ext i j
  apply s.injective
  simp [lift,axis,component]

theorem mem_span_iff (family : J→Matrix I I R) (M : Matrix I I R) :
    M∈Submodule.span R (Set.range family) ↔
      M.map (component R A s false)∈Submodule.span A
        (Set.range (fun j=>(family j).map (component R A s false))) ∧
      M.map (component R A s true)∈Submodule.span A
        (Set.range (fun j=>(family j).map (component R A s true))) := by
  constructor
  · intro hM
    exact ⟨map_mem_span I J R A _ family M hM,map_mem_span I J R A _ family M hM⟩
  · rintro ⟨h0,h1⟩
    rw [←lift_components_add I R A s M]
    exact Submodule.add_mem _ (lift_mem_span I J R A s false family _ h0)
      (lift_mem_span I J R A s true family _ h1)

end Feit.MatrixSpanProductSplitR7
