import Feit.MatrixSpanProductSplitR7

/-! Transpose and involution-stable matrix subalgebras in literal scalar
spans. All statements hold over arbitrary commutative target rings. -/

noncomputable section
namespace Feit.MatrixAdjointSpanR7
open Matrix

variable (I J A : Type*) [CommRing A]

theorem transpose_mem_span (family : J→Matrix I I A) (M : Matrix I I A)
    (hM : M∈Submodule.span A (Set.range family)) :
    M.transpose∈Submodule.span A (Set.range (fun j=>(family j).transpose)) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨j,rfl⟩ := hM
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add M N _ _ hM hN => exact Submodule.add_mem _ hM hN
  | smul a M _ hM => exact Submodule.smul_mem _ a hM

theorem transpose_mem_span_iff (family : J→Matrix I I A) (M : Matrix I I A) :
    M.transpose∈Submodule.span A (Set.range family) ↔
      M∈Submodule.span A (Set.range (fun j=>(family j).transpose)) := by
  constructor
  · exact transpose_mem_span I J A family M.transpose
  · intro hM
    exact transpose_mem_span I J A (fun j=>(family j).transpose) M hM

variable (K : Type*) [Field K] [Fintype I] [DecidableEq I]
  (sigma : K≃+*K) (hsigma : Function.Involutive sigma)
  (E : Subalgebra K (Matrix I I K))
  (hE : ∀ X∈E,(X.map sigma).transpose∈E) (f : K→+*A)

include hsigma hE in
theorem adjoint_span :
    Submodule.span A (Set.range (fun b:E=>(b.val.map (f.comp sigma.toRingHom)).transpose))=
      Submodule.span A (Set.range (fun b:E=>b.val.map f)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    exact Submodule.subset_span ⟨⟨(b.val.map sigma).transpose,hE b.val b.property⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨(b.val.map sigma).transpose,hE b.val b.property⟩,?_⟩
    ext i j
    exact congrArg f (hsigma (b.val i j))

include hsigma hE in
theorem adjoint_mem_span_iff (M : Matrix I I A) :
    M.transpose∈Submodule.span A (Set.range (fun b:E=>b.val.map (f.comp sigma.toRingHom))) ↔
      M∈Submodule.span A (Set.range (fun b:E=>b.val.map f)) := by
  rw [transpose_mem_span_iff,adjoint_span I A K sigma hsigma E hE f]

end Feit.MatrixAdjointSpanR7
