import Feit.FiniteBimoduleContractionR8

/-! Transport of the literal inverse-right finite bimodule contraction.
The lower group cardinal and the full sum are reindexed by the actual group
equivalence. The character factor remains beta(m), with no extra sign or
conjugation. This is used after the equivariant Lang-scheme isomorphism. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteBimoduleContractionEquivalenceR8
open FiniteBimoduleContractionR8
variable {N M N' M' : Type} [Group N] [Group M] [Group N'] [Group M']
  [Finite N] [Finite M] [Finite N'] [Finite M']

theorem comp_equiv (eN : N ≃* N') (eM : M ≃* M')
    (t : N'×M' → ℂ) (beta : M' → ℂ) (n : N) :
    contract (fun x : N×M => t (eN x.1,eM x.2)) (fun m => beta (eM m)) n=
      contract t beta (eN n) := by
  letI : Fintype M := Fintype.ofFinite M
  letI : Fintype M' := Fintype.ofFinite M'
  change (Nat.card M:ℂ)⁻¹*(∑m : M,t (eN n,eM m)*beta (eM m))=
    (Nat.card M':ℂ)⁻¹*(∑m : M',t (eN n,m)*beta m)
  rw [Nat.card_congr eM.toEquiv]
  congr 1
  exact Equiv.sum_comp eM.toEquiv (fun m : M' => t (eN n,m)*beta m)

theorem of_trace_equiv (eN : N ≃* N') (eM : M ≃* M')
    (t : N×M → ℂ) (t' : N'×M' → ℂ)
    (ht : ∀n m,t (n,m)=t' (eN n,eM m)) (beta : M' → ℂ) (n : N) :
    contract t (fun m => beta (eM m)) n=contract t' beta (eN n) := by
  have he : t=(fun x : N×M => t' (eN x.1,eM x.2)) := by
    funext x
    exact ht x.1 x.2
  rw [he]
  exact comp_equiv eN eM t' beta n

end Feit.FiniteBimoduleContractionEquivalenceR8
