import Feit.ScalarPeriodDifferenceR8
import Mathlib.Algebra.Module.Pi

/-! Linear cyclic coordinates and the manuscript inverse formula with
the difference equivalences constructed from genuine scalar periods.
The forward arrows remain arbitrary linear maps. -/
noncomputable section
namespace Feit.CyclicRationalDifferenceR8
open CyclicLatticeCokernelR8
variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
variable (A : ℕ → Module.End K M) (wrap : Module.End K M)

def shiftLinear (r : ℕ) : Module.End K (Fin (r+1) → M) where
  toFun := shift M (fun i=>(A i).toAddMonoidHom) wrap.toAddMonoidHom r
  map_add' := map_add _
  map_smul' a x := by
    ext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Pi.smul_apply, RingHom.id_apply, shift_last]
      change wrap (a • x 0)=a • wrap (x 0)
      exact map_smul wrap a (x 0)
    | cast i =>
      simp only [Pi.smul_apply, RingHom.id_apply, shift_castSucc]
      change A i.val (a • x i.succ)=a • A i.val (x i.succ)
      exact map_smul (A i.val) a (x i.succ)

def prefixLinear : ℕ → Module.End K M
  | 0 => 1
  | r+1 => prefixLinear r * A r

theorem prefixLinear_apply (r : ℕ) (x : M) :
    prefixLinear K M A r x=pullPrefix M (fun i=>(A i).toAddMonoidHom) r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    change prefixLinear K M A r (A r x)=
      pullPrefix M (fun i=>(A i).toAddMonoidHom) r (A r x)
    exact ih _

def monodromyLinear (r : ℕ) : Module.End K M := prefixLinear K M A r * wrap

theorem monodromyLinear_apply (r : ℕ) (x : M) :
    monodromyLinear K M A wrap r x=
      monodromy M (fun i=>(A i).toAddMonoidHom) wrap.toAddMonoidHom r x :=
  prefixLinear_apply K M A r (wrap x)

variable (r m n : ℕ) (c d : K) (hc : c≠1) (hd : d≠1)
  (hcycle : (shiftLinear K M A wrap r)^m=c • (1 : Module.End K (Fin (r+1)→M)))
  (hreturn : (monodromyLinear K M A wrap r)^n=d • (1 : Module.End K M))

theorem inverse_first (x : Fin (r+1)→M) :
    (ScalarPeriodDifferenceR8.differenceEquiv K (Fin (r+1)→M)
      (shiftLinear K M A wrap r) m c hc hcycle).symm x 0=
    (ScalarPeriodDifferenceR8.differenceEquiv K M
      (monodromyLinear K M A wrap r) n d hd hreturn).symm
      (total M (fun i=>(A i).toAddMonoidHom) r x) := by
  apply CyclicLatticeNaturalityR8.inverse_difference_first M
    (fun i=>(A i).toAddMonoidHom) wrap.toAddMonoidHom r
    (ScalarPeriodDifferenceR8.differenceEquiv K (Fin (r+1)→M)
      (shiftLinear K M A wrap r) m c hc hcycle).toAddEquiv
    (ScalarPeriodDifferenceR8.differenceEquiv K M
      (monodromyLinear K M A wrap r) n d hd hreturn).toAddEquiv
  · intro y
    rfl
  · intro y
    change monodromyLinear K M A wrap r y-y=
      monodromy M (fun i=>(A i).toAddMonoidHom) wrap.toAddMonoidHom r y-y
    rw [monodromyLinear_apply]

end Feit.CyclicRationalDifferenceR8
