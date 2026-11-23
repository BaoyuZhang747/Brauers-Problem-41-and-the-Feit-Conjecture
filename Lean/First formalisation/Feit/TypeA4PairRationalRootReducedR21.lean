import Feit.TypeA4PairRationalRootPairingR21
import Feit.ImportedLinearAlgebraRootSystemReducedR14

/-! Reducedness of the actual rational root pairing. Symmetry and the common
root-coroot value two force any scalar relating two original roots to be a
sign. No reducedness or comparison with a different root system is assumed. -/
noncomputable section
namespace Feit.TypeA4PairRationalRootReducedR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairRationalRootPairingR21

theorem coroot_root_symmetric (r s : Root) :
    corootQ r (rootQ s) = corootQ s (rootQ r) := by
  rw [show corootQ r (rootQ s) = (pairingHom r.val s.val : ℚ) from
    corootQ_rootMap r s.val]
  rw [show corootQ s (rootQ r) = (pairingHom s.val r.val : ℚ) from
    corootQ_rootMap s r.val]
  rw [pairingHom_symmetric]

theorem eq_or_eq_neg (r s : Root)
    (h : ¬ LinearIndependent ℚ ![pairing.root r, pairing.root s]) :
    pairing.root r = pairing.root s ∨ pairing.root r = -pairing.root s := by
  rw [LinearIndependent.pair_iff' (pairing.ne_zero r)] at h
  push_neg at h
  obtain ⟨a, ha⟩ := h
  change a • rootQ r = rootQ s at ha
  have hrr : corootQ r (rootQ r) = 2 := pairing.root_coroot_two r
  have hss : corootQ s (rootQ s) = 2 := pairing.root_coroot_two s
  have h1 := congrArg (corootQ r) ha
  have h2 := congrArg (corootQ s) ha
  simp only [map_smul, smul_eq_mul] at h1 h2
  rw [hrr] at h1
  rw [hss, ← coroot_root_symmetric r s] at h2
  have h3 := congrArg (fun z : ℚ => a * z) h1
  rw [h2] at h3
  have hf : (a - 1) * (a + 1) = 0 := by nlinarith [h3]
  rcases mul_eq_zero.mp hf with hp | hn
  · have ha1 : a = 1 := by linarith
    left
    change rootQ r = rootQ s
    simpa only [ha1, one_smul] using ha
  · have han : a = -1 := by linarith
    right
    change rootQ r = -rootQ s
    rw [← ha, han]
    simp

theorem isReduced : pairing.IsReduced := ⟨eq_or_eq_neg⟩

end Feit.TypeA4PairRationalRootReducedR21
