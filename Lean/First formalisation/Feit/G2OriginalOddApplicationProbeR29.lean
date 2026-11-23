import Feit.G2OriginalEvenMatchedPairR28
import Feit.G2OriginalRationalTwoMatchedPairR28

/-! Diagnostic only: original Odd endpoint with every original instance
argument supplied explicitly. No manuscript result is credited here. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalOddApplicationProbeR29
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient

#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_ODD_PROBE_IMPORTS_READY"
  out.flush
#check @G2OriginalOddMatchedPairR28.exists_original_odd_matched
#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_ODD_PROBE_HEADER_READY"
  out.flush

theorem odd_explicit
    (F L : Type) [instF : Field F] [instFinF : Fintype F]
    [instL : Field L] [instAlg : Algebra F L] [instClosed : IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f) (hodd : Odd f)
    [instFinS : Fintype (fixed (pointEnd L sigma) (2 * f))]
    (D : FlagGeometry (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      (R.character (.inr true)).realization ⊤) := by
  exact @G2OriginalOddMatchedPairR28.exists_original_odd_matched
    F L instF instFinF instL instAlg instClosed G sigma hLang hFinite hDomain recognition
    f hf hodd instFinS D hq A R hcard hBA hBH

#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_ODD_PROBE_APPLICATION_DONE"
  out.flush

end Feit.G2OriginalOddApplicationProbeR29
