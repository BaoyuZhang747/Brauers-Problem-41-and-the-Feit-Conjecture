import Feit.CarterGammaLongestReflectionEnumerationR24

/-! Mixed left/right descent for the SAME original relative Coxeter system.
The actual inversion-completeness theorem and the literal cons formula prove
the exchange step; no new root model, exchange or enumeration input is used.
This is a prerequisite for a generic Hecke action, not a deformation claim. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaMixedDescentR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open CarterGammaLengthSignR17 CarterGammaLongestReflectionEnumerationR24
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "H" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

theorem simple_mem_rightInvSeq_iff (word : List T) (hred : (cs).IsReduced word) (j : T) :
    (cs).simple j ∈ (cs).rightInvSeq word ↔
      (cs).IsRightDescent ((cs).wordProd word) j := by
  constructor
  · intro hm
    exact ((cs).isRightInversion_of_mem_rightInvSeq hred hm).2
  · intro hd
    have hj : reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen
        j (hT j j.property) = (cs).simple j := by
      rw [system_simple C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen]
      rfl
    have hm := reflection_mem_rightInvSeq_of_descent
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen word
      j (hT j j.property) (hext j j.property).1 (by
        rw [hj]
        exact hd)
    rwa [hj] at hm

theorem rightDescent_simple_mul_iff (w : H) (i j : T)
    (hne : (cs).simple i * w ≠ w * (cs).simple j) :
    (cs).IsRightDescent ((cs).simple i * w) j ↔ (cs).IsRightDescent w j := by
  have ascent : ∀ v : H, ¬(cs).IsLeftDescent v i →
      (cs).simple i * v ≠ v * (cs).simple j →
      ((cs).IsRightDescent ((cs).simple i * v) j ↔ (cs).IsRightDescent v j) := by
    intro v hv hne
    obtain ⟨word, hred, hw⟩ := (cs).exists_isReduced v
    have hlen := (cs).not_isLeftDescent_iff.mp hv
    have hlenword := hred.eq
    rw [← hw] at hlenword
    have hcons : (cs).IsReduced (i :: word) := by
      change (cs).length ((cs).wordProd (i :: word)) = (i :: word).length
      simpa only [CoxeterSystem.wordProd_cons, ← hw, List.length_cons, hlenword] using hlen
    have hhead : (cs).simple j ≠ v⁻¹ * (cs).simple i * v := by
      intro he
      apply hne
      calc
        (cs).simple i * v = v * (v⁻¹ * (cs).simple i * v) := by group
        _ = v * (cs).simple j := by rw [← he]
    calc
      (cs).IsRightDescent ((cs).simple i * v) j ↔
          (cs).simple j ∈ (cs).rightInvSeq (i :: word) := by
        simpa only [CoxeterSystem.wordProd_cons, ← hw] using
          (simple_mem_rightInvSeq_iff C hBN hroot hgeo longest J hJ rho
            T hT hlin hext hgen (i :: word) hcons j).symm
      _ ↔ (cs).simple j ∈ (cs).rightInvSeq word := by
        simp only [CoxeterSystem.rightInvSeq, ← hw, List.mem_cons, hhead, false_or]
      _ ↔ (cs).IsRightDescent v j := by
        simpa only [← hw] using
          simple_mem_rightInvSeq_iff C hBN hroot hgeo longest J hJ rho
            T hT hlin hext hgen word hred j
  by_cases hi : (cs).IsLeftDescent w i
  · have hv : ¬(cs).IsLeftDescent ((cs).simple i * w) i :=
      (cs).isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    have hn : (cs).simple i * ((cs).simple i * w) ≠
        ((cs).simple i * w) * (cs).simple j := by
      intro he
      apply hne
      have he' : w = ((cs).simple i * w) * (cs).simple j := by
        simpa only [CoxeterSystem.simple_mul_simple_cancel_left] using he
      have hm := congrArg (fun x => (cs).simple i * x) he'
      simpa only [← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul] using hm
    simpa only [CoxeterSystem.simple_mul_simple_cancel_left] using
      (ascent ((cs).simple i * w) hv hn).symm
  · exact ascent w hi hne

theorem leftDescent_mul_simple_iff (w : H) (i j : T)
    (hne : (cs).simple i * w ≠ w * (cs).simple j) :
    (cs).IsLeftDescent (w * (cs).simple j) i ↔ (cs).IsLeftDescent w i := by
  have hn : (cs).simple j * w⁻¹ ≠ w⁻¹ * (cs).simple i := by
    intro he
    apply hne
    have hi := congrArg Inv.inv he
    simpa only [mul_inv_rev, inv_inv, CoxeterSystem.inv_simple] using hi.symm
  have h := rightDescent_simple_mul_iff C hBN hroot hgeo longest J hJ rho
    T hT hlin hext hgen w⁻¹ j i hn
  have he : (cs).simple j * w⁻¹ = (w * (cs).simple j)⁻¹ := by
    simp only [mul_inv_rev, CoxeterSystem.inv_simple]
  rw [he, CoxeterSystem.isRightDescent_inv_iff, CoxeterSystem.isRightDescent_inv_iff] at h
  exact h

end Feit.CarterGammaMixedDescentR25
