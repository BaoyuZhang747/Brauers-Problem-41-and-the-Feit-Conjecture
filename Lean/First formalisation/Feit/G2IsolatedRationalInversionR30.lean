import Feit.LangFixedTransporterR3
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.GCD.Basic

/-! The original isolated G2 parameter calculation. A geometric longest-element
inverter is corrected by Lang on its actual centralizer; it is not assumed to
be rational. Prime-to-three parameter powers then have actual fixed conjugators.
Only the general centralizer Lang input is external to this calculation. -/
noncomputable section
namespace Feit.G2IsolatedRationalInversionR30
open LangFixedTransporterR3

variable {D : Type*} [Group D]

local instance conjugationMulAction : MulAction (ConjAct D) D :=
  (ConjAct.instMulDistribMulAction : MulDistribMulAction (ConjAct D) D).toMulAction

def conjugationAut (F : MulAut D) : MulAut (ConjAct D) :=
  ConjAct.ofConjAct.trans (F.trans ConjAct.toConjAct)

@[simp] theorem conjugationAut_val (F : MulAut D) (g : ConjAct D) :
    ConjAct.ofConjAct (conjugationAut F g) = F (ConjAct.ofConjAct g) := rfl

theorem conjugation_compatible (F : MulAut D) (g : ConjAct D) (x : D) :
    F.toEquiv (g • x) = conjugationAut F g • F.toEquiv x := by
  change F (ConjAct.ofConjAct g * x * (ConjAct.ofConjAct g)⁻¹) =
    ConjAct.ofConjAct (conjugationAut F g) * F x *
      (ConjAct.ofConjAct (conjugationAut F g))⁻¹
  simp only [map_mul, map_inv, conjugationAut_val]

def centralizerFrobenius (F : MulAut D) (s : fixedSubgroup F) :
    MulAut (MulAction.stabilizer (ConjAct D) (s : D)) :=
  @stabilizerAut (ConjAct D) _ D (conjugationMulAction (D := D))
    (conjugationAut F) F.toEquiv (conjugation_compatible F)
    (s : D) s.property

theorem exists_rational_inverter (F : MulAut D) (s : fixedSubgroup F)
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s))) :
    ∃ v : fixedSubgroup F, v * s * v⁻¹ = s⁻¹ := by
  have hinv : F.toEquiv ((s : D)⁻¹) = (s : D)⁻¹ := by
    change F ((s : D)⁻¹) = (s : D)⁻¹
    rw [map_inv, show F (s : D) = (s : D) from s.property]
  have hw' : ConjAct.toConjAct w • (s : D) = (s : D)⁻¹ := by
    simpa only [ConjAct.toConjAct_smul] using hw
  obtain ⟨u, hu⟩ := @exists_fixed_transporter
    (ConjAct D) _ D (conjugationMulAction (D := D)) (conjugationAut F) F.toEquiv (conjugation_compatible F)
    (s : D) s.property ((s : D)⁻¹) hinv (ConjAct.toConjAct w) hw' hLang
  have hfixed : F (ConjAct.ofConjAct (u : ConjAct D)) =
      ConjAct.ofConjAct (u : ConjAct D) := by
    exact congrArg ConjAct.ofConjAct u.property
  let v : fixedSubgroup F := ⟨ConjAct.ofConjAct (u : ConjAct D), hfixed⟩
  refine ⟨v, Subtype.ext ?_⟩
  change ConjAct.ofConjAct (u : ConjAct D) * (s : D) *
    (ConjAct.ofConjAct (u : ConjAct D))⁻¹ = (s : D)⁻¹
  simpa only [ConjAct.smul_def] using hu

theorem order_three_power (s : D) (hs : orderOf s = 3)
    (r : ℕ) (hr : Nat.Coprime r 3) : s ^ r = s ∨ s ^ r = s⁻¹ := by
  have hn : r % 3 ≠ 0 := by
    intro hzero
    have hbad : 3 = 1 := Nat.eq_one_of_dvd_coprimes hr
      (Nat.dvd_of_mod_eq_zero hzero) (dvd_refl 3)
    omega
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  have hcases : r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hp : s ^ r = s ^ (r % 3) := by
    simpa only [hs] using (pow_mod_orderOf s r).symm
  have hcube : s ^ 3 = 1 := by simpa only [hs] using pow_orderOf_eq_one s
  have hsquare : s ^ 2 = s⁻¹ := eq_inv_iff_mul_eq_one.mpr (by
    simpa only [pow_succ] using hcube)
  rcases hcases with h | h
  · exact Or.inl (hp.trans (by rw [h, pow_one]))
  · exact Or.inr (hp.trans (by rw [h, hsquare]))

theorem power_conjugator (s : D) (hs : orderOf s = 3)
    (w : D) (hw : w * s * w⁻¹ = s⁻¹)
    (r : ℕ) (hr : Nat.Coprime r 3) :
    ∃ v : D, v * s * v⁻¹ = s ^ r := by
  rcases order_three_power s hs r hr with h | h
  · exact ⟨1, by simpa only [one_mul, inv_one, mul_one] using h.symm⟩
  · exact ⟨w, hw.trans h.symm⟩

end Feit.G2IsolatedRationalInversionR30
