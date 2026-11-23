import Feit.EvenDTrialityVaryingImagesR55
import Feit.FiniteModelFixedActionR12

/-! The same rational scheme conjugator is applied to the full exceptional
generator. The original corrected selected endomorphism remains D.psi.
The original conjugator and its two power identities are not constructed here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.ReeOriginalFullGeneratorPowersR63

/-- Transport the full generator and recover the same original selected power.
The equality hSelected is the manuscript definition of D.psi before conjugation;
hSeries uses the very same u at the series-stabilizer power r/m. -/
theorem original_selected_power
    {k : Type} [Field k] (D : EvenDTrialityVaryingImagesR55.Data k)
    (gamma F sigmaPrime : End D.G) (u : D.G ≅ D.G)
    (r m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hmr : m ∣ r) (hdm : d ∣ m)
    (hReturn : gamma ^ r = F) (hFixed : u.conj F = F)
    (hSeries : u.conj (gamma ^ (r / m)) = sigmaPrime)
    (hSelected : D.psi = sigmaPrime ^ (m / d)) :
    let gammaPrime := u.conj gamma
    0 < m / d ∧ gammaPrime ^ r = F ∧ Commute F gammaPrime ∧
      gammaPrime ^ (r / d) = D.psi := by
  dsimp only
  have hquot : r / m * (m / d) = r / d := by
    calc
      r / m * (m / d) = (r / m * m) / d :=
        (Nat.mul_div_assoc (r / m) hdm).symm
      _ = r / d := congrArg (fun n : ℕ => n / d) (Nat.div_mul_cancel hmr)
  have hReturn' : (u.conj gamma) ^ r = F :=
    (u.conj_pow gamma r).symm.trans ((congrArg u.conj hReturn).trans hFixed)
  have hSeries' : (u.conj gamma) ^ (r / m) = sigmaPrime :=
    (u.conj_pow gamma (r / m)).symm.trans hSeries
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hdm) hd, hReturn',
    FiniteModelFixedActionR12.commute_of_power k D.G (u.conj gamma) F r hReturn', ?_⟩
  calc
    (u.conj gamma) ^ (r / d) = (u.conj gamma) ^ (r / m * (m / d)) :=
      congrArg (fun n : ℕ => (u.conj gamma) ^ n) hquot.symm
    _ = ((u.conj gamma) ^ (r / m)) ^ (m / d) := pow_mul _ _ _
    _ = sigmaPrime ^ (m / d) := congrArg (fun e : End D.G => e ^ (m / d)) hSeries'
    _ = D.psi := hSelected.symm

end Feit.ReeOriginalFullGeneratorPowersR63
