import Feit.FiniteCyclotomicLines
import Feit.PrimeToResidueTorsion

/-! Prime-to-residue torsion linear characters retain their exact order after
passage through the actual ring of integers and its prime localization. -/

noncomputable section
namespace Feit.IntegralFiniteLine
open NumberField NumberFieldModularSystem

variable {F G : Type*} [Field F] [NumberField F] [Group G] [Finite G]
  (P : Ideal (𝓞 F)) [P.IsPrime]

def reducedLine (ν : G →* Fˣ) : G →* (residueField F P)ˣ :=
  (Units.map (algebraMap (localRing F P) (residueField F P)).toMonoidHom).comp
    (localLine P ν)

theorem localLine_pow_eq_one {n : ℕ} (ν : G →* Fˣ) (g : G) (hν : ν g ^ n = 1) :
    localLine P ν g ^ n = 1 := by
  apply Units.ext
  apply IsFractionRing.injective (localRing F P) F
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one,
    localLine_fraction] using congrArg (fun x : Fˣ => (x : F)) hν

theorem localLine_eq_one_iff (ν : G →* Fˣ) : localLine P ν = 1 ↔ ν = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    have he := congrArg (fun μ : G →* (localRing F P)ˣ =>
      algebraMap (localRing F P) F (μ g : localRing F P)) h
    simpa only [localLine_fraction, MonoidHom.one_apply, Units.val_one, map_one] using he
  · rintro rfl
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply IsFractionRing.injective (localRing F P) F
    simp only [localLine_fraction, MonoidHom.one_apply, Units.val_one, map_one]

theorem localLine_orderOf (ν : G →* Fˣ) : orderOf (localLine P ν) = orderOf ν := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    have he := congrArg (fun μ : G →* (localRing F P)ˣ =>
      algebraMap (localRing F P) F (μ g : localRing F P)) h
    simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, map_pow,
      localLine_fraction, MonoidHom.one_apply, Units.val_one, map_one] using he
  · intro h
    apply MonoidHom.ext
    intro g
    exact localLine_pow_eq_one P ν g (congrArg (fun μ : G →* Fˣ => μ g) h)

variable {ℓ n : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]

theorem reducedLine_orderOf (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n)
    (ν : G →* Fˣ) (hν : ∀ g, ν g ^ n = 1) :
    orderOf (reducedLine P ν) = orderOf ν := by
  let : CharP (residueField F P) ℓ := characteristic_of_liesOver F P hℓ
  have hn' : (n : residueField F P) ≠ 0 := by
    exact fun h => hn ((CharP.cast_eq_zero_iff (residueField F P) ℓ n).mp h)
  exact (PrimeToResidueTorsion.line_orderOf
    (algebraMap (localRing F P) (residueField F P)) hn' (localLine P ν)
    (fun g => localLine_pow_eq_one P ν g (hν g))).trans (localLine_orderOf P ν)

theorem reducedLine_eq_one_iff (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n)
    (ν : G →* Fˣ) (hν : ∀ g, ν g ^ n = 1) :
    reducedLine P ν = 1 ↔ ν = 1 := by
  let : CharP (residueField F P) ℓ := characteristic_of_liesOver F P hℓ
  have hn' : (n : residueField F P) ≠ 0 := by
    exact fun h => hn ((CharP.cast_eq_zero_iff (residueField F P) ℓ n).mp h)
  exact (PrimeToResidueTorsion.line_eq_one_iff
    (algebraMap (localRing F P) (residueField F P)) hn' (localLine P ν)
    (fun g => localLine_pow_eq_one P ν g (hν g))).trans (localLine_eq_one_iff P ν)

end Feit.IntegralFiniteLine
