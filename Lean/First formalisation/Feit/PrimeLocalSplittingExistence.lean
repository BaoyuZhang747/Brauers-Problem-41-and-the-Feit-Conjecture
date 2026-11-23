import Feit.PrimeLocalResidueRootLift

/-! The rational prime has an actual prime in the ring of integers, and
its actual localization, finite residue field and algebraic closure supply
the required coefficient diagram and compatible root inverse. -/

noncomputable section
namespace Feit.NumberFieldModularSystem

open NumberField

variable (F : Type*) [Field F] [NumberField F]
  {ℓ n m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F]

theorem exists_prime_system_rootLift (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n) (hnm : n ∣ m) :
    ∃ (P : Ideal (𝓞 F)) (hP : P.IsPrime),
      letI := hP
      P.LiesOver (Ideal.span {(ℓ : ℤ)}) ∧
        DVRModularSystem (localRing F P) F (residueField F P) ∧
        Finite (residueField F P) ∧
        CompatibleResidueRootLift (localRing F P) (splittingResidueField P) n := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) (Ideal.span {(ℓ : ℤ)})
  let := hP
  let := hPo
  refine ⟨P, inferInstance, hPo, systemOfLiesOver F P hℓ,
    finite_of_liesOver F P hℓ, ?_⟩
  exact compatibleRootLift_of_cyclotomic (m := m) P hℓ hn hnm

theorem exists_prime_system_primeRegularRootLift
    (G : Type*) [Group G] [Finite G]
    (hℓ : ℓ.Prime) (hcard : Nat.card G ∣ m) :
    ∃ (P : Ideal (𝓞 F)) (hP : P.IsPrime),
      letI := hP
      P.LiesOver (Ideal.span {(ℓ : ℤ)}) ∧
        DVRModularSystem (localRing F P) F (residueField F P) ∧
        Finite (residueField F P) ∧
        CompatibleResidueRootLift (localRing F P) (splittingResidueField P)
          (primeRegularExponent ℓ G) := by
  exact exists_prime_system_rootLift (m := m) F hℓ
    (Nat.not_dvd_ordCompl hℓ Nat.card_pos.ne')
    ((Nat.ordCompl_dvd (Nat.card G) ℓ).trans hcard)

end Feit.NumberFieldModularSystem
