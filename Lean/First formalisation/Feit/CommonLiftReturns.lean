import Feit.CommonLift
import Feit.ProjectiveIntertwiners

/-!
# Pulling ordinary coefficient returns through the common lift

Round-08 `red:compositum`, equation `red:cochain`: a genuine ordinary
return character that kills the embedded normal subgroup gives a function
on the actual quotient. It need not be a homomorphism there. Both upper
and lower matrix returns use this same function. Their factor identity
then forces its coboundary identity.
-/

noncomputable section

namespace Feit.CommonLiftReturns

open Feit.CommonLift Feit.ProjectiveCochains Feit.ProjectiveIntertwiners

variable {V Ω K : Type*} [Group V] [Group Ω] [Field K]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- The quotient cochain uses the already normalized target representatives. -/
def returnCochain (D : Data N U H) (a : Ω →* Kˣ) (q : V ⧸ N) : Kˣ :=
  a (D.targetRepresentative q : Ω)

@[simp] theorem returnCochain_one (D : Data N U H) (a : Ω →* Kˣ) :
    returnCochain D a 1 = 1 := by
  simp [returnCochain]

/-- Triviality on the normal subgroup makes the pullback depend only on its coset. -/
theorem returnCochain_quotient (D : Data N U H) (a : Ω →* Kˣ)
    (ha : ∀ n : N, a (D.embed n) = 1) (v : V) :
    returnCochain D a (QuotientGroup.mk' N v) = a (D.lift v) := by
  simp [returnCochain, Data.lift, map_mul, ha]

/-- The same cochain is available on the lower subgroup without a separate choice. -/
def lowerLift (D : Data N U H) (u : U) : H :=
  ⟨D.lift (u : V), D.lift_mem_lower u.property⟩

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Pullback of the actual upper matrix intertwiner. -/
theorem upper_coefficient_return (D : Data N U H) (a : Ω →* Kˣ)
    (ha : ∀ n : N, a (D.embed n) = 1) (σ : K ≃+* K)
    (R : Ω → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ a R T) :
    HasCoefficientReturn σ
      (fun v => returnCochain D a (QuotientGroup.mk' N v))
      (fun v => R (D.lift v)) T := by
  intro v
  dsimp only
  rw [returnCochain_quotient D a ha]
  exact hT (D.lift v)

/-- Pullback of the lower intertwiner uses exactly the upper quotient cochain. -/
theorem lower_coefficient_return (D : Data N U H) (a : Ω →* Kˣ)
    (ha : ∀ n : N, a (D.embed n) = 1) (σ : K ≃+* K)
    (S : H → (Matrix κ κ K)ˣ) (T : (Matrix κ κ K)ˣ)
    (hT : HasCoefficientReturn σ (fun h : H => a (h : Ω)) S T) :
    HasCoefficientReturn σ
      (fun u : U => returnCochain D a (QuotientGroup.mk' N (u : V)))
      (fun u : U => S (lowerLift D u)) T := by
  intro u
  dsimp only
  rw [returnCochain_quotient D a ha]
  exact hT (lowerLift D u)

/-- The quotient coboundary identity follows from the pulled-back intertwiner
and the associated projective factor; it is not an assumed return property. -/
theorem returnCochain_coboundary [Nonempty ι]
    (D : Data N U H) (a : Ω →* Kˣ)
    (ha : ∀ n : N, a (D.embed n) = 1) (σ : K ≃+* K)
    (R : Ω → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ a R T)
    (f : V ⧸ N → V ⧸ N → Kˣ)
    (hf : HasMatrixFactor
      (fun v w => f (QuotientGroup.mk' N v) (QuotientGroup.mk' N w))
      (fun v => (R (D.lift v) : Matrix ι ι K)))
    (q r : V ⧸ N) :
    coboundary (returnCochain D a) q r = unitAction σ (f q r) / f q r := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N r
  simpa only [coboundary, map_mul] using
    coboundary_eq_of_coefficient_return
      (fun v w => f (QuotientGroup.mk' N v) (QuotientGroup.mk' N w))
      (fun v => returnCochain D a (QuotientGroup.mk' N v)) σ
      (fun v => R (D.lift v)) T hf
      (upper_coefficient_return D a ha σ R T hT) v w

end Feit.CommonLiftReturns
