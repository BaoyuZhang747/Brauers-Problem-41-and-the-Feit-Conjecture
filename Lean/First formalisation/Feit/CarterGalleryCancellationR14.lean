import Feit.CarterGalleryRootCertificatesR14
import Feit.CarterMovingGalleryRootTraceR14

/-! The root branch of the moving-gallery induction, using the same literal
Nat-indexed prefixes. Positivity and inversion certificates are derived from
actual additive lengths and wall signs. Gamma covariance and the original
no-negative-overlap condition remain explicit geometric obligations. -/
noncomputable section
open scoped BigOperators
namespace Feit.CarterGalleryCancellationR14
open RootCoxeterLengthR14 CarterThetaWordInductionR14

variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)
  (hsimple : ∀ i : b.support,
    e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)
  (n : ℕ → W) (k : ℕ)
  (htotal : cs.length (representativeWord n k) =
    ∑ i ∈ Finset.range k, cs.length (n i))
  (a : Fin k → I) (ha : ∀ j : Fin k, b.IsPos (a j))
  (hwall : ∀ j : Fin k, ¬ b.IsPos (rootAction P e (n j) (a j)))
  (v : W) (Gamma GammaV : Set I) (GammaCurrent : Fin k → Set I)
  (hcov : ∀ i, rootAction P e v i ∈ GammaV ↔ i ∈ Gamma)
  (hcurrent : ∀ (j : Fin k) i,
    rootAction P e (representativeWord n j * v) i ∈ GammaCurrent j ↔ i ∈ Gamma)
  (hno : ∀ beta ∈ GammaV, b.IsPos beta →
    ¬ b.IsPos (rootAction P e (representativeWord n k) beta) →
      b.IsPos (rootAction P e v⁻¹ beta))

include hsimple htotal ha hwall hcov hcurrent hno in
theorem negative_branch (j : Fin k)
    (hneg : ¬ b.IsPos (rootAction P e ((representativeWord n j * v)⁻¹) (a j))) :
    rootAction P e ((representativeWord n j * v)⁻¹) (a j) ∉ Gamma ∧
      a j ∉ GammaCurrent j := by
  have hc := CarterGalleryRootCertificatesR14.gallery_root_certificates
    P b cs e hsimple n k htotal a ha hwall j
  have happly (w : W) : P.weylGroupToPerm (e w) = rootAction P e w := rfl
  have htrace := CarterMovingGalleryRootTraceR14.canceled_root_and_wall P b
    (e (representativeWord n k)) (e v) (e (representativeWord n j))
    (a j) Gamma GammaV (GammaCurrent j)
    (by simpa only [happly] using hcov)
    (by simpa only [← map_mul, happly] using hcurrent j)
    (by simpa only [← map_inv, happly] using hc.1)
    (by simpa only [← map_inv, happly] using hc.2)
    (by simpa only [← map_inv, happly] using hno)
    (by simpa only [← map_inv, ← map_mul, happly] using hneg)
  simpa only [← map_inv, ← map_mul, happly] using htrace

include hsimple htotal ha hwall hcov hcurrent hno in
/-- The local sign alternative required before invoking the actual Carter wall
formula. The negative case includes both original and current-pair exclusions. -/
theorem wall_branch (j : Fin k) :
    b.IsPos (rootAction P e ((representativeWord n j * v)⁻¹) (a j)) ∨
      (¬ b.IsPos (rootAction P e ((representativeWord n j * v)⁻¹) (a j)) ∧
        rootAction P e ((representativeWord n j * v)⁻¹) (a j) ∉ Gamma ∧
          a j ∉ GammaCurrent j) := by
  by_cases h : b.IsPos (rootAction P e ((representativeWord n j * v)⁻¹) (a j))
  · exact Or.inl h
  · exact Or.inr ⟨h, negative_branch P b cs e hsimple n k htotal a ha hwall
      v Gamma GammaV GammaCurrent hcov hcurrent hno j h⟩

end Feit.CarterGalleryCancellationR14
