import Feit.RootCoxeterLengthR14

/-! Root certificates derived from actual additive gallery lengths and wall signs.
No prefix-root positivity or total inversion certificate is supplied. Actual
relative-wall/gallery existence and the wall-sign facts remain geometric tasks. -/
noncomputable section
open scoped BigOperators
namespace Feit.CarterGalleryRootCertificatesR14
open RootCoxeterLengthR14 CarterThetaWordInductionR14

variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)

theorem reflected_self_pos_iff (a : I) :
    b.IsPos (P.reflectionPerm a a) ↔ ¬ b.IsPos a := by
  change (0 < b.height (P.reflectionPerm a a)) ↔ ¬ (0 < b.height a)
  have hh : b.height (P.reflectionPerm a a) = -b.height a := b.height_reflectionPerm_self a
  have hn := b.height_ne_zero a
  rw [hh]
  omega

theorem rootAction_reflected_self (w : W) (a : I) :
    rootAction P e w (P.reflectionPerm a a) =
      P.reflectionPerm (rootAction P e w a) (rootAction P e w a) := by
  simpa only [map_mul, Equiv.Perm.mul_apply, rootAction_reflection]
    using rootAction_reflection_self P e w a

theorem rootAction_inv_cancel (w : W) (a : I) :
    rootAction P e w (rootAction P e w⁻¹ a) = a := by
  rw [map_inv]
  exact (rootAction P e w).apply_symm_apply a

variable (hsimple : ∀ i : b.support,
  e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)

include hsimple in
theorem negative_of_additive (u v : W)
    (hlen : cs.length (u * v) = cs.length u + cs.length v)
    (a : I) (ha : b.IsPos a) (hv : ¬ b.IsPos (rootAction P e v a)) :
    ¬ b.IsPos (rootAction P e (u * v) a) := by
  apply (negative_iff_length_mul_reflection_lt P b cs e hsimple (u * v) a ha).mpr
  apply CoxeterGalleryCertificatesR14.right_length_decrease_of_additive cs u v _ hlen
  exact (negative_iff_length_mul_reflection_lt P b cs e hsimple v a ha).mp hv

include hsimple in
/-- The positivity of alpha is essential. If p inverse(alpha) were negative,
its negative would be inverted by p but not by t*p, contradicting additivity. -/
theorem inverse_wall_root_pos (t p : W) (a : I) (ha : b.IsPos a)
    (hlen : cs.length (t * p) = cs.length t + cs.length p)
    (ht : ¬ b.IsPos (rootAction P e t a)) :
    b.IsPos (rootAction P e p⁻¹ a) := by
  let beta := rootAction P e p⁻¹ a
  have hc : rootAction P e p beta = a := rootAction_inv_cancel P e p a
  change b.IsPos beta
  by_contra hbeta
  have hpos : b.IsPos (P.reflectionPerm beta beta) :=
    (reflected_self_pos_iff P b beta).mpr hbeta
  have hneg : ¬ b.IsPos (rootAction P e p (P.reflectionPerm beta beta)) := by
    rw [rootAction_reflected_self, hc]
    intro h
    exact ((reflected_self_pos_iff P b a).mp h) ha
  have htotal := negative_of_additive P b cs e hsimple t p hlen
    (P.reflectionPerm beta beta) hpos hneg
  apply htotal
  rw [map_mul, Equiv.Perm.mul_apply, rootAction_reflected_self, hc,
    rootAction_reflected_self]
  exact (reflected_self_pos_iff P b (rootAction P e t a)).mpr ht

include hsimple in
/-- Both certificates consumed by RootTrace are derived from the same finite
length certificate and the actual negative image of each positive wall root. -/
theorem gallery_root_certificates (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, cs.length (n i))
    (a : Fin k → I) (ha : ∀ j : Fin k, b.IsPos (a j))
    (hwall : ∀ j : Fin k, ¬ b.IsPos (rootAction P e (n j) (a j))) :
    ∀ j : Fin k, b.IsPos (rootAction P e (representativeWord n j)⁻¹ (a j)) ∧
      ¬ b.IsPos (rootAction P e (representativeWord n k)
        (rootAction P e (representativeWord n j)⁻¹ (a j))) := by
  intro j
  have hlen := CoxeterGalleryCertificatesR14.length_step_eq cs n k htotal j j.isLt
  have hpos := inverse_wall_root_pos P b cs e hsimple (n j)
    (representativeWord n j) (a j) (ha j) hlen (hwall j)
  have hnext : ¬ b.IsPos (rootAction P e (representativeWord n (j + 1))
      (rootAction P e (representativeWord n j)⁻¹ (a j))) := by
    simpa only [representativeWord, map_mul, Equiv.Perm.mul_apply, rootAction_inv_cancel]
      using hwall j
  refine ⟨hpos, ?_⟩
  exact prefix_negative P b cs e hsimple n k htotal (j + 1) j.isLt
    (rootAction P e (representativeWord n j)⁻¹ (a j)) hpos hnext

end Feit.CarterGalleryRootCertificatesR14
