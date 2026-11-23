import Feit.InvariantLowerCyclotomicModelR13
import Feit.CoinducedCoefficientComparisonR13

/-! The one comparison of the constructed lower model induces the actual
comparison of both parabolic function spaces and their two-branch operators. -/

noncomputable section
namespace Feit.InvariantLowerInducedComparisonR13

open InvariantLowerFiniteCoverR13 InvariantLowerCyclotomicModelR13
  CoinducedCoefficientComparisonR13 FiniteFunctionRadicalTraceR12
  RadicalSumAutomorphismCovarianceR12

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))

variable {G : Type*} [Group G]

def inducedComparison (P : Subgroup G) (π : P →* L) :
    Representation.Equiv (Representation.coind P.subtype (τ.comp π))
      (Representation.coind P.subtype
        ((coordinateScalarExtension cyclotomicClosure.subtype (normal L τ hinv hB)).comp π)) :=
  inflatedEquiv P π τ _ (normalComparison L τ hinv hB)

theorem inducedComparison_apply (P : Subgroup G) (π : P →* L)
    (f : Representation.coindV P.subtype (τ.comp π)) (x : G) :
    (inducedComparison L τ hinv hB P π f).val x =
      (comparison L τ hinv hB).toLinearEquiv (f.val x) := rfl

variable [Fintype G]

theorem transport_comparison (h : H) (a : MulAut G) (f : G → V) :
    pointwise (comparison L τ hinv hB).toLinearEquiv
      (transport a (originalProjective L τ hinv h : Module.End ℂ V) f) =
      transport a (complexProjective L τ hinv hB h)
        (pointwise (comparison L τ hinv hB).toLinearEquiv f) :=
  pointwise_transport (comparison L τ hinv hB).toLinearEquiv a _ _
    (comparison_projective L τ hinv hB h) f

theorem upper_comparison (h : H) (a : MulAut G) (U : Subgroup G)
    (c : ℂ) (b : Bool) (f : G → V) :
    pointwise (comparison L τ hinv hB).toLinearEquiv
      (if b then (c • leftRadicalSum U)
        (transport a (originalProjective L τ hinv h : Module.End ℂ V) f)
      else transport a (originalProjective L τ hinv h : Module.End ℂ V) f) =
      if b then (c • leftRadicalSum U)
        (transport a (complexProjective L τ hinv hB h)
          (pointwise (comparison L τ hinv hB).toLinearEquiv f))
      else transport a (complexProjective L τ hinv hB h)
        (pointwise (comparison L τ hinv hB).toLinearEquiv f) :=
  pointwise_upper (comparison L τ hinv hB).toLinearEquiv a _ _
    (comparison_projective L τ hinv hB h) U c b f

end Feit.InvariantLowerInducedComparisonR13
