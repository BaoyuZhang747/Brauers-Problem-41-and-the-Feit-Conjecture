import Feit.TypeA4PairPointCentralizerFrobeniusR22

/-! Fixed points of the SAME point centralizer are the literal centralizer
of that point inside the SAME corrected-Frobenius fixed group. The maps
only reorder two subtype conditions and preserve every underlying matrix.
No properness of the fixed centralizer or finite-E8 identification follows. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFixedPointCentralizerR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairMatrixPointCentralizerR22 TypeA4PairPointCentralizerFrobeniusR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]
variable (n : ℕ)

def fixedRootGroup : Subgroup (rootGenerated k) :=
  (correctedRootFrobenius k p n).toMonoidHom.eqLocus (MonoidHom.id _)

variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)
variable (hfixed : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
  matrixPointInRootGroup k hζ)

def pointInFixedRootGroup : fixedRootGroup k p n :=
  ⟨matrixPointInRootGroup k hζ, hfixed⟩

def centralizerInFixedRootGroup : Subgroup (fixedRootGroup k p n) :=
  Subgroup.centralizer ({pointInFixedRootGroup k p n hζ hfixed} : Set _)

def fixedCentralizerEquiv (F : MulAut (pointCentralizer hζ))
    (hF : ∀ u : pointCentralizer hζ,
      (F u).val = correctedRootFrobenius k p n u.val) :
    fixedCentralizer k hζ F ≃* centralizerInFixedRootGroup k p n hζ hfixed := by
  let toFixed (u : fixedCentralizer k hζ F) : fixedRootGroup k p n :=
    ⟨u.val.val, by
      have hu : F u.val = u.val := u.property
      exact (hF u.val).symm.trans (congrArg Subtype.val hu)⟩
  let forward (u : fixedCentralizer k hζ F) :
      centralizerInFixedRootGroup k p n hζ hfixed :=
    ⟨toFixed u, by
      rintro v rfl
      apply Subtype.ext
      exact (mem_pointCentralizer_iff k hζ u.val.val).mp u.val.property⟩
  let toCentralizer (v : centralizerInFixedRootGroup k p n hζ hfixed) :
      pointCentralizer hζ :=
    ⟨v.val.val, (mem_pointCentralizer_iff k hζ v.val.val).mpr (by
      have hv := v.property (pointInFixedRootGroup k p n hζ hfixed) rfl
      exact congrArg Subtype.val hv)⟩
  let backward (v : centralizerInFixedRootGroup k p n hζ hfixed) :
      fixedCentralizer k hζ F :=
    ⟨toCentralizer v, by
      change F (toCentralizer v) = toCentralizer v
      apply Subtype.ext
      exact (hF (toCentralizer v)).trans v.val.property⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }

theorem fixedCentralizerEquiv_val (F : MulAut (pointCentralizer hζ))
    (hF : ∀ u : pointCentralizer hζ,
      (F u).val = correctedRootFrobenius k p n u.val)
    (u : fixedCentralizer k hζ F) :
    (fixedCentralizerEquiv k p n hζ hfixed F hF u).val.val = u.val.val := rfl

theorem exists_fixedPointCentralizer (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
        positiveLiftInRootGroup k ^ n ∧
      ∃ hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
          matrixPointInRootGroup k hζ,
      ∃ F : MulAut (pointCentralizer hζ),
        (∀ u : pointCentralizer hζ,
          (F u).val = correctedRootFrobenius k p n u.val) ∧
        ∃ e : fixedCentralizer k hζ F ≃* centralizerInFixedRootGroup k p n hζ hD,
          (∀ u, (e u).val.val = u.val.val) ∧
          ∃ s : fixedCentralizer k hζ F,
            s.val = pointInCentralizer k hζ ∧
            (e s).val = pointInFixedRootGroup k p n hζ hD ∧
            orderOf s = 5 ∧ orderOf (e s) = 5 := by
  obtain ⟨n, hn, hcoeff, F, hF, s, hs, horder⟩ :=
    exists_correctedCentralizerFrobenius k hζ p hp
  have hC : F (pointInCentralizer k hζ) = pointInCentralizer k hζ := by
    have h : F s.val = s.val := s.property
    simpa only [hs] using h
  have hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ :=
    (hF (pointInCentralizer k hζ)).symm.trans (congrArg Subtype.val hC)
  let e := fixedCentralizerEquiv k p n hζ hD F hF
  have he : (e s).val = pointInFixedRootGroup k p n hζ hD :=
    Subtype.ext (congrArg (fun u : pointCentralizer hζ => u.val) hs)
  exact ⟨n, hn, hcoeff, hD, F, hF, e, (fun _ => rfl), s, hs, he, horder,
    (e.orderOf_eq s).trans horder⟩

end Feit.TypeA4PairFixedPointCentralizerR22
