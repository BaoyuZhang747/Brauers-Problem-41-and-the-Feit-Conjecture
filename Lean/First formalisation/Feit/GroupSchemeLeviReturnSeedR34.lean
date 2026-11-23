import Feit.GroupSchemeInnerCorrectionR12
import Feit.FiniteModelFixedInclusionR12
import Feit.CyclicAutomorphismAmbient

/-! The initial return in the original proper-Levi normalization argument.
The actual pair stabilizer contains the corrected word. Its inner part lies
in the actual rational Levi. The SAME ordered norm therefore lifts to a
rational Levi point, and both return equations hold on group schemes.
The original pair, its normalizer and corrected-word membership remain
explicit application obligations; a return equation is never an input. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviReturnSeedR34
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open CyclicAutomorphismAmbient LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

/-- Pair preservation yields the original rational norm and both scheme returns. -/
theorem exists_return_seed
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hroot : sigma ^ m = F) (y0 : fixedPoints k F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma))
    (hF : FH ≫ i = i ≫ F) :
    let a := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    ∀ (P : Subgroup (Ambient a)),
      (⟨y0, generatorAut a⟩ : Ambient a) ∈ P →
      (∀ z : fixedPoints k F, (SemidirectProduct.inl z : Ambient a) ∈ P →
        z ∈ (fixedMap k i FH F hF).range) →
      ∃ y : fixedPoints k FH,
        pointMap k i y.val = twistedProduct (pointEnd k sigma) y0.val m ∧
        (innerEnd k G y0.val * sigma) ^ m = innerEnd k G (pointMap k i y.val) * F ∧
        tauH ^ m = innerEnd k H y.val * FH := by
  let a := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
  change ∀ P : Subgroup (Ambient a), _
  intro P hword hnormal
  let w : Ambient a := ⟨y0, generatorAut a⟩
  have ha : a ^ m = 1 := fixedAut_power k G K sigma F _ hDomainG m hroot
  have hright : (w ^ m).right = 1 := by
    change (SemidirectProduct.rightHom : Ambient a →* Subgroup.zpowers a) (w ^ m) = 1
    rw [map_pow]
    apply Subtype.ext
    exact ha
  have hw : (SemidirectProduct.inl (w ^ m).left : Ambient a) = w ^ m := by
    apply SemidirectProduct.ext
    · rfl
    · exact hright.symm
  have hin : (SemidirectProduct.inl (w ^ m).left : Ambient a) ∈ P := by
    rw [hw]
    exact P.pow_mem hword m
  obtain ⟨y, hy⟩ := hnormal (w ^ m).left hin
  have hnorm : pointMap k i y.val = twistedProduct (pointEnd k sigma) y0.val m := by
    calc
      pointMap k i y.val = (w ^ m).left.val := congrArg Subtype.val hy
      _ = twistedProduct (pointEnd k sigma) y0.val m :=
        semidirect_power_left (pointEnd k sigma) (Subgroup.zpowers a).subtype
          (inclusion k F) (generatorAut a) (by intro z; rfl) y0 m
  have hreturnG : (innerEnd k G y0.val * sigma) ^ m =
      innerEnd k G (pointMap k i y.val) * F := by
    rw [GroupSchemeInnerCorrectionR12.corrected_power, hroot, ← hnorm]
  have hp : ∀ n : ℕ, (tauH ^ n) ≫ i = i ≫ ((innerEnd k G y0.val * sigma) ^ n) := by
    intro n
    induction n with
    | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
    | succ n ih =>
      calc
        (tauH ^ (n + 1)) ≫ i = (tauH ^ n) ≫ (tauH ≫ i) := by
          simp only [pow_succ', End.mul_def, Category.assoc]
        _ = (tauH ^ n) ≫ (i ≫ (innerEnd k G y0.val * sigma)) := by rw [htau]
        _ = i ≫ ((innerEnd k G y0.val * sigma) ^ (n + 1)) := by
          rw [← Category.assoc, ih]
          simp only [pow_succ', End.mul_def, Category.assoc]
  have hs : (tauH ^ m) ≫ i = (innerEnd k H y.val * FH) ≫ i :=
    ((hp m).trans (congrArg (fun t => i ≫ t) hreturnG)).trans
      (corrected_intertwines k i FH F hF y.val).symm
  refine ⟨y, hnorm, hreturnG, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  exact congrArg (fun t : H ⟶ G => t.hom.hom) hs

end Feit.GroupSchemeLeviReturnSeedR34
