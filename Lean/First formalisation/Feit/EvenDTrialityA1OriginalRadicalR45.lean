import Feit.EvenDTrialityA1OriginalLiftsR45
import Feit.EvenDTrialityA1PinnedTransportR45
import Feit.EvenDTrialityToralSelectedRadicalR44

/-! The actual A1 O13/O15 join on the SAME parameter, positive root,
original correcting operators and adjoint cocharacter dictionary. Pair
regularity yields the correction relations. The six checked Weyl words
select a cocharacter with zero roots exactly the original A1 root pair.
Its positive integral lift is fixed by the original graph operator, so
the standard root-generator construction gives the literal graph-kernel
action on its radical. No toral-regularity hypothesis is used for A1.

The coordinates here are after the manuscript's pinned normalization;
if triality has inverse orientation one chooses its inverse generator.
Actual lattice/pairing/root-scheme covariance and the adapted-positive-base
application of MT12.2/12.6 remain precise structural model bindings.
The positive field operator need not preserve the radical. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityA1OriginalRadicalR45
open CategoryTheory EvenDOuterTrialityRootCertificateR44
open EvenDTrialityA2CocharactersR43 (root pairing)
open EvenDTrialityA1PinnedTransportR45
universe u v

private theorem pairing_scale (alpha z : Vec) (m : ℕ) :
    pairing alpha (m • z)=(m : ℤ)*pairing alpha z := by
  unfold pairing
  simp only [Pi.smul_apply,nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Original A1 correction and the SAME selected proper-Levi radical.
Neither the correction relations, graph stability nor zero-root conclusion
is assumed. -/
theorem original_A1_radical
    {E Q P : Type} [Group E] [Group Q] [MulAction E P] [MulAction E Vec]
    (pi : E →* Q) (t : P) (F : P → P) (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : P), F (g • x)=g • F x)
    (i j : Fin 4) (hij : i<j) (u v : Bool)
    (reflection : E)
    (hW : ∀ g, pi g=1 → g • t=t → g=1 ∨ g=reflection)
    (hreflection : reflection • root i j u v ≠ root i j u v)
    (gamma a w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgammaRoot : gamma • root i j u v=root i j u v)
    (hgraph : (pi gamma)^3=1) (haW : pi a=1) (hwW : pi w=1)
    (ha : a • F t=t) (haRoot : a • root i j u v=root i j u v)
    (hw : w • F^[r] t=t) (hwRoot : w • root i j u v=root i j u v)
    (hrootCoordinate : ∀ z : Vec, gammaNumerator.mulVec z=2 • (gamma • z))
    {C : Type u} [Category.{v} C] {G : C}
    {Y : Type} [AddCommGroup Y]
    (coords : Y →+ Vec) (hcoords : Function.Injective coords)
    (cocharAction : E →* Multiplicative (AddAut Y))
    (hcochar : ∀ y, gammaNumerator.mulVec (coords y)=
      2 • coords ((cocharAction gamma).toAdd y))
    (lambda : Fin 6 → Y) (scale : Fin 6 → ℕ)
    (hscale : ∀ k, 0<scale k)
    (hlambda : ∀ k, coords (lambda k)=scale k • selectedParabolic k)
    (radical : Y → C) (inc : ∀ y, radical y ⟶ G)
    [∀ y, Mono (inc y)] (lift : E →* Aut G)
    (rootConstructionFunctorial : ∀ (g : E) (y : Y),
      (cocharAction g).toAdd y=y →
      lift g ∈ SchemeAutomorphismNormalizerR8.normalizer (inc y)) :
    gamma^3=1 ∧ gamma*a=a*gamma ∧ a^r=w ∧
    ∃ k : Fin 6,
      (word k).mulVec (root i j u v)=alpha2 ∧
      (cocharAction gamma).toAdd (lambda k)=lambda k ∧
      (∀ x y : Fin 4, x<y → ∀ b c : Bool,
        pairing (root x y b c) (coords (lambda k))=0 ↔
          root x y b c=root i j u v ∨ root x y b c= -root i j u v) ∧
      ∃ graphAction : Subgroup.zpowers (gamma⁻¹) →* Aut (radical (lambda k)),
        ∀ g : Subgroup.zpowers (gamma⁻¹), inc (lambda k) ≫ (lift (g : E)).hom=
          (graphAction g).hom ≫ inc (lambda k) := by
  obtain ⟨hc,hcomm,hpower⟩ := EvenDTrialityA1OriginalLiftsR45.original_relations
    pi t (root i j u v) F hF hcov reflection hW hreflection gamma a w r
    hgamma hgammaRoot hgraph haW hwW ha haRoot hw hwRoot
  have hfixroot : gammaNumerator.mulVec (root i j u v)=2 • root i j u v := by
    rw [hrootCoordinate,hgammaRoot]
  obtain ⟨k,hword,hfixed,_,hzero⟩ := original_fixed_root_parabolic i j hij u v hfixroot
  have hfix : (cocharAction gamma).toAdd (lambda k)=lambda k := by
    apply hcoords
    apply nsmul_right_injective (by decide : (2 : ℕ)≠0)
    calc
      (2 : ℕ) • coords ((cocharAction gamma).toAdd (lambda k)) =
          gammaNumerator.mulVec (coords (lambda k)) := (hcochar _).symm
      _ = scale k • (2 • selectedParabolic k) := by
        rw [hlambda,Matrix.mulVec_smul,hfixed]
      _ = (2 : ℕ) • coords (lambda k) := by
        rw [hlambda]; exact smul_comm (scale k) 2 _
  have hinv : (cocharAction (gamma⁻¹)).toAdd (lambda k)=lambda k := by
    rw [map_inv]
    apply ((cocharAction gamma).toAdd).injective
    change (cocharAction gamma).toAdd ((cocharAction gamma).toAdd.symm (lambda k))=
      (cocharAction gamma).toAdd (lambda k)
    simpa only [AddEquiv.apply_symm_apply] using hfix.symm
  have hnormal := rootConstructionFunctorial (gamma⁻¹) (lambda k) hinv
  have hle : Subgroup.zpowers (gamma⁻¹) ≤
      (SchemeAutomorphismNormalizerR8.normalizer (inc (lambda k))).comap lift :=
    Subgroup.zpowers_le.mpr hnormal
  let ga : Subgroup.zpowers (gamma⁻¹) →* Aut (radical (lambda k)) :=
    SchemeAutomorphismRestrictionR8.action (inc (lambda k))
      (lift.comp (Subgroup.zpowers (gamma⁻¹)).subtype) (fun g => hle g.property)
  refine ⟨hc,hcomm,hpower,k,hword,hfix,?_,ga,?_⟩
  · intro x y hxy b c
    rw [hlambda,pairing_scale]
    have hm : (scale k : ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hscale k))
    simpa only [mul_eq_zero,hm,false_or] using hzero x y hxy b c
  · intro g
    exact SchemeAutomorphismRestrictionR8.action_square (inc (lambda k))
      (lift.comp (Subgroup.zpowers (gamma⁻¹)).subtype) (fun g => hle g.property) g

end Feit.EvenDTrialityA1OriginalRadicalR45
