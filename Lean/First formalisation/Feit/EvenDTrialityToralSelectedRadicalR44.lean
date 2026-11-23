import Feit.EvenDTrialityToralOriginalBorelVectorR44
import Feit.SchemeAutomorphismRestrictionR8

/-! Original toral O15 application. The same parameter calculation chooses
one of the checked integral vectors. An injective coordinate dictionary
into the ORIGINAL adjoint cocharacter lattice, with positive integral
scaling, identifies its actual cocharacter. The literal pinned action
then fixes that same cocharacter; its inverse fixes it as well. Published
root-group construction of parabolics/radicals supplies functoriality for
ALL cocharacters, not an unrelated desired stable Borel. Closure gives an
actual action of the original cyclic graph kernel on the chosen radical.

The published interface is the composite MT2011 A.5/A.7/A.9 and 12.2(c),
12.6 root-generator route, pinned in the accompanying source allocation.
The actual lattice/root pairing, pin lift and scheme construction remain
explicit structural model inputs. No pointwise-to-scheme upgrade is made.
Only the graph kernel normalizes the radical; the positive field map is
not asserted to preserve it. No full D4 matched conclusion is claimed. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityToralSelectedRadicalR44
open CategoryTheory
open EvenDOuterTrialityRootCertificateR44 EvenDTrialityToralLatticeBindingR44
open scoped BigOperators
universe v u

private theorem integral_cocharacter_fixed
    {Y : Type} [AddCommGroup Y] (coords : Y →+ Vec)
    (hinj : Function.Injective coords) (A : Mat) (act : Y ≃+ Y)
    (hact : ∀ y, A.mulVec (coords y)=2 • coords (act y))
    (z : Vec) (hz : A.mulVec z=2 • z)
    (y : Y) (m : ℕ) (hcoord : coords y=m • z) : act y=y := by
  apply hinj
  apply nsmul_right_injective (by decide : (2 : ℕ) ≠ 0)
  calc
    (2 : ℕ) • coords (act y) = A.mulVec (coords y) := (hact y).symm
    _ = m • (2 • z) := by rw [hcoord, Matrix.mulVec_smul, hz]
    _ = (2 : ℕ) • (m • z) := smul_comm m 2 z
    _ = (2 : ℕ) • coords y := by rw [hcoord]

private theorem pairing_nsmul (root z : Vec) (m : ℕ) :
    EvenDTrialityA2CocharactersR43.pairing root (m • z)=
      m * EvenDTrialityA2CocharactersR43.pairing root z := by
  unfold EvenDTrialityA2CocharactersR43.pairing
  simp only [Pi.smul_apply, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The original parameter/lift calculation now supplies the SAME actual
cocharacter and graph-kernel radical action. The universal cited radical
functoriality is specialized only after native fixedness is established. -/
theorem original_selected_radical_action
    {L E Q K : Type} [AddCommGroup L] [Group E] [Group Q] [Field K]
    [MulAction E (Multiplicative L →* Kˣ)]
    (pi : E →* Q) (t : Multiplicative L →* Kˣ)
    (F : (Multiplicative L →* Kˣ) → (Multiplicative L →* Kˣ))
    (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : Multiplicative L →* Kˣ), F (g • x)=g • F x)
    (hregular : ∀ g, pi g=1 → g • t=t → g=1)
    (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgraph : (pi gamma)^3=1)
    (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hw : w • F^[r] t=t)
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p)
    (hs : (∏ j, EvenDTrialityA2CocharactersR43.sign (s j))=1)
    (rho : E →* QMat)
    (hcoordinate : castMatrix (outerNumerator p s reverse)=2 • rho gamma)
    (a : L →+ L) (e : L →+ QVec) (he : Function.Injective e)
    (hact : ∀ l, (castMatrix (outerNumerator p s reverse)).mulVec (e l)=2 • e (a l))
    (hdual : ∀ l, (gamma • t) (Multiplicative.ofAdd l)=t (Multiplicative.ofAdd (a l)))
    (weights : Fin 4 → L)
    (hroot : ∀ i j : Fin 4, i<j → t (Multiplicative.ofAdd (weights i-weights j))≠1)
    {C : Type u} [Category.{v} C] {G : C}
    {Y : Type} [AddCommGroup Y]
    (coords : Y →+ Vec) (hcoords : Function.Injective coords)
    (cocharAction : E →* Multiplicative (AddAut Y))
    (hcochar : ∀ y, (outerNumerator p s reverse).mulVec (coords y)=
      2 • coords ((cocharAction gamma).toAdd y))
    (lambda : Fin 4 → Y) (scale : Fin 4 → ℕ)
    (hscale : ∀ j, 0 < scale j)
    (hlambda : ∀ j, coords (lambda j)=
      scale j • regularWitness (outerNumerator p s reverse) j)
    (radical : Y → C) (inc : ∀ y, radical y ⟶ G)
    [∀ y, Mono (inc y)] (lift : E →* Aut G)
    (rootConstructionFunctorial : ∀ (g : E) (y : Y),
      (cocharAction g).toAdd y=y →
      lift g ∈ SchemeAutomorphismNormalizerR8.normalizer (inc y)) :
    gamma^3=1 ∧ gamma*v=v*gamma ∧ v^r=w ∧
    ∃ j : Fin 4,
      (cocharAction gamma).toAdd (lambda j)=lambda j ∧
      (∀ i k : Fin 4, i<k → ∀ b c : Bool,
        EvenDTrialityA2CocharactersR43.pairing
          (EvenDTrialityA2CocharactersR43.root i k b c)
          (coords (lambda j))≠0) ∧
      ∃ graphAction : Subgroup.zpowers (gamma⁻¹) →* Aut (radical (lambda j)),
        ∀ g : Subgroup.zpowers (gamma⁻¹), inc (lambda j) ≫ (lift (g : E)).hom =
          (graphAction g).hom ≫ inc (lambda j) := by
  obtain ⟨hc,hcomm,hpower,j,hj,hregularj⟩ :=
    EvenDTrialityToralOriginalBorelVectorR44.original_parameter_regular_vector
      pi t F hF hcov hregular gamma v w r hgamma hgraph hvW hwW hv hw
      p s reverse hp hs rho hcoordinate a e he hact hdual weights hroot
  have hfixed : (cocharAction gamma).toAdd (lambda j)=lambda j :=
    integral_cocharacter_fixed coords hcoords _ ((cocharAction gamma).toAdd)
      hcochar _ hj _ _ (hlambda j)
  have hinverse : (cocharAction (gamma⁻¹)).toAdd (lambda j)=lambda j := by
    rw [map_inv]
    apply ((cocharAction gamma).toAdd).injective
    change (cocharAction gamma).toAdd ((cocharAction gamma).toAdd.symm (lambda j)) =
      (cocharAction gamma).toAdd (lambda j)
    simpa only [AddEquiv.apply_symm_apply] using hfixed.symm
  have hnormal : lift (gamma⁻¹) ∈
      SchemeAutomorphismNormalizerR8.normalizer (inc (lambda j)) :=
    rootConstructionFunctorial _ _ hinverse
  have hle : Subgroup.zpowers (gamma⁻¹) ≤
      (SchemeAutomorphismNormalizerR8.normalizer (inc (lambda j))).comap lift :=
    (Subgroup.zpowers_le).mpr hnormal
  let ga : Subgroup.zpowers (gamma⁻¹) →* Aut (radical (lambda j)) :=
    SchemeAutomorphismRestrictionR8.action (inc (lambda j))
      (lift.comp (Subgroup.zpowers (gamma⁻¹)).subtype) (fun g => hle g.property)
  refine ⟨hc,hcomm,hpower,j,hfixed,?_,ga,?_⟩
  · intro i k hik b c
    rw [hlambda, pairing_nsmul]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt (hscale j)))
      (hregularj i k hik b c)
  · intro g
    exact SchemeAutomorphismRestrictionR8.action_square (inc (lambda j))
      (lift.comp (Subgroup.zpowers (gamma⁻¹)).subtype) (fun g => hle g.property) g

end Feit.EvenDTrialityToralSelectedRadicalR44
