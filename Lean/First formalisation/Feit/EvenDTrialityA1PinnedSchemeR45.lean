import Feit.EvenDTrialityA1OriginalLiftsR45
import Feit.EvenDTrialityToralPinnedSchemeR44

/-! Bind the original A1 positive-root corrections to the actual pinned
scheme lift. Unlike the toral caller, the parameter may have Weyl stabilizer
W(A1); its SAME chosen positive root removes that ambiguity. The output is
the exact positive corrected-field power, graph cube and commutation used
by the already checked skew geometry. No inverse Frobenius morphism, new
field operator or replacement of the original root parameter is used. -/

set_option Elab.async false
namespace Feit.EvenDTrialityA1PinnedSchemeR45
open CategoryTheory EvenDTrialityToralPinnedSchemeR44
universe u v

variable {C : Type u} [Category.{v} C] (G : C)
  {E Q P R : Type} [Group E] [Group Q] [MulAction E P] [MulAction E R]

/-- The literal A1 source tuple gives the scheme equations, with the
residual inverse w twist still present in the original Frobenius. -/
theorem original_scheme_relations
    (pi : E →* Q) (t : P) (delta : R) (F : P → P)
    (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : P), F (g • x)=g • F x)
    (reflection : E)
    (hW : ∀ g, pi g=1 → g • t=t → g=1 ∨ g=reflection)
    (hreflection : reflection • delta≠delta)
    (gamma a w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgammaRoot : gamma • delta=delta)
    (hgraph : (pi gamma)^3=1) (haW : pi a=1) (hwW : pi w=1)
    (ha : a • F t=t) (haRoot : a • delta=delta)
    (hw : w • F^[r] t=t) (hwRoot : w • delta=delta)
    (lift : E →* Aut G) (phi Fq : End G)
    (hpin : ∀ g, Commute (rootEnd G lift g) phi) (hFq : phi^r=Fq) :
    (rootEnd G lift gamma⁻¹)^3=1 ∧
    (correctedField G lift a phi)^r=rootEnd G lift w⁻¹ * Fq ∧
    Commute (rootEnd G lift gamma⁻¹) (correctedField G lift a phi) := by
  obtain ⟨hc,hcomm,hpower⟩ := EvenDTrialityA1OriginalLiftsR45.original_relations
    pi t delta F hF hcov reflection hW hreflection gamma a w r
    hgamma hgammaRoot hgraph haW hwW ha haRoot hw hwRoot
  have hc' : (rootEnd G lift gamma⁻¹)^3=1 := by
    rw [← map_pow,inv_pow,hc,inv_one,map_one]
  have hp' : (correctedField G lift a phi)^r=rootEnd G lift w⁻¹ * Fq := by
    rw [correctedField,(hpin a⁻¹).mul_pow,← map_pow,inv_pow,hpower,hFq]
  have hm : Commute (rootEnd G lift gamma⁻¹) (rootEnd G lift a⁻¹) :=
    (Commute.inv_inv (show Commute gamma a from hcomm)).map (rootEnd G lift)
  exact ⟨hc',hp',hm.mul_right (hpin gamma⁻¹)⟩

end Feit.EvenDTrialityA1PinnedSchemeR45
