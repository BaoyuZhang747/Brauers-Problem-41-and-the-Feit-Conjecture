import Feit.EvenDTrialityToralOriginalLiftsR44
import Mathlib.CategoryTheory.Endomorphism

/-! Transport the original regular-toral O13 relations through the SAME
characteristic-two pinned lift. Only root/graph operators are lifted into
Aut G. The positive Frobenius remains phi : End G, commuting with those
published pinned operators; no inverse Frobenius is introduced.

For the application G is the original group scheme. The published lift
homomorphism and its finite-field definition are precise source data.
The corrected sigma power and its commutation with the original triality
operator are derived from the same parameter corrections. The actual
fixed-point/outer-coordinate identification is still the O14 application. -/

set_option Elab.async false
namespace Feit.EvenDTrialityToralPinnedSchemeR44
open CategoryTheory

universe u v
variable {C : Type u} [Category.{v} C] (G : C)
  {E : Type*} [Group E]

def rootEnd (lift : E →* Aut G) : E →* End G := (Aut.toEnd G).comp lift

def correctedField (lift : E →* Aut G) (v : E) (phi : End G) : End G :=
  rootEnd G lift v⁻¹ * phi

/-- The exact positive-field power and graph commutation required by the
original skew construction, derived from root relations on the same toral
parameter and the genuine pinned lift. -/
theorem original_scheme_relations
    {Q P : Type*} [Group Q] [MulAction E P]
    (pi : E →* Q) (t : P) (F : P → P) (hF : Function.Injective F)
    (hcov : ∀ (g : E) (x : P), F (g • x)=g • F x)
    (hregular : ∀ g, pi g=1 → g • t=t → g=1)
    (gamma v w : E) (r : ℕ)
    (hgamma : gamma • t=t) (hgraph : (pi gamma)^3=1)
    (hvW : pi v=1) (hwW : pi w=1)
    (hv : v • F t=t) (hw : w • F^[r] t=t)
    (lift : E →* Aut G) (phi Fq : End G)
    (hpin : ∀ g, Commute (rootEnd G lift g) phi)
    (hFq : phi^r=Fq) :
    (rootEnd G lift gamma⁻¹)^3=1 ∧
    (correctedField G lift v phi)^r=rootEnd G lift w⁻¹ * Fq ∧
    Commute (rootEnd G lift gamma⁻¹) (correctedField G lift v phi) := by
  obtain ⟨hc,hcomm,hpower⟩ := EvenDTrialityToralOriginalLiftsR44.original_relations
    pi t F hF hcov hregular gamma v w r hgamma hgraph hvW hwW hv hw
  have hc' : (rootEnd G lift gamma⁻¹)^3=1 := by
    rw [← map_pow, inv_pow, hc, inv_one, map_one]
  have hp' : (correctedField G lift v phi)^r=rootEnd G lift w⁻¹ * Fq := by
    rw [correctedField, (hpin v⁻¹).mul_pow, ← map_pow, inv_pow, hpower, hFq]
  have hcomm' : Commute (rootEnd G lift gamma⁻¹) (rootEnd G lift v⁻¹) :=
    (Commute.inv_inv (show Commute gamma v from hcomm)).map (rootEnd G lift)
  exact ⟨hc',hp',hcomm'.mul_right (hpin gamma⁻¹)⟩

end Feit.EvenDTrialityToralPinnedSchemeR44
