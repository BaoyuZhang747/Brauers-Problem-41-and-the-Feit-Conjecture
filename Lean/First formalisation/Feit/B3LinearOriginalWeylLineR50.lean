import Feit.B3LinearOriginalKappaR50
import Mathlib.GroupTheory.SemidirectProduct

/-! The original order-four product line has exactly the two uniform sign
patterns in its signed-permutation stabilizer. This is a finite coordinate
calculation; the standard B3 Weyl-coordinate and split normalizer dictionaries
remain established source inputs. The extension taking value one on a genuine
normalizer section is constructed by the existing semidirect-product API. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalWeylLineR50
open B3LinearOriginalKappaR50
variable {H : Type*} [CommGroup H]

def invertCoordinates (c : Fin 3 → Bool) (a : Fin 3 → H) : Fin 3 → H :=
  fun i => if c i=true then (a i)⁻¹ else a i

private theorem invert_mul (c : Fin 3 → Bool) (a b : Fin 3 → H) :
    invertCoordinates c (a*b)=invertCoordinates c a*invertCoordinates c b := by
  funext i
  by_cases h : c i=true <;> simp [invertCoordinates,h,mul_inv_rev,mul_comm]

private theorem invert_single (c : Fin 3 → Bool) (i : Fin 3) (x : H) :
    invertCoordinates c (fun j => if j=i then x else 1)=
      (fun j => if j=i then (if c i=true then x⁻¹ else x) else 1) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [invertCoordinates]
  · simp [invertCoordinates,h]

variable (g : H) (hg : ∀ x : H, ∃ n : ℕ, g^n=x)
  (kappa : H →* ℂˣ) (hkg : (kappa g : ℂ)=Complex.I)

def lineInvariant (c : Fin 3 → Bool) : Prop :=
  ∀ a : Fin 3 → H, IsSquare (∏ i,a i) →
    kappa (∏ i,invertCoordinates c a i)=kappa (∏ i,a i)

include hkg in
theorem partial_inversion_not_fixed (c : Fin 3 → Bool) (i j : Fin 3)
    (hi : c i=true) (hj : c j=false) : ¬lineInvariant kappa c := by
  intro h
  let ai : Fin 3 → H := fun k => if k=i then g else 1
  let aj : Fin 3 → H := fun k => if k=j then g else 1
  have ha : (∏ k,(ai*aj) k)=g*g := by
    change (∏ k, ai k*aj k)=g*g
    rw [Finset.prod_mul_distrib]
    simp [ai,aj]
  have hb : (∏ k,invertCoordinates c (ai*aj) k)=1 := by
    rw [invert_mul]
    simp only [Pi.mul_apply,Finset.prod_mul_distrib]
    dsimp [ai,aj]
    rw [invert_single,invert_single]
    simp [hi,hj]
  have hh := h (ai*aj) (by rw [ha]; exact ⟨g,rfl⟩)
  rw [ha,hb,map_one,map_mul] at hh
  have hc := congrArg (fun z : ℂˣ => (z:ℂ)) hh
  norm_num [hkg,Complex.I_sq,←pow_two] at hc

include hg hkg in
theorem original_sign_patterns (c : Fin 3 → Bool) :
    lineInvariant kappa c ↔ (∀ i,c i=false) ∨ (∀ i,c i=true) := by
  constructor
  · intro h
    by_cases hf : ∀ i,c i=false
    · exact Or.inl hf
    · right
      obtain ⟨i,hi⟩ := not_forall.mp hf
      have hit : c i=true := by cases hh : c i <;> simp_all
      intro j
      by_contra hj
      have hjf : c j=false := by cases hh : c j <;> simp_all
      exact partial_inversion_not_fixed g kappa hkg c i j hit hjf h
  · rintro (hf|ht) a ha
    · simp [invertCoordinates,hf]
    · simp only [invertCoordinates,ht,ite_true,Finset.prod_inv_distrib,map_inv]
      have hs := original_square_kappa_square g hg kappa hkg (∏ i,a i) ha
      have hu : kappa (∏ i,a i)*kappa (∏ i,a i)=1 := by
        apply Units.ext
        simpa only [Units.val_mul,Units.val_one,pow_two] using hs
      exact inv_eq_of_mul_eq_one_left hu

include hg hkg in
theorem original_signed_permutation_stabilizer (w : Equiv.Perm (Fin 3)) (c : Fin 3 → Bool) :
    (∀ a : Fin 3 → H, IsSquare (∏ i,a i) →
      kappa (∏ i,invertCoordinates c (fun j => a (w j)) i)=kappa (∏ i,a i)) ↔
      (∀ i,c i=false) ∨ (∀ i,c i=true) := by
  rw [←original_sign_patterns g hg kappa hkg c]
  constructor
  · intro h a ha
    let b : Fin 3 → H := fun i => a (w.symm i)
    have hb : (∏ i,b i)=(∏ i,a i) := Equiv.prod_comp w.symm a
    have hc : (fun i => b (w i))=a := by funext i; exact congrArg a (w.symm_apply_apply i)
    have hh := h b (by rw [hb]; exact ha)
    rw [hc,hb] at hh
    exact hh
  · intro h a ha
    have hb : (∏ i,a (w i))=(∏ i,a i) := Equiv.prod_comp w a
    have hh := h (fun i => a (w i)) (by rw [hb]; exact ha)
    rw [hb] at hh
    exact hh

include hg hkg in
theorem original_square_product_rational {B : Type*}
    (coord : B → Fin 3 → H) (beta : B → ℂˣ)
    (hbeta : ∀ b, beta b=kappa (∏ i,coord b i))
    (hsquare : ∀ b, IsSquare (∏ i,coord b i)) (b : B) :
    ∃ a : ℚ, (beta b : ℂ)=(a : ℂ) := by
  have hs := original_square_kappa_square g hg kappa hkg (∏ i,coord b i) (hsquare b)
  rw [hbeta]
  rcases sq_eq_one_iff.mp hs with h|h
  · exact ⟨1,by simpa using h⟩
  · exact ⟨-1,by simpa using h⟩

theorem uniform_signed_permutation_card : Fintype.card (Equiv.Perm (Fin 3) × Bool)=12 := by
  decide

section SplitNormalizer
variable {T W N : Type*} [Group T] [Group W] [Group N]
  (action : W →* MulAut T) (line : T →* ℂˣ)
  (hinv : ∀ w t, line (action w t)=line t)

include hinv in
def splitLine : T ⋊[action] W →* ℂˣ :=
  SemidirectProduct.lift line (1 : W →* ℂˣ) (by
    intro w
    apply MonoidHom.ext
    intro t
    change line (action w t)=(1:ℂˣ)*line t*(1:ℂˣ)⁻¹
    simpa only [one_mul,inv_one,mul_one] using hinv w t)

theorem splitLine_base (t : T) : splitLine action line hinv (SemidirectProduct.inl t)=line t :=
  SemidirectProduct.lift_inl _ _ _ _

theorem splitLine_section (w : W) : splitLine action line hinv (SemidirectProduct.inr w)=1 :=
  SemidirectProduct.lift_inr _ _ _ _

theorem original_section_cocycle (sectionMap : W →* N) (extension : N →* ℂˣ) (w v : W) :
    extension (sectionMap w*sectionMap v*(sectionMap (w*v))⁻¹)=1 := by
  rw [←map_mul,mul_inv_cancel,map_one]

/-- The genuine matrix section is in the SO-derived quotient. Spin lifts need
not themselves form a section; inflation kills their projected defect. -/
theorem original_inflated_section_cocycle {S : Type*} [Group S]
    (project : N →* S) (sectionMap : W →* S) (lift : W → N)
    (hlift : ∀ w, project (lift w)=sectionMap w)
    (extension : S →* ℂˣ) (w v : W) :
    extension (project (lift w*lift v*(lift (w*v))⁻¹))=1 := by
  have hp : project (lift w*lift v*(lift (w*v))⁻¹)=
      sectionMap w*sectionMap v*(sectionMap (w*v))⁻¹ := by
    rw [map_mul,map_mul,map_inv,hlift,hlift,hlift]
  rw [hp]
  exact original_section_cocycle sectionMap extension w v

end SplitNormalizer

set_option pp.maxSteps 20000 in
#check original_sign_patterns
set_option pp.maxSteps 20000 in
#check splitLine
#check original_section_cocycle
end Feit.B3LinearOriginalWeylLineR50
