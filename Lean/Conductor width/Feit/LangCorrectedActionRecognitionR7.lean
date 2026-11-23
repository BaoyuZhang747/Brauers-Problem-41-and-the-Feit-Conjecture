import Feit.InnerTwistFixedCoordinatesR6

/-! Exact recognition of an inner-corrected action after the SAME Lang
coordinate change. The actual conjugating element is computed, and the
literal Frobenius/permutation equations imply that it is genuinely fixed,
not merely projectively fixed. No existence or source normalizer premise. -/

noncomputable section
namespace Feit.LangCorrectedActionRecognitionR7
open LangFixedTransporterR3 InnerTwistFixedCoordinatesR6

variable {G : Type*} [Group G]

def conjugator (h Q : G) (a : MulAut G) : G := h*Q*(a h)⁻¹

theorem transported_apply (h Q : G) (a : MulAut G) (g : G) :
    h*(Q*a (h⁻¹*g*h)*Q⁻¹)*h⁻¹ =
      conjugator h Q a*a g*(conjugator h Q a)⁻¹ := by
  simp only [conjugator,map_mul,map_inv,mul_inv_rev]
  simp only [inv_inv,mul_assoc]

theorem conjugated_action (h Q : G) (a : MulAut G) :
    MulAut.congr (MulAut.conj h) (MulAut.conj Q*a)=
      MulAut.conj (conjugator h Q a)*a := by
  ext g
  exact transported_apply h Q a g

theorem conjugator_fixed (F0 a : MulAut G) (P Q h : G)
    (hLang : h⁻¹*F0 h=P) (hcomm : Function.Commute F0 a)
    (haP : a P=P) (hFQ : F0 Q=Q) (hPQ : Commute P Q) :
    F0 (conjugator h Q a)=conjugator h Q a := by
  have hh := solution_equation F0 P h hLang
  rw [conjugator,map_mul,map_mul,map_inv,hFQ,hcomm h,hh,map_mul,haP,mul_inv_rev]
  calc
    h*P*Q*(P⁻¹*(a h)⁻¹) = h*(P*Q*P⁻¹)*(a h)⁻¹ := by simp only [mul_assoc]
    _ = h*Q*(a h)⁻¹ := by rw [hPQ.eq]; simp only [mul_inv_cancel_right]

def fixedConjugator (F0 a : MulAut G) (P Q h : G)
    (hLang : h⁻¹*F0 h=P) (hcomm : Function.Commute F0 a)
    (haP : a P=P) (hFQ : F0 Q=Q) (hPQ : Commute P Q) : fixedSubgroup F0 :=
  ⟨conjugator h Q a,conjugator_fixed F0 a P Q h hLang hcomm haP hFQ hPQ⟩

theorem fixedConjugator_val (F0 a : MulAut G) (P Q h : G)
    (hLang : h⁻¹*F0 h=P) (hcomm : Function.Commute F0 a)
    (haP : a P=P) (hFQ : F0 Q=Q) (hPQ : Commute P Q) :
    (fixedConjugator F0 a P Q h hLang hcomm haP hFQ hPQ).val=h*Q*(a h)⁻¹ := rfl

end Feit.LangCorrectedActionRecognitionR7
