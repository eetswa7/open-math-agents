import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.Finite.Basic
/-!
# Paley sum cliques and the Green 68 reduction

Standalone companion to reduction R2 in PR 263283. This file reuses the definition
of MeetsLinesInAtMost from the pinned upstream module, and H1 verbatim from the
submitted reduction. PaleyLift.lift_cap, PaleyLift.size and PaleyLift.few_on_cubic
are unconditional. PaleyLift.consequence assumes H1 and shows an obstacle to proving
it. It does not assert H1 or the original Green bound.
-/
namespace Green68

def MeetsLinesInAtMost {d p : ℕ} [Fact p.Prime] (k : ℕ) (A : Finset (Fin d → ZMod p)) : Prop :=
  ∀ s ⊆ A, s.card = k + 1 → ¬ Collinear (ZMod p) (s : Set (Fin d → ZMod p))

end Green68

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2

def H1 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 3 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
      (∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 →
         (F.totalDegree ≤ 2 ∨
           ∃ (s x z w : MvPolynomial (Fin 3) (ZMod p)) (b : ZMod p),
             b ≠ 0 ∧ s.totalDegree ≤ 1 ∧ x.totalDegree ≤ 1 ∧
             z.totalDegree ≤ 1 ∧ w.totalDegree ≤ 1 ∧
             (∀ i j k l : ZMod p, i • s + j • x + k • z + l • w = 0 →
               i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∧
             F = s * z * w - s * x ^ 2 - MvPolynomial.C b * w ^ 3) →
         (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3) →
      (B.card : ℝ) ≤ C * (p : ℝ) ^ (1 + ε)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2

/-!
# A consequence of the proposed three-dimensional inverse problem

We lift a clique in a prime-field Paley sum graph to a cap of size p times
the clique size. A substitution in one variable bounds its intersection
with every cubic. The final theorem is conditional on R2.H1.
-/

namespace PaleyLift
open Finset
open OMA.R_Green68_green_68_variants_f_four_polynomial_R2

variable {k : Type} [Field k]

def Clique (S : Finset k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a+b ≠ 0 ∧ ∃ w : k, a+b = w^2

def pt (d : k) (a : k × k) (i : Fin 3) : k :=
  match i with
  | 0 => (d*a.1)^2
  | 1 => a.2
  | 2 => a.2^2+d*a.1

lemma pt_inj {d : k} (hd : d ≠ 0) : Function.Injective (pt d) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have xy : x = y := congrFun h 1
  have wz : x^2+d*a = y^2+d*b := congrFun h 2
  subst y
  have ab := mul_left_cancel₀ hd (add_left_cancel wz)
  exact Prod.ext ab rfl

lemma sq_inj {S : Finset k} (hs : Clique S) {a b : k} (ha : a ∈ S) (hb : b ∈ S)
    (h : a^2 = b^2) : a = b := by
  by_contra n
  exact mul_ne_zero (sub_ne_zero.mpr n) (hs a ha b hb n).1
    (by linear_combination h)

set_option maxHeartbeats 800000 in
lemma on_chord {S : Finset k} (hs : Clique S) {d : k} (hd : d ≠ 0)
    (hn : ∀ w : k, d ≠ w^2) {a b c x y z t : k}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ht : t ≠ 0) (hu : t ≠ 1)
    (h : pt d (c,z) = t • (pt d (b,y) - pt d (a,x)) + pt d (a,x)) :
    pt d (a,x) = pt d (b,y) := by
  have hs0 : (d*c)^2 = t*((d*b)^2-(d*a)^2)+(d*a)^2 := congrFun h 0
  have hz : z = t*(y-x)+x := congrFun h 1
  have hs2 : z^2+d*c = t*(y^2+d*b-(x^2+d*a))+(x^2+d*a) := congrFun h 2
  subst z
  have hq : c^2 = t*(b^2-a^2)+a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination hs0
  have hf : d*(c-a-t*(b-a)) = t*(1-t)*(x-y)^2 := by linear_combination hs2
  have htt := mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm hu))
  by_cases ab : a = b
  · subst b
    have ca := sq_inj hs hc ha (by simpa using hq)
    subst c
    have xy : x = y := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
      ((mul_eq_zero.mp (show t*(1-t)*(x-y)^2 = 0 by simpa using hf.symm)).resolve_left htt))
    rw [xy]
  have cab : b^2-a^2 ≠ 0 := sub_ne_zero.mpr (fun e => ab (sq_inj hs hb ha e).symm)
  have ca : c ≠ a := by
    rintro rfl
    exact mul_ne_zero ht cab (by linear_combination -hq)
  have cb : c ≠ b := by
    rintro rfl
    exact mul_ne_zero (sub_ne_zero.mpr hu) cab (by linear_combination -hq)
  obtain ⟨_,u,h₁⟩ := hs a ha b hb ab
  obtain ⟨_,v,h₂⟩ := hs c hc a ha ca
  obtain ⟨_,w,h₃⟩ := hs c hc b hb cb
  have hu' : u ≠ 0 := by
    intro e
    exact (hs a ha b hb ab).1 (by rw [h₁,e]; simp)
  have aux : (c-a-t*(b-a))*(c+a) = t*(b-a)*(b-c) := by linear_combination hq
  have aux' : (b-c)*(c+b) = (1-t)*(b-a)*(a+b) := by linear_combination -hq
  have eq : (x-y)^2*(c+a)*(c+b) = d*(b-a)^2*(a+b) := by
    apply mul_left_cancel₀ htt
    linear_combination -(c+a)*(c+b)*hf + d*(c+b)*aux + d*t*(b-a)*aux'
  rw [h₁,h₂,h₃] at eq
  apply (hn ((x-y)*v*w/((b-a)*u))).elim
  rw [div_pow,eq_div_iff (pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ab)) hu'))]
  linear_combination -eq

variable {p : ℕ} [Fact p.Prime]

def liftSet (d : ZMod p) (S : Finset (ZMod p)) :=
  (S ×ˢ (univ : Finset (ZMod p))).image (pt d)

lemma size {d : ZMod p} (hd : d ≠ 0) (S : Finset (ZMod p)) :
    (liftSet d S).card = S.card * p := by
  rw [liftSet,card_image_of_injective _ (pt_inj hd),card_product,card_univ,ZMod.card]

lemma lift_cap {S : Finset (ZMod p)} (hs : Clique S) {d : ZMod p} (hd : d ≠ 0)
    (hn : ∀ w : ZMod p, d ≠ w^2) :
    Green68.MeetsLinesInAtMost 2 (liftSet d S) := by
  intro s sub size' col
  obtain ⟨x,y,z,nxy,nxz,nyz,rfl⟩ := card_eq_three.mp size'
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem
    (show x ∈ (({x,y,z} : Finset (Fin 3 → ZMod p)) : Set (Fin 3 → ZMod p)) by simp)).mp col
  obtain ⟨a,ha⟩ := hv y (by simp)
  obtain ⟨b,hb⟩ := hv z (by simp)
  change y = a • v + x at ha
  change z = b • v + x at hb
  have na : a ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at ha
    exact nxy ha.symm
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at hb
    exact nxz hb.symm
  have nba : b/a ≠ 1 := by
    intro e
    rw [div_eq_one_iff_eq na] at e
    rw [e] at hb
    exact nyz (ha.trans hb.symm)
  have ez : z = (b/a) • (y-x) + x := by
    rw [ha,add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ na,hb]
  obtain ⟨⟨i,r⟩,hi,rfl⟩ := mem_image.mp (sub (show x ∈ {x,y,z} by simp))
  obtain ⟨⟨j,s⟩,hj,rfl⟩ := mem_image.mp (sub (show y ∈ {pt d (i,r),y,z} by simp))
  obtain ⟨⟨k,l⟩,hk,rfl⟩ := mem_image.mp (sub (show z ∈ {pt d (i,r),pt d (j,s),z} by simp))
  exact nxy (on_chord hs hd hn (mem_product.mp hi).1 (mem_product.mp hj).1
    (mem_product.mp hk).1 (div_ne_zero nb na) nba ez)
end PaleyLift

namespace PaleyLift
open Finset
open OMA.R_Green68_green_68_variants_f_four_polynomial_R2

variable {k : Type} [Field k]
abbrev Three (k : Type) [Field k] := MvPolynomial (Fin 3) k
abbrev Two (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Mono := Fin 3 →₀ ℕ

def wt (m : Mono) := m 0 * 16 + m 1 * 4 + m 2

lemma deg_bound {F : Three k} (hd : F.totalDegree ≤ 3) {m : Mono} (hm : m ∈ F.support) :
    m 0 + m 1 + m 2 ≤ 3 := by
  have h := le_trans (MvPolynomial.le_totalDegree hm) hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three] at h
  exact h

lemma wt_inj {F : Three k} (hd : F.totalDegree ≤ 3) {m n : Mono}
    (hm : m ∈ F.support) (hn : n ∈ F.support) (h : wt m = wt n) : m = n := by
  have h1 := deg_bound hd hm
  have h2 := deg_bound hd hn
  unfold wt at h
  have e0 : m 0 = n 0 := by omega
  have e1 : m 1 = n 1 := by omega
  have e2 : m 2 = n 2 := by omega
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

noncomputable section

open MvPolynomial

def monoSub (F : Three k) (m : Mono) : Two k :=
  C (MvPolynomial.coeff m F) *
    ((X 0 ^ 2) ^ m 0 * X 1 ^ m 1 * (X 1 ^ 2 + X 0) ^ m 2)

def substQ (F : Three k) : Two k := ∑ m ∈ F.support, monoSub F m

lemma deg_subst {F : Three k} (hd : F.totalDegree ≤ 3) : (substQ F).totalDegree ≤ 6 := by
  unfold substQ
  apply totalDegree_finsetSum_le
  intro m hm
  have he := deg_bound hd hm
  have hx (i : Fin 2) : (X i : Two k).totalDegree = 1 := totalDegree_X i
  have h0 : ((X 0 : Two k)^2).totalDegree ≤ 2 := by
    simp
  have h1 : ((X 1 : Two k)^2 + X 0).totalDegree ≤ 2 := by
    apply le_trans (totalDegree_add ..)
    apply max_le
    · simp
    · rw [hx]; decide
  unfold monoSub
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_mul ..).trans
  refine le_trans (add_le_add (totalDegree_mul ..) (totalDegree_pow ..)) ?_
  refine le_trans (add_le_add (add_le_add (totalDegree_pow ..) (totalDegree_pow ..))
    (Nat.mul_le_mul_left _ h1)) ?_
  rw [hx]
  exact le_trans (add_le_add (add_le_add (Nat.mul_le_mul_left _ h0) le_rfl) le_rfl) (by omega)

def pull : Two k →+* Polynomial k :=
  eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X - Polynomial.X^8 else Polynomial.X^4)

lemma pull_mono (F : Three k) (m : Mono) :
    pull (monoSub F m) = Polynomial.C (MvPolynomial.coeff m F) *
      (((Polynomial.X - Polynomial.X^8)^2)^m 0 *
      (Polynomial.X^4)^m 1 * Polynomial.X^m 2) := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  simp only [monoSub,pull,map_mul,map_add,map_pow,eval₂Hom_C,eval₂Hom_X',
    ite_true,if_neg one]
  rw [show ((Polynomial.X : Polynomial k)^4)^2 + (Polynomial.X - Polynomial.X^8) =
    Polynomial.X by ring]

lemma pull_info (F : Three k) {m : Mono} (hm : m ∈ F.support) :
    pull (monoSub F m) ≠ 0 ∧ (pull (monoSub F m)).natDegree = wt m := by
  rw [pull_mono]
  have h : ((Polynomial.X : Polynomial k)-Polynomial.X^8).natDegree = 8 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hn : (Polynomial.X : Polynomial k)-Polynomial.X^8 ≠ 0 := by
    intro e
    rw [e,Polynomial.natDegree_zero] at h
    contradiction
  have hc := MvPolynomial.mem_support_iff.mp hm
  have nx : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
  have n1 := pow_ne_zero (m 0) (pow_ne_zero 2 hn)
  have n2 := pow_ne_zero (m 1) (pow_ne_zero 4 nx)
  have n3 := pow_ne_zero (m 2) nx
  constructor
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (mul_ne_zero (mul_ne_zero n1 n2) n3)
  · rw [Polynomial.natDegree_C_mul hc,Polynomial.natDegree_mul (mul_ne_zero n1 n2) n3,
      Polynomial.natDegree_mul n1 n2]
    simp only [Polynomial.natDegree_pow,h,Polynomial.natDegree_X,wt,mul_one]

lemma subst_ne {F : Three k} (hn : F ≠ 0) (hd : F.totalDegree ≤ 3) : substQ F ≠ 0 := by
  obtain ⟨m,hm,mx⟩ := exists_max_image F.support wt (MvPolynomial.support_nonempty.mpr hn)
  obtain ⟨nz,deg⟩ := pull_info F hm
  have key : (pull (substQ F)).coeff (wt m) ≠ 0 := by
    rw [substQ,map_sum,Polynomial.finsetSum_coeff,sum_eq_single_of_mem m hm]
    · rw [← deg,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr nz
    · intro n hn' hne
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [(pull_info F hn').2]
      exact lt_of_le_of_ne (mx _ hn') (fun e => hne (wt_inj hd hn' hm e))
  intro e
  rw [e,map_zero,Polynomial.coeff_zero] at key
  contradiction

lemma eval_subst (F : Three k) (r : Fin 2 → k) (v : Fin 3 → k)
    (h0 : v 0 = r 0 ^ 2) (h1 : v 1 = r 1) (h2 : v 2 = r 1 ^ 2 + r 0) :
    eval r (substQ F) = eval v F := by
  rw [substQ,map_sum,eval_eq' v]
  apply sum_congr rfl
  intro m _
  simp only [monoSub,map_mul,map_add,map_pow,eval_C,eval_X,Fin.prod_univ_three,h0,h1,h2]

end
end PaleyLift

namespace PaleyLift
open Finset
open OMA.R_Green68_green_68_variants_f_four_polynomial_R2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def params (v : Fin 3 → ZMod p) (i : Fin 2) : ZMod p :=
  match i with
  | 0 => v 2 - v 1 ^ 2
  | 1 => v 1

lemma params_eq {d : ZMod p} {S : Finset (ZMod p)} {v : Fin 3 → ZMod p}
    (h : v ∈ liftSet d S) :
    v 0 = params v 0 ^ 2 ∧ v 1 = params v 1 ∧ v 2 = params v 1 ^ 2 + params v 0 := by
  obtain ⟨⟨t,x⟩,_,rfl⟩ := mem_image.mp h
  simp [params,pt]

theorem few_on_cubic (S : Finset (ZMod p)) (d : ZMod p)
    {F : Three (ZMod p)} (hn : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    ((liftSet d S).filter fun v => eval v F = 0).card ≤ 6*p := by
  let G := substQ F
  let B := (Fintype.piFinset (fun _ : Fin 2 => (univ : Finset (ZMod p)))).filter
    (fun r => eval r G = 0)
  have hs : (B.card : ℚ≥0) / (p : ℚ≥0)^2 ≤ (G.totalDegree : ℚ≥0) / p := by
    simpa only [card_univ,ZMod.card] using
      schwartz_zippel_totalDegree (subst_ne hn hd) (univ : Finset (ZMod p))
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < (p : ℚ≥0) := by exact_mod_cast hp
  rw [div_le_div_iff₀ (pow_pos hq 2) hq, pow_two, ← mul_assoc, mul_le_mul_iff_left₀ hq] at hs
  have hz : B.card ≤ G.totalDegree * p := by exact_mod_cast hs
  apply le_trans _ (hz.trans (Nat.mul_le_mul_right p (deg_subst hd)))
  apply card_le_card_of_injOn params
  · intro v hv
    obtain ⟨mem,e⟩ := mem_filter.mp hv
    obtain ⟨e0,e1,e2⟩ := params_eq mem
    exact mem_filter.mpr ⟨by simp, (eval_subst F _ _ e0 e1 e2).trans e⟩
  · intro v hv w hw he
    obtain ⟨v0,v1,v2⟩ := params_eq (mem_filter.mp hv).1
    obtain ⟨w0,w1,w2⟩ := params_eq (mem_filter.mp hw).1
    rw [he] at v0 v1 v2
    funext i
    fin_cases i
    · exact v0.trans w0.symm
    · exact v1.trans w1.symm
    · exact v2.trans w2.symm

lemma cubic_deg {s x z w : Three (ZMod p)} {b : ZMod p}
    (hs : s.totalDegree ≤ 1) (hx : x.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) (hw : w.totalDegree ≤ 1) :
    (s*z*w - s*x^2 - C b*w^3).totalDegree ≤ 3 := by
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  · refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine (totalDegree_mul ..).trans ?_
      have := totalDegree_mul s z
      omega
    · refine (totalDegree_mul ..).trans ?_
      have := totalDegree_pow x 2
      omega
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C]
    have := totalDegree_pow w 3
    omega

theorem consequence (inv : H1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ S : Finset (ZMod p), Clique S → (S.card : ℝ) ≤ C * (p : ℝ)^ε := by
  intro ε hε
  obtain ⟨C,hC⟩ := inv (6^4) ε hε
  refine ⟨C,?_⟩
  intro p hp hodd S hs
  obtain ⟨d,hn⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hodd)
  have hd : d ≠ 0 := fun e => hn (by rw [e]; exact IsSquare.zero)
  have hns : ∀ u, d ≠ u^2 := fun u e => hn ⟨u,by rw [e,pow_two]⟩
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have bnd : ((liftSet d S).card : ℝ) ≤ C * (p : ℝ)^(1+ε) := by
    apply hC p _ (lift_cap hs hd hns)
    intro F hf hdeg
    have hdg : F.totalDegree ≤ 3 := by
      rcases hdeg with h|⟨s,x,z,w,b,_,ds,dx,dz,dw,_,rfl⟩
      · omega
      · exact cubic_deg ds dx dz dw
    by_cases he : S.card = 0
    · have empty : liftSet d S = ∅ := card_eq_zero.mp (by rw [size hd,he,zero_mul])
      simp [empty]
    calc
      _ ≤ (6*p)^4 := Nat.pow_le_pow_left (few_on_cubic S d hf hdg) 4
      _ = 6^4 * p * p^3 := by ring
      _ ≤ 6^4 * p * (liftSet d S).card^3 := by
        rw [size hd]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left p
          (Nat.pos_of_ne_zero he)) 3)
  rw [size hd,Nat.cast_mul,Real.rpow_add hpos,Real.rpow_one] at bnd
  apply le_of_mul_le_mul_right _ hpos
  exact bnd.trans_eq (by ring)

end PaleyLift
