import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Green68

def MeetsLinesInAtMost {d p : ℕ} [Fact p.Prime] (k : ℕ) (A : Finset (Fin d → ZMod p)) : Prop :=
  ∀ s ⊆ A, s.card = k + 1 → ¬ Collinear (ZMod p) (s : Set (Fin d → ZMod p))

end Green68
namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "U" => (Fin 3 → ZMod p)
local notation "V" => (Fin 4 → ZMod p)

def tail3 (x : V) : U := fun i => x i.succ
def level (a : U) (x : V) : k := x 0 - ∑ i, a i * x i.succ
def size (A : Finset V) (a : U) (b : k) :=
  (A.filter fun x => level a x = b).card

theorem shift (a : U) (x : V) (i : Fin 3) (s : k) :
    level (fun j => a j + if i = j then s else 0) x =
    level a x - s * x i.succ := by
  simp [level, add_mul, sum_add_distrib, ite_mul, sub_sub]

theorem collision (x y : V) (hne : x ≠ y) :
    (univ.filter fun a : U => level a x = level a y).card ≤ p^2 := by
  classical
  let D := univ.filter fun a : U => level a x = level a y
  by_cases h : ∀ i : Fin 3, x i.succ = y i.succ
  · have he : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      apply hne
      have hh := (mem_filter.mp ha).2
      funext j
      refine Fin.cases ?_ (fun i => h i) j
      simpa [level, h] using hh
    change D.card ≤ _
    simp [he]
  replace h := not_forall.mp h
  obtain ⟨i, hi⟩ := h
  let f : U × k → U := fun z j => z.1 j + if i = j then z.2 else 0
  have bound : (D ×ˢ (univ : Finset k)).card ≤ (univ : Finset U).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb hab
    have eq1 := (mem_filter.mp (mem_product.mp ha).1).2
    have eq2 := (mem_filter.mp (mem_product.mp hb).1).2
    have eq3 := congrArg (fun c => level c x - level c y) hab
    simp only [f, shift, eq1, eq2] at eq3
    have st : s = t := by
      have z : (s-t)*(x i.succ-y i.succ) = 0 := by linear_combination -eq3
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hi))
    subst t
    have ab : a = b := by
      funext j
      exact add_right_cancel (congrFun hab j)
    rw [ab]
  simp only [card_product, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at bound
  exact le_of_mul_le_mul_right (show D.card*p ≤ p^2*p by simpa [pow_succ] using bound)
    (Fact.out : p.Prime).pos

theorem first (A : Finset V) (a : U) : ∑ b : k, size A a b = A.card := by
  exact (card_eq_sum_card_fiberwise (f := level a) (t := univ) (s := A)
    (fun _ _ => mem_univ _)).symm

theorem second (A : Finset V) :
    ∑ a : U, ∑ b : k, size A a b ^ 2 ≤ A.card * (p^3 + A.card * p^2) := by
  classical
  have one (a : U) : ∑ b : k, size A a b ^ 2 = ∑ x ∈ A, size A a (level a x) := by
    rw [← sum_fiberwise_of_maps_to (g := level a) (t := univ) (s := A)
      (fun _ _ => mem_univ _) (fun x => size A a (level a x))]
    apply sum_congr rfl
    intro b _
    calc
      _ = ∑ _x ∈ A.filter (fun x => level a x = b), size A a b := by
        simp [size, sq]
      _ = _ := sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  simp_rw [one]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => p^3 + A.card * p^2) ?_) (by simp)
  intro x hx
  simp only [size, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ A, ((if x = y then p^3 else 0) + p^2) := by
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · subst y
        simp [ZMod.card]
      · rw [← card_filter, if_neg e, zero_add]; exact collision y x (Ne.symm e)
    _ = _ := by simp [sum_add_distrib, hx]

theorem pick (A : Finset V) (small : A.card ≤ 2*p^2) :
    ∃ (a : U) (b : k), A.card ≤ 2*p*size A a b ∧ size A a b ≤ 8*p := by
  have hp := (Fact.out : p.Prime).pos
  by_cases hz : A.card = 0
  · exact ⟨0,0,by simp [hz],by simp [size,card_eq_zero.mp hz]⟩
  by_contra! h
  have bad (a : U) (b : k) : 8*p*size A a b ≤ 4*A.card + size A a b ^ 2 := by
    by_cases hy : A.card ≤ 2*p*size A a b
    · have hb := h a b hy
      exact le_trans (Nat.mul_le_mul_right _ hb.le) (by rw [sq]; omega)
    · nlinarith
  have allb (a : U) := sum_le_sum (s := univ) (fun b _ => bad a b)
  have both := sum_le_sum (s := univ) (fun a _ => allb a)
  simp only [← mul_sum, first, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at both
  have aux := second A
  have pp : 0 < A.card*p^4 := Nat.mul_pos (Nat.pos_of_ne_zero hz) (pow_pos hp _)
  nlinarith only [both, aux, pp, Nat.mul_le_mul_left (A.card*p^3) (show 1 ≤ p from hp), Nat.mul_le_mul_left (A.card*p^2) small]

def liftLin (a : U) : U →ₗ[k] V where
  toFun y := Fin.cons (∑ i, a i * y i) y
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_add, sum_add_distrib]
    · simp
  map_smul' c y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_sum, mul_left_comm]
    · simp

def graph (a : U) (b : k) : U →ᵃ[k] V where
  toFun y := Fin.cons (b + ∑ i, a i * y i) y
  linear := liftLin a
  map_vadd' y v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftLin, mul_add, sum_add_distrib, add_left_comm]
    · simp [liftLin]

theorem graph_inj (a : U) (b : k) : Function.Injective (graph a b) := by
  intro x y h
  funext i
  simpa [graph] using congrFun h i.succ

theorem in_graph (a : U) (b : k) (x : V) :
    graph a b (tail3 x) = x ↔ level a x = b := by
  constructor
  · intro e
    simpa [level, graph, tail3, sub_eq_iff_eq_add] using (congrFun e 0).symm
  · intro e
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [level, graph, tail3, sub_eq_iff_eq_add] using (sub_eq_iff_eq_add.mp e).symm
    · simp [graph, tail3]

theorem pullCap {A : Finset V} {B : Finset U} {φ : U →ᵃ[k] V}
    (hA : Green68.MeetsLinesInAtMost 2 A)
    (inj : Function.Injective φ) (mem : ∀ y ∈ B, φ y ∈ A) :
    Green68.MeetsLinesInAtMost 2 B := by
  intro s hs hc col
  apply hA (s.image φ) (image_subset_iff.mpr (fun y hy => mem y (hs hy)))
    ((card_image_of_injective _ inj).trans hc)
  obtain ⟨x,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨φ x,φ.linear v,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨t,rfl⟩ := h y hy
  exact ⟨t, by rw [AffineMap.map_vadd, map_smul]⟩

theorem parallel (A : Finset V) (a : U) : ∃ b : k, A.card ≤ 2*p*size A a b := by
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset k) (size A a) univ_nonempty
  have t := sum_le_sum hb
  simp only [first, sum_const, card_univ, ZMod.card, smul_eq_mul] at t
  exact ⟨b, by nlinarith⟩

theorem small_section (A : Finset V) (cap : Green68.MeetsLinesInAtMost 2 A)
    (small : A.card ≤ 2*p^2 ∨ A.card ≤ 8*p) :
    ∃ (B : Finset U) (φ : U →ᵃ[k] V),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2*p*B.card ∧
      ∀ F : MvPolynomial (Fin 3) k, F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ 8*p*B.card ^ 3 := by
  obtain ⟨a,b,lo,hi⟩ : ∃ (a : U) (b : k), A.card ≤ 2*p*size A a b ∧ size A a b ≤ 8*p := by
    rcases small with h | h
    · exact pick A h
    obtain ⟨b,hb⟩ := parallel A 0
    exact ⟨0,b,hb,(card_filter_le A _).trans h⟩
  let S := A.filter fun x => level a x = b
  let B := S.image tail3
  have back (x) (hx : x ∈ S) := (in_graph a b x).mpr (mem_filter.mp hx).2
  have mem (y) : y ∈ B ↔ graph a b y ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [back x hx]
      exact (mem_filter.mp hx).1
    · intro h
      have e : tail3 (graph a b y) = y := by ext i; simp [tail3,graph]
      exact mem_image.mpr ⟨graph a b y, mem_filter.mpr ⟨h,(in_graph a b _).mp
        (congrArg (graph a b) e)⟩,e⟩
  have cardB : B.card = size A a b := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (back x hx).symm.trans ((congrArg (graph a b) he).trans (back y hy))
  refine ⟨B,graph a b,graph_inj a b,mem,pullCap cap (graph_inj a b)
    (fun y hy => (mem y).mp hy),by rwa [cardB],?_⟩
  intro F _ _
  exact le_trans (Nat.pow_le_pow_left (card_filter_le B _) 4)
    (by rw [show B.card^4 = B.card * B.card^3 by ring]; exact Nat.mul_le_mul_right _ (cardB.le.trans hi))

end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "U" => (Fin 3 → ZMod p)
local notation "V" => (Fin 4 → ZMod p)

-- Young's inequality with a better constant for sections below half the mean.
theorem local_count (n y s m p : ℕ)
    (bad : n ≤ 2*p*y → 4*s ≤ m*p^4) :
    4*s*(8*p*n*y) ≤ 4*s*(4*p^2*y^2 + 3*n^2) + m*p^4*n^2 := by
  by_cases h : n ≤ 2*p*y
  · have z : 8*p*n*y ≤ 4*p^2*y^2 + 3*n^2 + n^2 := by
      have t := sq_nonneg ((p:ℤ)*y-n)
      apply Int.ofNat_le.mp
      push_cast
      nlinarith only [t]
    have r := Nat.mul_le_mul_left (4*s) z
    rw [mul_add] at r
    exact r.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bad h)) _)
  · have z : 8*p*n*y ≤ 4*p^2*y^2 + 3*n^2 := by
      have t : (2:ℤ)*p*y ≤ n := by exact_mod_cast (le_of_not_ge h)
      apply Int.ofNat_le.mp
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr t) (show (0:ℤ) ≤ 3*n-2*p*y by omega)]
    exact (Nat.mul_le_mul_left _ z).trans (Nat.le_add_right _ _)

theorem many_sections (A : Finset V) (big : 8*p < A.card)
    (M : U → k → ℕ) (S : ℕ) (hS : 0 < S)
    (hM : ∑ a : U, ∑ b : k, M a b ≤ S) :
    ∃ (a : U) (b : k), A.card ≤ 2*p*size A a b ∧ M a b * p^4 ≤ 4*S := by
  by_contra! h
  have each (a : U) (b : k) :=
    local_count A.card (size A a b) S (M a b) p (fun e => (h a b e).le)
  have tot := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) (fun b _ => each a b))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, first, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at tot
  have hp := (Fact.out : p.Prime).pos
  have hn : 0 < A.card := by omega
  have h1 := Nat.mul_le_mul_left (16*S*p^2) (second A)
  have h2 := Nat.mul_le_mul_right (p^4*A.card^2) hM
  have h3 := Nat.mul_lt_mul_of_pos_left big
    (show 0 < 2*S*p^4*A.card by positivity)
  nlinarith only [tot,h1,h2,h3,show 0 < S*p^4*A.card^2 by positivity]

theorem fourth_transfer (n y s m p c : ℕ) (hp : 0 < p)
    (hn : n ≤ 2*p*y) (hm : m*p^4 ≤ 4*s) (hs : s^4 ≤ c*p^14*n^3) :
    m^4 ≤ 2048*c*p*y^3 := by
  apply le_of_mul_le_mul_right _ (show 0 < p^16 by positivity)
  calc
    m^4 * p^16 = (m*p^4)^4 := by ring
    _ ≤ (4*s)^4 := Nat.pow_le_pow_left hm _
    _ = 256 * s^4 := by ring
    _ ≤ 256 * (c*p^14*n^3) := Nat.mul_le_mul_left _ hs
    _ ≤ 256 * (c*p^14*(2*p*y)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    _ = 2048*c*p*y^3 * p^16 := by ring

-- The aggregate inequality is the geometric input still needed.
theorem section_from_average (A : Finset V) (cap : Green68.MeetsLinesInAtMost 2 A)
    (big : 8*p < A.card) (M : U → k → ℕ) (S C : ℕ) (hS : 0 < S)
    (hM : ∑ a : U, ∑ b : k, M a b ≤ S) (bound : S^4 ≤ C*p^14*A.card^3)
    (major : ∀ (a : U) (b : k) (F : MvPolynomial (Fin 3) k),
      F ≠ 0 → F.totalDegree ≤ 3 →
      (((A.filter fun x => level a x = b).image tail3).filter
        fun y => MvPolynomial.eval y F = 0).card ≤ M a b) :
    ∃ (B : Finset U) (φ : U →ᵃ[k] V),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2*p*B.card ∧
      ∀ F : MvPolynomial (Fin 3) k, F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ 2048*C*p*B.card ^ 3 := by
  obtain ⟨a,b,lo,hi⟩ := many_sections A big M S hS hM
  let slice := A.filter fun x => level a x = b
  let B := slice.image tail3
  have back (x) (hx : x ∈ slice) := (in_graph a b x).mpr (mem_filter.mp hx).2
  have mem (y) : y ∈ B ↔ graph a b y ∈ A := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [back x hx]
      exact (mem_filter.mp hx).1
    · intro h
      have e : tail3 (graph a b y) = y := by ext i; simp [tail3,graph]
      exact mem_image.mpr ⟨graph a b y, mem_filter.mpr ⟨h,(in_graph a b _).mp
        (congrArg (graph a b) e)⟩,e⟩
  have cardB : B.card = size A a b := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (back x hx).symm.trans ((congrArg (graph a b) he).trans (back y hy))
  refine ⟨B,graph a b,graph_inj a b,mem,pullCap cap (graph_inj a b)
    (fun y hy => (mem y).mp hy),by rwa [cardB],?_⟩
  intro F hf hd
  rw [cardB]
  exact (Nat.pow_le_pow_left (major a b F hf hd) 4).trans
    (fourth_transfer _ _ _ _ _ _ (Fact.out : p.Prime).pos lo hi bound)

end Green68Section

namespace Green68Section
open Finset

theorem cs_ones {ι : Type*} (E : Finset ι) (x : ι → ℕ) :
    (∑ i ∈ E, x i)^2 ≤ E.card * ∑ i ∈ E, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℕ)) x

theorem two_sq (a b : ℕ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
  apply Int.ofNat_le.mp
  push_cast
  nlinarith only [sq_nonneg ((a:ℤ)-b)]

-- The upper tail is sufficient. Subtract the mean before using Cauchy–Schwarz.
theorem exceptional_pairs {ι : Type*} (E : Finset ι) (x : ι → ℕ)
    (p n c : ℕ) (hp : 0 < p) (hn : n ≤ 2*p^3)
    (he : E.card^2 ≤ c*p^15)
    (hv : ∑ i ∈ E, (p^2*x i - n)^2 ≤ c*p^10*n) :
    (∑ i ∈ E, x i)^2 ≤ (4*c + 2*c^2)*p^14*n := by
  let d := fun i => p^2*x i - n
  have hmean : (E.card*n)^2 ≤ 2*c*p^18*n := by
    calc
      _ = E.card^2*n*n := by ring
      _ ≤ c*p^15*(2*p^3)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul he hn)
      _ = _ := by ring
  have he' : E.card ≤ c*p^8 := by
    by_cases hz : c = 0
    · simp [hz] at he
      simp [he,hz]
    have t : c*p^15 ≤ (c*p^8)^2 := by
      calc
        _ ≤ c^2*p^16 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right hp (by decide))
        _ = _ := by ring
    by_contra! lt
    exact (not_lt_of_ge (he.trans t)) (Nat.pow_lt_pow_left lt (by decide))
  have htail : (∑ i ∈ E, d i)^2 ≤ c^2*p^18*n := by
    exact (cs_ones E d).trans ((Nat.mul_le_mul he' hv).trans (by apply le_of_eq; ring))
  have hsum : p^2*(∑ i ∈ E, x i) ≤ E.card*n + ∑ i ∈ E, d i := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp [d]
    omega
  apply le_of_mul_le_mul_left _ (show 0 < p^4 by positivity)
  calc
    _ = (p^2*(∑ i ∈ E, x i))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hsum 2
    _ ≤ _ := two_sq _ _
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 2 hmean) (Nat.mul_le_mul_left 2 htail)
    _ = _ := by ring

theorem incidence_transfer (s n p c t : ℕ)
    (hn : p^2 ≤ n) (ht : t^2 ≤ (4*c+2*c^2)*p^14*n)
    (hs : s^2 ≤ c*n*(c*p^8+t)) :
    s^4 ≤ c^2*(6*c^2 + 8*c)*p^14*n^3 := by
  have a : (c*p^8)^2 ≤ c^2*p^14*n := by
    calc
      _ = c^2*p^14*p^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  calc
    _ = (s^2)^2 := by ring
    _ ≤ (c*n*(c*p^8+t))^2 := Nat.pow_le_pow_left hs 2
    _ = (c*n)^2*(c*p^8+t)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left ((c*n)^2) (two_sq _ _)
    _ ≤ _ := Nat.mul_le_mul_left ((c*n)^2)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 a) (Nat.mul_le_mul_left 2 ht))
    _ = _ := by ring
end Green68Section

namespace Green68Section
open Finset

-- The same four incidences can be counted from either side.
theorem energy {α β : Type*} (I : Finset α) (J : Finset β) (f : α → β → ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, (∑ x ∈ J, f i x * f j x)^2) =
    ∑ x ∈ J, ∑ y ∈ J, (∑ i ∈ I, f i x * f i y)^2 := by
  simp only [sq, sum_mul_sum]
  -- Move the two inner sums past the two outer sums.
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "U" => (Fin 3 → ZMod p)
local notation "V" => (Fin 4 → ZMod p)
local notation "I" => ((Fin 3 → ZMod p) × ZMod p)

def hit (i : I) (x : V) : ℕ := if level i.1 x = i.2 then 1 else 0
def common (A : Finset V) (ij : I × I) :=
  ∑ x ∈ A, hit ij.1 x * hit ij.2 x

theorem hit_sum (x : V) : ∑ i : I, hit i x = p^3 := by
  rw [Fintype.sum_prod_type]
  simp [hit, ZMod.card]

theorem common_sum (A : Finset V) : ∑ ij : I × I, common A ij = A.card*p^6 := by
  unfold common
  rw [sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := I) (α₂ := I), sum_const, smul_eq_mul, ← mul_sum, ← sum_mul, hit_sum,
    show p^6 = p^3*p^3 by ring]

theorem joint (x y : V) :
    (∑ i : I, hit i x * hit i y)^2 ≤ (if x = y then p^6 else 0) + p^4 := by
  have h : (∑ i : I, hit i x * hit i y) =
      (univ.filter fun a : U => level a x = level a y).card := by
    rw [Fintype.sum_prod_type, card_filter]
    apply sum_congr rfl
    intro a _
    simp [hit, eq_comm]
  rw [h]
  by_cases e : x = y
  · subst y
    simp [ZMod.card, ← pow_mul]
  · simpa [e, ← pow_mul] using Nat.pow_le_pow_left (collision x y e) 2

theorem common_sq (A : Finset V) :
    ∑ ij : I × I, common A ij ^ 2 ≤ A.card*(p^6 + A.card*p^4) := by
  unfold common
  rw [Fintype.sum_prod_type, energy univ A hit]
  refine le_trans (sum_le_sum (g := fun _ => p^6 + A.card*p^4) ?_) (by simp)
  intro x hx
  exact (sum_le_sum (s := A) (fun y _ => joint x y)).trans
    (by simp [sum_add_distrib, hx])

theorem excess (r n : ℕ) : (r-n)^2 + 2*n*r ≤ r^2 + n^2 := by
  by_cases h : n ≤ r
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    exact le_of_eq (by ring)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    apply Int.ofNat_le.mp
    push_cast
    nlinarith only [sq_nonneg ((r:ℤ)-n)]

theorem variance (A : Finset V) (E : Finset (I × I)) :
    ∑ ij ∈ E, (p^2*common A ij - A.card)^2 ≤ p^10*A.card := by
  have h := sum_le_sum (s := univ) (fun ij _ => excess (p^2*common A ij) A.card)
  have hc : (univ : Finset (I × I)).card = p^8 := by
    simp [ZMod.card]
    ring
  simp only [sum_add_distrib, ← mul_sum, common_sum, mul_pow, sum_const, hc,
    smul_eq_mul] at h
  refine le_trans (sum_le_sum_of_subset (subset_univ E)) ?_
  nlinarith only [h, Nat.mul_le_mul_left (p^4) (common_sq A)]
end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "U" => (Fin 3 → ZMod p)
local notation "V" => (Fin 4 → ZMod p)
local notation "I" => ((Fin 3 → ZMod p) × ZMod p)

def Sparse (A : Finset V) :=
  ∀ G : MvPolynomial (Fin 4) k, G ≠ 0 → G.totalDegree ≤ 3 →
    (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card

-- Only required on the large range. E may include the diagonal.
def PairEstimate (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → Sparse A → 2*p^2 < A.card → 8*p < A.card →
    ∃ (M : (Fin 3 → ZMod p) → ZMod p → ℕ) (E : Finset
      (((Fin 3 → ZMod p) × ZMod p) × ((Fin 3 → ZMod p) × ZMod p))),
      (∀ a b (F : MvPolynomial (Fin 3) (ZMod p)), F ≠ 0 → F.totalDegree ≤ 3 →
        (((A.filter fun x => level a x = b).image tail3).filter
          fun y => MvPolynomial.eval y F = 0).card ≤ M a b) ∧
      E.card^2 ≤ c*p^15 ∧
      (1 + ∑ a, ∑ b, M a b)^2 ≤ c*A.card*(c*p^8 + ∑ ij ∈ E, common A ij)

theorem cap_size (A : Finset V) (cap : Green68.MeetsLinesInAtMost 2 A) :
    A.card ≤ 2*p^3 := by
  let f := fun y : U => A.filter fun x => tail3 x = y
  have h (y : U) : (f y).card ≤ 2 := by
    by_contra! he
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (f y).card from he)
    apply cap s (hs.trans (filter_subset _ _)) hc
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      ⟨graph 0 0 y,fun j => if j = 0 then 1 else 0,?_⟩
    intro x hx
    refine ⟨x 0,?_⟩
    have e : tail3 x = y := (mem_filter.mp (hs hx)).2
    subst y
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [graph]
    · simp [graph,tail3]
  have t := sum_le_sum (s := univ) (fun y _ => h y)
  have eq := card_eq_sum_card_fiberwise (f := tail3) (t := univ) (s := A)
    (fun _ _ => mem_univ _)
  exact eq.trans_le (t.trans (by simp [ZMod.card,mul_comm]))

theorem h2_of_pairs (c : ℕ) (hc : 1 ≤ c) (pairs : PairEstimate c) :
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3 := by
  let C := c^2*(6*c^2 + 8*c)
  have posC : 0 < C := by unfold C; positivity
  refine ⟨2048*C,?_⟩
  intro p inst A cap sparse
  by_cases small : A.card ≤ 2*p^2 ∨ A.card ≤ 8*p
  · obtain ⟨B,φ,inj,mem,cb,lo,hi⟩ := small_section A cap small
    refine ⟨B,φ,inj,mem,cb,lo,?_⟩
    intro F hf hd
    exact (hi F hf hd).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8 ≤ 2048*C by unfold C; omega)))
  push Not at small
  obtain ⟨M,E,major,he,hs⟩ := pairs p A cap sparse small.1 small.2
  have hv := (variance A E).trans (show p^10*A.card ≤ c*p^10*A.card by
    simpa using Nat.mul_le_mul_right (p^10*A.card) hc |>.trans (le_of_eq (mul_assoc c _ _).symm))
  have ht := exceptional_pairs E (common A) p A.card c (Fact.out : p.Prime).pos
    (cap_size A cap) he hv
  have avg := incidence_transfer _ _ _ _ _ (by have := small.1; omega) ht hs
  exact section_from_average A cap small.2 M _ C (Nat.succ_pos _ |>.trans_le
    (le_of_eq (Nat.add_comm _ 1))) (Nat.le_add_left _ 1) avg major

end Green68Section

namespace Green68Section
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "U" => (Fin 3 → ZMod p)
local notation "V" => (Fin 4 → ZMod p)
local notation "I" => ((Fin 3 → ZMod p) × ZMod p)

theorem rich_sections (D : Finset V) (n : ℕ) (hn : p^2 ≤ n)
    (hd : D.card^2 ≤ p^2*n) :
    (univ.filter fun i : I => 4*n ≤ size D i.1 i.2 ^ 2).card ≤ p^3 := by
  have hp := (Fact.out : p.Prime).pos
  have hdn : D.card ≤ n := by
    by_contra! e
    exact (not_lt_of_ge (hd.trans (Nat.mul_le_mul_right n hn)))
      (by simpa [sq] using Nat.pow_lt_pow_left e (show 2 ≠ 0 by decide))
  have each (y : ℕ) :
      (if 4*n ≤ y^2 then 1 else 0)*(p^2*n) + 2*D.card*(p*y) ≤
        p^2*y^2 + D.card^2 := by
    split
    · next h =>
        have h1 := Nat.mul_le_mul_left (p^2) h
        have h2 : 2*D.card ≤ p*y := by
          by_contra! e
          nlinarith only [hd,h1,Nat.pow_lt_pow_left e (show 2 ≠ 0 by decide)]
        apply Int.ofNat_le.mp
        have h4 : 2*(D.card:ℤ) ≤ p*y := by exact_mod_cast h2
        have h5 : (p:ℤ)^2*(4*n) ≤ (p:ℤ)^2*y^2 := by exact_mod_cast h1
        push_cast
        nlinarith only [h5, mul_nonneg (sub_nonneg.mpr h4)
          (show (0:ℤ) ≤ 3*(p*y)-2*D.card by omega)]
    · apply Int.ofNat_le.mp
      push_cast
      nlinarith only [sq_nonneg ((p:ℤ)*y-D.card)]
  have h := sum_le_sum (s := univ) (fun (a : U) _ =>
    sum_le_sum (s := univ) (fun (b : k) _ => each (size D a b)))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, first, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul] at h
  rw [card_filter, Fintype.sum_prod_type]
  apply le_of_mul_le_mul_right _ (show 0 < p^2*n from Nat.mul_pos
    (pow_pos hp _) (lt_of_lt_of_le (pow_pos hp _) hn))
  nlinarith only [h, Nat.mul_le_mul_left (p^2) (second D),
    Nat.mul_le_mul_left (p^5) hdn]

theorem sparse_rich (A : Finset V) (hs : Sparse A) (hn : p^2 ≤ A.card)
    (G : MvPolynomial (Fin 4) k) (hg : G ≠ 0) (hdeg : G.totalDegree ≤ 3) :
    (univ.filter fun i : I => 4*A.card ≤
      size (A.filter fun y => MvPolynomial.eval y G = 0) i.1 i.2 ^ 2).card ≤ p^3 :=
  rich_sections _ _ hn (hs G hg hdeg)
end Green68Section

#print axioms Green68Section.small_section
#print axioms Green68Section.variance
#print axioms Green68Section.sparse_rich
#print axioms Green68Section.h2_of_pairs
