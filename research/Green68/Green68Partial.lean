import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Four-dimensional caps over prime fields

Partial results for Green68.green_68.variants.f_four_polynomial.
Checked with Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

* CircleProduct.general_bounds gives the unconditional bounds for every prime at least 5.
* CircleProduct.restricted_maximum computes the largest cap containing the product
  of two prescribed anisotropic norm circles.
* CircleProduct.product_excludes_maximum shows why this case does not suffice.

The two definitions in Green68 are copied verbatim for standalone checking from
https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/68.lean
In that project's environment the Green68 block may be replaced by importing
FormalConjectures.GreensOpenProblems.«68» above the Mathlib imports.
-/
namespace Green68

def MeetsLinesInAtMost {d p : ℕ} [Fact p.Prime] (k : ℕ) (A : Finset (Fin d → ZMod p)) : Prop :=
  ∀ s ⊆ A, s.card = k + 1 → ¬ Collinear (ZMod p) (s : Set (Fin d → ZMod p))

noncomputable def maxNoThreeCollinear (d p : ℕ) [Fact p.Prime] : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Fin d → ZMod p), A.card = k ∧ MeetsLinesInAtMost 2 A}

end Green68

/-!
An upper bound for a cap containing the whole product of two norm circles.
The affine-line condition is written with explicit scalar interpolation.
This file is independent of the unresolved asymptotic conjecture.
-/
namespace CircleProduct

open Finset

variable {F : Type} [Field F]

abbrev Plane (F : Type) := F × F

def mix (t : F) (x y : Plane F) : Plane F :=
  (x.1 + t * (y.1 - x.1), x.2 + t * (y.2 - x.2))

def PlaneCap (A : Finset (Plane F)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t : F, t ≠ 0 → t ≠ 1 → mix t x y ∈ A → x = y

def Cap (A : Finset (Plane F × Plane F)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t : F, t ≠ 0 → t ≠ 1 →
    (mix t x.1 y.1, mix t x.2 y.2) ∈ A → x = y

lemma same_line {A : Finset (Plane F)} (hc : PlaneCap A)
    {x y z : Plane F} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    {t : F} (he : mix t x y = z) : z = x ∨ z = y := by
  by_cases ht : t = 0
  · left
    simpa [mix, ht] using he.symm
  by_cases hu : t = 1
  · right
    rw [← he, hu]
    apply Prod.ext <;> simp [mix]
  have hxy := hc x hx y hy t ht hu (he.symm ▸ hz)
  left
  rw [← he, hxy]
  simp [mix]

variable [Fintype F] [DecidableEq F]

lemma plane_bound {A : Finset (Plane F)} (hc : PlaneCap A)
    (odd : Fintype.card F % 2 = 1) : A.card ≤ Fintype.card F + 1 := by
  by_contra! h
  have lo (x : Plane F) (hx : x ∈ A) : (A.filter fun y => ¬ y.1 = x.1).card ≤ Fintype.card F := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun y => (y.2 - x.2) / (y.1 - x.1)) (by
      intro y _
      exact mem_univ _)
    intro y hy z hz he
    obtain ⟨hy,ny⟩ := mem_filter.mp hy
    obtain ⟨hz,nz⟩ := mem_filter.mp hz
    have uy := sub_ne_zero.mpr ny
    have uz := sub_ne_zero.mpr nz
    have hm : mix ((z.1 - x.1) / (y.1 - x.1)) x y = z := by
      apply Prod.ext
      · change x.1 + (z.1 - x.1) / (y.1 - x.1) * (y.1 - x.1) = z.1
        rw [div_mul_cancel₀ _ uy]
        ring
      · change (y.2 - x.2) / (y.1 - x.1) = (z.2 - x.2) / (z.1 - x.1) at he
        change x.2 + (z.1 - x.1) / (y.1 - x.1) * (y.2 - x.2) = z.2
        rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div, he,
          div_mul_cancel₀ _ uz]
        ring
    rcases same_line hc hx hy hz hm with eq | eq
    · exact (nz (congrArg Prod.fst eq)).elim
    · exact eq.symm
  have double : ∀ a ∈ A.image Prod.fst, (A.filter fun x => x.1 = a).card = 2 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have low := lo x hx
    have n := card_filter_add_card_filter_not (s := A) (fun y => y.1 = x.1)
    let B := A.filter fun y => y.1 = x.1
    have two : 2 ≤ B.card := by unfold B; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase x).card by
      rw [card_erase_of_mem (show x ∈ B from mem_filter.mpr ⟨hx,rfl⟩)]
      omega)
    obtain ⟨ny,hy⟩ := mem_erase.mp hy
    obtain ⟨hyd,hye⟩ := mem_filter.mp hy
    have uy := sub_ne_zero.mpr (show y.2 ≠ x.2 from fun eq => ny (Prod.ext hye eq))
    have sub : B ⊆ {x,y} := by
      intro z hz
      obtain ⟨hzd,hze⟩ := mem_filter.mp hz
      have hm : mix ((z.2 - x.2) / (y.2 - x.2)) x y = z := by
        apply Prod.ext
        · simp [mix,hye,hze]
        · change x.2 + (z.2 - x.2) / (y.2 - x.2) * (y.2 - x.2) = z.2
          rw [div_mul_cancel₀ _ uy]
          ring
      simpa only [mem_insert,mem_singleton] using same_line hc hx hyd hzd hm
    exact le_antisymm ((card_le_card sub).trans card_le_two) two
  have n : A.card = (A.image Prod.fst).card * 2 := by
    calc
      A.card = _ := card_eq_sum_card_image Prod.fst A
      _ = ∑ _a ∈ A.image Prod.fst, 2 := sum_congr rfl double
      _ = _ := by simp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have bound := lo x hx
  have two := double x.1 (mem_image_of_mem _ hx)
  have eq := card_filter_add_card_filter_not (s := A) (fun y => y.1 = x.1)
  omega

def norm (d : F) (x : Plane F) := x.1 ^ 2 - d * x.2 ^ 2
def dot (d : F) (x y : Plane F) := x.1 * y.1 - d * x.2 * y.2
def det (x y : Plane F) := x.1 * y.2 - x.2 * y.1
def circle (d : F) : Finset (Plane F) := univ.filter fun x => norm d x = 1

lemma mem_circle {d : F} {x : Plane F} : x ∈ circle d ↔ norm d x = 1 := by
  simp [circle]

variable {d : F}

section
omit [Fintype F] [DecidableEq F]

lemma norm_diff (x y : Plane F) :
    norm d (x.1-y.1, x.2-y.2) = norm d x - 2 * dot d x y + norm d y := by
  simp only [norm, dot]
  ring

lemma norm_mix (t : F) (x y : Plane F) :
    norm d (mix t x y) = norm d x + t * (t * norm d (y.1-x.1, y.2-x.2)
      - 2 * (norm d x - dot d y x)) := by
  simp only [norm, dot, mix]
  ring

def Anisotropic (d : F) := ∀ x : Plane F, norm d x = 0 → x = (0,0)

lemma diff_ne (hd : Anisotropic d) {x y : Plane F} (n : x ≠ y) :
    norm d (x.1-y.1,x.2-y.2) ≠ 0 := by
  intro he
  have z := hd _ he
  exact n (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst z))
    (sub_eq_zero.mp (congrArg Prod.snd z)))

lemma norm_identity (x y : Plane F) :
    norm d x * norm d y = dot d x y ^ 2 - d * det x y ^ 2 := by
  unfold norm dot det
  ring

lemma det_injective {x y z : Plane F} (nx : norm d x ≠ 0)
    (g : dot d x y = dot d x z) (e : det x y = det x z) : y = z := by
  apply Prod.ext
  · apply mul_left_cancel₀ nx
    calc
      norm d x * y.1 = x.1 * dot d x y + d * x.2 * det x y := by
        unfold norm dot det
        ring
      _ = norm d x * z.1 := by rw [g,e]; unfold norm dot det; ring
  · apply mul_left_cancel₀ nx
    calc
      norm d x * y.2 = x.2 * dot d x y + x.1 * det x y := by
        unfold norm dot det
        ring
      _ = norm d x * z.2 := by rw [g,e]; unfold norm dot det; ring

end

/-- Every noncentral linear section of the circle has at most two points. -/
lemma section_bound (hd : Anisotropic d) {x : Plane F} (hx : x ≠ (0,0))
    (S : Finset (Plane F)) (hs : S ⊆ circle d)
    (same : ∀ y ∈ S, ∀ z ∈ S, dot d x y = dot d x z) : S.card ≤ 2 := by
  have nx : norm d x ≠ 0 := fun e => hx (hd _ e)
  have nd : d ≠ 0 := by
    intro de
    have eq := hd (0,1) (by simp [norm,de])
    simpa using congrArg Prod.snd eq
  by_cases ne : S.Nonempty
  · obtain ⟨y,hy⟩ := ne
    have inj : Set.InjOn (det x) (S : Set (Plane F)) := by
      intro a ha b hb he
      exact det_injective nx (same a ha b hb) he
    have sub : S.image (det x) ⊆ {det x y, -det x y} := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      have he : norm d x * norm d z = norm d x * norm d y := by
        rw [mem_circle.mp (hs hz),mem_circle.mp (hs hy)]
      rw [norm_identity, norm_identity, same z hz y hy] at he
      have sq := mul_left_cancel₀ nd (sub_right_inj.mp he)
      simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp sq
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

/-- A rational parametrization supplies at least q+1 circle points. -/
lemma circle_lower (hd : Anisotropic d) (h2 : (2:F) ≠ 0) :
    Fintype.card F + 1 ≤ (circle d).card := by
  let f : F → Plane F := fun t =>
    ((1+d*t^2)/(1-d*t^2), 2*t/(1-d*t^2))
  have nz (t : F) : 1-d*t^2 ≠ 0 := by
    intro h
    have z := hd (1,t) (by simpa [norm] using h)
    simpa using congrArg Prod.fst z
  have mul (t : F) : (f t).1 + 1 = 2/(1-d*t^2) := by
    change (1+d*t^2)/(1-d*t^2) + 1 = _
    field_simp [nz t]
    ring
  have pos (t : F) : (f t).1 + 1 ≠ 0 := by
    rw [mul]
    exact div_ne_zero h2 (nz t)
  have rev (t : F) : (f t).2 / ((f t).1 + 1) = t := by
    apply (div_eq_iff (pos t)).mpr
    rw [mul]
    change 2*t/(1-d*t^2) = _
    ring
  have inj : Function.Injective f := by
    intro t u he
    calc
      t = _ := (rev t).symm
      _ = u := by rw [he, rev]
  have sub : insert ((-1:F), (0:F)) (univ.image f) ⊆ circle d := by
    intro x hx
    rw [mem_circle]
    rcases mem_insert.mp hx with eq | hi
    · rw [eq]; simp [norm]
    · obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      simp only [norm, f]
      field_simp [nz t]
      ring
  have miss : ((-1:F), (0:F)) ∉ univ.image f := by
    intro hi
    obtain ⟨t,_,he⟩ := mem_image.mp hi
    exact pos t (by rw [he]; simp)
  have ct := card_le_card sub
  rw [card_insert_of_notMem miss,card_image_of_injective _ inj,card_univ] at ct
  exact ct

def weights (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  (univ : Finset F) \ {0,1}

def ratios (d : F) (x : Plane F) : Finset F :=
  ((circle d).filter fun a => dot d x a ≠ 1).image
    (fun a => norm d (x.1-a.1, x.2-a.2) / (2 * (1 - dot d x a)))

omit [Fintype F] [DecidableEq F] in
lemma parameter (h2 : (2:F) ≠ 0)
    {x a : Plane F} (ha : norm d a = 1)
    (hda : dot d x a ≠ 1) :
    norm d (x.1-a.1,x.2-a.2) / (2 * (1 - dot d x a)) =
      1 + (norm d x - 1) / (2 * (1 - dot d x a)) := by
  rw [norm_diff,ha]
  have n : 1 - dot d x a ≠ 0 := sub_ne_zero.mpr (Ne.symm hda)
  field_simp
  ring

lemma ratios_witness (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    {x : Plane F} (hx : norm d x ≠ 1) {t : F} (ht : t ∈ ratios d x) :
    t ∈ weights F ∧ ∃ a ∈ circle d, ∃ b ∈ circle d, mix t a b = x := by
  obtain ⟨a,ha,he⟩ := mem_image.mp ht
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  have na := mem_circle.mp ha
  have ne := diff_ne hd (show x ≠ a from fun e => hx (e.symm ▸ na))
  have nn := mul_ne_zero h2 (sub_ne_zero.mpr (Ne.symm da))
  have nt : t ≠ 0 := he ▸ div_ne_zero ne nn
  have et : t ≠ 1 := by
    rw [← he,parameter h2 na da]
    exact fun e => (div_ne_zero (sub_ne_zero.mpr hx) nn) (add_left_cancel
      (show (1:F) + (norm d x - 1) / (2 * (1-dot d x a)) = 1 + 0 by rw [add_zero,e]))
  have et' : t⁻¹ * norm d (x.1-a.1,x.2-a.2) = 2 * (1 - dot d x a) := by
    rw [← he, inv_div, div_mul_cancel₀ _ ne]
  refine ⟨by simp [weights,nt,et],a,ha,mix t⁻¹ a x,?_,?_⟩
  · rw [mem_circle,norm_mix,na,et']
    ring
  · apply Prod.ext <;> simp only [mix] <;> field_simp <;> ring

/-- At least half of the nontrivial weights realize any off-circle, nonzero
point as an affine combination of two circle points. -/
lemma ratios_lower (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    {x : Plane F} (hx : norm d x ≠ 1) (nx : x ≠ (0,0)) :
    Fintype.card F + 1 ≤ (ratios d x).card * 2 + 2 := by
  let S := (circle d).filter fun a => ¬ dot d x a = 1
  let T := (circle d).filter fun a => dot d x a = 1
  have ct : T.card ≤ 2 := by
    apply section_bound hd nx _ (filter_subset _ _)
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have low : Fintype.card F + 1 ≤ S.card + 2 := by
    have le := circle_lower hd h2
    have eq := card_filter_add_card_filter_not (s := circle d) (fun a => dot d x a = 1)
    unfold S
    unfold T at ct
    omega
  let f := fun a : Plane F => norm d (x.1-a.1,x.2-a.2) / (2 * (1 - dot d x a))
  have fib (t : F) : (S.filter fun a => f a = t).card ≤ 2 := by
    apply section_bound hd nx _ ((filter_subset _ _).trans (filter_subset _ _))
    intro a ha b hb
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    obtain ⟨hb,db⟩ := mem_filter.mp hb
    have eq := ea.trans eb.symm
    unfold f at eq
    rw [parameter h2 (mem_circle.mp ha) da,
      parameter h2 (mem_circle.mp hb) db] at eq
    have ee := add_left_cancel eq
    rw [div_eq_mul_inv,div_eq_mul_inv] at ee
    have den := inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr hx) ee)
    exact sub_right_inj.mp (mul_left_cancel₀ h2 den)
  have up : S.card ≤ (S.image f).card * 2 := by
    calc
      S.card = _ := card_eq_sum_card_image f S
      _ ≤ ∑ _t ∈ S.image f, 2 := sum_le_sum fun t _ => fib t
      _ = _ := by simp
  exact low.trans (Nat.add_le_add_right up 2)

lemma weights_size : (weights F).card + 2 = Fintype.card F := by
  have c : ({(0:F),1} : Finset F).card = 2 := by simp
  have e : 2 ≤ Fintype.card F := c ▸ card_le_univ ({(0:F),1} : Finset F)
  unfold weights
  rw [card_sdiff_of_subset (subset_univ _),c,card_univ]
  omega

lemma many_weights (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    (odd : Fintype.card F % 2 = 1) {x : Plane F} (nx : x ≠ (0,0)) :
    ∃ S : Finset F, S ⊆ weights F ∧ (weights F).card < S.card * 2 ∧
      ∀ t ∈ S, ∃ a ∈ circle d, ∃ b ∈ circle d, mix t a b = x := by
  have eq := weights_size (F := F)
  by_cases hx : norm d x = 1
  · refine ⟨weights F,Subset.rfl,by omega,?_⟩
    intro t _
    exact ⟨x,mem_circle.mpr hx,x,mem_circle.mpr hx,by simp [mix]⟩
  · have ct := ratios_lower hd h2 hx nx
    exact ⟨ratios d x,fun _ ht => (ratios_witness hd h2 hx ht).1,by omega,
      fun _ ht => (ratios_witness hd h2 hx ht).2⟩

/-- Two sets of successful parameters must overlap. -/
lemma covering (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    (odd : Fintype.card F % 2 = 1)
    {A : Finset (Plane F × Plane F)} (hc : Cap A)
    (inc : circle d ×ˢ circle d ⊆ A) {x y : Plane F} (hxy : (x,y) ∈ A)
    (nx : x ≠ (0,0)) (ny : y ≠ (0,0)) : (x,y) ∈ circle d ×ˢ circle d := by
  obtain ⟨S,hs,cs,ws⟩ := many_weights hd h2 odd nx
  obtain ⟨T,ht,ct,wt⟩ := many_weights hd h2 odd ny
  have ne : 0 < (S ∩ T).card := by
    have e := card_union_add_card_inter S T
    have l := card_le_card (union_subset hs ht)
    omega
  obtain ⟨t,hh⟩ := card_pos.mp ne
  obtain ⟨h1,h2'⟩ := mem_inter.mp hh
  obtain ⟨a,ha,b,hb,ex⟩ := ws t h1
  obtain ⟨c,hc',e,he,ey⟩ := wt t h2'
  have hw := hs h1
  simp [weights] at hw
  have p : (a,c) ∈ circle d ×ˢ circle d := mem_product.mpr ⟨ha,hc'⟩
  have q : (b,e) ∈ circle d ×ˢ circle d := mem_product.mpr ⟨hb,he⟩
  have eq := hc (a,c) (inc p) (b,e) (inc q) t hw.1 hw.2 (by
    change (mix t a b,mix t c e) ∈ A
    rwa [ex,ey])
  have e1 : a = b := congrArg Prod.fst eq
  have e2 : c = e := congrArg Prod.snd eq
  rw [← ex,← ey,← e1,← e2]
  simpa only [mix,sub_self,mul_zero,add_zero,Prod.mk.eta] using p

/-- Sharp upper bound for caps containing an entire product of two circles. -/
theorem full_product_bound (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    (odd : Fintype.card F % 2 = 1)
    {A : Finset (Plane F × Plane F)} (hc : Cap A)
    (inc : circle d ×ˢ circle d ⊆ A) :
    A.card ≤ (Fintype.card F + 1) * (Fintype.card F + 3) := by
  let O : Plane F := (0,0)
  let X := (A.filter fun p => p.2 = O).image Prod.fst
  let Y := (A.filter fun p => p.1 = O).image Prod.snd
  have mx (x : Plane F) : x ∈ X ↔ (x,O) ∈ A := by
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      obtain ⟨hp,ep⟩ := mem_filter.mp hp
      rwa [← e,← ep]
    · intro h
      exact mem_image.mpr ⟨(x,O),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have my (y : Plane F) : y ∈ Y ↔ (O,y) ∈ A := by
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      obtain ⟨hp,ep⟩ := mem_filter.mp hp
      rwa [← e,← ep]
    · intro h
      exact mem_image.mpr ⟨(O,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have ax : PlaneCap X := by
    intro x hx y hy t nt ut hm
    apply congrArg Prod.fst (hc (x,O) ((mx _).mp hx) (y,O) ((mx _).mp hy) t nt ut ?_)
    simpa [mix] using (mx _).mp hm
  have ay : PlaneCap Y := by
    intro x hx y hy t nt ut hm
    apply congrArg Prod.snd (hc (O,x) ((my _).mp hx) (O,y) ((my _).mp hy) t nt ut ?_)
    simpa [mix] using (my _).mp hm
  have cu : PlaneCap (circle d) := by
    intro x hx y hy t nt ut hm
    have mem (z : Plane F) (hz : z ∈ circle d) : (z,z) ∈ A :=
      inc (mem_product.mpr ⟨hz,hz⟩)
    exact congrArg Prod.fst (hc (x,x) (mem x hx) (y,y) (mem y hy) t nt ut (mem _ hm))
  let T := circle d ×ˢ circle d
  let I := X ×ˢ ({O} : Finset (Plane F))
  let J := ({O} : Finset (Plane F)) ×ˢ Y
  have sub : A ⊆ T ∪ (I ∪ J) := by
    rintro ⟨x,y⟩ hp
    by_cases nx : x = O
    · subst x
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton_self _,(my _).mpr hp⟩))
    by_cases ny : y = O
    · subst y
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr
        ⟨(mx _).mpr hp,mem_singleton_self _⟩))
    exact mem_union_left _ (covering hd h2 odd hc inc hp nx ny)
  have ub := (card_le_card sub).trans ((card_union_le T (I ∪ J)).trans
    (Nat.add_le_add_left (card_union_le I J) _))
  simp only [T,I,J,card_product,card_singleton,mul_one,one_mul] at ub
  refine ub.trans ?_
  calc
    _ ≤ (Fintype.card F + 1) * (Fintype.card F + 1) +
      ((Fintype.card F + 1) + (Fintype.card F + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul (plane_bound cu odd) (plane_bound cu odd))
          (Nat.add_le_add (plane_bound ax odd) (plane_bound ay odd))
    _ = _ := by ring

end CircleProduct

/-!
The matching construction for full_product_bound. The field conditions are
given explicitly so one may pick any nonsquare d different from -1.
-/
namespace CircleProduct
open Finset

variable {F : Type} [Field F] {d l : F}

lemma norm_mix_same {x y : Plane F} (hx : norm d x = l) (hy : norm d y = l) (t : F) :
    norm d (mix t x y) = l + t * (t-1) * norm d (y.1-x.1,y.2-x.2) := by
  rw [norm_mix,norm_diff,hx,hy]
  ring

lemma rigid (hd : Anisotropic d) {x y : Plane F} (hx : norm d x = l)
    (hy : norm d y = l) {t : F} (nt : t ≠ 0) (ut : t ≠ 1)
    (hz : norm d (mix t x y) = l) : x = y := by
  by_contra eq
  rw [norm_mix_same hx hy] at hz
  exact (mul_ne_zero (mul_ne_zero nt (sub_ne_zero.mpr ut)) (diff_ne hd (Ne.symm eq)))
    (add_left_cancel (hz.trans (add_zero _).symm))

lemma scaled_zero (t : F) (y : Plane F) :
    norm d (mix t (0,0) y) = t^2 * norm d y := by
  simp only [mix,norm]
  ring

lemma mix_swap (t : F) (x y : Plane F) : mix t x y = mix (1-t) y x := by
  apply Prod.ext <;> simp only [mix] <;> ring

lemma mix_inv {t : F} (nt : t ≠ 0) (x y : Plane F) :
    mix t⁻¹ x (mix t x y) = y := by
  apply Prod.ext <;> simp only [mix] <;> field_simp <;> ring

/-- The two scalar obstructions for a proposed axis radius. -/
structure Suitable (d l : F) : Prop where
  nz : l ≠ 0
  cross : ∀ v : F, v^2*l ≠ 1
  midpoint : ∀ v : F, d*v^2 ≠ l*(l-1)

lemma no_axis (h : Suitable d l) {a b x y : Plane F}
    (ha : norm d a = 1) (hb : norm d b = 1)
    (hx : norm d x = 1) (hy : norm d y = 1)
    {t : F} (hz : mix t a b = (0,0)) (he : norm d (mix t x y) = l) :
    False := by
  have ht : 2*t = 1 := by
    have z1 : a.1 + t * (b.1-a.1) = 0 := congrArg Prod.fst hz
    have z2 : a.2 + t * (b.2-a.2) = 0 := congrArg Prod.snd hz
    have n : (1-t)^2 * norm d a = t^2 * norm d b := by
      have e1 : (1-t)*a.1 = -(t*b.1) := by
        rw [eq_neg_iff_add_eq_zero]
        convert z1 using 1
        ring
      have e2 : (1-t)*a.2 = -(t*b.2) := by
        rw [eq_neg_iff_add_eq_zero]
        convert z2 using 1
        ring
      calc
        _ = ((1-t)*a.1)^2 - d*((1-t)*a.2)^2 := by unfold norm; ring
        _ = _ := by rw [e1,e2]; unfold norm; ring
    rw [ha,hb] at n
    calc
      _ = 1 - ((1-t)^2*1 - t^2*1) := by ring
      _ = 1 := by rw [n,sub_self,sub_zero]
  rw [norm_mix_same hx hy,norm_diff,hy,hx] at he
  have e : dot d y x = 2*l-1 := by
    calc
      _ = (2*(1+t*(t-1)*(1-2*dot d y x+1))-1) -
          (2*t-1)^2*(1-dot d y x) := by ring
      _ = _ := by rw [ht,he]; ring
  have f := norm_identity (d := d) y x
  rw [hy,hx,e] at f
  apply h.midpoint (t * det y x)
  calc
    _ = t^2 * ((2*l-1)^2 - 1*1) := by rw [f]; ring
    _ = (2*t)^2*(l*(l-1)) := by ring
    _ = _ := by rw [ht]; ring

def tag (d l : F) (a : Plane F × Plane F) : Prop :=
  (norm d a.1 = 1 ∧ norm d a.2 = 1) ∨
  (norm d a.1 = l ∧ a.2 = (0,0)) ∨ (a.1 = (0,0) ∧ norm d a.2 = l)

lemma unit_axis (h : Suitable d l) {a b x y : Plane F}
    (ha : norm d a = 1) (hb : norm d b = 1)
    (hy : norm d y = l) (hx : x = (0,0))
    {t : F} (nt : t ≠ 0) (ut : t ≠ 1) (hz : tag d l (mix t a x, mix t b y)) : False := by
  subst x
  have n1 : norm d (mix t a (0,0)) = (1-t)^2 := by
    rw [mix_swap,scaled_zero,ha,mul_one]
  rcases hz with ⟨e,f⟩|⟨e,_⟩|⟨e,_⟩
  · apply no_axis h ha e hb f (t := t⁻¹)
    · exact mix_inv nt a (0,0)
    · change norm d (mix t⁻¹ b (mix t b y)) = l
      rw [mix_inv nt,hy]
  · apply h.cross ((1-t)⁻¹)
    change norm d (mix t a (0,0)) = l at e
    rw [← e,n1,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ut)))]
  · change mix t a (0,0) = (0,0) at e
    rw [e] at n1
    exact (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ut))) (by simpa [norm] using n1.symm)

lemma swap_tag {x y : Plane F} (h : tag d l (x,y)) : tag d l (y,x) := by
  unfold tag at *
  simp only at *
  tauto

lemma both_axes (h : Suitable d l) {x y : Plane F}
    (hx : norm d x = l) (hy : norm d y = l)
    {t : F} (nt : t ≠ 0) (ut : t ≠ 1)
    (hz : tag d l (mix t x (0,0), mix t (0,0) y)) : False := by
  rcases hz with ⟨_,e⟩|⟨_,e⟩|⟨e,_⟩
  · apply h.cross t
    change norm d (mix t (0,0) y) = 1 at e
    rwa [scaled_zero,hy] at e
  · change mix t (0,0) y = (0,0) at e
    have he := scaled_zero (d := d) t y
    rw [e,hy] at he
    exact (mul_ne_zero (pow_ne_zero 2 nt) h.nz) (by simpa [norm] using he.symm)
  · change mix t x (0,0) = (0,0) at e
    rw [mix_swap] at e
    have he := scaled_zero (d := d) (1-t) x
    rw [e,hx] at he
    exact (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ut))) h.nz)
      (by simpa [norm] using he.symm)

lemma single_axis (hd : Anisotropic d) (h : Suitable d l) {x y : Plane F}
    (hx : norm d x = l) (hy : norm d y = l)
    {t : F} (nt : t ≠ 0) (ut : t ≠ 1)
    (hz : tag d l (mix t x y, mix t (0,0) (0,0))) : x = y := by
  rcases hz with ⟨_,e⟩|⟨e,_⟩|⟨_,e⟩
  · simp [mix,norm] at e
  · exact rigid hd hx hy nt ut e
  · exact (h.nz (by simpa [mix,norm] using e.symm)).elim

lemma extension_cap (hd : Anisotropic d) (h : Suitable d l)
    (A : Finset (Plane F × Plane F)) (all : ∀ p ∈ A, tag d l p) : Cap A := by
  rintro ⟨a,b⟩ ha ⟨x,y⟩ hx t nt ut hz
  have H := all _ hz
  have s := all _ ha
  have r := all _ hx
  unfold tag at s r
  simp only at s r H
  rcases s with ⟨aa,ab⟩|⟨aa,rfl⟩|⟨rfl,ab⟩ <;>
    rcases r with ⟨ax,ay⟩|⟨ax,rfl⟩|⟨rfl,ay⟩
  · rcases H with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact Prod.ext (rigid hd aa ax nt ut i) (rigid hd ab ay nt ut j)
    · exact (no_axis h ab ay aa ax j i).elim
    · exact (no_axis h aa ax ab ay i j).elim
  · exact (unit_axis h ab aa ax rfl nt ut (swap_tag H)).elim
  · exact (unit_axis h aa ab ay rfl nt ut H).elim
  · rw [mix_swap t a x,mix_swap t (0,0) y] at H
    exact (unit_axis h ay ax aa rfl (sub_ne_zero.mpr (Ne.symm ut))
      (by simpa using nt) (swap_tag H)).elim
  · exact Prod.ext (single_axis hd h aa ax nt ut H) rfl
  · exact (both_axes h aa ay nt ut H).elim
  · rw [mix_swap t (0,0) x,mix_swap t b y] at H
    exact (unit_axis h ax ay ab rfl (sub_ne_zero.mpr (Ne.symm ut))
      (by simpa using nt) H).elim
  · exact (both_axes h ab ax nt ut (swap_tag H)).elim
  · exact Prod.ext rfl (single_axis hd h ab ay nt ut (swap_tag H))

/-- If d is nonsquare and not -1 the two consecutive nonsquares can be chosen explicitly. -/
lemma exists_suitable (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    (hm : d ≠ -1) : ∃ l : F, Suitable d l := by
  have ns (x : F) : x^2 ≠ d := by
    intro eq
    have z := hd (x,1) (by simp [norm,eq])
    simpa using congrArg Prod.snd z
  have nd : d ≠ 0 := fun e => ns 0 (by simp [e])
  have n1 : d ≠ 1 := fun e => ns 1 (by simp [e])
  let u := (d+1)/(2*d)
  let v := (d-1)/(2*d)
  have nu : u ≠ 0 := div_ne_zero (by simpa [eq_neg_iff_add_eq_zero] using hm)
    (mul_ne_zero h2 nd)
  have nv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr n1) (mul_ne_zero h2 nd)
  have eq : d*u^2-1 = d*v^2 := by
    unfold u v
    field_simp
    ring
  refine ⟨d*u^2, mul_ne_zero nd (pow_ne_zero 2 nu), ?_, ?_⟩
  · intro s he
    apply ns (s*u*d)
    calc
      _ = s^2*(d*u^2)*d := by ring
      _ = d := by rw [he,one_mul]
  · intro s he
    rw [eq] at he
    have he' : s^2 = d * (u*v)^2 := by
      apply mul_left_cancel₀ nd
      rw [he]
      ring
    apply ns (s/(u*v))
    rw [div_pow,he',mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero nu nv))]

variable [Fintype F] [DecidableEq F]

lemma many_squares : Fintype.card F < (univ.image (fun x : F => x^2)).card * 2 := by
  let S := (univ : Finset F).erase 0
  let f := fun x : F => x^2
  have up : S.card ≤ (S.image f).card * 2 := by
    calc
      S.card = _ := card_eq_sum_card_image f S
      _ ≤ ∑ _z ∈ S.image f, 2 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨a,_,rfl⟩ := mem_image.mp hz
        have sub : (S.filter fun b => f b = f a) ⊆ {a,-a} := by
          intro b hb
          simpa only [mem_insert,mem_singleton] using
            sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hb).2
        exact (card_le_card sub).trans card_le_two
      _ = _ := by simp
  have strict : S.image f ⊂ univ.image f := by
    refine ⟨image_subset_image (subset_univ _),?_⟩
    intro h
    obtain ⟨b,hb,eq⟩ := mem_image.mp (h (mem_image_of_mem f (mem_univ 0)))
    exact (mem_erase.mp hb).1 (by simpa [f] using eq)
  have le := card_lt_card strict
  have cs : S.card = Fintype.card F - 1 := by simp [S]
  change Fintype.card F < (univ.image f).card * 2
  omega

lemma represented (hd : Anisotropic d) (l : F) : ∃ x : Plane F, norm d x = l := by
  have nd : d ≠ 0 := by
    intro he
    have z := hd (0,1) (by simp [norm,he])
    simpa using congrArg Prod.snd z
  let S := univ.image fun x : F => x^2
  let g := fun y : F => l+d*y
  have gi : Function.Injective g := fun _ _ eq => mul_left_cancel₀ nd (add_left_cancel eq)
  have ne : 0 < (S ∩ S.image g).card := by
    have a : Fintype.card F < S.card * 2 := many_squares
    have b := card_union_add_card_inter S (S.image g)
    rw [card_image_of_injective _ gi] at b
    have c := card_le_univ (S ∪ S.image g)
    omega
  obtain ⟨w,hw⟩ := card_pos.mp ne
  obtain ⟨hs,hi⟩ := mem_inter.mp hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨u,hu,he⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hu
  refine ⟨(x,y),?_⟩
  change l + d * y^2 = x^2 at he
  change x^2-d*y^2 = l
  rw [← he,add_sub_cancel_right]

def mult (d : F) (x y : Plane F) := (x.1*y.1+d*x.2*y.2, x.2*y.1+x.1*y.2)

omit [Fintype F] [DecidableEq F] in
lemma norm_mult (x y : Plane F) : norm d (mult d x y) = norm d x * norm d y := by
  unfold norm mult
  simp only
  ring

/-- The optimal size is attained when the entire product is prescribed. -/
theorem full_product_sharp (hd : Anisotropic d) (h2 : (2:F) ≠ 0)
    (hm : d ≠ -1) (odd : Fintype.card F % 2 = 1) :
    ∃ A : Finset (Plane F × Plane F), Cap A ∧ circle d ×ˢ circle d ⊆ A ∧
      A.card = (Fintype.card F + 1) * (Fintype.card F + 3) := by
  obtain ⟨l,h⟩ := exists_suitable hd h2 hm
  obtain ⟨v,hv⟩ := represented hd l
  let U := circle d
  let C := U.image (mult d v)
  let O : Plane F := (0,0)
  let T := U ×ˢ U
  let X := C ×ˢ ({O} : Finset (Plane F))
  let Y := ({O} : Finset (Plane F)) ×ˢ C
  let A := T ∪ (X ∪ Y)
  have level (x : Plane F) (hx : x ∈ C) : norm d x = l := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [norm_mult,hv,mem_circle.mp hy,mul_one]
  have hc : Cap A := by
    apply extension_cap hd h
    intro p hp
    rcases mem_union.mp hp with ht|hi
    · obtain ⟨a,b⟩ := mem_product.mp ht
      exact Or.inl ⟨mem_circle.mp a,mem_circle.mp b⟩
    rcases mem_union.mp hi with hx|hy
    · obtain ⟨a,b⟩ := mem_product.mp hx
      exact Or.inr (Or.inl ⟨level _ a,mem_singleton.mp b⟩)
    · obtain ⟨a,b⟩ := mem_product.mp hy
      exact Or.inr (Or.inr ⟨mem_singleton.mp a,level _ b⟩)
  have inc : circle d ×ˢ circle d ⊆ A := subset_union_left
  have no : O ∉ U := by simp [O,U,mem_circle,norm]
  have nc : O ∉ C := by
    intro he
    exact h.nz (by simpa [norm,O] using (level O he).symm)
  have dx : Disjoint X Y := by
    rw [disjoint_left]
    intro p px py
    have eq : p.1 = O := mem_singleton.mp (mem_product.mp py).1
    exact nc (eq ▸ (mem_product.mp px).1)
  have dt : Disjoint T (X ∪ Y) := by
    rw [disjoint_left]
    intro p pt ph
    obtain ⟨a,b⟩ := mem_product.mp pt
    rcases mem_union.mp ph with px|py
    · have eq : p.2 = O := mem_singleton.mp (mem_product.mp px).2
      exact no (eq ▸ b)
    · have eq : p.1 = O := mem_singleton.mp (mem_product.mp py).1
      exact no (eq ▸ a)
  have mi : Function.Injective (mult d v) := by
    intro x y he
    let z : Plane F := (x.1-y.1,x.2-y.2)
    have ez : mult d v z = (0,0) := by
      apply Prod.ext
      · have e := congrArg Prod.fst he
        simp only [mult,z] at *
        rw [← sub_eq_zero] at e
        convert e using 1
        ring
      · have e := congrArg Prod.snd he
        simp only [mult,z] at *
        rw [← sub_eq_zero] at e
        convert e using 1
        ring
    have n := norm_mult (d := d) v z
    rw [ez,hv] at n
    have zn := hd z ((mul_eq_zero.mp (show l * norm d z = 0 by
      simpa [norm] using n.symm)).resolve_left h.nz)
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst zn))
      (sub_eq_zero.mp (congrArg Prod.snd zn))
  have sz : C.card = U.card := card_image_of_injective _ mi
  refine ⟨A,hc,inc,le_antisymm (full_product_bound hd h2 odd hc inc) ?_⟩
  unfold A
  rw [card_union_of_disjoint dt,card_union_of_disjoint dx]
  simp only [T,X,Y,card_product,card_singleton,mul_one,one_mul,sz]
  have lo : Fintype.card F + 1 ≤ U.card := circle_lower hd h2
  calc
    _ = (Fintype.card F+1)*(Fintype.card F+1) +
        ((Fintype.card F+1)+(Fintype.card F+1)) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul lo lo) (Nat.add_le_add lo lo)

end CircleProduct

namespace CircleProduct
open Finset

variable {p : ℕ} [Fact p.Prime]

lemma odd_prime (hp : 5 ≤ p) : Fintype.card (ZMod p) % 2 = 1 := by
  rw [ZMod.card]
  exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)

lemma two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 2 := fun e => (by have := Nat.le_of_dvd (by decide) e; omega)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

lemma choose_form (hp : 5 ≤ p) : ∃ d : ZMod p, Anisotropic d ∧ d ≠ -1 := by
  let f := fun x : ZMod p => x^2
  let S := (univ : Finset (ZMod p)).erase 0
  have lo : (S.image f).card * 2 ≤ S.card := by
    calc
      _ = ∑ _z ∈ S.image f, 2 := by simp
      _ ≤ ∑ z ∈ S.image f, (S.filter fun x => f x = z).card := by
        apply sum_le_sum
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        have nx := (mem_erase.mp hx).1
        have negx : -x ∈ S := by simp [S,nx]
        have diff : x ≠ -x := by
          intro e
          have eq := eq_neg_iff_add_eq_zero.mp e
          exact (mul_ne_zero (two_ne hp) nx) (by rwa [two_mul])
        exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,-x,
          mem_filter.mpr ⟨negx,by simp [f]⟩,diff⟩
      _ = _ := (card_eq_sum_card_image f S).symm
  have size : S.card = p - 1 := by simp [S,ZMod.card]
  have small := card_insert_le (-1) (S.image f)
  have ex : ∃ d ∈ S, d ∉ insert (-1) (S.image f) := by
    by_contra! h
    have le := card_le_card (show S ⊆ insert (-1) (S.image f) from fun x hx => h x hx)
    omega
  obtain ⟨d,hd,miss⟩ := ex
  refine ⟨d,?_,fun he => miss (mem_insert.mpr (Or.inl he))⟩
  rintro ⟨x,y⟩ eq
  change x^2 - d*y^2 = 0 at eq
  by_cases ny : y = 0
  · subst y
    simp at eq
    simp [eq]
  have sq : (x/y)^2 = d := by
    rw [div_pow, sub_eq_zero.mp eq, mul_div_cancel_right₀ _ (pow_ne_zero _ ny)]
  have nz : x/y ≠ 0 := by
    intro e
    exact (mem_erase.mp hd).1 (by rw [← sq,e]; simp)
  exact (miss (mem_insert.mpr (Or.inr (mem_image.mpr
    ⟨x/y,mem_erase.mpr ⟨nz,mem_univ _⟩,sq⟩)))).elim

abbrev Four (p : ℕ) := Fin 4 → ZMod p
abbrev Pairs (p : ℕ) := Plane (ZMod p) × Plane (ZMod p)

def split (x : Four p) : Pairs p := ((x 0,x 1),(x 2,x 3))
def join (x : Pairs p) (i : Fin 4) : ZMod p :=
  match i with
  | 0 => x.1.1
  | 1 => x.1.2
  | 2 => x.2.1
  | 3 => x.2.2

omit [Fact p.Prime] in
lemma split_join (x : Pairs p) : split (join x) = x := by rfl
omit [Fact p.Prime] in
lemma join_split (x : Four p) : join (split x) = x := by
  funext i
  fin_cases i <;> rfl

omit [Fact p.Prime] in
lemma split_inj : Function.Injective (@split p) :=
  Function.LeftInverse.injective join_split

omit [Fact p.Prime] in
lemma join_inj : Function.Injective (@join p) :=
  Function.LeftInverse.injective split_join

lemma split_mix (x y : Four p) (t : ZMod p) :
    split (t • (y-x) + x) = (mix t (split x).1 (split y).1, mix t (split x).2 (split y).2) := by
  simp [split,mix,add_comm]

end CircleProduct

namespace CircleProduct
open Finset

variable {p : ℕ} [Fact p.Prime]

lemma three_points {A : Finset (Four p)} (h : Green68.MeetsLinesInAtMost 2 A)
    {x y : Four p} (hx : x ∈ A) (hy : y ∈ A) {t : ZMod p}
    (nt : t ≠ 0) (ut : t ≠ 1) (hz : t • (y-x) + x ∈ A) : x = y := by
  by_contra ne
  let z := t • (y-x) + x
  have xz : x ≠ z := by
    intro e
    have eq : t • (y-x) = 0 := add_right_cancel
      (show t • (y-x) + x = 0 + x by rw [zero_add]; exact e.symm)
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left nt)).symm
  have yz : y ≠ z := by
    intro e
    have eq : (t-1) • (y-x) = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact eq_sub_of_add_eq e.symm
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ut))).symm
  apply h {x,y,z} (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz) (card_triple_eq_three_iff.mpr ⟨ne,xz,yz⟩)
  rw [collinear_iff_of_mem (show x ∈ (({x,y,z} : Finset (Four p)) : Set (Four p)) by simp)]
  refine ⟨y-x,?_⟩
  intro w hw
  simp only [mem_coe,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨t,rfl⟩

lemma cap_split {A : Finset (Four p)} (h : Green68.MeetsLinesInAtMost 2 A) :
    Cap (A.image split) := by
  intro x hx y hy t nt ut hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [← split_mix] at hz
  obtain ⟨c,hc,e⟩ := mem_image.mp hz
  have eq := split_inj e
  exact congrArg split (three_points h ha hb nt ut (eq ▸ hc))

lemma cap_join {B : Finset (Pairs p)} (hc : Cap B) :
    Green68.MeetsLinesInAtMost 2 (B.image join) := by
  intro s sub size col
  obtain ⟨x,y,z,nxy,nxz,nyz,rfl⟩ := card_eq_three.mp size
  have mem (v : Four p) (h : v ∈ ({x,y,z} : Finset (Four p))) : split v ∈ B := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (sub h)
    exact hw
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem
    (show x ∈ (({x,y,z} : Finset (Four p)) : Set (Four p)) by simp)).mp col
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
  have mz := mem z (by simp)
  rw [ez,split_mix] at mz
  exact nxy (split_inj (hc _ (mem x (by simp)) _ (mem y (by simp)) _
    (div_ne_zero nb na) nba mz))

def prescribed (d : ZMod p) := (circle d ×ˢ circle d).image join

/-- The maximum over caps containing a prescribed product of norm circles. -/
theorem restricted_maximum (hp : 5 ≤ p) :
    ∃ d : ZMod p, Anisotropic d ∧
    IsGreatest {n : ℕ | ∃ A : Finset (Fin 4 → ZMod p), prescribed d ⊆ A ∧
      Green68.MeetsLinesInAtMost 2 A ∧ A.card = n} ((p+1)*(p+3)) := by
  obtain ⟨d,hd,hm⟩ := choose_form hp
  obtain ⟨B,hB,inc,num⟩ := full_product_sharp hd (two_ne hp) hm (odd_prime hp)
  refine ⟨d,hd,⟨B.image join,image_subset_image inc,cap_join hB,?_⟩,?_⟩
  · rw [card_image_of_injective _ join_inj,num,ZMod.card]
  · rintro n ⟨A,sub,hA,rfl⟩
    have incl : circle d ×ˢ circle d ⊆ A.image split := by
      intro w hw
      exact mem_image.mpr ⟨join w,sub (mem_image_of_mem _ hw),split_join w⟩
    have ub := full_product_bound hd (two_ne hp) (odd_prime hp) (cap_split hA) incl
    rwa [card_image_of_injective _ split_inj,ZMod.card] at ub

end CircleProduct

/-!
The standard signed elliptic cone construction, also described in the
Left to Solve notes for this problem by @eetswa7 on 5 December 2026.
-/

namespace CircleProduct
open Finset
variable {F : Type} [Field F] {d : F}

lemma two_values {r s t : F} (nt : t ≠ 0) (ut : t ≠ 1)
    (hr : r^2 = 1) (hs : s^2 = 1) (he : (r+t*(s-r))^2 = 1) : r = s := by
  by_contra ne
  apply (mul_ne_zero (mul_ne_zero nt (sub_ne_zero.mpr ut))
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ne))))
  linear_combination he - (1-t)*hr - t*hs

def valid (d : F) (x : Plane F × Plane F) : Prop :=
  x.1.1*x.1.2 = norm d x.2 ∧ (x.1.1 = 0 → x.1.2^2 = 1) ∧
    (x.1.1 ≠ 0 → x.1.1^2 = 1)

lemma cross {r s u v : F} {x y : Plane F}
    (ha : r*s = norm d x) (hb : u*v = norm d y)
    {t : F} (nt : t ≠ 0) (ut : t ≠ 1)
    (hc : (r+t*(u-r))*(s+t*(v-s)) = norm d (mix t x y)) :
    r*v + u*s = 2 * dot d x y := by
  apply mul_left_cancel₀ (mul_ne_zero nt (sub_ne_zero.mpr (Ne.symm ut)))
  unfold norm at ha hb hc
  unfold mix at hc
  unfold dot
  simp only at hc
  linear_combination hc - (1-t)^2 * ha - t^2 * hb

lemma zero_layer (hd : Anisotropic d) {s u v : F} {x y : Plane F}
    (h : valid d ((0,s),x)) (e : 0*v + u*s = 2*dot d x y) :
    x = (0,0) ∧ u = 0 := by
  have ex := hd x (by simpa using h.1.symm)
  have ns : s ≠ 0 := by
    intro z
    have hs : s^2 = 1 := h.2.1 rfl
    simp [z] at hs
  rw [ex] at e
  simp [dot] at e
  exact ⟨ex,e.resolve_right ns⟩

lemma cone_cap (hd : Anisotropic d) {A : Finset (Plane F × Plane F)}
    (all : ∀ p ∈ A, valid d p) : Cap A := by
  rintro ⟨⟨r,s⟩,x⟩ hx ⟨⟨u,v⟩,y⟩ hy t nt ut hz
  have a := all _ hx
  have b := all _ hy
  have c := all _ hz
  change valid d ((r+t*(u-r),s+t*(v-s)),mix t x y) at c
  have e := cross (r := r) (s := s) (u := u) (v := v) (x := x) (y := y)
    a.1 b.1 nt ut c.1
  have ed : dot d y x = dot d x y := by unfold dot; ring
  by_cases nr : r = 0
  · subst r
    obtain ⟨ex,eu⟩ := zero_layer hd a e
    subst u
    have ey := hd y (by simpa using b.1.symm)
    have es := two_values (r := s) (s := v) nt ut (a.2.1 rfl) (b.2.1 rfl)
      (c.2.1 (by simp))
    rw [es,ex,ey]
  have nu : u ≠ 0 := by
    intro hu
    subst u
    exact nr (zero_layer (v := s) (y := x) hd b (by rw [ed,add_comm]; exact e)).2
  have nw : r+t*(u-r) ≠ 0 := by
    intro hw
    have ew := hd (mix t x y) (by
      have H := c.1
      change (r+t*(u-r))*(s+t*(v-s)) = norm d (mix t x y) at H
      rw [hw,zero_mul] at H
      exact H.symm)
    have ef : r*(s+t*(v-s)) + (r+t*(u-r))*s = 2*dot d x (mix t x y) := by
      have ee : r*s = norm d x := a.1
      unfold norm at ee
      unfold dot at e
      unfold dot mix
      simp only
      linear_combination t*e + 2*(1-t)*ee
    rw [hw,ew] at ef
    have z : s+t*(v-s) = 0 := (mul_eq_zero.mp (by simpa [dot] using ef :
      r*(s+t*(v-s)) = 0)).resolve_left nr
    have w : (s+t*(v-s))^2 = 1 := c.2.1 hw
    simp [z] at w
  have eu := two_values (r := r) (s := u) nt ut (a.2.2 nr) (b.2.2 nu) (c.2.2 nw)
  subst u
  have xy := hd (x.1-y.1,x.2-y.2) (by
    rw [norm_diff,← a.1,← b.1,← e]
    change r*s - (r*v+r*s) + r*v = 0
    ring)
  have eq : x = y := Prod.ext (sub_eq_zero.mp (congrArg Prod.fst xy))
    (sub_eq_zero.mp (congrArg Prod.snd xy))
  subst y
  have sv : s = v := mul_left_cancel₀ nr (a.1.trans b.1.symm)
  rw [sv]

variable [Fintype F] [DecidableEq F]

lemma signed_cone (hd : Anisotropic d) (h2 : (2:F) ≠ 0) :
    ∃ A : Finset (Plane F × Plane F), Cap A ∧ A.card = 2*(Fintype.card F ^ 2 + 1) := by
  let B : Finset F := {1,-1}
  have ne : (1:F) ≠ -1 := fun eq => h2 (by
    simpa only [one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp eq)
  have bc : B.card = 2 := card_pair ne
  have sq (r : F) (hr : r ∈ B) : r^2 = 1 := by
    rcases mem_insert.mp hr with e|e
    · rw [e]; simp
    · rw [mem_singleton.mp e]; simp
  have nz (r : F) (hr : r ∈ B) : r ≠ 0 := by
    intro eq
    have w := sq r hr
    simp [eq] at w
  let f := fun p : F × Plane F => ((p.1,p.1 * norm d p.2),p.2)
  let g := fun r : F => (((0:F),r),((0:F),(0:F)))
  let U := (B ×ˢ (univ : Finset (Plane F))).image f
  let V := B.image g
  have fi : Function.Injective f := by
    intro x y he
    exact Prod.ext (congrArg (fun z => z.1.1) he) (congrArg (fun z : Plane F × Plane F => z.2) he)
  have gi : Function.Injective g := fun _ _ he => congrArg (fun z => z.1.2) he
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨r,w⟩,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,he⟩ := mem_image.mp hy
    exact nz r (mem_product.mp hr).1 (congrArg (fun z => z.1.1) he.symm)
  refine ⟨U ∪ V,cone_cap hd ?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with e | e
    · obtain ⟨⟨r,w⟩,hr,rfl⟩ := mem_image.mp e
      have br : r ∈ B := (mem_product.mp hr).1
      refine ⟨?_,fun he => (nz r br he).elim,fun _ => sq r br⟩
      change r*(r*norm d w) = norm d w
      rw [← mul_assoc,← pow_two,sq r br,one_mul]
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp e
      exact ⟨by simp [g,norm],fun _ => sq s hs,fun he => (he rfl).elim⟩
  · rw [card_union_of_disjoint dis]
    unfold U V
    rw [card_image_of_injective _ fi,card_product,card_univ,card_image_of_injective _ gi,bc]
    simp only [Plane,Fintype.card_prod]
    ring

variable {p : ℕ} [Fact p.Prime]

theorem general_lower_bound (hp : 5 ≤ p) :
    2 * (p^2+1) ≤ Green68.maxNoThreeCollinear 4 p := by
  obtain ⟨d,hd,_⟩ := choose_form hp
  obtain ⟨A,hA,size⟩ := signed_cone hd (two_ne hp)
  unfold Green68.maxNoThreeCollinear
  apply le_csSup
  · refine ⟨Fintype.card (Four p), ?_⟩
    rintro _ ⟨S,rfl,_⟩
    exact card_le_univ _
  · exact ⟨A.image join, by rw [card_image_of_injective _ join_inj,size,ZMod.card],cap_join hA⟩

theorem product_excludes_maximum (hp : 5 ≤ p) :
    ∃ d : ZMod p, Anisotropic d ∧
      ∀ A : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 A →
        prescribed d ⊆ A → A.card < Green68.maxNoThreeCollinear 4 p := by
  obtain ⟨d,hd,_,up⟩ := restricted_maximum hp
  refine ⟨d,hd,?_⟩
  intro A hA inc
  have ub : A.card ≤ (p+1)*(p+3) := up ⟨A,inc,hA,rfl⟩
  apply lt_of_le_of_lt ub
  apply lt_of_lt_of_le _ (general_lower_bound hp)
  nlinarith [Nat.mul_le_mul_right p hp]

end CircleProduct

/-!
Unconditional upper bound by counting planes through a secant.
-/
namespace CircleProduct
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma cap_fiber (A : Finset (Four p)) (h : Green68.MeetsLinesInAtMost 2 A)
    (v x : Four p) : (A.filter fun y => ∃ t : ZMod p, y = x + t • v).card ≤ 2 := by
  by_contra! hh
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hh)
  apply h s (hs.trans (filter_subset _ _)) he
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x,v,?_⟩
  intro y hy
  obtain ⟨t,ht⟩ := (mem_filter.mp (hs hy)).2
  exact ⟨t,by rw [ht,add_comm]; rfl⟩

def chart (x v z : Four p) (w : Plane (ZMod p)) := x + w.1 • v + w.2 • z

lemma chart_inj {x v z : Four p} (nv : v ≠ 0)
    (nz : ∀ a : ZMod p, a • v ≠ z) : Function.Injective (chart x v z) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change x + a • v + b • z = x + c • v + d • z at he
  have eq : (c-a) • v = (b-d) • z := by
    rw [sub_smul, sub_smul]
    have e := add_left_cancel (show x + (a • v + b • z) = x + (c • v + d • z) by
      simpa only [add_assoc] using he)
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm (b • z)]
    exact e.symm
  have bd : b = d := by
    by_contra ne
    apply nz ((b-d)⁻¹*(c-a))
    rw [mul_smul,eq,inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  rw [bd,sub_self,zero_smul] at eq
  have ca := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nv)
  rw [ca,bd]

lemma plane_section {A : Finset (Four p)} (cap : Green68.MeetsLinesInAtMost 2 A)
    (hp : 5 ≤ p) {x y : Four p} (hx : x ∈ A) (hy : y ∈ A) (nxy : x ≠ y)
    {z : Four p} (nz : ∀ a : ZMod p, a • (y-x) ≠ z) :
    (univ.filter fun w => chart x (y-x) z w ∈ A \ {x,y}).card ≤ p-1 := by
  let f := chart x (y-x) z
  have fi : Function.Injective f := chart_inj (sub_ne_zero.mpr nxy.symm) nz
  let B := univ.filter fun w => f w ∈ A
  have bcap : PlaneCap B := by
    intro a ha b hb t nt ut hw
    have he : f (mix t a b) = t • (f b - f a) + f a := by
      simp only [f,chart,mix]
      module
    have hit := (mem_filter.mp hw).2
    rw [he] at hit
    exact fi (three_points cap (mem_filter.mp ha).2 (mem_filter.mp hb).2 nt ut hit)
  have top := plane_bound bcap (odd_prime hp)
  rw [ZMod.card] at top
  let P : Finset (Plane (ZMod p)) := {(0,0),(1,0)}
  have nc : P.card = 2 := card_pair (by simp)
  have e0 : f (0,0) = x := by simp [f,chart]
  have e1 : f (1,0) = y := by simp [f,chart]
  have sub : P ⊆ B := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_filter.mpr ⟨mem_univ _,e0.symm ▸ hx⟩
    · rw [mem_singleton.mp hw]
      exact mem_filter.mpr ⟨mem_univ _,e1.symm ▸ hy⟩
  have le : (B \ P).card ≤ p-1 := by
    rw [card_sdiff_of_subset sub,nc]
    omega
  apply le_trans _ le
  apply card_le_card
  intro w hw
  obtain ⟨_,hw⟩ := mem_filter.mp hw
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,?_⟩
  intro he
  apply h2
  change f w ∈ _
  rcases mem_insert.mp he with rfl|he
  · rw [e0]; simp
  · rw [mem_singleton.mp he,e1]; simp

theorem pencil_bound {A : Finset (Four p)} (cap : Green68.MeetsLinesInAtMost 2 A)
    (hp : 5 ≤ p) : A.card ≤ p^3+1 := by
  by_cases h : A.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,nxy⟩ := one_lt_card.mp (not_le.mp h)
  let v := y-x
  have nv : v ≠ 0 := sub_ne_zero.mpr nxy.symm
  let L := (univ : Finset (ZMod p)).image fun t => t • v
  have sizeL : L.card = p := by
    have inj : Function.Injective (fun t : ZMod p => t • v) := by
      intro a b eq
      change a • v = b • v at eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp
        (show (a-b) • v = 0 by rw [sub_smul,eq,sub_self])).resolve_right nv)
    unfold L
    rw [card_image_of_injective _ inj,card_univ,ZMod.card]
  let Z := (univ : Finset (Four p)) \ L
  have sizeZ : Z.card = p^4-p := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),sizeL,card_univ]
    simp [Four,ZMod.card]
  let R := A \ {x,y}
  have sizeR : R.card = A.card - 2 := by
    have sub : ({x,y} : Finset (Four p)) ⊆ A := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hx
      · rwa [mem_singleton.mp hw]
    exact (card_sdiff_of_subset sub).trans (by rw [card_pair nxy])
  let T := (univ : Finset (ZMod p)) ×ˢ ((univ : Finset (ZMod p)).erase 0)
  have sizeT : T.card = p * (p-1) := by simp [T,ZMod.card]
  let P := fun z => univ.filter fun t => chart x v z t ∈ R
  have upper : (Z.sigma P).card ≤ (p^4-p)*(p-1) := by
    rw [card_sigma]
    calc
      _ ≤ ∑ _z ∈ Z, (p-1) := by
        apply sum_le_sum
        intro z hz
        apply plane_section cap hp hx hy nxy
        intro a he
        exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨a,mem_univ _,he⟩)
      _ = _ := by simp [sizeZ]
  let g := fun (w : Four p) (t : Plane (ZMod p)) => t.2⁻¹ • (w - (x+t.1 • v))
  have recov (w : Four p) (t : Plane (ZMod p)) (ht : t ∈ T) :
      chart x v (g w t) t = w := by
    have nt : t.2 ≠ 0 := (mem_erase.mp (mem_product.mp ht).2).1
    unfold chart g
    rw [smul_inv_smul₀ nt]
    abel
  have outside (w : Four p) (hw : w ∈ R) (t : Plane (ZMod p)) (ht : t ∈ T) :
      g w t ∈ Z := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro he
    obtain ⟨b,_,hb⟩ := mem_image.mp he
    have eq := recov w t ht
    rw [← hb] at eq
    let r := t.1+t.2*b
    have er : r • (y-x)+x = w := by
      rw [← eq]
      unfold chart r v
      module
    obtain ⟨aw,nw⟩ := mem_sdiff.mp hw
    by_cases r0 : r = 0
    · exact nw (by rw [← er,r0]; simp)
    by_cases r1 : r = 1
    · exact nw (by rw [← er,r1]; simp)
    exact nxy (three_points cap hx hy r0 r1 (er.symm ▸ aw))
  let f := fun a : Four p × Plane (ZMod p) =>
    (⟨g a.1 a.2,a.2⟩ : Σ _z : Four p, Plane (ZMod p))
  have lower : (R ×ˢ T).card ≤ (Z.sigma P).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨w,t⟩ hw
      obtain ⟨hw,ht⟩ := mem_product.mp hw
      refine mem_sigma.mpr ⟨outside w hw t ht,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change chart x v (g w t) t ∈ R
      rwa [recov w t ht]
    · rintro ⟨w,t⟩ hw ⟨w',t'⟩ hw' eq
      have a : t = t' := congrArg (fun z : Σ _z : Four p, Plane (ZMod p) => z.2) eq
      subst t'
      have b : g w t = g w' t := congrArg Sigma.fst eq
      have rec1 := recov w t (mem_product.mp hw).2
      have rec2 := recov w' t (mem_product.mp hw').2
      rw [b,rec2] at rec1
      rw [rec1]
  rw [card_product,sizeR,sizeT,← mul_assoc] at lower
  have le := Nat.le_of_mul_le_mul_right (lower.trans upper) (by omega)
  have le' : (A.card-2+1)*p ≤ p^3*p := by
    rw [Nat.add_mul,one_mul,← pow_succ]
    have pos : 1 ≤ p^3 := Nat.one_le_pow _ _ (by omega)
    have small := Nat.mul_le_mul_right p pos
    rw [one_mul,← pow_succ] at small
    change p ≤ p^4 at small
    change (A.card-2)*p + p ≤ p^4
    omega
  have ca := Nat.le_of_mul_le_mul_right le' (by omega)
  omega

theorem general_bounds (hp : 5 ≤ p) :
    2*(p^2+1) ≤ Green68.maxNoThreeCollinear 4 p ∧
      Green68.maxNoThreeCollinear 4 p ≤ p^3+1 := by
  refine ⟨general_lower_bound hp,?_⟩
  let S := {n : ℕ | ∃ A : Finset (Four p), A.card = n ∧ Green68.MeetsLinesInAtMost 2 A}
  have bound : BddAbove S := by
    refine ⟨p^3+1,?_⟩
    rintro _ ⟨A,rfl,hA⟩
    exact pencil_bound hA hp
  have ne : S.Nonempty := by
    obtain ⟨_,_,⟨A,_,hA,s⟩,_⟩ := restricted_maximum hp
    exact ⟨_,A,s,hA⟩
  obtain ⟨A,sz,hA⟩ := Nat.sSup_mem ne bound
  change sSup S ≤ _
  rw [← sz]
  exact pencil_bound hA hp

end CircleProduct
