import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1

-- Credit: @eetswa7
-- A line on the quadric gives a partition into lines and punctured lines.
-- Use the binary Chevalley-Warning theorem in the four displacement coordinates.

namespace CapQuadric
open Finset MvPolynomial
variable {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) := Fin 4 → ZMod p
abbrev Poly (p : ℕ) := MvPolynomial (Fin 4) (ZMod p)

def Expansion (a : V p) (F : Poly p) : Prop :=
  ∃ L Q : Poly p, L.totalDegree ≤ 1 ∧ Q.totalDegree ≤ 2 ∧
    (∀ x, eval (a+x) F = eval a F + eval x L + eval x Q) ∧
    ∀ x v : V p, ∃ b : ZMod p, ∀ s t : ZMod p,
      eval (s • x + t • v) L = s * eval x L + t * eval v L ∧
      eval (s • x + t • v) Q =
        s^2 * eval x Q + t^2 * eval v Q + s*t*b

lemma exp_add (a : V p) (F G : Poly p) (f : Expansion a F) (g : Expansion a G) :
    Expansion a (F+G) := by
  obtain ⟨L,Q,l,q,h,k⟩ := f
  obtain ⟨M,R,m,r,i,j⟩ := g
  refine ⟨L+M,Q+R,(totalDegree_add _ _).trans (max_le l m),
    (totalDegree_add _ _).trans (max_le q r),?_,?_⟩
  · intro x
    simp only [map_add,h x,i x]
    ring
  · intro x v
    obtain ⟨b,hb⟩ := k x v
    obtain ⟨c,hc⟩ := j x v
    refine ⟨b+c,?_⟩
    intro s t
    simp only [map_add,(hb s t).1,(hb s t).2,(hc s t).1,(hc s t).2]
    constructor <;> ring

lemma exp_C (a : V p) (c : ZMod p) : Expansion a (C c) := by
  refine ⟨0,0,by simp,by simp,by simp,?_⟩
  intro x v
  exact ⟨0,by simp⟩

lemma exp_one (a : V p) (c : ZMod p) (i : Fin 4) :
    Expansion a (C c * X i) := by
  refine ⟨C c * X i,0,(totalDegree_mul _ _).trans (by simp),by simp,?_,?_⟩
  · intro x
    simp [mul_add]
  · intro x v
    refine ⟨0,?_⟩
    intro s t
    simp [smul_eq_mul]
    ring

lemma exp_two (a : V p) (c : ZMod p) (i j : Fin 4) :
    Expansion a (C c * X i * X j) := by
  refine ⟨C (c*a i) * X j + C (c*a j) * X i,C c * X i * X j,
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]))),?_,?_,?_⟩
  · have h : (C c * X i : Poly p).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x
    simp
    ring
  · intro x v
    refine ⟨c*(x i*v j+v i*x j),?_⟩
    intro s t
    simp only [map_add,map_mul,eval_C,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> ring

lemma expand (a : V p) (F : Poly p) (hd : F.totalDegree ≤ 2) : Expansion a F := by
  classical
  have basic (m : Fin 4 →₀ ℕ) (c : ZMod p) :
      let P : Poly p := monomial m c
      (P.totalDegree ≤ 1 → (∃ r, P = C r) ∨ ∃ r i, P = C r * X i) ∧
      (P.totalDegree ≤ 2 → Expansion a P) := by
    apply induction_on_monomial (motive := fun P : Poly p =>
      (P.totalDegree ≤ 1 → (∃ r, P = C r) ∨ ∃ r i, P = C r * X i) ∧
      (P.totalDegree ≤ 2 → Expansion a P))
    · exact fun r => ⟨fun _ => Or.inl ⟨r,rfl⟩, fun _ => exp_C a r⟩
    · intro P i ih
      by_cases z : P = 0
      · rw [z,zero_mul,← map_zero (C : ZMod p →+* Poly p)]
        exact ⟨fun _ => Or.inl ⟨0,rfl⟩,fun _ => exp_C a 0⟩
      have eq : (P * X i).totalDegree = P.totalDegree + 1 := by
        rw [totalDegree_mul_of_isDomain z (X_ne_zero i),totalDegree_X]
      constructor
      · intro d
        have he := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
        exact Or.inr ⟨P.coeff 0,i,congrArg (fun u : Poly p => u * X i) he⟩
      · intro d
        rcases ih.1 (by omega) with ⟨r,hr⟩|⟨r,j,hr⟩
        · rw [hr]
          exact exp_one a r i
        · rw [hr]
          exact exp_two a r j i
  have aux (s : Finset (Fin 4 →₀ ℕ)) (hs : s ⊆ F.support) :
      Expansion a (∑ m ∈ s, monomial m (F.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => simpa using exp_C a 0
    | @insert m s hm ih =>
      rw [sum_insert hm]
      exact exp_add a _ _ ((basic m (F.coeff m)).2
        ((totalDegree_monomial_le _ _).trans ((le_totalDegree (hs (mem_insert_self _ _))).trans hd)))
        (ih (fun i hi => hs (mem_insert_of_mem hi)))
  exact F.as_sum.symm ▸ aux F.support (by exact fun _ h => h)

lemma line_seed (L Q : Poly p) (l : L.totalDegree ≤ 1) (q : Q.totalDegree ≤ 2)
    (h : ∀ x v : V p, ∃ b : ZMod p, ∀ s t : ZMod p,
      eval (s • x + t • v) L = s * eval x L + t * eval v L ∧
      eval (s • x + t • v) Q = s^2 * eval x Q + t^2 * eval v Q + s*t*b) :
    ∃ v : V p, v ≠ 0 ∧ eval v L = 0 ∧ eval v Q = 0 := by
  classical
  obtain ⟨b,hb⟩ := h 0 0
  have z : eval (0 : V p) L = 0 ∧ eval (0 : V p) Q = 0 := by simpa using hb 0 0
  have d := char_dvd_card_solutions_of_add_lt p (f₁ := L) (f₂ := Q)
    (by rw [Fintype.card_fin]; omega)
  by_contra! no
  have eq : (univ.filter fun x : V p => eval x L = 0 ∧ eval x Q = 0) = {0} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hx => by by_contra hn; exact no x hn hx.1 hx.2, fun hx => hx.symm ▸ z⟩
  rw [Fintype.card_subtype,eq,card_singleton] at d
  exact (Fact.out : p.Prime).not_dvd_one d

lemma directions (a : V p) (F : Poly p) (hd : F.totalDegree ≤ 2) (ha : eval a F = 0) :
    ∃ D : V p → V p, ∀ y : V p, eval y F = 0 →
      D y ≠ 0 ∧ ∀ t : ZMod p, 1+t ≠ 0 →
        eval (y + t • D y) F = 0 ∧
        ∃ r : ZMod p, r ≠ 0 ∧ D (y + t • D y) = r • D y := by
  obtain ⟨L,Q,l,q,h,k⟩ := expand a F hd
  obtain ⟨v,vn,vl,vq⟩ := line_seed L Q l q k
  choose b hb using fun x => k x v
  have lin (x : V p) (s t : ZMod p) : eval (s • x + t • v) L = s * eval x L := by
    simpa [vl] using (hb x s t).1
  have quad (x : V p) (s t : ZMod p) :
      eval (s • x + t • v) Q = s^2 * eval x Q + s*t*b x := by
    simpa [vq] using (hb x s t).2
  have cross (x : V p) (s t : ZMod p) : b (s • x + t • v) = s * b x := by
    have e := quad (s • x + t • v) 1 1
    rw [one_smul,add_assoc,← add_smul,quad,quad] at e
    linear_combination -e
  let W : V p → V p := fun x =>
    if b x = 0 then v else x + (eval x L / b x) • v
  refine ⟨fun y => W (y-a),fun y hy => ?_⟩
  let x := y-a
  have ex : a + x = y := by dsimp [x]; abel
  have ey : eval x L + eval x Q = 0 := by
    simpa [ex,ha,hy] using (h x).symm
  change W x ≠ 0 ∧ ∀ t : ZMod p, 1+t ≠ 0 →
    eval (y+t • W x) F = 0 ∧ ∃ r : ZMod p, r ≠ 0 ∧ W (y+t • W x-a) = r • W x
  by_cases e : b x = 0
  · have w : W x = v := if_pos e
    rw [w]
    refine ⟨vn,fun t _ => ?_⟩
    have eq : y+t • v = a+(1 : ZMod p) • x+t • v := by rw [one_smul,ex]
    rw [eq,add_assoc,add_sub_cancel_left,h,ha,lin,quad]
    have be : b ((1 : ZMod p) • x+t • v) = 0 := by rw [cross,e,mul_zero]
    exact ⟨by simpa [e] using ey,1,one_ne_zero,by rw [show (1 : ZMod p) • v = v by simp]; exact if_pos be⟩
  · let c := eval x L / b x
    have w : W x = x+c • v := if_neg e
    have cb : c*b x = eval x L := div_mul_cancel₀ _ e
    have wn : W x ≠ 0 := by
      intro z
      have bz : b 0 = 0 := by simpa using cross x 0 0
      have hbx := cross x 1 c
      rw [one_smul,← w,z,bz,one_mul] at hbx
      exact e hbx.symm
    refine ⟨wn,fun t ht => ?_⟩
    have eq : y+t • W x = a+((1+t) • x+(t*c) • v) := by
      rw [w,smul_add,smul_smul,add_smul,one_smul,← ex]
      abel
    rw [eq,add_sub_cancel_left,h,ha,lin,quad]
    constructor
    · linear_combination (1+t)^2 * ey + (1+t)*t * cb
    · refine ⟨1+t,ht,?_⟩
      have bn : b ((1+t) • x+(t*c) • v) ≠ 0 := by rw [cross]; exact mul_ne_zero ht e
      rw [w,show W ((1+t) • x+(t*c) • v) = _ from if_neg bn,lin,cross,
        mul_div_mul_left _ _ ht,smul_add,smul_smul]
      change (1+t) • x+(t*c) • v+c • v = (1+t) • x+((1+t)*c) • v
      rw [add_assoc,← add_smul,add_mul,one_mul,add_comm (t*c)]

lemma count (A : Finset (V p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (F : Poly p) (hd : F.totalDegree ≤ 2) (allz : ∀ x ∈ A, eval x F = 0) :
    A.card * (p-1) ≤ (univ.filter fun x : V p => eval x F = 0).card * 2 := by
  classical
  by_cases ne : A.Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨D,hD⟩ := directions a F hd (allz a ha)
    let T := (univ : Finset (ZMod p)).erase (-1)
    let Z := univ.filter fun x : V p => eval x F = 0
    let f : V p × ZMod p → V p := fun u => u.1 + u.2 • D u.1
    have ts (t : ZMod p) (ht : t ∈ T) : 1+t ≠ 0 :=
      fun e => (mem_erase.mp ht).1 (eq_neg_of_add_eq_zero_right e)
    have mp : ∀ u ∈ A ×ˢ T, f u ∈ Z := by
      rintro ⟨x,t⟩ hu
      obtain ⟨hx,ht⟩ := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_univ _,((hD x (allz x hx)).2 t (ts t ht)).1⟩
    have cardT : T.card = p-1 := by simp [T,ZMod.card]
    rw [← cardT,← card_product]
    by_contra! big
    obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mp big
    let S := (A ×ˢ T).filter fun u => f u = y
    have sub : S.image Prod.fst ⊆ A := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hu).1).1
    have inj : Set.InjOn Prod.fst (S : Set (V p × ZMod p)) := by
      rintro ⟨x,t⟩ hxt ⟨z,s⟩ hzs (h : x = z)
      subst z
      obtain ⟨hx,e⟩ := mem_filter.mp hxt
      have nz := (hD x (allz x (mem_product.mp hx).1)).1
      have he : x+t • D x = x+s • D x := e.trans (mem_filter.mp hzs).2.symm
      have hts : t = s := smul_left_injective (ZMod p) nz (add_left_cancel he)
      rw [hts]
    have many : 3 ≤ (S.image Prod.fst).card := by
      rw [card_image_of_injOn inj]
      exact hy
    obtain ⟨B,hB,cardB⟩ := exists_subset_card_eq many
    apply cap B (hB.trans sub) cardB
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨y,D y,?_⟩
    intro x hx
    obtain ⟨⟨z,t⟩,hu,(e : z = x)⟩ := mem_image.mp (hB hx)
    subst z
    obtain ⟨hxt,he⟩ := mem_filter.mp hu
    obtain ⟨ha',ht⟩ := mem_product.mp hxt
    obtain ⟨r,rn,hr⟩ := ((hD x (allz x ha')).2 t (ts t ht)).2
    refine ⟨-t/r,?_⟩
    change x = (-t/r) • D y + y
    change x+t • D x = y at he
    rw [← he,hr,smul_smul,div_mul_cancel₀ _ rn,neg_smul]
    abel
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

lemma zeros (F : Poly p) (nz : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    (univ.filter fun x : V p => eval x F = 0).card ≤ 2*p^3 := by
  have h := schwartz_zippel_totalDegree nz (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at h
  have hp := (Fact.out : p.Prime).pos
  have e := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have k : (univ.filter fun x : V p => eval x F = 0).card * p ≤ F.totalDegree * p^4 :=
    by exact_mod_cast e
  apply le_of_mul_le_mul_right _ hp
  exact k.trans ((Nat.mul_le_mul_right _ hd).trans (by rw [mul_assoc,← pow_succ]))

lemma quad_bound (A : Finset (V p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (F : Poly p) (nz : F ≠ 0) (hd : F.totalDegree ≤ 2) (allz : ∀ x ∈ A, eval x F = 0) :
    A.card ≤ 8*p^2 := by
  have k := (count A cap F hd allz).trans (Nat.mul_le_mul_right 2 (zeros F nz hd))
  have hp := (Fact.out : p.Prime).two_le
  apply le_of_mul_le_mul_right _ (show 0 < p by omega)
  calc
    _ ≤ A.card * ((p-1)*2) := Nat.mul_le_mul_left _ (by omega)
    _ = A.card * (p-1) * 2 := (mul_assoc _ _ _).symm
    _ ≤ 2 * p^3 * 2 * 2 := Nat.mul_le_mul_right 2 k
    _ = _ := by ring

end CapQuadric

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H1 := by
  intro ε hε
  refine ⟨8,?_⟩
  intro p hp A cap F nz hd allz
  have h : (A.card : ℝ) ≤ 8 * (p : ℝ)^2 := by
    exact_mod_cast CapQuadric.quad_bound A cap F nz hd allz
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le)
    (le_add_of_nonneg_right hε.le)
