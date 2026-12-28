import Rainbow.A3Lists

/-! Almost every hot vertex has a large monochromatic star in the hot set. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

noncomputable def pool (c : V → V → C) (S : Finset V) (d : ℕ) :=
  sel S (Hot c d)

noncomputable def trouble (c : V → V → C) (S : Finset V) (d b : ℕ) :=
  sel S fun x => Hot c d x ∧
    (b < count S (twin c d x) ∨ ¬ ∃ i, Star c (pool c S d) b x i)

theorem thinHot (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d) (pb : 1 ≤ b)
    (st : T ⊆ pool c S d) (few : ∀ x ∈ T, count S (twin c d x) ≤ b)
    (small : ∀ x ∈ T, ¬ ∃ i, Star c (pool c S d) b x i) :
    T.card ≤ (20*d+13)*b := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  have cap (y : V) (hy : y ∈ T) (i : C) : (nbr c T {i} y).card ≤ 10*b :=
    (card_le_card (filter_subset_filter _ st)).trans
      (le_of_not_gt (fun u => small y hy ⟨i,u⟩))
  let agree (y z : V) := y ≠ z ∧ c x z = c y z
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*d*(10*b) + count T (agree y) + if twin c d x y then T.card else 0 := by
    split_ifs with r
    · omega
    rw [add_zero]
    let Y := sel T (SplitView c T (10*b) x y)
    have lim : Y.card ≤ 2*d*(10*b) := by
      apply le_of_not_gt
      intro high
      exact r (bothInk K bad hd (mem_sel.mp (st hx)).2 (mem_sel.mp (st hy)).2
        (shared (Y:=Y) (fun _ p => (mem_sel.mp p).1) high (fun _ p => (mem_sel.mp p).2)))
    have pair : ({x,y} : Finset V).card ≤ 2 := by
      have h := card_insert_le x ({y} : Finset V)
      rw [card_singleton] at h
      exact h
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add pair lim) _)
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases l : x = z
    · exact mem_union_left _ (mem_union_left _ (by simp [l]))
    by_cases g : y = z
    · exact mem_union_left _ (mem_union_left _ (by simp [g]))
    by_cases e : c x z = c y z
    · exact mem_union_right _ (mem_sel.mpr ⟨hz,g,e⟩)
    exact mem_union_left _ (mem_union_right _
      (mem_sel.mpr ⟨hz,⟨l,cap x hx _⟩,⟨g,cap y hy _⟩,e⟩))
  have h := below T _ step
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at h
  have u : (∑ y ∈ T, count T (agree y)) ≤ T.card*(10*b) := by
    unfold agree
    rw [count_same K.sym]
    exact times T _ (fun y hy => cap y hy _)
  have v : (∑ y ∈ T, if twin c d x y then T.card else 0) ≤ b*T.card := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    have s : T ⊆ S := fun _ p => (mem_sel.mp (st p)).1
    exact (card_le_card (filter_subset_filter _ s)).trans (few x hx)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [h,u,v,Nat.mul_le_mul_left T.card pb]

theorem troubleBound (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (pb : 1 ≤ b) (hs : A ≤ a*a) (rel : S.card*a ≤ b*b) :
    (trouble c S d b).card ≤ (20*d+16)*b := by
  let J := sel S (fun x => b < count S (twin c d x))
  let T := trouble c S d b \ J
  have cost : (∑ x ∈ S, count S (twin c d x)) ≤ 3*S.card*1*a :=
    both Subset.rfl (ink c d) (fun i _ => K.all i) (fun x _ => single bad hd x) hs
  have sj : J ⊆ S := fun _ e => (mem_sel.mp e).1
  have lim : J.card ≤ 3*b := by
    have g : J.card*b ≤ ∑ x ∈ S, count S (twin c d x) :=
      (below J _ (fun _ p => (mem_sel.mp p).2.le)).trans (sum_le_sum_of_subset sj)
    apply Nat.le_of_mul_le_mul_right _ pb
    linarith only [cost,rel,g]
  have st : T ⊆ pool c S d := by
    intro x p
    obtain ⟨sx,px,_⟩ := mem_sel.mp (mem_sdiff.mp p).1
    exact mem_sel.mpr ⟨sx,px⟩
  have few (x) (p : x ∈ T) : count S (twin c d x) ≤ b :=
    le_of_not_gt (fun l => (mem_sdiff.mp p).2 (mem_sel.mpr ⟨(mem_sel.mp (st p)).1,l⟩))
  have t := thinHot K bad hd pb st few (fun x p =>
    (mem_sel.mp (mem_sdiff.mp p).1).2.2.resolve_left (not_lt.mpr (few x p)))
  have f : (trouble c S d b).card ≤ T.card + J.card := card_le_card_sdiff_add_card
  linarith only [lim,t,f]

theorem hotEntry (P : Locks c d) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (ab : a ≤ b) (sx : x ∈ S) (sy : y ∈ S) (px : Hot c d x) (py : Hot c d y)
    (nx : x ∉ trouble c S d b) (ny : y ∉ trouble c S d b) (edge : dotD c D x y) :
    c x y ∈ popular (pool c S d) (P.L x) b ∨
      Debt c S b (fun v => popular (pool c S d) (P.L v) b) x y := by
  have low : count S (twin c d x) ≤ b :=
    le_of_not_gt (fun p => nx (mem_sel.mpr ⟨sx,px,.inl p⟩))
  have high : ∃ i, Star c (pool c S d) b y i :=
    of_not_not (fun no => ny (mem_sel.mpr ⟨sy,py,.inr no⟩))
  apply starEntry P K (fun _ p => (mem_sel.mp p).1) _ ab sy high edge
  apply le_trans _ low
  apply card_le_card
  intro u p
  obtain ⟨h,g⟩ := mem_sel.mp p
  exact mem_sel.mpr ⟨(mem_sel.mp h).1,bothInk K bad hd px (mem_sel.mp h).2 g⟩

end Rainbow.Hinge.A3
