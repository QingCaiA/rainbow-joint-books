import Rainbow.A3Result

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

/-! Local variants of A3.weakDegree, A3.starEntry and A3.thinHot. -/
theorem weakFlexible (H : Caps c S B b A) {R : V → V → Prop} (P : LocalBarrier c q R) 
    (sy : Y ⊆ S) (ok : ∀ y ∈ Y, x ≠ y ∧ (nbr c S {c x y} y).card ≤ b ∧ R x y)
    (rep : ∀ T ⊆ Y, ∀ i, count T (fun y => c x y = i) ≤ b) :
    Y.card ≤ factor q * b := by
  have bound := fibres (Y := Y) (P.rank x) (m := 3*q*b + 2*(q*b+b+1)) (by
    intro T st same
    let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c y u = c x y
    refine local_bound H (st.trans sy) (by rw [← sq]; exact H.sq) (P.L x)
      (fun y _ => P.bound _ _) g ?_ ?_
    · intro y hy
      have a := banned T x (P.L x y)
        (fun u _ => rep T st (c x u))
      have l := (ok y (st hy)).2.1
      apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
        (sel T (fun u => c x u ∈ P.L x y) ∪ nbr c S {c x y} y) from ?_))
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _))) l)) _)
      intro u hu
      obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
      by_cases yu : y = u
      · exact mem_insert.mpr (.inl yu.symm)
      exact mem_insert_of_mem (mem_union_right _ (mem_nbr.mpr ⟨sy (st tu),yu,mem_singleton.mpr e⟩))
    intro y hy u hu ng gn
    have yu : y ≠ u := fun e => ng (.inl e)
    refine ⟨yu,?_⟩
    rcases P.cover x y u (ok y (st hy)).2.2 (ok u (st hu)).2.2 (ok _ (st hy)).1 (ok _ (st hu)).1 yu (same y hy u hu) with l|l|l
    · exact (ng (.inr (.inl l))).elim
    · exact l
    exact (gn (.inr (.inr ((H.sym u y).trans l)))).elim)
  rw [Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left q H.pos,Nat.zero_le (q^3*b),Nat.zero_le (q^2*b),
    Nat.zero_le (q*b),Nat.zero_le b]

theorem entry4 (P : Locks c d) (K : Caps c S D a A) (sw : W ⊆ S)
    (few : count W (fun u => Deep c d x 1 u) ≤ h) (ah : a ≤ h)
    (sy : y ∈ S) (large : ∃ i, 4*h < (nbr c W {i} y).card)
    (edge : dotD c D x y) :
    c x y ∈ popular W (P.L x) h ∨ Debt c S h (fun v => popular W (P.L v) h) x y := by
  obtain ⟨i,big⟩ := large
  let U := nbr c W {i} y
  have big' : 4*h < U.card := big
  have inc : U ⊆ nbr c S {i} y := filter_subset_filter _ sw
  have hi : h ≤ (nbr c S {i} y).card := by have := card_le_card inc; omega
  have diff : c x y ≠ i := by
    intro eq
    have u : i ∈ D := eq ▸ edge.2
    have := (card_le_card inc).trans (degree_bound K.sym sy (K.small _ u))
    omega
  apply or_iff_not_imp_left.mpr
  intro no
  refine ⟨i,?_,hi⟩
  apply mem_pop.mpr
  have low : count W (fun v => c x y ∈ P.L x v) ≤ h := le_of_not_gt (mt mem_pop.mpr no)
  have bd : U.card ≤ count W (fun v => Deep c d x 1 v) +
      count W (fun v => c x y ∈ P.L x v) + count W (fun v => i ∈ P.L x v) := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v p
    obtain ⟨wv,g,e⟩ := mem_nbr.mp p
    by_cases a : Deep c d x 1 v
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨wv,a⟩))
    have l := P.one x v y a edge.1 g.symm
    rw [(K.sym v y).trans (mem_singleton.mp e)] at l
    rcases l.resolve_left diff with m|m
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨wv,m⟩))
    exact mem_union_right _ (mem_sel.mpr ⟨wv,m⟩)
  omega

theorem thinLocal (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d) (pb : 1 ≤ b)
    (st : T ⊆ pool c S d) (sub : T ⊆ W) (few : ∀ x ∈ T, count S (twin c d x) ≤ b)
    (small : ∀ x ∈ T, ¬ ∃ i, Star c W b x i) :
    T.card ≤ (20*d+13)*b := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  have cap (y : V) (hy : y ∈ T) (i : C) : (nbr c T {i} y).card ≤ 10*b :=
    (card_le_card (filter_subset_filter _ sub)).trans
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

end Rainbow.Hinge.Match
