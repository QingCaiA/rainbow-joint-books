import Rainbow.A3Mass
import Rainbow.A3Cross

/-! Bounds for ordered incidences, short lists, and stars. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

noncomputable def vol (S : Finset V) (R : V → V → Prop) : ℕ :=
  ∑ x ∈ S, count S (R x)

theorem volFlip (S : Finset V) (R : V → V → Prop) :
    vol S (fun x y => R y x) = vol S R :=
  (swap_count S S R).symm

theorem volAdd {P Q R : V → V → Prop}
    (f : ∀ x ∈ S, ∀ y ∈ S, P x y → Q x y ∨ R x y) :
    vol S P ≤ vol S Q + vol S R := by
  unfold vol
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨sy,p⟩ := mem_sel.mp hy
  exact mem_union.mpr ((f _ hx _ sy p).imp (fun a => mem_sel.mpr ⟨sy,a⟩)
    (fun a => mem_sel.mpr ⟨sy,a⟩))

def dotD (c : V → V → C) (D : Finset C) (x y : V) := x ≠ y ∧ c x y ∈ D

theorem volMass (c : V → V → C) (S : Finset V) (D : Finset C) :
    vol S (dotD c D) = mass c S D := by
  rw [mass_rows]
  unfold vol count sel dotD nbr
  apply sum_congr rfl
  intro x _
  congr 1
  ext
  simp

theorem swapD (H : Caps c S D a A) (e : dotD c D x y) : dotD c D y x :=
  ⟨e.1.symm,by rw [H.sym];exact e.2⟩

theorem fullInk (bad : Absent c d) (hd : 3 ≤ d) (yhot : Hot c d y)
    (g : Deep c d x 1 y) : c x y ∈ ink c d y := by
  obtain ⟨u,p⟩ := yhot
  exact mem_sel.mpr ⟨mem_univ _,u,p,unique bad hd p g⟩

theorem bothInk (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (px : Hot c d x) (py : Hot c d y) (g : Deep c d x 1 y) : twin c d x y :=
  ⟨g.1,mem_univ _,by rw [K.sym]; exact fullInk bad hd px (flipOne g),fullInk bad hd py g⟩

def expend (c : V → V → C) (D : Finset C) (d : ℕ) (x y : V) : Prop :=
  dotD c D x y ∧ (Hot c d x ∨ ¬ Deep c d x (d+1) y)

theorem expendBound (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d) (hx : x ∈ S) :
    count S (expend c D d x) ≤ (factor (d+1)+1)*a := by
  let Y := sel S (fun y => dotD c D x y ∧ ¬ Deep c d x (d+1) y)
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d)
    (fun u v => ¬ Deep c d u (d+1) v) (fun _ _ p => p)
  have low : Y.card ≤ factor (d+1)*a :=
    weakDegree K P hx (fun _ e => (mem_sel.mp e).1)
      (fun _ e => ⟨(mem_sel.mp e).2.1.1,(mem_sel.mp e).2.1.2,(mem_sel.mp e).2.2⟩)
  have i : (nbr c S (ink c d x ∩ D) x).card ≤ 1*a :=
    (row_palette (fun j g => degree_bound K.sym hx (K.small j (mem_inter.mp g).2))).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (single bad hd x)))
  rw [add_mul]
  apply le_trans _ (Nat.add_le_add low i)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨sy,e,f⟩ := mem_sel.mp hy
  by_cases t : Deep c d x (d+1) y
  · have p := f.resolve_right (not_not.mpr t)
    have k := fullInk bad hd p (flipOne (reduceDeep (by omega) t))
    exact mem_union_right _ (mem_nbr.mpr ⟨sy,e.1,mem_inter.mpr ⟨by rw [K.sym];exact k,e.2⟩⟩)
  exact mem_union_left _ (mem_sel.mpr ⟨sy,e,t⟩)

theorem expendTotal (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (T : Finset V) (st : T ⊆ S) :
    vol S (fun x y => x ∈ T ∧ expend c D d x y) ≤ T.card*((factor (d+1)+1)*a) := by
  unfold vol
  rw [swap_count S S]
  apply le_trans (b:=∑ y ∈ S, count T (fun x => expend c D d x y))
  · exact sum_le_sum (fun _ _ => card_le_card (fun _ p =>
      mem_sel.mpr ⟨(mem_sel.mp p).2.1,(mem_sel.mp p).2.2⟩))
  rw [← swap_count T S (expend c D d)]
  exact times T _ (fun _ p => expendBound K bad hd (st p))

def Debt (c : V → V → C) (S : Finset V) (a : ℕ) (L : V → Finset C) (x y : V) :=
  ∃ i ∈ L x, a ≤ (nbr c S {i} y).card

theorem debtBound (K : Caps c S D a A) {L : V → Finset C} (len : ∀ x, (L x).card ≤ q)
    (ph : 1 ≤ h) (cost : 2*A ≤ h*s) :
    vol S (Debt c S h L) ≤ S.card*(q*s) := by
  let U (i : C) := sel S fun y => h ≤ (nbr c S {i} y).card
  have lim (i : C) : (U i).card ≤ s := by
    have e := cap_many K Subset.rfl (show U i ⊆ S from fun _ p => (mem_sel.mp p).1) i
      (m:=h) (fun _ p => (mem_sel.mp p).2)
    apply Nat.le_of_mul_le_mul_right _ ph
    exact e.trans (cost.trans_eq (Nat.mul_comm ..))
  apply times
  intro x _
  apply le_trans _ (Nat.mul_le_mul_right s (len x))
  apply le_trans _ (card_biUnion_le_card_mul (L x) U s (fun i _ => lim i))
  apply card_le_card
  intro y p
  obtain ⟨sy,i,m,r⟩ := mem_sel.mp p
  exact mem_biUnion.mpr ⟨i,m,mem_sel.mpr ⟨sy,r⟩⟩

structure Locks (c : V → V → C) (d : ℕ) where
  L : V → V → Finset C
  F : V → V → Finset C
  short : ∀ x y, (L x y).card ≤ d
  brief : ∀ x y, (F x y).card ≤ d
  one : ∀ x y v, ¬ Deep c d x 1 y → x ≠ v → y ≠ v →
    c x v = c y v ∨ c x v ∈ L x y ∨ c y v ∈ L x y
  many : ∀ x y v, ¬ Deep c d x (d+1) y → Deep c d x (d+1) v → y ≠ v →
    c x v = c y v ∨ c x v ∈ F x y ∨ c y v ∈ F x y

theorem lockExists (c : V → V → C) (d : ℕ) : Nonempty (Locks c d) := by
  have opt (j : ℕ) (x y : V) : ∃ L : Finset C, L.card ≤ d ∧
      ∀ v, ¬ Deep c d x (j+1) y → Deep c d x j v → y ≠ v →
        c x v = c y v ∨ c x v ∈ L ∨ c y v ∈ L := by
    by_cases eq : x = y
    · exact ⟨∅,by simp,fun v _ _ _ => .inl (by rw [eq])⟩
    by_cases p : Deep c d x (j+1) y
    · exact ⟨∅,by simp,fun _ no => (no p).elim⟩
    change ¬ (x ≠ y ∧ ∀ F : Finset C, F.card ≤ d → ∃ u,
      Deep c d x j u ∧ y ≠ u ∧ c x u ≠ c y u ∧ c x u ∉ F ∧ c y u ∉ F) at p
    push_neg at p
    obtain ⟨L,m,t⟩ := p eq
    refine ⟨L,m,fun v _ g h => ?_⟩
    by_contra! no
    exact no.2.2 (t v g h no.1 no.2.1)
  choose L hit using opt
  exact ⟨L 0,L d,fun x y => (hit 0 x y).1,fun x y => (hit d x y).1,
    fun x y v p g h => (hit 0 x y).2 v p g h,
    fun x y v p g h => (hit d x y).2 v p (descend g) h⟩

theorem popSize (P : Locks c d) (bound : W.card ≤ r*h) (ph : 1 ≤ h) (x : V) :
    (popular W (P.L x) h).card ≤ r*d := by
  have e := pop_bound W (P.L x) h (fun y _ => P.short x y)
  apply Nat.le_of_mul_le_mul_right _ ph
  linarith only [e,Nat.mul_le_mul_right d bound,Nat.zero_le (popular W (P.L x) h).card]

/-- A vertex with a large monochromatic star produces a popular list entry
for every observer whose strong spines into the leaf set are rare. -/
theorem starEntry (P : Locks c d) (K : Caps c S D a A) (sw : W ⊆ S)
    (few : count W (fun u => Deep c d x 1 u) ≤ h) (ah : a ≤ h)
    (sy : y ∈ S) (large : ∃ i, Star c W h y i)
    (edge : dotD c D x y) :
    c x y ∈ popular W (P.L x) h ∨ Debt c S h (fun v => popular W (P.L v) h) x y := by
  obtain ⟨i,big⟩ := large
  let U := nbr c W {i} y
  have big' : 10*h < U.card := big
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

end Rainbow.Hinge.A3
