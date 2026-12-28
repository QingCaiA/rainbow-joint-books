import Rainbow.MatchLocal

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

def Calm (c : V → V → C) (W : Finset V) (h : ℕ) (y : V) : Prop :=
  ∀ i, (nbr c W {i} y).card ≤ 4*h

def Target (c : V → V → C) (S W : Finset V) (_d a b h : ℕ) (z y : V) : Prop :=
  y ∉ aligned c S W z h ∧ Calm c W h y ∧
    a < (nbr c S {c z y} y).card ∧ (nbr c S {c z y} y).card ≤ b

lemma climb (u : Band c S B d a m h z W) (sy : y ∈ S)
    (ny : y ∉ aligned c S W z h) (low : Calm c W h y) : Deep c d z (d+1) y :=
  rise u sy ny (fun ⟨i,hi⟩ => by have := low i; unfold Book.Star at hi;omega)

set_option maxHeartbeats 900000 in
lemma starMatch (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (u : Band c S B d a m h z W) (bh : b ≤ h)
    (sx : x ∈ S) (nx : x ∉ aligned c S W z h)
    {i : C} (hi : Star c W h x i)
    (sy : y ∈ S) (tar : Target c S W d a b h z y) (xy : Deep c d x (d+1) y) :
    c x y = i := by
  by_contra ne
  have id := unique bad hd (climb u sy tar.1 tar.2.1) (reduceDeep (by omega) xy)
  have xz : z ≠ x := by
    intro e
    have eq : count W (agrees c z x) = W.card := all_count W (fun r p =>
      ⟨e ▸ (fromBand u p).2.2.1.1,by rw [e]⟩)
    have small := alignedLow sx nx
    have wide := u.ample
    have ph := u.pos.trans (u.am.trans u.mh)
    rw [mul_assoc,add_mul,one_mul] at wide
    omega
  let F : Finset C := {i,c x y}
  have bound : count W (fun w => c z w ∈ F) ≤ 2*m := by
    have sw : W ⊆ S := fun _ p => (fromBand u p).1
    apply (banned W z F (light_cap sw (fun w p => (fromBand u p).2.2.2.1))).trans
    have le := card_insert_le i {c x y}
    rw [card_singleton] at le
    exact Nat.mul_le_mul_right _ le
  have high : (nbr c W {c x y} y).card ≤ b :=
    (card_le_card (filter_subset_filter _ (show W ⊆ S from fun _ p => (fromBand u p).1))).trans
      (by rw [← id];exact tar.2.2.2)
  have cap : (nbr c W {i} x).card ≤ 1+2*m+h+4*h+b := by
    apply le_trans _ (Nat.add_le_add (le_refl _) high)
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add (le_refl _) (tar.2.1 i)) _)
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (le_refl _) (alignedLow sy tar.1)) _) _)
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (show ({y} : Finset V).card ≤ 1 by simp) bound) _) _) _)
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (card_union_le _ _) _) _) _)
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _)
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro w p
    obtain ⟨hw,xw,cw⟩ := mem_nbr.mp p
    have e := mem_singleton.mp cw
    by_cases yw : y=w
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_singleton.mpr yw.symm))))
    by_cases f : c z w ∈ F
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_sel.mpr ⟨hw,f⟩))))
    by_cases eq : c y w = c z w
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_sel.mpr ⟨hw,yw,eq⟩)))
    by_cases g : c y w = i
    · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨hw,yw,mem_singleton.mpr g⟩))
    by_cases k : c y w = c x y
    · exact mem_union_right _ (mem_nbr.mpr ⟨hw,yw,mem_singleton.mpr k⟩)
    have zw := (fromBand u hw).2.2.1
    simp only [F,mem_insert,mem_singleton,not_or] at f
    exact (bad ⟨z,w,x,y,reduceDeep (by omega) zw,descend xy,xz,
      (climb u sy tar.1 tar.2.1).1,xw,Ne.symm yw,by rw [e];exact f.1,Ne.symm f.2,by rw [e];exact ne,
      by rw [H.sym];exact eq,by rw [H.sym w y,e];exact g,
      by rw [H.sym w y];exact Ne.symm k,.inl (descend zw)⟩).elim
  have ph := u.pos.trans (u.am.trans u.mh)
  have mh := u.mh
  unfold Book.Star at hi
  omega

lemma coldCount (H : Caps c S B b (a*a)) (bad : Absent c d) (hd : 3 ≤ d)
    (u : Band c S B d a m h z W) (bh : b ≤ h) (ab : 2*a ≤ b)
    (sx : x ∈ S) (cold : ¬ Hot c d x) (nx : x ∉ aligned c S W z h)
    (sub : T ⊆ S) (ok : ∀ y ∈ T, Target c S W d a b h z y) :
    count T (fun y => Deep c d x 1 y) ≤ (factor (d+1)+1)*b := by
  let L := sel T (fun y => Deep c d x 1 y)
  let U := sel L (fun y => ¬ Deep c d x (d+1) y)
  have lt : L ⊆ T := fun _ p => (mem_sel.mp p).1
  have ul : U ⊆ L := fun _ p => (mem_sel.mp p).1
  have id (y) (p : y ∈ L) : c z y = c x y :=
    unique bad hd (climb u (sub (lt p)) (ok _ (lt p)).1 (ok _ (lt p)).2.1) (mem_sel.mp p).2
  have rep (R : Finset V) (sr : R ⊆ L) (i : C) :
      count R (fun y => c x y = i) ≤ b := by
    have pa := u.pos
    apply Nat.le_of_mul_le_mul_right _ pa
    have co : sel R (fun y => c x y = i) ⊆ L := fun _ p => sr (mem_sel.mp p).1
    have s := cap_many H Subset.rfl (co.trans (lt.trans sub)) i (m:=a) (by
      intro y p
      rw [← (mem_sel.mp p).2,← id y (co p)]
      exact (ok _ (lt (co p))).2.2.1.le)
    exact s.trans (by linarith only [Nat.mul_le_mul_right a ab])
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d)
    (fun u v => ¬ Deep c d u (d+1) v) (fun _ _ p => p)
  have few : U.card ≤ factor (d+1)*b := by
    apply weakFlexible H P (x:=x) (ul.trans (lt.trans sub))
    · intro y p
      refine ⟨(mem_sel.mp (ul p)).2.1,?_,(mem_sel.mp p).2⟩
      rw [← id y (ul p)]
      exact (ok _ (lt (ul p))).2.2.2
    exact fun R sr => rep R (sr.trans ul)
  have large : ∃ i, Star c W h x i :=
    of_not_not (fun no => cold ⟨z,rise u sx nx no⟩)
  obtain ⟨i,hi⟩ := large
  change L.card ≤ _
  rw [add_mul,one_mul]
  apply le_trans _ (Nat.add_le_add few (rep L Subset.rfl i))
  apply split_count
  intro y p
  by_cases g : Deep c d x (d+1) y
  · exact .inr (starMatch H bad hd u bh sx nx hi (sub (lt p)) (ok y (lt p)) g)
  exact .inl g

end Rainbow.Hinge.Match
