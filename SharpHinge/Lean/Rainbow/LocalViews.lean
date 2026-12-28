import Rainbow.Depth
/-! The two-view argument of Canopy.Depth, restricted to failed ordered pairs. -/
open Finset
namespace Rainbow.Hinge
open Book Canopy
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S U T Y : Finset V} {c : V → V → C} {B : Finset C} {x z : V}
  {b A q m d s : ℕ}

structure LocalBarrier (c : V → V → C) (q : ℕ) (R : V → V → Prop) where
  rank : V → V → Fin q
  L : V → V → Finset C
  bound : ∀ x y, (L x y).card ≤ q
  cover : ∀ x y u, R x y → R x u → x ≠ y → x ≠ u → y ≠ u → rank x y = rank x u →
    c x u ∈ L x y ∨ c y u ∈ L x y ∨ c y u = c x u

theorem localObstruction (R : V → V → Prop) (bad : ∀ x y, R x y → ¬ Deep c d x (d+1) y) :
    Nonempty (LocalBarrier c (d+1) R) := by
  have opt (x y : V) : ∃ i : Fin (d+1), (R x y → x ≠ y → Deep c d x i.val y) ∧
      (R x y → ¬ Deep c d x (i.val+1) y) := by
    have e : ∃ i : ℕ, R x y → ¬ Deep c d x (i+1) y := ⟨d,bad x y⟩
    refine ⟨⟨Nat.find e,Nat.lt_succ_of_le (Nat.find_min' e
      (show R x y → ¬ Deep c d x (d+1) y from bad x y))⟩,?_,Nat.find_spec e⟩
    intro ry ne
    change Deep c d x (Nat.find e) y
    cases h : Nat.find e with
    | zero => exact ne
    | succ n => exact of_not_not (fun no => Nat.find_min e (show n < Nat.find e by omega) (fun _ => no))
  choose r hr using opt
  have block (x y : V) : ∃ L : Finset C, L.card ≤ d+1 ∧ ∀ u, R x y → R x u → x ≠ y → x ≠ u → y ≠ u →
      r x y = r x u → c x u ∈ L ∨ c y u ∈ L ∨ c y u = c x u := by
    by_cases out : ¬ R x y
    · exact ⟨∅,by simp,fun _ e => (out e).elim⟩
    have ry := of_not_not out
    by_cases ne : x = y
    · exact ⟨∅,by simp,fun _ _ _ e => (e ne).elim⟩
    have h := (hr x y).2 ry
    change ¬ (x ≠ y ∧ ∀ F : Finset C, F.card ≤ d →
      ∃ u, Deep c d x (r x y).val u ∧ y ≠ u ∧ c x u ≠ c y u ∧ c x u ∉ F ∧ c y u ∉ F) at h
    push_neg at h
    obtain ⟨F,lim,hF⟩ := h ne
    refine ⟨F,by omega,fun u _ ru _ xu yu same => ?_⟩
    by_contra! no
    exact no.2.1 (hF u (same.symm ▸ (hr x u).1 ru xu) yu (Ne.symm no.2.2) no.1)
  choose L hl using block
  exact ⟨r,L,fun x y => (hl x y).1,fun x y => (hl x y).2⟩

theorem localViews (H : Caps c S B b A) {R : V → V → Prop} (P : LocalBarrier c q R) (sub : U ⊆ S)
    (su : Y ⊆ U) (hs : A ≤ m*m) (pos : 1 ≤ m)
    (hr : ∀ y ∈ Y, R x y ∧ R z y)
    (h : ∀ y ∈ Y, Light c S m x y ∧ Light c U m z y ∧ c x y ≠ c z y) :
    Y.card ≤ factor q * m := by
  have bound := fibres (Y := Y) (fun y => (P.rank x y,P.rank z y))
    (m := 3*(q+q)*m + 2*(q*m+q*m+1)) (by
      intro T st same
      let D (y : V) := P.L x y ∪ P.L z y
      let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c z u ∈ P.L z y
      refine local_bound H ((st.trans su).trans sub) hs D (fun y _ =>
        (card_union_le _ _).trans (Nat.add_le_add (P.bound _ _) (P.bound _ _))) g ?_ ?_
      · intro y _
        have a := banned T x (P.L x y) (light_cap ((st.trans su).trans sub)
          (fun u hu => (h u (st hu)).1))
        have b' := banned T z (P.L z y) (light_cap (st.trans su)
          (fun u hu => (h u (st hu)).2.1))
        apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
          (sel T (fun u => c x u ∈ P.L x y) ∪ sel T (fun u => c z u ∈ P.L z y)) from ?_))
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _)))
              (b'.trans (Nat.mul_le_mul_right _ (P.bound _ _))))) _)
        intro u hu
        obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
        · exact mem_insert.mpr (.inl e.symm)
        · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
        exact mem_insert_of_mem (mem_union_right _ (mem_sel.mpr ⟨tu,e⟩))
      intro y hy u hu ng _
      obtain ⟨xy,zy,_⟩ := h y (st hy)
      obtain ⟨xu,zu,ne⟩ := h u (st hu)
      have yu : y ≠ u := fun e => ng (.inl e)
      obtain ⟨a,b'⟩ := Prod.mk.inj (same y hy u hu)
      refine ⟨yu,?_⟩
      rcases P.cover x y u (hr _ (st hy)).1 (hr _ (st hu)).1 xy.1 xu.1 yu a with l|l|l
      · exact (ng (.inr (.inl l))).elim
      · exact mem_union_left _ l
      rcases P.cover z y u (hr _ (st hy)).2 (hr _ (st hu)).2 zy.1 zu.1 yu b' with r|r|r
      · exact (ng (.inr (.inr r))).elim
      · exact mem_union_right _ r
      exact (ne (l.symm.trans r)).elim)
  rw [Fintype.card_prod,Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left (q*q) pos,Nat.zero_le (q^3*m),Nat.zero_le (q^2*m),
    Nat.zero_le (q*m),Nat.zero_le m]

end Rainbow.Hinge
