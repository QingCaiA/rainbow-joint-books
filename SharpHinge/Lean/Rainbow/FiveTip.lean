import Rainbow.FivePage

namespace Rainbow.Five
open Book
open scoped Classical
set_option linter.unusedSectionVars false

variable {X Y I K : Type*} [LinearOrder X] [LinearOrder I]
  {u : X → I} {v : Y → I} {p : X → K} {q : I → K} {d : Y → K} {f : X → Y → K}
  {x : X} {y r : Y} {a b z w l : X ⊕ Y}


lemma mixedTip (h : Format u v p d f) (e : Run (paint p v q f) (Sum.inl x) (Sum.inr y) (Sum.inr r) w l)
    (bad : q (min (v y) (v r)) ≠ q (v r)) : False := by
  have lt : v y < v r := lt_of_not_ge (fun t => bad (congrArg q (min_eq_right t)))
  have pay : (paint p v q f) (Sum.inr y) (Sum.inr r) = q (v y) := congrArg q (min_eq_left lt.le)
  by_cases i : f x y = p x
  · have j : f x r ≠ p x := fun eq => e.1.1.1 (eq.trans i.symm)
    have big := ((h x r).resolve_left j).1
    rcases ordinary h i e.1.2.1 with ⟨m,rfl,ne,price⟩|k
    · rcases e.2 with one|two
      · exact noXX h one.1
      have tr := two.1.2.1.turn (paint_sym p v q f)
      rcases matched h ne tr with a|b
      · exact two.1.2.2.2.2 (a.trans ((congrArg p (min_comm x m)).symm.trans price).symm)
      exact two.2.1.1 (b.trans pay.symm)
    rw [big,min_eq_left lt.le] at k
    exact e.1.2.2.2.2 (k.trans pay.symm)
  have eq := ((h x y).resolve_left i).1
  have j : f x r = p x := (h x r).resolve_right
    (fun k => (ne_of_lt lt) (eq.symm.trans k.1))
  rcases matched h i e.1.2.1 with a|b
  · exact e.1.2.2.1.1 (a.trans j.symm)
  exact e.1.2.2.2.2 (b.trans pay.symm)

/-- On a rainbow gem, its path endpoint pays its own outgoing colour. -/
theorem tip (h : Format u v p d f) (e : Run (paint p v q f) a b z w l) :
    (paint p v q f) a z = Sum.elim p (q ∘ v) z ∨ (paint p v q f) b z = Sum.elim p (q ∘ v) z := by
  cases a with
  | inl x =>
    cases b with
    | inl s => exact (noXX h e.1).elim
    | inr y =>
      cases z with
      | inl s =>
        have tr := e.1.1.rotate (paint_sym p v q f)
        rcases le_total x s with lt|lt
        · right; exact leftPage h lt tr
        left
        exact congrArg p (min_eq_right lt)
      | inr r => exact .inr (of_not_not (mixedTip h e))
  | inr y =>
    cases b with
    | inl x =>
      have rev := e.turn (paint_sym p v q f)
      cases z with
      | inl s =>
        have tr := rev.1.1.rotate (paint_sym p v q f)
        rcases le_total x s with lt|lt
        · left; exact leftPage h lt tr
        right
        exact congrArg p (min_eq_right lt)
      | inr r => exact .inl (of_not_not (mixedTip h rev))
    | inr s =>
      cases z with
      | inl x =>
        by_cases i : f x y = p x
        · exact .inl i
        exact .inr (of_not_not (noRR h e.1 i))
      | inr r => exact (noMin v q y s r e.1.1).elim

/-- An internal page on an edge avoiding both endpoint colours must use one. -/
theorem gate (h : Format u v p d f) (tr : Tri (paint p v q f) a b w)
    (n : (paint p v q f) a b ≠ Sum.elim p (q ∘ v) a) (m : (paint p v q f) a b ≠ Sum.elim p (q ∘ v) b) :
    (paint p v q f) a w = Sum.elim p (q ∘ v) a ∨ (paint p v q f) b w = Sum.elim p (q ∘ v) b := by
  cases a with
  | inl x =>
    cases b with
    | inl r =>
      rcases min_choice x r with i|i
      · exact (n (congrArg p i)).elim
      exact (m (congrArg p i)).elim
    | inr y => exact matched h n tr
  | inr y =>
    cases b with
    | inl x => exact (matched h m (tr.turn (paint_sym p v q f))).symm
    | inr r =>
      rcases min_choice (v y) (v r) with i|i
      · exact (n (congrArg q i)).elim
      exact (m (congrArg q i)).elim

end Rainbow.Five
