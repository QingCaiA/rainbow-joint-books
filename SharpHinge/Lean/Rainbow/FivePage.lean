import Rainbow.Paired

/-! Two compatible pages, and the two choices of the next spine. -/
namespace Rainbow.Five
open Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V K : Type*} {c : V → V → K} {a b z w l : V}

def Tri (c : V → V → K) (a b z : V) : Prop :=
  c a z ≠ c a b ∧ c b z ≠ c a b ∧ c a z ≠ c b z

def Free (c : V → V → K) (a b w : V) (t : K) : Prop :=
  c a w ≠ t ∧ c b w ≠ t

def Duo (c : V → V → K) (a b z w : V) : Prop :=
  Tri c a b z ∧ Tri c a b w ∧ Free c a b w (c a z) ∧ Free c a b w (c b z)

def Run (c : V → V → K) (a b z w l : V) : Prop :=
  Duo c a b z w ∧
    ((Duo c a w b l ∧ Free c a w l (c a z) ∧ Free c a w l (c b z)) ∨
     (Duo c b w a l ∧ Free c b w l (c b z) ∧ Free c b w l (c a z)))

lemma Tri.turn (e : Tri c a b z) (sc : ∀ x y, c x y = c y x) : Tri c b a z := by
  unfold Tri
  rw [sc b a]
  exact ⟨e.2.1,e.1,e.2.2.symm⟩

lemma Tri.rotate (e : Tri c a b z) (sc : ∀ x y, c x y = c y x) : Tri c a z b := by
  unfold Tri
  rw [sc z b]
  exact ⟨e.1.symm,e.2.2.symm,e.2.1.symm⟩

lemma Free.turn {i : K} (e : Free c a b w i) : Free c b a w i := ⟨e.2,e.1⟩

lemma Duo.turn (e : Duo c a b z w) (sc : ∀ x y, c x y = c y x) : Duo c b a z w :=
  ⟨e.1.turn sc,e.2.1.turn sc,e.2.2.2.turn,e.2.2.1.turn⟩

lemma Run.turn (e : Run c a b z w l) (sc : ∀ x y, c x y = c y x) : Run c b a z w l :=
  ⟨e.1.turn sc,e.2.symm⟩

lemma noMin {I : Type*} [LinearOrder I] (f : V → I) (p : I → K) (x y z : V) :
    ¬ Tri (fun a b => p (min (f a) (f b))) x y z := by
  intro tr
  rcases le_total (f x) (f y) with h|h
  · rcases le_total (f x) (f z) with g|g
    · exact tr.1 (by simp only [min_eq_left h,min_eq_left g])
    exact tr.2.2 (by simp only [min_eq_right g,min_eq_right (g.trans h)])
  rcases le_total (f y) (f z) with g|g
  · exact tr.2.1 (by simp only [min_eq_right h,min_eq_left g])
  exact tr.2.2 (by simp only [min_eq_right g,min_eq_right (g.trans h)])

section Grid
variable {X Y I : Type*} [LinearOrder X] [LinearOrder I]
  {u : X → I} {v : Y → I} {p : X → K} {q : I → K} {d : Y → K} {f : X → Y → K}
  {x x' : X} {y y' : Y} {z w : X ⊕ Y}


lemma leftPage (h : Format u v p d f) (lt : x ≤ x')
    (tr : Tri (paint p v q f) (Sum.inl x) (Sum.inl x') z) : (paint p v q f) (Sum.inl x') z = p x' := by
  cases z with
  | inl r => exact (noMin (fun a : X => a) p x x' r tr).elim
  | inr r =>
    have a : f x r ≠ p x := by simpa [paint,min_eq_left lt] using tr.1
    rcases h x' r with k|k
    · exact k
    exact (tr.2.2 (((h x r).resolve_left a).2.trans k.2.symm)).elim

lemma noXX (h : Format u v p d f) (e : Duo (paint p v q f) (Sum.inl x) (Sum.inl x') z w) : False := by
  rcases le_total x x' with lt|lt
  · exact e.2.2.2.2 ((leftPage h lt e.2.1).trans (leftPage h lt e.1).symm)
  have r := e.turn (paint_sym p v q f)
  exact r.2.2.2.2 ((leftPage h lt r.2.1).trans (leftPage h lt r.1).symm)

lemma noRR (h : Format u v p d f) (e : Duo (paint p v q f) (Sum.inr y) (Sum.inr y') (Sum.inl x) w)
    (a : f x y ≠ p x) (b : f x y' ≠ p x) : False := by
  cases w with
  | inr r => exact noMin v q y y' r e.2.1
  | inl r =>
    rcases h r y with r1|r1
    · rcases h r y' with r2|r2
      · exact e.2.1.2.2 (r1.trans r2.symm)
      exact e.2.2.2.2 (r2.2.trans ((h x y').resolve_left b).2.symm)
    exact e.2.2.1.1 (r1.2.trans ((h x y).resolve_left a).2.symm)

lemma matched (h : Format u v p d f) (a : f x y ≠ p x)
    (tr : Tri (paint p v q f) (Sum.inl x) (Sum.inr y) w) :
    (paint p v q f) (Sum.inl x) w = p x ∨ (paint p v q f) (Sum.inr y) w = q (v y) := by
  obtain ⟨e,k⟩ := (h x y).resolve_left a
  cases w with
  | inl r =>
    rcases le_total x r with lt|lt
    · left; exact congrArg p (min_eq_left lt)
    rcases h r y with i|i
    · exact (tr.2.2 ((congrArg p (min_eq_right lt)).trans i.symm)).elim
    exact (tr.2.1 (i.2.trans k.symm)).elim
  | inr r =>
    rcases h x r with i|i
    · exact .inl i
    right
    change q (min (v y) (v r)) = _
    rw [← i.1,e,min_self]

lemma ordinary (h : Format u v p d f) (a : f x y = p x)
    (tr : Tri (paint p v q f) (Sum.inl x) (Sum.inr y) w) :
    (∃ r : X, w = Sum.inl r ∧ f r y ≠ p r ∧ p (min x r) = p r) ∨
    (paint p v q f) (Sum.inr y) w = q (min (v y) (u x)) := by
  cases w with
  | inl r =>
    have eq : p (min x r) = p r := by
      rcases min_choice x r with lt|lt
      · exact (tr.1 ((congrArg p lt).trans a.symm)).elim
      exact congrArg p lt
    exact .inl ⟨r,rfl,fun z => tr.2.2 (eq.trans z.symm),eq⟩
  | inr r =>
    have e := ((h x r).resolve_left (fun i => tr.1 (i.trans a.symm))).1
    right
    change q (min (v y) (v r)) = _
    rw [e]

end Grid
end Rainbow.Five
