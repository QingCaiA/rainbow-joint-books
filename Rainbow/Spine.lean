import Rainbow.Alternate
import Rainbow.Classification

namespace Rainbow.Hinge
open Finset Graph Defect
variable {W C : Type*} {G : W → W → Prop} {X : Finset W} {c : W → W → C}
  {s : W → Bool} {r : W → ℕ} {p q : W → C} {x y z w : W}

def Thick (G : W → W → Prop) (X : Finset W) (x y : W) :=
  x ∈ X ∧ y ∈ X ∧ G x y ∧ ∃ z ∈ X, ∃ w ∈ X, z ≠ w ∧ G x z ∧ G y z ∧ G x w ∧ G y w

def Stars (G : W → W → Prop) (X : Finset W) :=
  ∃ s : W → Bool, (∀ x y, Thick G X x y → s x ≠ s y) ∧
    ∀ x y z, Thick G X x y → Thick G X x z → s x = true → y = z

structure Witness (G : W → W → Prop) (X : Finset W) (c : W → W → C)
    (s : W → Bool) (r : W → ℕ) (p q : W → C) : Prop where
  pay : ReversePay c s r p q
  sym : ∀ u v, c u v = c v u
  one : ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, G u v → G u w → c u v = c u w → v = w

def Tri (c : W → W → C) (x y z : W) :=
  c x y ≠ c x z ∧ c y x ≠ c y z ∧ c z x ≠ c z y

lemma swap (t : Tri c x y z) : Tri c y x z := ⟨t.2.1,t.1,t.2.2.symm⟩
lemma shift (t : Tri c x y z) : Tri c x z y := ⟨t.1.symm,t.2.2,t.2.1⟩

lemma before (h : Witness G X c s r p q) (l : r x ≤ r y)
    (sx : s x = false ∨ s y = false) : c x y = p x := by
  rw [h.pay _ _ l]
  rcases sx with e|e <;> simp [e]

lemma after (h : Witness G X c s r p q) (l : r x ≤ r y)
    (sx : s x = true) (sy : s y = true) : c y x = q y := by
  rw [h.sym,h.pay _ _ l,sx,sy]
  rfl

lemma cannot (h : Witness G X c s r p q) (t : Tri c x y z)
    (a : s x = false) (b : s y = false) : False := by
  have l : r z < r x ∨ r z < r y := by
    by_contra! big
    rcases le_total (r x) (r y) with e|e
    · exact t.1 ((before h e (.inl a)).trans (before h big.1 (.inl a)).symm)
    exact t.2.1 ((before h e (.inl b)).trans (before h big.2 (.inl b)).symm)
  rcases l with e|e
  · rcases le_total (r z) (r y) with u|u
    · exact t.2.2 ((before h e.le (.inr a)).trans (before h u (.inr b)).symm)
    exact t.2.1 ((before h (u.trans e.le) (.inl b)).trans (before h u (.inl b)).symm)
  rcases le_total (r z) (r x) with u|u
  · exact t.2.2 ((before h u (.inr a)).trans (before h e.le (.inr b)).symm)
  exact t.1 ((before h (u.trans e.le) (.inl a)).trans (before h u (.inl a)).symm)

lemma low (h : Witness G X c s r p q) (t : Tri c x y z)
    (a : s x = true) (b : s y = true) (l : r x ≤ r y) : c x z = p x := by
  have d : s z = false := by
    by_contra! no
    have f := Bool.eq_true_of_not_eq_false no
    rcases le_total (r z) (r y) with e|e
    · exact t.2.1 ((after h l a b).trans (after h e f b).symm)
    exact t.2.2 ((after h (l.trans e) a f).trans (after h e b f).symm)
  rcases le_total (r x) (r z) with e|e
  · exact before h e (.inr d)
  exact (t.2.2 ((before h e (.inl d)).trans (before h (e.trans l) (.inl d)).symm)).elim

lemma high (h : Witness G X c s r p q) (t : Tri c x y z)
    (a : s x = true) (b : s y = false) (l : r y ≤ r x) : c x z = q x := by
  have f : s z = true := Bool.eq_true_of_not_eq_false
    (fun g => cannot h (shift (swap t)) b g)
  rcases le_total (r z) (r x) with e|e
  · exact after h e f a
  exact (t.2.1 ((before h l (.inl b)).trans (before h (l.trans e) (.inl b)).symm)).elim

lemma thick_swap (sym : ∀ u v, G u v → G v u) (e : Thick G X x y) : Thick G X y x := by
  obtain ⟨u,v,g,t,m,r',n,d,i,j,k,l⟩ := e
  exact ⟨v,u,sym _ _ g,t,m,r',n,d,j,i,l,k⟩

theorem thick_rule (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (h : Witness G X c s r p q) (e : Thick G X x y) :
    s x ≠ s y ∧ (s x = true → c x y = p x) := by
  obtain ⟨u,v,g,z,m,w,n,d,i,j,k,l⟩ := e
  have tri (t) (ht : t ∈ X) (xt : G x t) (yt : G y t) : Tri c x y t := by
    exact ⟨fun a => loop _ ((h.one _ u _ v _ ht g xt a).symm ▸ yt),
      fun a => loop _ ((h.one _ v _ u _ ht (sym _ _ g) yt a).symm ▸ xt),
      fun a => loop _ ((h.one _ ht _ u _ v (sym _ _ xt) (sym _ _ yt) a).symm ▸ g)⟩
  have t := tri z m i j
  have t' := tri w n k l
  have dx (a : C) (s : c x z = a) (r : c x w = a) := d (h.one _ u _ m _ n i k (s.trans r.symm))
  cases a : s x <;> cases b : s y
  · exact (cannot h t a b).elim
  · simp
  · refine ⟨by decide,fun _ => ?_⟩
    rcases le_total (r x) (r y) with e|e
    · exact before h e (.inr b)
    exact (dx _ (high h t a b e) (high h t' a b e)).elim
  rcases le_total (r x) (r y) with e|e
  · exact (dx _ (low h t a b e) (low h t' a b e)).elim
  exact (d (h.one _ v _ m _ n j l ((low h (swap t) b a e).trans
    (low h (swap t') b a e).symm))).elim

theorem star_test (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    {k : ℕ} (hk : 1 ≤ k) (bad : ¬ Graph.Universal X G k (8*k)) : Stars G X := by
  unfold Graph.Universal at bad
  push_neg at bad
  obtain ⟨n,hn,w',ws,all⟩ := bad
  obtain ⟨c,ok,s,r,p,q,pay⟩ := alternate hk hn w' ws
  obtain ⟨f,_,rain⟩ := all c ok.1 ok.2
  have h : Witness G X (fun x y => c (f x) (f y)) (s ∘ f) (r ∘ f) (p ∘ f) (q ∘ f) := by
    refine ⟨fun a b => pay _ _,fun a b => ok.1 _ _,?_⟩
    intro a ha b hb d hd e i eq
    rcases rain _ ha _ hb e _ ha _ hd i eq with l|l
    · exact l.2
    exact l.2.trans l.1
  refine ⟨s ∘ f,fun _ _ e => (thick_rule sym loop h e).1,?_⟩
  intro a b d e i t
  exact h.one _ e.1 _ e.2.1 _ i.2.1 e.2.2.1 i.2.2.1
    (((thick_rule sym loop h e).2 t).trans ((thick_rule sym loop h i).2 t).symm)

theorem star_linear (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (fail : ¬ Stars G X) :
    LinearGrowth G X ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (8*k) := by
  have h : ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (8*k) :=
    fun _ hk => of_not_not fun bad => fail (star_test sym loop hk bad)
  exact ⟨Overlap.start_linear loop h,h⟩

end Rainbow.Hinge
