import Rainbow.FiveTip

namespace Rainbow.Five
open Book Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {T V H K : Type*} {p : V → K} {c : V → V → K}

/-- Cross edges are charged to their first-part endpoint. -/
noncomputable def bridge (a : T → T → K) (b : V → V → K) (f : T → K)
    (x y : T ⊕ V) : K :=
  Sum.elim (fun t => Sum.elim (a t) (fun _ => f t) y)
    (fun v => Sum.elim f (b v) y) x

lemma bridgeSym {a : T → T → K} (ha : ∀ x y, a x y = a y x)
    (hc : ∀ x y, c x y = c y x) (f : T → K) (x y : T ⊕ V) :
    bridge a c f x y = bridge a c f y x := by
  cases x <;> cases y <;> simp [bridge,ha,hc]

structure Frame (c : V → V → K) (p : V → K) : Prop where
  sym : ∀ x y, c x y = c y x
  shield : ∀ a b, ∃ i j, ∀ z, Touch (c a b) i j (c a z) (c b z)
  bar : ∀ {a b z}, Tri c a b z → c a b ≠ p a → c a b ≠ p b →
    c a z = p a ∨ c b z = p b
  leaf : ∀ {a b z w l}, Run c a b z w l → c a z = p z ∨ c b z = p z

lemma gridFrame {X Y I : Type*} [LinearOrder X] [LinearOrder I] [Fintype X] [Fintype Y]
    {u : X → I} {v : Y → I} {P : X → K} {d : Y → K} {f : X → Y → K}
    (h : Format u v P d f) (q : I → K) :
    Frame (paint P v q f) (Sum.elim P (q ∘ v)) := by
  refine ⟨paint_sym P v q f,?_,fun e => gate h e,fun e => tip h e⟩
  intro a b
  obtain ⟨i,j,s⟩ := protected_paint h q a (mem_univ _) b (mem_univ _)
  exact ⟨i,j,fun z => s z (mem_univ _)⟩

section Padding
variable [LinearOrder T] {A B : T → K}

noncomputable def prior (A : T → K) (x y : T) := A (min x y)
noncomputable def pad (A : T → K) (c : V → V → K) := bridge (prior A) c A

lemma priorSym (A : T → K) (x y : T) : prior A x y = prior A y x :=
  congrArg A (min_comm x y)

lemma padTri {x : T} {y z : T ⊕ V} : ¬ Tri (pad A c) (.inl x) y z := by
  intro tr
  cases y with
  | inl y =>
    cases z with
    | inl z => exact noMin (fun a : T => a) A x y z tr
    | inr z =>
      rcases min_choice x y with i|i
      · exact tr.1 (congrArg A i.symm)
      exact tr.2.1 (congrArg A i.symm)
  | inr y =>
    cases z with
    | inl z =>
      rcases min_choice x z with i|i
      · exact tr.1 (congrArg A i)
      exact tr.2.2 (congrArg A i)
    | inr z => exact tr.1 rfl

lemma padFrame (h : Frame c p) (A B : T → K) :
    Frame (pad A c) (Sum.elim B p) := by
  have sc : ∀ x y, pad A c x y = pad A c y x := bridgeSym (priorSym A) h.sym A
  refine ⟨sc,?_,?_,?_⟩
  · intro a b
    have bad (x y z : T ⊕ V) (i j : K) (n : ¬ Tri (pad A c) x y z) :
        Touch (pad A c x y) i j (pad A c x z) (pad A c y z) := by
      by_cases l : pad A c x z = pad A c x y
      · exact .inr (.inl l)
      by_cases r : pad A c y z = pad A c x y
      · exact .inr (.inr (.inl r))
      exact .inl (of_not_not (fun e => n ⟨l,r,e⟩))
    cases a with
    | inl a => exact ⟨A a,A a,fun z => bad _ _ z _ _ padTri⟩
    | inr a =>
      cases b with
      | inl b => exact ⟨A b,A b,fun z => bad _ _ z _ _ (fun tr => padTri (tr.turn sc))⟩
      | inr b =>
        obtain ⟨i,j,t⟩ := h.shield a b
        refine ⟨i,j,?_⟩
        rintro (z|z)
        · exact .inl rfl
        exact t z
  · rintro (a|a) b z tr
    · exact (padTri tr).elim
    cases b with
    | inl b => exact (padTri (tr.turn sc)).elim
    | inr b =>
      cases z with
      | inl z => exact (tr.2.2 rfl).elim
      | inr z => exact h.bar (a:=a) (b:=b) (z:=z) tr
  · rintro (a|a) b z w l e
    · exact (padTri e.1.1).elim
    cases b with
    | inl b => exact (padTri (e.1.1.turn sc)).elim
    | inr b =>
      cases z with
      | inl z => exact (e.1.1.2.2 rfl).elim
      | inr z =>
        cases w with
        | inl w => exact (e.1.2.1.2.2 rfl).elim
        | inr w =>
          cases l with
          | inl l =>
            rcases e.2 with u|u <;> exact (u.1.2.1.2.2 rfl).elim
          | inr l => exact h.leaf (a:=a) (b:=b) (z:=z) (w:=w) (l:=l) e

end Padding

def Hub : V ⊕ H → Prop := Sum.elim (fun _ => False) (fun _ => True)

noncomputable def joinH (c : V → V → K) (p : V → K) (J : K) : V ⊕ H → V ⊕ H → K :=
  bridge c (fun _ _ => J) p

variable {J : K} {a b z w l : V ⊕ H}

lemma fixedHub (x : V ⊕ H) {y z : V ⊕ H} (u : Hub y) (v : Hub z) :
    (joinH (H:=H) c p J) x y = (joinH (H:=H) c p J) x z := by
  cases y with
  | inl y => exact (show False from u).elim
  | inr y =>
    cases z with
    | inl z => exact (show False from v).elim
    | inr z => cases x <;> rfl

lemma noHubPage (h : Frame c p) (e : Duo (joinH (H:=H) c p J) a b z w) : ¬ Hub z := by
  cases z with
  | inl z => exact fun t => t
  | inr z =>
    intro _
    cases a with
    | inr a => cases b <;> exact e.1.2.1 rfl
    | inl a =>
      cases b with
      | inr b => exact e.1.1 rfl
      | inl b =>
        cases w with
        | inr w => exact e.2.2.1.1 rfl
        | inl w =>
          rcases h.bar (a:=a) (b:=b) (z:=w) e.2.1 e.1.1.symm e.1.2.1.symm with i|i
          · exact e.2.2.1.1 i
          exact e.2.2.2.2 i

lemma uses {x y z : V} {i j : K} (tr : Tri c x y z)
    (t : Touch (c x y) i j (c x z) (c y z)) :
    (c x z = i ∨ c y z = i) ∨ (c x z = j ∨ c y z = j) := by
  rcases t with h|h|h|h|h|h|h
  · exact (tr.2.2 h).elim
  · exact (tr.1 h).elim
  · exact (tr.2.1 h).elim
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  exact .inr (.inr h)

lemma clash {x y z w : V} (e : Duo c x y z w) {i : K}
    (a : c x z = i ∨ c y z = i) (b : c x w = i ∨ c y w = i) : False := by
  rcases a with a|a
  · rcases b with b|b
    · exact e.2.2.1.1 (b.trans a.symm)
    exact e.2.2.1.2 (b.trans a.symm)
  rcases b with b|b
  · exact e.2.2.2.1 (b.trans a.symm)
  exact e.2.2.2.2 (b.trans a.symm)

lemma spine (h : Frame c p) (e : Duo (joinH (H:=H) c p J) a b z w) (f : Duo (joinH (H:=H) c p J) a b w l)
    (r : Duo (joinH (H:=H) c p J) a b l z) : Hub a ∨ Hub b := by
  cases a with
  | inr a => exact .inl trivial
  | inl a =>
    cases b with
    | inr b => exact .inr trivial
    | inl b =>
      have hz := noHubPage h e
      have hw := noHubPage h f
      have hl := noHubPage h r
      cases z with
      | inr z => exact (hz trivial).elim
      | inl z =>
        cases w with
        | inr w => exact (hw trivial).elim
        | inl w =>
          cases l with
          | inr l => exact (hl trivial).elim
          | inl l =>
            obtain ⟨i,j,t⟩ := h.shield a b
            have uz := uses e.1 (t z)
            have uw := uses f.1 (t w)
            have ul := uses r.1 (t l)
            rcases uz with u|u
            · have y := uw.resolve_left (clash e u)
              have d := ul.resolve_left (fun o => clash r o u)
              exact (clash f y d).elim
            have y := uw.resolve_right (clash e u)
            have d := ul.resolve_right (fun o => clash r o u)
            exact (clash f y d).elim

lemma leafHit (h : Frame c p) (e : Run (joinH (H:=H) c p J) a b z w l)
    (na : ¬ Hub a) (nb : ¬ Hub b) (nz : ¬ Hub z) (nw : ¬ Hub w) (nl : ¬ Hub l)
    {v : V ⊕ H} (hv : Hub v) : (joinH (H:=H) c p J) a z = (joinH (H:=H) c p J) z v ∨ (joinH (H:=H) c p J) b z = (joinH (H:=H) c p J) z v := by
  cases v with
  | inl v => exact (show False from hv).elim
  | inr v =>
    cases a with
    | inr a => exact (na trivial).elim
    | inl a =>
      cases b with
      | inr b => exact (nb trivial).elim
      | inl b =>
        cases z with
        | inr z => exact (nz trivial).elim
        | inl z =>
          cases w with
          | inr w => exact (nw trivial).elim
          | inl w =>
            cases l with
            | inr l => exact (nl trivial).elim
            | inl l => exact h.leaf (a:=a) (b:=b) (z:=z) (w:=w) (l:=l) e

end Rainbow.Five
