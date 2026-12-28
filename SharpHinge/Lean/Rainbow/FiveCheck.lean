import Rainbow.FiveResult

/-! Independent restatement of the graph, quantifiers and numerical bounds. -/
namespace Rainbow.FiveCheck
open Finset Filter Overlap Hinge
open Example (V X)
open Nine (C)

theorem graphC :
    X = (univ : Finset (Fin 9)) ∧ A3.edgesC.card = 14 ∧
    (∀ i j, C i j ↔ (i,j) ∈ A3.edgesC ∨ (j,i) ∈ A3.edgesC) ∧
    C 1 2 ∧ ¬ C 1 8 := A3.original

theorem listed :
    A3.edgesC = ({(0,1),(1,2),(2,8),(0,6),(1,6),(2,6),(6,8),(7,8),
        (3,7),(3,8),(4,7),(4,8),(5,7),(5,8)} : Finset (Fin 9 × Fin 9)) := rfl

theorem orderC :
    Graph.twiceEdges C X = 28 := (Variants.data true).1

theorem checkForce :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, (k:ℝ)^((6:ℝ)/5) ≤ (L:ℝ)*n ∧
        ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
          (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
          ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c X C :=
  A3.forceC

theorem checkRealize : ∀ {k n : ℕ}, 1 ≤ k → 1280*(k:ℝ)^((5:ℝ)/4) ≤ n →
    ∀ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Graph.Copy c X C :=
  @Five.realizeC

theorem checkLiteral {k n : ℕ} (hk : 1 ≤ k) (hn : 1280*(k:ℝ)^((5:ℝ)/4) ≤ n)
    (w : Fin k → ℕ) (total : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k,
      ((∀ x y, c x y = c y x) ∧
        ∀ i, ((univ ×ˢ univ).filter (fun xy : Fin n × Fin n =>
          xy.1 ≠ xy.2 ∧ c xy.1 xy.2 ∈ ({i} : Finset (Fin k)))).card = 2*w i) ∧
      ¬ ∃ f : Fin 9 → Fin n, Set.InjOn f ↑X ∧
        ∀ x ∈ X, ∀ y ∈ X, C x y → ∀ u ∈ X, ∀ v ∈ X, C u v →
          c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u) :=
  Five.realizeC hk hn w total

theorem checkLeast {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal X C k n} N ∧
      (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) := Five.leastC hk

theorem checkBounds :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        (k:ℝ)^((6:ℝ)/5) < (L:ℝ)*N ∧ (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) :=
  Five.boundsC

end Rainbow.FiveCheck
