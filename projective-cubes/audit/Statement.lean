import Init

/-- A subset is a Boolean membership table on the residues 0 through m−1.
    Addition on Fin m is modulo m. Any of the generators may agree. -/
def C3Statement : Prop :=
  ∀ m : Nat, 0 < m →
    let free := fun A : Fin m → Bool =>
      ∀ x y z : Fin m, A x = true → A y = true → A z = true →
        A (x+y) = true → A (x+z) = true → A (y+z) = true →
        A (x+y+z) = true → False
    let count := fun A : Fin m → Bool => ((List.finRange m).filter A).length
    (¬ 3 ∣ m → ∀ A : Fin m → Bool, free A → 8 * count A ≤ 5 * m) ∧
    (8 ∣ m →
      let E := fun x : Fin m => decide (x.val % 2 = 1 ∨ x.val % 8 = 4)
      free E ∧ 8 * count E = 5 * m)
