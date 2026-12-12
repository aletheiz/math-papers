import Init

/-! The finite question alone. Coefficients run from least to most significant.
    Only the empty list is used for zero. No asymptotic claim occurs here. -/
namespace P6

def canonical : List Nat → Prop
  | [] => True
  | [a] => a ≠ 0
  | _ :: b :: xs => canonical (b :: xs)

def representation (d k n : Nat) (xs : List Nat) :=
  canonical xs ∧ (∀ a ∈ xs, a ≤ k) ∧ xs.foldr (fun a b => a + d*b) 0 = n

def allHigh (d g : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | j+1, n => g ≤ n%d ∧ allHigh d g j (n/d)

-- The base prefix is a power with at least one zero. In the exceptional
-- case r = 2 we may append any sequence of digits strictly greater than g.
def prefixOK (d r g : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | j+1, t => t = d^(j+1) ∨ (r = 2 ∧ g < t%d ∧ prefixOK d r g j (t/d))

def Statement : Prop :=
  ∀ d k : Nat, 2 ≤ d → d-1 ≤ k → k < d*d →
    let r := k/d
    let g := k%d+1
    ∃ W : Nat → List (List Nat),
      (∀ n, (W n).Nodup ∧ ∀ xs, xs ∈ W n ↔ representation d k n xs) ∧
      let f := fun n => (W n).length
      (∀ n < d, f n = 1) ∧
      (∀ t a, 1 ≤ t → t < d → a < d →
        let m := min 2 (if g = d then r+1 else r)
        f (d*t+a) = min (t+1) (if a < g then r+1 else r) ∧
        f (d+(d-1)) = m ∧ m ≤ f (d*t+a) ∧
        (f (d*t+a) = m ↔ t+1 = m ∨ (if a < g then r+1 else r) = m)) ∧
      (r = 0 → ∀ n, f n = 1) ∧
      (r = 1 → g < d → ∀ j n, d^j ≤ n → n < d^(j+1) →
        f (d^(j+1)-1) = 1 ∧ 1 ≤ f n ∧ (f n = 1 ↔ allHigh d g j n)) ∧
      (0 < r → g = d → ∀ j n, 0 < j → d^(j+1) ≤ n → n < d^(j+2) →
        f (d^(j+1)) ≤ f n ∧ (f (d^(j+1)) = f n ↔ n < d^(j+1)+d)) ∧
      (2 ≤ r → g < d → ∀ j n, 0 < j → d^(j+1) ≤ n → n < d^(j+2) →
        let x := d^(j+1)+g
        d^(j+1) ≤ x ∧ x < d^(j+2) ∧ f x ≤ f n ∧
          (f x = f n ↔ g ≤ n%d ∧ prefixOK d r g j (n/d)))
end P6
