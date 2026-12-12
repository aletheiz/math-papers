import Statement
import CubeFree

-- Rephrase the target using only Fin addition, a membership predicate
-- and the number of accepted residues. No library-specific hypotheses.
theorem audit {m : Nat} (hm : ¬ 3 ∣ m)
    (A : Fin m → Prop) [DecidablePred A]
    (free : ∀ x y z : Fin m, A x → A y → A z → A (x+y) →
      A (x+z) → A (y+z) → A (x+y+z) → False) :
    let n := ((List.finRange m).filter fun i => decide (A i)).length
    let d := 3 * (3 + Nat.gcd m 5 + Nat.gcd m 7) + 17
    8*n ≤ 5*m ∧ 3*d*n + 3*m ≤ 2*d*m ∧ 186*n ≤ 121*m ∧
      (Nat.gcd m 35 = 1 → 96*n ≤ 61*m) := by
  have h : CubeFree.NoCube A := by
    rintro x y z ⟨a,b,c,d,e,f,g⟩
    exact free x y z a b c d e f g
  have mod3 : m % 3 ≠ 0 := fun bad => hm (Nat.dvd_of_mod_eq_zero bad)
  refine ⟨CubeFree.five_eighths A h mod3, ?_, CubeFree.uniform_density A h mod3,
    CubeFree.coprime_density A h mod3⟩
  have bound := CubeFree.cyclic_density A h mod3
  rw [Nat.gcd_comm m 5, Nat.gcd_comm m 7, Nat.mul_comm 3 (_ + 17),
    Nat.mul_comm 2 (_ + 17), Nat.mul_assoc _ 3 _, Nat.mul_assoc _ 2 _]
  exact bound

#print axioms audit
#print CubeFree.NoCube
#print CubeFree.size
#check CubeFree.five_eighths
#print CubeFree.gapDen
#check CubeFree.cyclic_density
#check CubeFree.uniform_density
#check CubeFree.coprime_density
#check CubeFree.odd_density
#check CubeFree.odd_uniform
#check CubeFree.odd_five_eighths

-- The matching lower bound uses exactly the named five residues.
theorem audit_attainment {m : Nat} (hm : 0 < m) (dvd : 8 ∣ m) :
    let A := fun i : Fin m => (i.val % 8) % 2 = 1 ∨ i.val % 8 = 4
    (∀ x y z : Fin m, A x → A y → A z → A (x+y) →
      A (x+z) → A (y+z) → A (x+y+z) → False) ∧
      8 * ((List.finRange m).filter fun i => decide (A i)).length = 5 * m := by
  obtain ⟨free,count⟩ := CubeFree.five_eighths_attained hm dvd
  exact ⟨fun x y z a b c d e f g => free x y z ⟨a,b,c,d,e,f,g⟩, count⟩

#print axioms audit_attainment

-- Match the statement compiled without importing any of this proof.
theorem audited_C3 : C3Statement := by
  intro m hm
  constructor
  · intro h A free
    have bound := (audit h (fun x => A x = true) free).1
    simpa using bound
  · intro dvd
    have result := audit_attainment hm dvd
    have parity (i : Fin m) : (i.val % 8) % 2 = i.val % 2 :=
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)
    simp only [parity] at result
    simpa only [decide_eq_true_eq] using result

#print C3Statement
#print axioms audited_C3
