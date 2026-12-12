import P6Statement
import PartitionMinima

namespace P6
open Radix

private theorem cap (p : Base) (k : Nat) (hk : p.d*p.r+p.g = k+1) (xs : List Nat) :
    valid p xs ↔ canonical xs ∧ ∀ a ∈ xs, a ≤ k := by
  induction xs with
  | nil => simp [valid, canonical]
  | cons a xs ih =>
    have hc : canonical (a :: xs) ↔ (xs = [] → a ≠ 0) ∧ canonical xs := by
      cases xs <;> simp [canonical]
    rw [valid, ih, hc, hk, List.forall_mem_cons, Nat.lt_succ_iff]
    exact ⟨fun ⟨b,h,c,t⟩ => ⟨⟨h,c⟩,b,t⟩, fun ⟨⟨h,c⟩,b,t⟩ => ⟨b,h,c,t⟩⟩

private theorem number (d : Nat) (xs : List Nat) :
    value d xs = xs.foldr (fun a b => a + d*b) 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [value, List.foldr_cons, ih]

private theorem digits (p : Base) (j n : Nat) :
    high p j n ↔ allHigh p.d p.g j n := by
  induction j generalizing n with
  | zero => simp [high, allHigh]
  | succ j ih => rw [high, allHigh, ih]

private theorem locations (p : Base) (j t : Nat) :
    tie p j t ↔ prefixOK p.d p.r p.g j t := by
  induction j generalizing t with
  | zero => simp [tie, prefixOK]
  | succ j ih => rw [tie, prefixOK, ih]

theorem audited_P6 : Statement := by
  intro d k hd hlo hhi
  have dp : 0 < d := by omega
  have hg := Nat.mod_lt k dp
  have hu := (Nat.div_lt_iff_lt_mul dp).mpr hhi
  have eq := Nat.mod_add_div k d
  have hr : 0 < k/d ∨ k%d+1 = d := by
    by_cases hz : k/d = 0
    · rw [hz, Nat.mul_zero] at eq
      omega
    · exact Or.inl (Nat.pos_of_ne_zero hz)
  let p : Base := ⟨d,k/d,k%d+1,hd,hr,by omega,by omega⟩
  have hk : p.d*p.r+p.g = k+1 := by
    change d*(k/d)+(k%d+1) = k+1
    omega
  refine ⟨words p, ?_, one_digit p, ?_, ordinary p, ?_, ?_, ?_⟩
  · intro n
    refine ⟨words_nodup p n, ?_⟩
    intro xs
    rw [mem_words, cap p k hk, number, and_assoc]
    rfl
  · intro t a ht ht' ha
    exact ⟨two_digits p t a ht' ha, two_digit_minimum p t a ht' ha ht⟩
  · intro h1 hs j n hn hu'
    exact ⟨single_attained p h1 hs j, positive p n,
      (single p h1 j n hn hu').trans (digits p j n)⟩
  · intro h1 hs
    exact uniform_minimum p hs h1 hu
  · intro h1 hs j n hj hn hu'
    obtain ⟨a,b,c,e⟩ := block_minimum p ⟨h1,hu,hs⟩ j n hj hn hu'
    rw [locations] at e
    exact ⟨a,b,c,e⟩

#print axioms audited_P6
end P6
