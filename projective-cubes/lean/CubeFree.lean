import Init

/-! Projective cubes in cyclic groups, using Lean 4.15.0 core only.
    The main results are five_eighths and five_eighths_attained.
    The earlier cyclic_density bound is retained as a separate proof.
    The high odd-density case builds on Proposition 2 of
    3-Cube-Free Sets in Cyclic Groups, arXiv:2611.23559v1.
    The construction is from Table 1 of arXiv:1810.01225.
    No result from either paper is assumed as an axiom. -/

namespace CubeFree

variable {m : Nat}

/-- The seven nonempty subset sums may coincide. There is no distinctness
    condition on the three generators. Addition on Fin m is modulo m. -/
def NoCube (A : Fin m → Prop) : Prop :=
  ∀ x y z : Fin m, ¬ (A x ∧ A y ∧ A z ∧ A (x + y) ∧ A (x + z) ∧
    A (y + z) ∧ A (x + y + z))

def multiple (x : Fin m) (i : Nat) : Fin m :=
  ⟨i * x.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

private theorem multiple_add (x : Fin m) (i j : Nat) :
    multiple x (i + j) = multiple x i + multiple x j := by
  apply Fin.ext
  change ((i + j) * x.val) % m = (i * x.val % m + j * x.val % m) % m
  rw [Nat.add_mul, Nat.add_mod]

/-- Count positions in the triple, including repetitions. -/
def Two (p q r : Prop) : Prop :=
  (¬p ∧ q ∧ r) ∨ (p ∧ ¬q ∧ r) ∨ (p ∧ q ∧ ¬r)

variable {p q r : Prop}

private theorem Two.miss₁ (h : Two p q r) (hp : ¬p) : q ∧ r := by
  rcases h with ⟨_, hq, hr⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
  · exact ⟨hq, hr⟩
  · exact (hp h').elim
  · exact (hp h').elim

private theorem Two.miss₂ (h : Two p q r) (hq : ¬q) : p ∧ r := by
  rcases h with ⟨_, h', _⟩ | ⟨hp, _, hr⟩ | ⟨_, h', _⟩
  · exact (hq h').elim
  · exact ⟨hp, hr⟩
  · exact (hq h').elim

private theorem Two.miss₃ (h : Two p q r) (hr : ¬r) : p ∧ q := by
  rcases h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨hp, hq, _⟩
  · exact (hr h').elim
  · exact (hr h').elim
  · exact ⟨hp, hq⟩

private theorem Two.exclude (h : Two p q r) (hp : p) (hq : q) (hr : r) : False := by
  rcases h with ⟨h', _, _⟩ | ⟨_, h', _⟩ | ⟨_, _, h'⟩
  · exact h' hp
  · exact h' hq
  · exact h' hr

def Good (A : Fin m → Prop) (x : Fin m) (b : Nat) : Prop :=
  Two (A (multiple x b)) (A (multiple x (2*b))) (A (multiple x (3*b)))

/-- For every cyclic group, every cube-free set and every starting point,
    the eight triples cannot all have exactly two entries in the set. -/
theorem eight_triples (A : Fin m → Prop) (free : NoCube A) (x : Fin m) :
    ¬ (Good A x 1 ∧ Good A x 2 ∧ Good A x 3 ∧ Good A x 4 ∧
       Good A x 5 ∧ Good A x 6 ∧ Good A x 7 ∧ Good A x 9) := by
  let a (i : Nat) := A (multiple x i)
  have cube (i j k : Nat) :
      ¬ (a i ∧ a j ∧ a k ∧ a (i+j) ∧ a (i+k) ∧ a (j+k) ∧ a (i+j+k)) := by
    unfold a
    simp only [multiple_add]
    exact free (multiple x i) (multiple x j) (multiple x k)
  unfold Good
  intro h
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t9⟩ := h
  rcases t1 with ⟨_, h2, h3⟩ | ⟨h1, n2, h3⟩ | ⟨h1, h2, n3⟩
  · have n6 : ¬a 6 := by
      intro h6
      have n4 : ¬a 4 := fun h4 => t2.exclude h2 h4 h6
      have n9 := t3.exclude h3 h6
      have h12 := (t4.miss₁ n4).2
      exact t6.exclude h6 h12 (t9.miss₁ n9).1
    have h4 := (t2.miss₃ n6).2
    have h9 := (t3.miss₂ n6).2
    obtain ⟨h12,h18⟩ := t6.miss₁ n6
    have n21 : ¬a 21 := fun h21 => cube 3 9 9 ⟨h3,h9,h9,h12,h12,h18,h21⟩
    obtain ⟨h7,h14⟩ := t7.miss₃ n21
    have n5 : ¬a 5 := fun h5 => cube 2 2 3 ⟨h2,h2,h3,h4,h5,h5,h7⟩
    have h10 := (t5.miss₁ n5).1
    exact cube 2 2 10 ⟨h2,h2,h10,h4,h12,h12,h14⟩
  · obtain ⟨h4,h6⟩ := t2.miss₁ n2
    obtain ⟨h18,_⟩ := t9.miss₁ (t3.exclude h3 h6)
    have n12 : ¬a 12 := fun h12 => t6.exclude h6 h12 h18
    have h8 := (t4.miss₃ n12).2
    have n7 : ¬a 7 := fun h7 => cube 1 3 3 ⟨h1,h3,h3,h4,h4,h6,h7⟩
    obtain ⟨h14,h21⟩ := t7.miss₁ n7
    have n15 : ¬a 15 := fun h15 => cube 3 3 15 ⟨h3,h3,h15,h6,h18,h18,h21⟩
    have h10 := (t5.miss₃ n15).2
    exact cube 4 4 6 ⟨h4,h4,h6,h8,h10,h10,h14⟩
  · have h6 := (t3.miss₁ n3).1
    have n4 : ¬a 4 := fun h4 => t2.exclude h2 h4 h6
    obtain ⟨h8,h12⟩ := t4.miss₁ n4
    have n7 : ¬a 7 := fun h7 => cube 1 1 6 ⟨h1,h1,h6,h2,h7,h7,h8⟩
    have h14 := (t7.miss₁ n7).1
    exact cube 2 6 6 ⟨h2,h6,h6,h8,h8,h12,h14⟩

#print axioms eight_triples

/-- Membership count of a triple with the three positions kept separate. -/
def hits (A : Fin m → Prop) [DecidablePred A] (x : Fin m) (b : Nat) : Nat :=
  (if A (multiple x b) then 1 else 0) +
  (if A (multiple x (2*b)) then 1 else 0) +
  (if A (multiple x (3*b)) then 1 else 0)

private theorem count_two [Decidable p] [Decidable q] [Decidable r]
    (h : ¬ (p ∧ q ∧ r)) :
    let n : Nat := (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0)
    n ≤ 2 ∧ (n = 2 → Two p q r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    simp [Two, hp, hq, hr] at *

/-- The pointwise inequality used before averaging. -/
theorem at_most_fifteen (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (x : Fin m) :
    hits A x 1 + hits A x 2 + hits A x 3 + hits A x 4 +
    hits A x 5 + hits A x 6 + hits A x 7 + hits A x 9 ≤ 15 := by
  have bound (b : Nat) : hits A x b ≤ 2 ∧ (hits A x b = 2 → Good A x b) := by
    apply count_two
    rintro ⟨hb,h2,h3⟩
    rw [show 2*b = b+b by omega, multiple_add] at h2
    rw [show 3*b = b+b+b by omega, multiple_add, multiple_add] at h3
    exact free _ _ _ ⟨hb,hb,hb,h2,h2,h2,h3⟩
  have upper (b : Nat) := (bound b).1
  have h1 := upper 1
  have h2 := upper 2
  have h3 := upper 3
  have h4 := upper 4
  have h5 := upper 5
  have h6 := upper 6
  have h7 := upper 7
  have h9 := upper 9
  apply Nat.le_of_not_gt
  intro h
  apply eight_triples A free x
  exact ⟨(bound 1).2 (by omega), (bound 2).2 (by omega), (bound 3).2 (by omega),
    (bound 4).2 (by omega), (bound 5).2 (by omega), (bound 6).2 (by omega),
    (bound 7).2 (by omega), (bound 9).2 (by omega)⟩

#print axioms at_most_fifteen

/-- Final numerical step only. All the rational deficits D₀ to D₄ have
    been multiplied by a common positive denominator s. The hypotheses
    include the averaged inequality, which still requires a separate proof.
    The possible weights correspond to neither, either or both of 5 and 7
    dividing the order. -/
theorem scaled_gap (s w D₀ D₁ D₂ D₃ D₄ : Int)
    (scale : 0 < s)
    (weights : w = 5 ∨ w = 9 ∨ w = 11 ∨ w = 15)
    (first : D₁ ≤ 2 * D₀)
    (second : D₀ ≤ D₂) (third : D₀ ≤ D₃) (fourth : D₀ ≤ D₄)
    (averaged : s ≤ w * (4 * D₀ - D₂) + 2 * (4 * D₁ - D₃) + (4 * D₂ - D₄)) :
    s ≤ (3 * w + 17) * D₀ ∧ s ≤ 62 * D₀ := by
  rcases weights with rfl | rfl | rfl | rfl <;> simp only [Int.reduceMul, Int.reduceAdd] at * <;> omega

#print axioms scaled_gap

/-- A sharpness test for the local statement. Take residues 3 through 8
    modulo 11, with starting point 1. This is not a sharpness claim about
    the global density estimate. -/
def interval11 (i : Fin 11) : Prop := 3 ≤ i.val ∧ i.val ≤ 8

instance : DecidablePred interval11 := fun i => by unfold interval11; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem fifteen_attained :
    NoCube interval11 ∧
    hits interval11 1 1 + hits interval11 1 2 + hits interval11 1 3 +
    hits interval11 1 4 + hits interval11 1 5 + hits interval11 1 6 +
    hits interval11 1 7 + hits interval11 1 9 = 15 := by
  unfold NoCube
  decide

#print axioms fifteen_attained

/-- Work in coordinates of a cyclic subgroup of order m. Its first layer
    is all residues for odd m, and the odd residues otherwise. -/
def InLayer (m x : Nat) : Prop :=
  x < m ∧ (m % 2 = 1 ∨ x % 2 = 1)

/-- The next layer inside the same coordinates. If m is twice an odd
    number the even subgroup repeats, so all even residues are included. -/
def InNextLayer (m y : Nat) : Prop :=
  y < m ∧ (m % 2 = 1 ∨ (y % 2 = 0 ∧ (m % 4 ≠ 0 ∨ y % 4 = 2)))

def DoubleFibre (m y x : Nat) : Prop :=
  InLayer m x ∧ 2 * x % m = y

private theorem fibre_iff (m y x : Nat) :
    DoubleFibre m y x ↔ InLayer m x ∧ y < m ∧ (2*x = y ∨ 2*x = y+m) := by
  unfold DoubleFibre InLayer
  by_cases hx : x < m
  · by_cases h : 2*x < m
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (show m ≤ 2*x by omega),
          Nat.mod_eq_of_lt (show 2*x - m < m by omega)]
      omega
  · simp [hx]

/-- Under doubling the image is exactly the next layer, with two
    preimages at each point if 4 divides m, and one otherwise. -/
theorem doubling_layer_fibres (m y : Nat) (hm : 0 < m) :
    ((∃ x, DoubleFibre m y x) ↔ InNextLayer m y) ∧
    (InNextLayer m y →
      if m % 4 = 0 then
        ∃ a b, a ≠ b ∧ ∀ x, DoubleFibre m y x ↔ x = a ∨ x = b
      else
        ∃ a, ∀ x, DoubleFibre m y x ↔ x = a) := by
  have exactCount (hy : InNextLayer m y) :
      if m % 4 = 0 then
        ∃ a b, a ≠ b ∧ ∀ x, DoubleFibre m y x ↔ x = a ∨ x = b
      else
        ∃ a, ∀ x, DoubleFibre m y x ↔ x = a := by
    unfold InNextLayer at hy
    split
    · refine ⟨y/2, (y+m)/2, by omega, ?_⟩
      intro x
      rw [fibre_iff]
      unfold InLayer
      omega
    · by_cases h : y % 2 = 0 ∧ (m % 2 = 1 ∨ y % 4 = 2)
      · refine ⟨y/2, ?_⟩
        intro x
        rw [fibre_iff]
        unfold InLayer
        omega
      · refine ⟨(y+m)/2, ?_⟩
        intro x
        rw [fibre_iff]
        unfold InLayer
        omega
  refine ⟨⟨?_, ?_⟩, exactCount⟩
  · rintro ⟨x,h⟩
    rw [fibre_iff] at h
    unfold InLayer at h
    unfold InNextLayer
    omega
  · intro hy
    have h := exactCount hy
    split at h
    · obtain ⟨a,_,_,ha⟩ := h
      exact ⟨a, (ha a).2 (.inl rfl)⟩
    · obtain ⟨a,ha⟩ := h
      exact ⟨a, (ha a).2 rfl⟩

#print axioms doubling_layer_fibres

/-- Total shortfall from two hits at multiplier b. Repeated starting
    points are allowed, so the list can also encode a uniform covering. -/
def shortfall (A : Fin m → Prop) [DecidablePred A] (xs : List (Fin m)) (b : Nat) : Nat :=
  (xs.map fun x => 2 - hits A x b).sum

/-- Sum the pointwise obstruction over any list of starting points. -/
theorem sum_shortfalls (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (xs : List (Fin m)) :
    xs.length ≤ shortfall A xs 1 + shortfall A xs 2 + shortfall A xs 3 +
      shortfall A xs 4 + shortfall A xs 5 + shortfall A xs 6 +
      shortfall A xs 7 + shortfall A xs 9 := by
  induction xs with
  | nil => simp [shortfall]
  | cons x xs ih =>
    have h := at_most_fifteen A free x
    simp only [shortfall, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

#print axioms sum_shortfalls

private theorem perm_total {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Sum over one injective slice of the domain. Each image point
    contributes at most once, so consuming that entry is safe. -/
private theorem slice_total {α : Type} [DecidableEq α] (f : α → α) (v tag : α → Nat)
    (inj : ∀ x y, f x = f y → tag x = tag y → x = y)
    (k : Nat) (xs ys : List α) (distinct : xs.Nodup)
    (closed : ∀ x, x ∈ xs → tag x = k → f x ∈ ys) :
    (xs.map fun x => if tag x = k then v (f x) else 0).sum ≤ (ys.map v).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons]
    by_cases ha : tag a = k
    · rw [if_pos ha]
      have mem := closed a (by simp) ha
      rw [perm_total ((List.perm_cons_erase mem).map v), List.map_cons, List.sum_cons]
      apply Nat.add_le_add_left
      apply ih _ tail
      intro x hx hk
      have ne : f x ≠ f a := by
        intro he
        exact fresh (inj x a he (hk.trans ha.symm) ▸ hx)
      exact (List.mem_erase_of_ne ne).2 (closed x (by simp [hx]) hk)
    · rw [if_neg ha, Nat.zero_add]
      exact ih _ tail fun x hx => closed x (by simp [hx])

private theorem sliced_total {α : Type} [DecidableEq α] (f : α → α) (v tag : α → Nat)
    (inj : ∀ x y, f x = f y → tag x = tag y → x = y)
    (n : Nat) (xs : List α) (distinct : xs.Nodup)
    (closed : ∀ x, x ∈ xs → f x ∈ xs) (small : ∀ x, tag x < n) :
    (xs.map fun x => v (f x)).sum ≤ n * (xs.map v).sum := by
  let below (k : Nat) (x : α) := if tag x < k then v (f x) else 0
  have bound (k : Nat) : (xs.map (below k)).sum ≤ k * (xs.map v).sum := by
    induction k with
    | zero =>
      suffices ∀ l : List α, (l.map (below 0)).sum = 0 by rw [this]; exact Nat.zero_le _
      intro l
      induction l <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, below, Nat.not_lt_zero, if_false, Nat.zero_add]
    | succ k ih =>
      let one (x : α) := if tag x = k then v (f x) else 0
      have split (l : List α) :
          (l.map (below (k+1))).sum = (l.map (below k)).sum + (l.map one).sum := by
        induction l with
        | nil => rfl
        | cons a as ih' =>
          simp only [List.map_cons, List.sum_cons, ih']
          unfold below one
          split <;> split <;> split <;> omega
      rw [split, Nat.succ_mul]
      exact Nat.add_le_add ih (slice_total f v tag inj k xs xs distinct (fun x h _ => closed x h))
  have h := bound n
  simpa only [below, small, if_true] using h

/-- If two residues have the same u-multiple, then the difference
    of their gcd-multiples is divisible by m. Within one quotient
    interval this forces equality. -/
private theorem slice_le (u m x y : Nat) (hm : 0 < m)
    (same : u*x % m = u*y % m)
    (quot : (u.gcd m)*x / m = (u.gcd m)*y / m) : x ≤ y := by
  let g := u.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  apply Nat.le_of_not_gt
  intro less
  have du : m ∣ u*(x-y) := by
    rw [Nat.mul_sub_left_distrib, ← Nat.mod_add_div (u*x) m,
        ← Nat.mod_add_div (u*y) m, same, Nat.add_sub_add_left,
        ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right _ _
  have dg := Nat.dvd_gcd du (Nat.dvd_mul_right m (x-y))
  rw [Nat.gcd_mul_right, Nat.mul_sub_left_distrib] at dg
  have positive := Nat.mul_lt_mul_of_pos_left less hg
  have large := Nat.le_of_dvd (Nat.sub_pos_of_lt positive) dg
  have ex := Nat.mod_add_div (g*x) m
  have ey := Nat.mod_add_div (g*y) m
  have small := Nat.mod_lt (g*x) hm
  change g*x / m = g*y / m at quot
  rw [quot] at ex
  change m ≤ g*x - g*y at large
  omega

/-- Multiplication by u charges each point at most gcd(u,m) times
    on any invariant set without repetitions. -/
theorem multiplier_bound (u : Nat) (v : Fin m → Nat) (xs : List (Fin m))
    (distinct : xs.Nodup) (closed : ∀ x, x ∈ xs → multiple x u ∈ xs) :
    (xs.map fun x => v (multiple x u)).sum ≤ (u.gcd m) * (xs.map v).sum := by
  let tag (x : Fin m) := (u.gcd m) * x.val / m
  have hm (x : Fin m) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  apply sliced_total (fun x => multiple x u) v tag _ _ _ distinct closed
  · intro x
    exact (Nat.div_lt_iff_lt_mul (hm x)).2
      (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.gcd_pos_of_pos_right _ (hm x)))
  · intro x y h ht
    have eq := congrArg Fin.val h
    exact Fin.ext (Nat.le_antisymm (slice_le u m _ _ (hm x) eq ht)
      (slice_le u m _ _ (hm x) eq.symm ht.symm))

#print axioms multiplier_bound

private theorem multiple_mul (x : Fin m) (u b : Nat) :
    multiple (multiple x u) b = multiple x (b*u) := by
  apply Fin.ext
  change b * (u*x.val % m) % m = b*u*x.val % m
  rw [Nat.mul_comm b, Nat.mod_mul_mod, Nat.mul_comm (_ * _), Nat.mul_assoc]

private theorem odd_closed (xs : List (Fin m)) (layer : ∀ x, x ∈ xs ↔ InLayer m x.val)
    (u : Nat) (odd : u % 2 = 1) (x : Fin m) (hx : x ∈ xs) : multiple x u ∈ xs := by
  apply (layer _).2
  refine ⟨(multiple x u).isLt, ?_⟩
  by_cases h : m % 2 = 1
  · exact .inl h
  · have hx' := (layer x).1 hx
    have hodd := hx'.2.resolve_left h
    right
    change (u*x.val % m) % 2 = 1
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (show m % 2 = 0 by omega)),
        Nat.mul_mod, odd, hodd]

private theorem shortfall_mul (A : Fin m → Prop) [DecidablePred A] (xs : List (Fin m))
    (distinct : xs.Nodup) (layer : ∀ x, x ∈ xs ↔ InLayer m x.val)
    (u b : Nat) (odd : u % 2 = 1) :
    shortfall A xs (b*u) ≤ (u.gcd m) * shortfall A xs b := by
  have h := multiplier_bound u (fun x => 2 - hits A x b) xs distinct
    (odd_closed xs layer u odd)
  simpa only [shortfall, hits, multiple_mul, Nat.mul_assoc] using h

private theorem three_unit (h : m % 3 ≠ 0) : Nat.gcd 3 m = 1 := by
  rw [Nat.gcd_rec]
  have r : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases r with r | r <;> rw [r] <;> decide

/-- The weighted obstruction summed over the first layer, with its
    exact gcd weights. No probabilistic or averaging hypothesis is used. -/
theorem weighted_shortfalls (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m % 3 ≠ 0) (xs : List (Fin m)) (distinct : xs.Nodup)
    (layer : ∀ x, x ∈ xs ↔ InLayer m x.val) :
    xs.length ≤ (3 + Nat.gcd 5 m + Nat.gcd 7 m) * shortfall A xs 1 +
      2 * shortfall A xs 2 + shortfall A xs 4 := by
  have mult := shortfall_mul A xs distinct layer
  have triple (b : Nat) : shortfall A xs (b*3) ≤ shortfall A xs b := by
    simpa only [three_unit coprime, Nat.one_mul] using mult 3 b rfl
  have h3 : shortfall A xs 3 ≤ shortfall A xs 1 := triple 1
  have h6 : shortfall A xs 6 ≤ shortfall A xs 2 := triple 2
  have h9 : shortfall A xs 9 ≤ shortfall A xs 3 := triple 3
  have h5 : shortfall A xs 5 ≤ Nat.gcd 5 m * shortfall A xs 1 := mult 5 1 rfl
  have h7 : shortfall A xs 7 ≤ Nat.gcd 7 m * shortfall A xs 1 := mult 7 1 rfl
  have h := sum_shortfalls A free xs
  rw [Nat.add_mul, Nat.add_mul]
  omega

#print axioms weighted_shortfalls

/-- Cardinality by enumeration of the m distinct residues. -/
def size (A : Fin m → Prop) [DecidablePred A] : Nat :=
  ((List.finRange m).filter fun x => decide (A x)).length

private theorem all_distinct (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_finRange, List.getElem_finRange] at eq
  have e : i = j := congrArg Fin.val eq
  omega

private theorem all_mem (x : Fin m) : x ∈ List.finRange m := by
  apply List.mem_iff_getElem.mpr
  refine ⟨x.val, by simpa only [List.length_finRange] using x.isLt, ?_⟩
  rw [List.getElem_finRange]
  rfl

private def miss (A : Fin m → Prop) [DecidablePred A] (x : Fin m) : Nat :=
  if A x then 0 else 1

private theorem miss_count (A : Fin m → Prop) [DecidablePred A] :
    ((List.finRange m).map (miss A)).sum + size A = m := by
  have h (xs : List (Fin m)) :
      (xs.map (miss A)).sum + (xs.filter fun x => decide (A x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : A a <;> simp [miss,ha,List.filter_cons] at * <;> omega
  exact (h (List.finRange m)).trans (List.length_finRange m)

private theorem sum_misses (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (xs : List (Fin m)) :
    shortfall A xs 1 + xs.length = (xs.map (miss A)).sum +
      (xs.map fun x => miss A (multiple x 2)).sum +
      (xs.map fun x => miss A (multiple x 3)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have single : multiple x 1 = x := by
      apply Fin.ext
      change 1*x.val % m = x.val
      rw [Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
    have point : 2 - hits A x 1 + 1 =
        miss A x + miss A (multiple x 2) + miss A (multiple x 3) := by
      have h : ¬ (A x ∧ A (multiple x 2) ∧ A (multiple x 3)) := by
        rintro ⟨a,b,c⟩
        rw [show 2 = 1+1 by rfl, multiple_add, single] at b
        rw [show 3 = 1+1+1 by rfl, multiple_add, multiple_add, single] at c
        exact free _ _ _ ⟨a,a,a,b,b,b,c⟩
      unfold hits miss
      rw [single, Nat.mul_one, Nat.mul_one]
      by_cases a : A x <;> by_cases b : A (multiple x 2) <;>
        by_cases c : A (multiple x 3) <;> simp [a,b,c] at h ⊢
    simp only [shortfall, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem odd_estimates (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (odd : m % 2 = 1) (coprime : m % 3 ≠ 0) :
    let t := shortfall A (List.finRange m) 1
    t + 3 * size A ≤ 2 * m ∧ m ≤ (6 + Nat.gcd 5 m + Nat.gcd 7 m) * t := by
  let xs := List.finRange m
  have h2 : Nat.gcd 2 m = 1 := by rw [Nat.gcd_rec, odd]; decide
  have h3 := three_unit coprime
  have unit (u : Nat) (hu : Nat.gcd u m = 1) (v : Fin m → Nat) :
      (xs.map fun x => v (multiple x u)).sum ≤ (xs.map v).sum := by
    simpa only [hu,Nat.one_mul] using
      multiplier_bound u v xs (all_distinct m) (fun _ _ => all_mem _)
  constructor
  · have two := unit 2 h2 (miss A)
    have three := unit 3 h3 (miss A)
    have count := miss_count A
    have total := sum_misses A free xs
    simp only [xs, h2, h3, Nat.one_mul, List.length_finRange] at two three total
    omega
  · have layer (x : Fin m) : x ∈ xs ↔ InLayer m x.val :=
      ⟨fun _ => ⟨x.isLt, .inl odd⟩, fun _ => all_mem x⟩
    have weighted := weighted_shortfalls A free coprime xs (all_distinct m) layer
    have double (b : Nat) : shortfall A xs (b*2) ≤ shortfall A xs b := by
      simpa only [h2, Nat.one_mul, shortfall, hits, multiple_mul, Nat.mul_assoc]
        using unit 2 h2 (fun x => 2 - hits A x b)
    have two : shortfall A xs 2 ≤ shortfall A xs 1 := double 1
    have four : shortfall A xs 4 ≤ shortfall A xs 2 := double 2
    simp only [xs, List.length_finRange, Nat.add_mul] at weighted two four ⊢
    omega

/-- For odd order with 3 not dividing m, put k = 6 + gcd(5,m) + gcd(7,m).
    The density is at most 2/3 - 1/(3k). All denominators are cleared. -/
theorem odd_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (odd : m % 2 = 1) (coprime : m % 3 ≠ 0) :
    let k := 6 + Nat.gcd 5 m + Nat.gcd 7 m
    k * (3 * size A) + m ≤ k * (2 * m) := by
  obtain ⟨upper, lower⟩ := odd_estimates A free odd coprime
  have bound := Nat.mul_le_mul_left (6 + Nat.gcd 5 m + Nat.gcd 7 m) upper
  rw [Nat.mul_add] at bound
  omega

#print axioms odd_density

theorem odd_uniform (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (odd : m % 2 = 1) (coprime : m % 3 ≠ 0) : 54 * size A ≤ 35 * m := by
  obtain ⟨upper, lower⟩ := odd_estimates A free odd coprime
  have a := Nat.le_of_dvd (by decide : 0 < 5) (Nat.gcd_dvd_left 5 m)
  have b := Nat.le_of_dvd (by decide : 0 < 7) (Nat.gcd_dvd_left 7 m)
  have h := Nat.le_trans lower (Nat.mul_le_mul_right _ (show
    6 + Nat.gcd 5 m + Nat.gcd 7 m ≤ 18 by omega))
  omega

#print axioms odd_uniform

theorem odd_five_eighths (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (odd : m % 2 = 1) (coprime : m % 3 ≠ 0)
    (five : m % 5 ≠ 0) (seven : m % 7 ≠ 0) : 8 * size A ≤ 5 * m := by
  have g5 : Nat.gcd 5 m = 1 := by
    rw [Nat.gcd_rec]
    have r : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases r with r | r | r | r <;> rw [r] <;> decide
  have g7 : Nat.gcd 7 m = 1 := by
    rw [Nat.gcd_rec]
    have r : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨
        m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases r with r | r | r | r | r | r <;> rw [r] <;> decide
  obtain ⟨upper, lower⟩ := odd_estimates A free odd coprime
  rw [g5, g7] at lower
  omega

#print axioms odd_five_eighths

/-! ## Counting in even groups

All sums below stay in the original group. Pulling a set back along
multiplication by b automatically counts repeated fibres. This avoids
changing the modulus when a doubling subgroup stops shrinking. -/

private def total (xs : List (Fin m)) (v : Fin m → Nat) : Nat :=
  (xs.map v).sum

private theorem total_add (xs : List (Fin m)) (f g : Fin m → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_one (xs : List (Fin m)) :
    total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem cover (xs : List (Fin m)) (f : Fin m → Nat)
    (h : ∀ x, x ∈ xs → 1 ≤ f x) : xs.length ≤ total xs f := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    have rest := ih fun x hx => h x (by simp [hx])
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at rest ⊢
    omega

private theorem add_assoc_fin (x y z : Fin m) : x+y+z = x+(y+z) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem shift_inj (a x y : Fin m) (same : x+a = y+a) : x=y := by
  have cancel (z : Fin m) : ((z+a).val + (m-a.val)) % m = z.val := by
    rw [Fin.val_add, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt a.isLt),
        Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
  have h := cancel x
  rw [same, cancel] at h
  exact Fin.ext h.symm

private theorem shift_total (xs : List (Fin m)) (distinct : xs.Nodup) (a : Fin m)
    (closed : ∀ x, x ∈ xs → x+a ∈ xs) (v : Fin m → Nat) :
    total xs (fun x => v (x+a)) ≤ total xs v := by
  have h := slice_total (fun x => x+a) v (fun _ => 0)
    (fun x y eq _ => shift_inj a x y eq) 0 xs xs distinct (fun x hx _ => closed x hx)
  simpa only [total, if_true] using h

def odds (m : Nat) : List (Fin m) :=
  (List.finRange m).filter fun x => decide (x.val % 2 = 1)

private theorem odds_mem (x : Fin m) : x ∈ odds m ↔ x.val % 2 = 1 := by
  simp [odds, all_mem]

private theorem odds_distinct (m : Nat) : (odds m).Nodup :=
  List.Pairwise.filter _ (all_distinct m)

private theorem odds_layer (even : m % 2 = 0) (x : Fin m) :
    x ∈ odds m ↔ InLayer m x.val := by
  simp [odds_mem, InLayer, even, x.isLt]

private theorem parity_add (even : m % 2 = 0) (x y : Fin m) :
    (x+y).val % 2 = (x.val+y.val) % 2 := by
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even)]

private theorem parity_double (even : m % 2 = 0) (x : Fin m) :
    (multiple x 2).val % 2 = 0 := by
  change 2*x.val % m % 2 = 0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even), Nat.mul_mod_right]

private theorem split_total (v : Fin m → Nat) :
    total (odds m) v +
      total (List.finRange m) (fun x => if x.val % 2 = 1 then 0 else v x) =
      total (List.finRange m) v := by
  unfold odds
  generalize List.finRange m = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases odd : x.val % 2 = 1 <;>
      simp only [List.filter_cons, decide_eq_true_eq, odd, if_true, if_false,
        total, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private theorem doubling_le (even : m % 2 = 0) (v : Fin m → Nat) :
    2 * total (odds m) v + total (List.finRange m) (fun x => v (multiple x 2)) ≤
      2 * total (List.finRange m) v := by
  let e (x : Fin m) := if x.val % 2 = 1 then 0 else v x
  have h := multiplier_bound 2 e (List.finRange m) (all_distinct m)
    (fun _ _ => all_mem _)
  have he (x : Fin m) : e (multiple x 2) = v (multiple x 2) := by
    simp [e, parity_double even]
  simp only [he, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero even)] at h
  have split := split_total v
  unfold total at split ⊢
  unfold e at h
  omega

private theorem odds_length (even : m % 2 = 0) (positive : 0 < m) :
    2 * (odds m).length = m := by
  have bound := doubling_le even (fun _ => 1)
  simp only [total_one, List.length_finRange] at bound
  let one : Fin m := ⟨1, by omega⟩
  let e (x : Fin m) := if x.val % 2 = 1 then 1 else 0
  have h := shift_total (List.finRange m) (all_distinct m) one
    (fun _ _ => all_mem _) e
  have both (x : Fin m) : e x + e (x+one) = 1 := by
    unfold e
    rw [parity_add even]
    change (if x.val % 2 = 1 then 1 else 0) + (if (x.val+1) % 2 = 1 then 1 else 0) = 1
    split <;> split <;> omega
  have sum := total_add (List.finRange m) e (fun x => e (x+one))
  simp only [both, total_one, List.length_finRange] at sum
  have count : total (List.finRange m) e = (odds m).length := by
    unfold odds
    generalize List.finRange m = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases odd : x.val % 2 = 1 <;>
        simp only [total, List.map_cons, List.sum_cons, e, List.filter_cons, decide_eq_true_eq,
          odd, if_true, if_false, List.length_cons] at ih ⊢ <;> omega
  omega

/-- For any indicator the count over all inputs to doubling is twice
    the count on even residues. No condition on the parity of m/2. -/
private theorem doubling_identity (even : m % 2 = 0) (positive : 0 < m)
    (v : Fin m → Nat) (small : ∀ x, v x ≤ 1) :
    2 * total (odds m) v + total (List.finRange m) (fun x => v (multiple x 2)) =
      2 * total (List.finRange m) v := by
  have upper := doubling_le even v
  let w (x : Fin m) := 1 - v x
  have lower := doubling_le even w
  have complement (x : Fin m) : v x + w x = 1 := Nat.add_sub_of_le (small x)
  have h₀ := total_add (List.finRange m) v w
  have h₁ := total_add (odds m) v w
  have h₂ := total_add (List.finRange m) (fun x => v (multiple x 2))
    (fun x => w (multiple x 2))
  simp only [complement, total_one, List.length_finRange] at h₀ h₁ h₂
  have len := odds_length even positive
  omega

/-- Number of misses along x ↦ bx over all m starting points.
    The same image point is counted as often as it occurs. -/
def missing (A : Fin m → Prop) [DecidablePred A] (b : Nat) : Nat :=
  total (List.finRange m) (fun x => miss A (multiple x b))

def oddMissing (A : Fin m → Prop) [DecidablePred A] (b : Nat) : Nat :=
  total (odds m) (fun x => miss A (multiple x b))

private theorem miss_small (A : Fin m → Prop) [DecidablePred A] (x : Fin m) :
    miss A x ≤ 1 := by unfold miss; split <;> decide

private theorem missing_split (A : Fin m → Prop) [DecidablePred A] (b : Nat)
    (even : m % 2 = 0) (positive : 0 < m) :
    2 * oddMissing A b + missing A (2*b) = 2 * missing A b := by
  have h := doubling_identity even positive (fun x => miss A (multiple x b))
    (fun _ => miss_small _ _)
  simpa only [oddMissing, missing, multiple_mul, Nat.mul_comm b 2] using h

private theorem one_multiple (x : Fin m) : multiple x 1 = x := by
  apply Fin.ext
  change 1*x.val % m = x.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt x.isLt]

private theorem missing_one (A : Fin m → Prop) [DecidablePred A] :
    missing A 1 + size A = m := by
  simpa only [missing, total, one_multiple] using miss_count A

private theorem odd_shortfall_le (A : Fin m → Prop) [DecidablePred A]
    (free : NoCube A) (even : m % 2 = 0) (coprime : m % 3 ≠ 0) (b : Nat) :
    shortfall A (odds m) b + (odds m).length ≤
      2 * oddMissing A b + oddMissing A (2*b) := by
  have trip := multiplier_bound 3 (fun x => miss A (multiple x b)) (odds m)
    (odds_distinct m) (odd_closed _ (odds_layer even) 3 rfl)
  simp only [multiple_mul, three_unit coprime, Nat.one_mul, Nat.mul_comm b 3] at trip
  have counted := sum_misses A free ((odds m).map fun x => multiple x b)
  have eq : shortfall A ((odds m).map fun x => multiple x b) 1 =
      shortfall A (odds m) b := by
    simp only [shortfall, List.map_map, Function.comp_def, hits,
      multiple_mul, Nat.mul_one, Nat.one_mul]
  rw [eq] at counted
  simp only [List.length_map, List.map_map, Function.comp_def, multiple_mul] at counted
  unfold oddMissing total
  omega

/-- Summing shortfalls at b over odd x only needs two whole-group
    counts, those at b and 4b. The intermediate term cancels. -/
theorem even_shortfall (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (coprime : m % 3 ≠ 0) (b : Nat) :
    2 * shortfall A (odds m) b + m + missing A (4*b) ≤ 4 * missing A b := by
  have pos : 0 < m := by omega
  have a := missing_split A b even pos
  have c := missing_split A (2*b) even pos
  rw [← Nat.mul_assoc, show 2*2 = 4 by rfl] at c
  have h := odd_shortfall_le A free even coprime b
  have len := odds_length even pos
  omega

#print axioms even_shortfall

/-- The denominator of the improvement over two thirds. -/
def gapDen (m : Nat) : Nat := 3 * (3 + Nat.gcd 5 m + Nat.gcd 7 m) + 17

private theorem weight_bounds (m : Nat) :
    5 ≤ 3 + Nat.gcd 5 m + Nat.gcd 7 m ∧ 3 + Nat.gcd 5 m + Nat.gcd 7 m ≤ 15 := by
  have a := Nat.le_of_dvd (by decide : 0 < 5) (Nat.gcd_dvd_left 5 m)
  have b := Nat.le_of_dvd (by decide : 0 < 7) (Nat.gcd_dvd_left 7 m)
  have a' := Nat.gcd_pos_of_pos_left m (by decide : 0 < 5)
  have b' := Nat.gcd_pos_of_pos_left m (by decide : 0 < 7)
  omega

/-- Eliminate the middle count z by reserving four copies of the
    first inequality. The remaining w-4 copies use x ≤ z. -/
private theorem combine_counts (w m n x y z u v a b c s : Nat)
    (weight : 4 ≤ w) (len : 2*n = m) (count : x + s = m)
    (first : 3*y + m ≤ 6*x) (second : x ≤ z) (third : x ≤ u) (fourth : x ≤ v)
    (one : 2*a + m + z ≤ 4*x) (two : 2*b + m + u ≤ 4*y)
    (four : 2*c + m + v ≤ 4*z) (sum : n ≤ w*a + 2*b + c) :
    (3*w+17)*(3*s) + 3*m ≤ (3*w+17)*(2*m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le weight
  have extra := Nat.mul_le_mul_left k (show 2*a + m ≤ 3*x by omega)
  have scaled := congrArg (fun t => k*t) count
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm k 2, Nat.mul_left_comm k 3,
    Nat.mul_assoc 3 k] at sum extra scaled ⊢
  omega

/-- Low odd-residue density. It suffices that the original set is
    at least as dense as its pullbacks along multiplication by 4,8,16. -/
theorem low_odd_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (coprime : m % 3 ≠ 0)
    (low : (odds m).length ≤ 3 * oddMissing A 1)
    (d4 : missing A 1 ≤ missing A 4)
    (d8 : missing A 1 ≤ missing A 8)
    (d16 : missing A 1 ≤ missing A 16) :
    gapDen m * (3 * size A) + 3*m ≤ gapDen m * (2*m) := by
  have pos : 0 < m := by omega
  have len := odds_length even pos
  have split := missing_split A 1 even pos
  have first : 3 * missing A 2 + m ≤ 6 * missing A 1 := by
    rw [Nat.mul_one] at split
    omega
  have counts := weighted_shortfalls A free coprime (odds m)
    (odds_distinct m) (odds_layer even)
  exact combine_counts _ _ _ _ _ _ _ _ _ _ _ _
    (Nat.le_trans (by decide : 4 ≤ 5) (weight_bounds m).1) len (missing_one A)
    first d4 d8 d16 (even_shortfall A free even coprime 1)
    (even_shortfall A free even coprime 2) (even_shortfall A free even coprime 4) counts

#print axioms low_odd_density

/-! ## When the odd residues are dense

The two translate tests below follow arXiv:2611.23559v1,
Proposition 2 and Lemma 3. The final count only needs the pullbacks
along 2 and 4. In particular, there is no assumption that 4 divides m. -/

private theorem shift_odds (A : Fin m → Prop) [DecidablePred A]
    (even : m % 2 = 0) (a : Fin m) (ha : a.val % 2 = 0) :
    total (odds m) (fun x => miss A (x+a)) ≤ oddMissing A 1 := by
  have closed (x : Fin m) (hx : x ∈ odds m) : x+a ∈ odds m := by
    rw [odds_mem, parity_add even, Nat.add_mod, ha, (odds_mem x).mp hx]
  simpa only [oddMissing, one_multiple] using
    shift_total _ (odds_distinct m) a closed (miss A)

private theorem hit {A : Fin m → Prop} [DecidablePred A] {x : Fin m}
    (h : miss A x = 0) : A x := by
  unfold miss at h
  split at h
  · assumption
  · contradiction

/-- With more than two thirds of the odd residues, no even x and
    its double can both occur. Each omitted odd residue covers at
    most three starting points of a progression. -/
private theorem even_pair (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (a : Fin m) (ha : a.val % 2 = 0)
    (h : A a) (hh : A (a+a)) : (odds m).length ≤ 3 * oddMissing A 1 := by
  have point (z : Fin m) (_ : z ∈ odds m) :
      1 ≤ miss A z + miss A (z+a) + miss A (z+(a+a)) := by
    apply Nat.le_of_not_gt
    intro small
    have az : A z := hit (by omega)
    have za : A (z+a) := hit (by omega)
    have zaa : A (z+a+a) := by rw [add_assoc_fin]; exact hit (by omega)
    exact free z a a ⟨az,h,h,za,za,hh,zaa⟩
  have sum := cover (odds m) _ point
  rw [total_add, total_add] at sum
  have twice : (a+a).val % 2 = 0 := by rw [parity_add even, Nat.add_mod, ha]
  have h₁ := shift_odds A even a ha
  have h₂ := shift_odds A even (a+a) twice
  have h₀ : total (odds m) (miss A) = oddMissing A 1 := by
    simp only [oddMissing, one_multiple]
  omega

/-- With more than three quarters of the odd residues, the even
    part is sum-free. Use z, z+a, z+b, z+(a+b) for odd z. -/
private theorem even_triple (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (a b : Fin m) (ha : a.val % 2 = 0) (hb : b.val % 2 = 0)
    (u : A a) (v : A b) (w : A (a+b)) : (odds m).length ≤ 4 * oddMissing A 1 := by
  have point (z : Fin m) (_ : z ∈ odds m) :
      1 ≤ miss A z + miss A (z+a) + miss A (z+b) + miss A (z+(a+b)) := by
    apply Nat.le_of_not_gt
    intro small
    have az : A z := hit (by omega)
    have za : A (z+a) := hit (by omega)
    have zb : A (z+b) := hit (by omega)
    have zab : A (z+a+b) := by rw [add_assoc_fin]; exact hit (by omega)
    exact free z a b ⟨az,u,v,za,zb,w,zab⟩
  have sum := cover (odds m) _ point
  rw [total_add, total_add, total_add] at sum
  have both : (a+b).val % 2 = 0 := by rw [parity_add even, Nat.add_mod, ha, hb]
  have h₁ := shift_odds A even a ha
  have h₂ := shift_odds A even b hb
  have h₃ := shift_odds A even (a+b) both
  have h₀ : total (odds m) (miss A) = oddMissing A 1 := by
    simp only [oddMissing, one_multiple]
  omega

private theorem multiple_distrib (x y : Fin m) (b : Nat) :
    multiple (x+y) b = multiple x b + multiple y b := by
  apply Fin.ext
  change b * ((x.val + y.val) % m) % m = (b*x.val % m + b*y.val % m) % m
  rw [Nat.mul_comm b, Nat.mod_mul_mod, Nat.mul_comm (_ + _), Nat.mul_add, Nat.add_mod]

private theorem pair_bound (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (dense : 3 * oddMissing A 1 < (odds m).length) :
    m ≤ missing A 2 + missing A 4 := by
  have point (x : Fin m) (_ : x ∈ List.finRange m) :
      1 ≤ miss A (multiple x 2) + miss A (multiple x 4) := by
    apply Nat.le_of_not_gt
    intro h
    have a : A (multiple x 2) := hit (by omega)
    have b : A (multiple x 4) := hit (by omega)
    rw [show 4 = 2+2 by rfl, multiple_add] at b
    exact Nat.not_le_of_lt dense (even_pair A free even _ (parity_double even x) a b)
  have sum := cover _ _ point
  rw [List.length_finRange, total_add] at sum
  exact sum

private theorem four_even (even : m % 2 = 0) (x : Fin m) : (multiple x 4).val % 2 = 0 := by
  rw [show 4 = 2*2 by rfl, ← multiple_mul]
  exact parity_double even _

private theorem sum_free_bound (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (dense : 4 * oddMissing A 1 < (odds m).length) :
    m ≤ 2 * missing A 4 := by
  let v (x : Fin m) := miss A (multiple x 4)
  by_cases h : ∃ a : Fin m, A (multiple a 4)
  · obtain ⟨a,ha⟩ := h
    have point (x : Fin m) (_ : x ∈ List.finRange m) : 1 ≤ v x + v (x+a) := by
      apply Nat.le_of_not_gt
      intro small
      unfold v at small
      have hx : A (multiple x 4) := hit (by omega)
      have both : A (multiple (x+a) 4) := hit (by omega)
      rw [multiple_distrib] at both
      exact Nat.not_le_of_lt dense (even_triple A free even _ _
        (four_even even x) (four_even even a) hx ha both)
    have sum := cover _ _ point
    rw [List.length_finRange, total_add] at sum
    have moved := shift_total _ (all_distinct m) a (fun _ _ => all_mem _) v
    change m ≤ 2 * total (List.finRange m) v
    omega
  · have point (x : Fin m) (_ : x ∈ List.finRange m) : 1 ≤ v x := by
      unfold v miss
      split
      · exact (h ⟨x, by assumption⟩).elim
      · exact Nat.le_refl _
    have sum := cover _ _ point
    rw [List.length_finRange] at sum
    change m ≤ 2 * total (List.finRange m) v
    omega

/-- The high-density conclusion of Proposition 2 in arXiv:2611.23559v1, using only whole-group
    counts. More than two thirds of the odd residues belong to A. -/
theorem high_odd_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (coprime : m % 3 ≠ 0)
    (dense : 3 * oddMissing A 1 < (odds m).length) :
    8 * size A ≤ 5 * m := by
  have pos : 0 < m := by omega
  have len := odds_length even pos
  have count := missing_one A
  have split : 2 * oddMissing A 1 + missing A 2 = 2 * missing A 1 :=
    missing_split A 1 even pos
  have one : 2 * shortfall A (odds m) 1 + m + missing A 4 ≤ 4 * missing A 1 :=
    even_shortfall A free even coprime 1
  by_cases very : 4 * oddMissing A 1 < (odds m).length
  · have h := sum_free_bound A free even very
    omega
  · have h := pair_bound A free even dense
    omega

#print axioms high_odd_density

/-! ## Removing the density comparisons

The pullback by b lives in the same group, so even a noninjective
multiplier leaves the order and all the gcd weights unchanged.
A denser pullback has strictly fewer missing residues. -/

private def pull (A : Fin m → Prop) (b : Nat) (x : Fin m) : Prop :=
  A (multiple x b)

private instance pullDecidable (A : Fin m → Prop) [DecidablePred A] (b : Nat) :
    DecidablePred (pull A b) := fun x => inferInstanceAs (Decidable (A (multiple x b)))

private theorem pull_free (A : Fin m → Prop) (free : NoCube A) (b : Nat) :
    NoCube (pull A b) := by
  intro x y z
  unfold pull
  simp only [multiple_distrib]
  exact free _ _ _

private theorem pull_count (A : Fin m → Prop) [DecidablePred A] (b : Nat) :
    missing A b + size (pull A b) = m := by
  exact miss_count (pull A b)

private theorem weaken_gap {s m a b : Nat} (positive : 0 < a) (le : a ≤ b)
    (bound : a*(3*s) + 3*m ≤ a*(2*m)) : b*(3*s) + 3*m ≤ b*(2*m) := by
  have basic := Nat.le_of_mul_le_mul_left (show a*(3*s) ≤ a*(2*m) by omega) positive
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have extra := Nat.mul_le_mul_left k basic
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- The full even-order bound. The induction runs on the size of the
    complement and never assumes an averaging inequality. -/
theorem even_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (even : m % 2 = 0) (coprime : m % 3 ≠ 0) :
    gapDen m * (3 * size A) + 3*m ≤ gapDen m * (2*m) := by
  suffices step : ∀ n : Nat, ∀ (B : Fin m → Prop) [DecidablePred B],
      NoCube B → missing B 1 = n →
      gapDen m * (3 * size B) + 3*m ≤ gapDen m * (2*m) from
    step _ A free rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B inst hB count
    by_cases low : (odds m).length ≤ 3 * oddMissing B 1
    · apply Nat.le_of_not_gt
      intro bad
      have compare (b : Nat) : missing B 1 ≤ missing B b := by
        apply Nat.le_of_not_gt
        intro fewer
        have before := missing_one B
        have after := pull_count B b
        have eq : missing (pull B b) 1 = missing B b := by
          have current := missing_one (pull B b)
          omega
        have win := ih (missing B b) (by omega) (pull B b) (pull_free B hB b) eq
        have larger := Nat.mul_le_mul_left (gapDen m)
          (show 3 * size B ≤ 3 * size (pull B b) by omega)
        omega
      exact Nat.not_le_of_lt bad (low_odd_density B hB even coprime low
        (compare 4) (compare 8) (compare 16))
    · have strong := high_odd_density B hB even coprime (by omega)
      have weights := weight_bounds m
      exact weaken_gap (by decide : 0 < 24) (by unfold gapDen; omega) (by omega)

#print axioms even_density

/-- C3. For every cyclic group of order m not divisible by 3 and every
    cube-free subset A, the density is at most 2/3 - 1/d, where
    d = 3 * (3 + gcd(5,m) + gcd(7,m)) + 17. The condition on m implies
    it is positive. Multiplication clears all denominators. -/
theorem cyclic_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m % 3 ≠ 0) :
    gapDen m * (3 * size A) + 3*m ≤ gapDen m * (2*m) := by
  by_cases even : m % 2 = 0
  · exact even_density A free even coprime
  · let k := 6 + Nat.gcd 5 m + Nat.gcd 7 m
    have odd : k * (3 * size A) + m ≤ k * (2*m) :=
      odd_density A free (by omega) coprime
    apply weaken_gap (show 0 < 3*k by unfold k; omega) (by unfold gapDen k; omega)
    rw [Nat.mul_assoc, Nat.mul_assoc 3 k]
    omega

#print axioms cyclic_density

/-- Uniform bound 2/3 - 1/62, for all eligible orders. -/
theorem uniform_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m % 3 ≠ 0) : 186 * size A ≤ 121 * m := by
  have weights := weight_bounds m
  have h := weaken_gap (show 0 < gapDen m by unfold gapDen; omega)
    (show gapDen m ≤ 62 by unfold gapDen; omega) (cyclic_density A free coprime)
  omega

#print axioms uniform_density

/-- If neither 5 nor 7 divides m the gap is at least 1/32.
    This includes powers of two. -/
theorem coprime_density (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m % 3 ≠ 0) (units : Nat.gcd m 35 = 1) :
    96 * size A ≤ 61 * m := by
  have unit (b : Nat) (hb : b ∣ 35) : Nat.gcd b m = 1 := by
    have d := Nat.dvd_gcd (Nat.gcd_dvd_right b m)
      (Nat.dvd_trans (Nat.gcd_dvd_left b m) hb)
    rw [units] at d
    exact Nat.eq_one_of_dvd_one d
  have den : gapDen m = 32 := by
    unfold gapDen
    rw [unit 5 (by decide), unit 7 (by decide)]
  have h := cyclic_density A free coprime
  rw [den] at h
  omega

#print axioms coprime_density

/-! ## From many pairs to a large sum-free set

If both p and 2p belong to A, then no translate of 0,p,2p lies
inside A. In a run of seven positions this forces at most four
hits unless both endpoints occur. All positions count with
multiplicity even if the step has small order. -/

section Sharp

private theorem commute (x y : Fin m) : x+y = y+x := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Nat.add_comm]

local instance : Std.Associative ((· + ·) : Fin m → Fin m → Fin m) := ⟨add_assoc_fin⟩
local instance : Std.Commutative ((· + ·) : Fin m → Fin m → Fin m) := ⟨commute⟩

private def opp (x : Fin m) : Fin m :=
  ⟨(m-x.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

private theorem cancel_opp [NeZero m] (x : Fin m) : x+opp x = 0 := by
  apply Fin.ext
  change (x.val+(m-x.val)%m)%m = 0
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]

private theorem unshift [NeZero m] (x y : Fin m) : x + y + opp y = x := by
  rw [add_assoc_fin, cancel_opp, Fin.add_zero]

private def mass (v : Fin m → Nat) := total (List.finRange m) v

private theorem mass_plus (f g : Fin m → Nat) :
    mass (fun x => f x + g x) = mass f + mass g := total_add _ _ _

private theorem mass_shift [NeZero m] (a : Fin m) (v : Fin m → Nat) :
    mass (fun x => v (x+a)) = mass v := by
  have le (b : Fin m) (w : Fin m → Nat) : mass (fun x => w (x+b)) ≤ mass w :=
    shift_total _ (all_distinct m) b (fun _ _ => all_mem _) w
  apply Nat.le_antisymm (le a v)
  have h := le (opp a) (fun x => v (x+a))
  simpa only [add_assoc_fin, commute (opp a) a, cancel_opp, Fin.add_zero] using h

private theorem mass_const (k : Nat) : mass (fun _ : Fin m => k) = k*m := by
  have h (l : List (Fin m)) : total l (fun _ => k) = k*l.length := by
    induction l with
    | nil => simp [total]
    | cons x l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
      omega
  exact (h _).trans (by rw [List.length_finRange])

private theorem mass_le {f g : Fin m → Nat} (h : ∀ x, f x ≤ g x) : mass f ≤ mass g := by
  suffices ∀ l : List (Fin m), total l f ≤ total l g from this _
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x) ih

private theorem mass_mult (b : Nat) (v : Fin m → Nat) :
    mass (fun x => v (multiple x b)) ≤ Nat.gcd b m * mass v :=
  multiplier_bound b v _ (all_distinct m) (fun _ _ => all_mem _)

private def mark (S : Fin m → Prop) [DecidablePred S] (x : Fin m) := if S x then 1 else 0

private theorem indicator (S : Fin m → Prop) [DecidablePred S] (x : Fin m) :
    mark S x + miss S x = 1 := by unfold mark miss; split <;> rfl

private theorem mark_size (S : Fin m → Prop) [DecidablePred S] :
    mass (mark S) = size S := by
  have one := mass_plus (mark S) (miss S)
  simp only [indicator, mass_const] at one
  have h : mass (miss S) + size S = m := miss_count S
  omega

private theorem twiceF (x : Fin m) : multiple x 2 = x+x := by
  rw [show 2 = 1+1 by rfl, multiple_add, one_multiple]

private theorem thriceF (x : Fin m) : multiple x 3 = x+x+x := by
  rw [show 3 = 2+1 by rfl, multiple_add, twiceF, one_multiple]

private theorem sixF (x : Fin m) : multiple x 6 = x+x+x+x+x+x := by
  rw [show 6 = 3+3 by rfl, multiple_add, thriceF]
  ac_rfl

private def pairs (A : Fin m → Prop) (x : Fin m) := A x ∧ A (x+x)

private instance pair_dec (A : Fin m → Prop) [DecidablePred A] : DecidablePred (pairs A) :=
  fun x => inferInstanceAs (Decidable (A x ∧ A (x+x)))

private theorem pair_slack (A : Fin m → Prop) [DecidablePred A]
    (dense : 5*m < 8*size A)
    (low : m % 2 = 0 → (odds m).length ≤ 3*oddMissing A 1) :
    24*(mass (miss A) + missing A 2) + 5*m < 24*m := by
  have basic : mass (miss A) + size A = m := miss_count A
  by_cases even : m%2 = 0
  · have pos : 0 < m := by omega
    have h : 2 * oddMissing A 1 + missing A 2 = 2 * missing A 1 := missing_split A 1 even pos
    have l := odds_length even pos
    have q := low even
    have r := missing_one A
    omega
  · have g : Nat.gcd 2 m = 1 := by rw [Nat.gcd_rec, show m%2=1 by omega]; decide
    have h : missing A 2 ≤ mass (miss A) := by
      simpa only [g, Nat.one_mul] using mass_mult 2 (miss A)
    omega

private theorem many_pairs (A : Fin m → Prop) [DecidablePred A]
    (dense : 5*m < 8*size A)
    (low : m % 2 = 0 → (odds m).length ≤ 3*oddMissing A 1) :
    5*m < 24*size (pairs A) := by
  have point (x : Fin m) : 1 ≤ mark (pairs A) x + miss A x + miss A (multiple x 2) := by
    rw [twiceF]
    by_cases h : A x <;> by_cases k : A (x+x) <;> simp [mark, pairs, miss, h, k]
  have count := mass_le point
  rw [mass_const, mass_plus, mass_plus, mark_size] at count
  change 1*m ≤ size (pairs A) + mass (miss A) + missing A 2 at count
  have h := pair_slack A dense low
  omega

/-- If A has density above 5/8 but contains at most two thirds
    of the odd residues when m is even, some p, 2p and 6p all lie in A.
    Otherwise tripling injects every pair of hits into a pair of misses. -/
theorem six_witness (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m%3 ≠ 0) (dense : 5*m < 8*size A)
    (low : m%2 = 0 → (odds m).length ≤ 3*oddMissing A 1) :
    ∃ p, A p ∧ A (p+p) ∧ A (multiple p 6) := by
  apply Classical.byContradiction
  intro no
  let q (x : Fin m) := if ¬ A x ∧ ¬ A (x+x) then 1 else 0
  have maps (x : Fin m) : mark (pairs A) x ≤ q (multiple x 3) := by
    unfold mark q
    split
    · next h =>
      have h3 : ¬ A (multiple x 3) := by
        rw [thriceF]
        exact fun hh => free x x x ⟨h.1,h.1,h.1,h.2,h.2,h.2,hh⟩
      have h6 : ¬ A (multiple x 3 + multiple x 3) := by
        rw [← multiple_add]
        exact fun hh => no ⟨x,h.1,h.2,hh⟩
      rw [if_pos ⟨h3,h6⟩]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have h := mass_le maps
  have u := mass_mult 3 q
  rw [three_unit coprime, Nat.one_mul] at u
  have identity (x : Fin m) :
      1 + q x = mark (pairs A) x + miss A x + miss A (multiple x 2) := by
    rw [twiceF]
    by_cases a : A x <;> by_cases b : A (x+x) <;> simp [q, mark, pairs, miss, a, b]
  have eq := congrArg mass (funext identity)
  rw [mass_plus, mass_const, mass_plus, mass_plus] at eq
  have step : m ≤ mass (miss A) + missing A 2 := by
    change m ≤ mass (miss A) + mass (fun x => miss A (multiple x 2))
    omega
  have bound := pair_slack A dense low
  omega

#print axioms six_witness

def link (A : Fin m → Prop) (a x : Fin m) := A x ∧ A (x+a)

instance link_dec (A : Fin m → Prop) [DecidablePred A] (a : Fin m) :
    DecidablePred (link A a) := fun x => inferInstanceAs (Decidable (A x ∧ A (x+a)))

def SumFree (S : Fin m → Prop) : Prop :=
  ∀ x y, S x → S y → S (x+y) → False

private theorem link_free (A : Fin m → Prop) (free : NoCube A) (a : Fin m) (ha : A a) :
    SumFree (link A a) := by
  intro x y h k l
  exact free x y a ⟨h.1,k.1,ha,l.1,h.2,k.2,l.2⟩

/-- If p and 2p occur then the overlap of A with its translate
    by 6p has size at least 7|A| − 4m. -/
theorem seven_positions (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (p : Fin m) (hp : A p) (hh : A (p+p)) :
    7*size A ≤ 4*m + size (link A (multiple p 6)) := by
  letI : NeZero m := ⟨by have := p.isLt; omega⟩
  have three (y : Fin m) : mark A y + mark A (y+p) + mark A (y+p+p) ≤ 2 := by
    have h (a : A y) (b : A (y+p)) (c : A (y+p+p)) : False :=
      free y p p ⟨a,hp,hp,b,b,hh,c⟩
    unfold mark
    split <;> split <;> split <;> first | decide | exact (h (by assumption) (by assumption) (by assumption)).elim
  let S := link A (multiple p 6)
  have point (y : Fin m) :
      mark A y + mark A (y+p) + mark A (y+(p+p)) + mark A (y+(p+p+p)) +
      mark A (y+(p+p+p+p)) + mark A (y+(p+p+p+p+p)) + mark A (y+multiple p 6) ≤
        4 + mark S y := by
    have h0 := three y
    have h1 := three (y+p)
    have h3 := three (y+p+p+p)
    have h4 := three (y+p+p+p+p)
    have ends : mark A y + mark A (y+multiple p 6) ≤ 1 + mark S y := by
      by_cases a : A y <;> by_cases b : A (y+multiple p 6) <;> simp [S, link, mark, a,b]
    simp only [sixF, ← add_assoc_fin] at *
    omega
  have sum := mass_le point
  simp only [mass_plus, mass_const, mass_shift, mark_size] at sum
  change 7*size A ≤ 4*m + size S
  omega

#print axioms seven_positions

/-! ## Five steps in a large sum-free set

For a sum-free S, let C consist of the shifts taking S off itself.
Then S ⊆ C. If |S| > 3m/8, three pairwise disjoint translates are
impossible, so C too is sum-free. A closed walk of five steps in C
can visit S at most twice. Swapping its first two steps changes
only one vertex. The next counting argument shows the two steps
must induce identical translations of C. -/

private def apart (S : Fin m → Prop) (a : Fin m) : Prop :=
  ∀ x, S x → S (x+a) → False

private theorem apart_neg [NeZero m] {S : Fin m → Prop} {a : Fin m}
    (h : apart S a) : apart S (opp a) := by
  intro x u v
  apply h (x+opp a) v
  rwa [add_assoc_fin, commute (opp a) a, cancel_opp, Fin.add_zero]

private theorem near {S : Fin m → Prop} {a : Fin m} (h : ¬ apart S a) :
    ∃ x, S x ∧ S (x+a) := by
  apply Classical.byContradiction
  exact fun bad => h fun x u v => bad ⟨x,u,v⟩

private theorem subset_apart {S : Fin m → Prop} (sf : SumFree S)
    {a : Fin m} (ha : S a) : apart S a := fun x hx => sf x a hx ha

private theorem edge {S : Fin m → Prop} [DecidablePred S] {a : Fin m}
    (h : apart S a) (x : Fin m) : mark S x + mark S (x+a) ≤ 1 := by
  unfold mark
  split <;> split <;> first | decide | exact (h x (by assumption) (by assumption)).elim

private theorem apart_free [NeZero m] (S : Fin m → Prop) [DecidablePred S]
    (big : 3*m < 8*size S) : SumFree (apart S) := by
  intro a b ha hb hab
  have point (x : Fin m) : mark S x + mark S (x+a) + mark S (x+(a+b)) ≤ 1 := by
    have e := edge ha x
    have f := edge hb (x+a)
    rw [add_assoc_fin] at f
    have g := edge hab x
    omega
  have h := mass_le point
  simp only [mass_plus, mass_shift, mass_const, mark_size] at h
  omega

private def Same (C : Fin m → Prop) (a b : Fin m) : Prop :=
  ∀ y, C (y+a) ↔ C (y+b)

private theorem Same.refl (C : Fin m → Prop) (x : Fin m) : Same C x x :=
  fun _ => Iff.rfl

private theorem Same.symm {C : Fin m → Prop} {a b : Fin m} (h : Same C a b) :
    Same C b a := fun y => (h y).symm

private theorem Same.trans {C : Fin m → Prop} {a b c : Fin m}
    (h : Same C a b) (k : Same C b c) : Same C a c := fun y => (h y).trans (k y)

private theorem Same.add {C : Fin m → Prop} {a b c d : Fin m}
    (h : Same C a b) (k : Same C c d) : Same C (a+c) (b+d) := by
  intro y
  rw [show y+(a+c)=y+c+a by ac_rfl, h (y+c), show y+c+b=y+b+c by ac_rfl,
      k (y+b), add_assoc_fin]

private theorem Same.cancel [NeZero m] {C : Fin m → Prop} {a b c : Fin m}
    (h : Same C (a+c) (b+c)) : Same C a b := by
  intro y
  have e := h (y+opp c)
  rw [show y+opp c+(a+c)=y+a+c+opp c by ac_rfl, unshift,
      show y+opp c+(b+c)=y+b+c+opp c by ac_rfl, unshift] at e
  exact e

private theorem Same.mem [NeZero m] {C : Fin m → Prop} {a b : Fin m}
    (h : Same C a b) : C a ↔ C b := by
  simpa only [Fin.zero_add] using h 0

private theorem Same.inverse [NeZero m] {C : Fin m → Prop} {a b : Fin m}
    (h : Same C a b) : Same C (opp a) (opp b) := by
  have e := h.symm.add (Same.refl C (opp a+opp b))
  rw [show b+(opp a+opp b)=opp a+(b+opp b) by ac_rfl, cancel_opp,
      show a+(opp a+opp b)=opp b+(a+opp a) by ac_rfl, cancel_opp,
      Fin.add_zero, Fin.add_zero] at e
  exact e

private theorem five_count {S : Fin m → Prop} [DecidablePred S] {a b c d : Fin m}
    (ha : apart S a) (hb : apart S b) (hc : apart S c) (hd : apart S d)
    (last : apart S (a+b+c+d)) (x : Fin m) :
    mark S x + mark S (x+a) + mark S (x+(a+b)) +
      mark S (x+(a+b+c)) + mark S (x+(a+b+c+d)) ≤ 2 := by
  have e := edge ha x
  have f := edge hb (x+a)
  have g := edge hc (x+(a+b))
  have i := edge hd (x+(a+b+c))
  have j := edge last x
  simp only [add_assoc_fin] at *
  omega

private theorem swap_one [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S) {a b c d : Fin m}
    (ha : apart S a) (hb : apart S b) (hc : apart S c) (hd : apart S d)
    (last : apart S (a+b+c+d)) (z : Fin m) (hz : apart S (z+a)) :
    apart S (z+b) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,hu,hv⟩ := near bad
  let v := u+(z+b)
  -- u and v lie in S. The two disjointness tests below use sum-freeness
  -- of S, which is supplied explicitly.
  have hv' : S v := hv
  have point (y : Fin m) :
      mark S (y+u) + mark S (y+(u+a)) + mark S (y+(u+b)) +
      mark S (y+(u+(a+b))) + mark S (y+(u+(a+b+c))) +
      mark S (y+(u+(a+b+c+d))) + mark S (y+a) + mark S (y+(a+v)) ≤ 3 := by
    have first := five_count ha hb hc hd last (y+u)
    have second := five_count hb ha hc hd (by rwa [commute b a]) (y+u)
    rw [commute b a] at second
    have r := edge hz (y+(u+b))
    rw [show y+(u+b)+(z+a) = y+(a+v) by unfold v; ac_rfl] at r
    have f := edge (subset_apart sf hu) (y+a)
    rw [show y+a+u = y+(u+a) by ac_rfl] at f
    have g := edge (subset_apart sf hv') (y+a)
    simp only [add_assoc_fin] at first second f g r ⊢
    omega
  have h := mass_le point
  simp only [mass_plus, mass_const, mass_shift, mark_size] at h
  omega

private theorem swap_steps [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S) {a b c d : Fin m}
    (ha : apart S a) (hb : apart S b) (hc : apart S c) (hd : apart S d)
    (last : apart S (a+b+c+d)) : Same (apart S) a b := by
  intro z
  exact ⟨swap_one sf big ha hb hc hd last z,
    swap_one sf big hb ha hc hd (by rwa [commute b a]) z⟩

private theorem swap_closed [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S) {a b c d e : Fin m}
    (ha : apart S a) (hb : apart S b) (hc : apart S c) (hd : apart S d)
    (he : apart S e) (closed : Same (apart S) (a+b+c+d+e) 0) :
    Same (apart S) a b := by
  apply swap_steps sf big ha hb hc hd
  have h := closed.add (Same.refl _ (opp e))
  rw [unshift, Fin.zero_add] at h
  exact h.mem.mpr (apart_neg he)

private def five (c : Fin m) := c+c+c+c+c

private theorem period_five [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S)
    {c x : Fin m} (hc : apart S c) (dbl : c = x+x) :
    Same (apart S) (five c) 0 := by
  have nx : ¬ apart S x := fun hx => apart_free S big x x hx hx (dbl ▸ hc)
  obtain ⟨u,hu,hv⟩ := near nx
  let v := opp (u+x)
  have a := subset_apart sf hu
  have b : apart S v := apart_neg (subset_apart sf hv)
  have walk : c+u+u+v+v = 0 := by
    rw [dbl, show x+x+u+u+v+v=(u+x+v)+(u+x+v) by ac_rfl]
    unfold v
    rw [cancel_opp, Fin.add_zero]
  have close : Same (apart S) (c+u+u+v+v) 0 := by rw [walk]; exact Same.refl _ _
  have ca := swap_closed sf big hc a a b b close
  have cb := swap_closed sf big hc b a a b
    (by rw [show c+v+u+u+v=c+u+u+v+v by ac_rfl]; exact close)
  exact (((((Same.refl _ c).add ca).add ca).add cb).add cb).trans close

private theorem directions [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S)
    {c : Fin m} (hc : apart S c) (per : Same (apart S) (five c) 0)
    {d : Fin m} (hd : apart S d) :
    Same (apart S) d c ∨ Same (apart S) d (opp c) := by
  by_cases h : apart S (d+c+c)
  · right
    have close : Same (apart S) (opp d+c+(d+c+c)+c+c) 0 := by
      rw [show opp d+c+(d+c+c)+c+c = five c + (d+opp d) by unfold five; ac_rfl,
          cancel_opp, Fin.add_zero]
      exact per
    have eq := (swap_closed sf big (apart_neg hd) hc h hc hc close).inverse
    have inv : opp (opp d) = d := by
      apply shift_inj (opp d)
      rw [commute (opp (opp d)), cancel_opp, cancel_opp]
    rwa [inv] at eq
  · left
    obtain ⟨u,hu,hv⟩ := near h
    apply swap_closed sf big hd hc hc (subset_apart sf hu) (apart_neg (subset_apart sf hv))
    rw [commute (d+c+c) u, cancel_opp]
    exact Same.refl _ _

private theorem five_bound [NeZero m] (C : Fin m → Prop) [DecidablePred C] (sf : SumFree C)
    {c : Fin m} (hc : C c) (per : Same C (five c) 0) : 5*size C ≤ 2*m := by
  have tail : apart C (c+c+c+c) := by
    have h := per.add (Same.refl _ (opp c))
    unfold five at h
    rw [unshift, Fin.zero_add] at h
    intro y hy h'
    exact apart_neg (subset_apart sf hc) y hy ((h y).mp h')
  have step := subset_apart sf hc
  have sum := mass_le (five_count step step step step tail)
  simp only [mass_plus, mass_shift, mass_const, mark_size] at sum
  omega

private theorem five_inv [NeZero m] {C : Fin m → Prop} {c : Fin m}
    (h : Same C (five c) 0) : Same C (five (opp c)) 0 := by
  have k := h.add (Same.refl _ (five (opp c)))
  rw [show five c+five (opp c) = five (c+opp c) by unfold five; ac_rfl,
      cancel_opp, Fin.zero_add] at k
  simpa only [five, Fin.add_zero] using k.symm

private theorem after_five [NeZero m] {S : Fin m → Prop} {x : Fin m}
    (hx : apart S x) (per : Same (apart S) (five x) 0) :
    apart S (multiple x 4) ∧ apart S (multiple x 6) := by
  have l := per.add (Same.refl _ (opp x))
  have r := per.add (Same.refl _ x)
  unfold five at l r
  rw [unshift, Fin.zero_add] at l
  rw [Fin.zero_add] at r
  rw [show 4 = 3+1 by rfl, multiple_add, thriceF, one_multiple, sixF]
  exact ⟨l.mem.mpr (apart_neg hx), r.mem.mpr hx⟩

private theorem same_five {C : Fin m → Prop} {x y : Fin m} (h : Same C x y) :
    Same C (five x) (five y) := (((h.add h).add h).add h).add h

private theorem from_double [NeZero m] {S : Fin m → Prop} {c x : Fin m}
    (hc : apart S c) (per : Same (apart S) (five c) 0)
    (h : Same (apart S) x (c+c)) : apart S (multiple x 3) := by
  have step := (h.add h).add h
  rw [thriceF]
  apply step.mem.mpr
  rw [show c+c+(c+c)+(c+c) = multiple c 6 by rw [sixF]; ac_rfl]
  exact (after_five hc per).2

private theorem classify [NeZero m] {S : Fin m → Prop} [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S)
    {c : Fin m} (hc : apart S c) (per : Same (apart S) (five c) 0)
    (x : Fin m) :
    Same (apart S) x 0 ∨ apart S (multiple x 3) ∨
    (apart S (multiple x 4) ∧ apart S (multiple x 6)) := by
  have dir := @directions m _ S _ sf big c hc per
  by_cases hx : apart S x
  · right; right
    apply after_five hx
    rcases dir hx with p|p
    · exact (same_five p).trans per
    · exact (same_five p).trans (five_inv per)
  obtain ⟨u,hu,hv⟩ := near hx
  have equal (h : Same (apart S) (u+x) u) : Same (apart S) x 0 := by
    apply Same.cancel (c := u)
    rwa [commute x u, Fin.zero_add]
  rcases dir (subset_apart sf hu) with a|a <;> rcases dir (subset_apart sf hv) with b|b
  · exact .inl (equal (b.trans a.symm))
  · right; left
    apply from_double (apart_neg hc) (five_inv per)
    have e := (Same.refl _ x).add a
    rw [commute x u] at e
    have t := (e.symm.trans b).add (Same.refl _ (opp c))
    rwa [unshift] at t
  · right; left
    apply from_double hc per
    have e := (Same.refl _ x).add a
    rw [commute x u] at e
    have t := (e.symm.trans b).add (Same.refl _ c)
    rwa [add_assoc_fin x, commute (opp c) c, cancel_opp, Fin.add_zero] at t
  · exact .inl (equal (b.trans a.symm))

/-- A sum-free set of density above 3/8 containing a double
    lies in a set C of density at most 2/5. Every x is a period of C,
    has 3x in C or has both 4x and 6x in C. The argument uses
    the five-step count above, without any classification theorem. -/
theorem large_sum_free (S : Fin m → Prop) [DecidablePred S]
    (sf : SumFree S) (big : 3*m < 8*size S) (dbl : ∃ y, S (y+y)) :
    ∃ (C : Fin m → Prop) (dec : DecidablePred C),
      (∀ x, S x → C x) ∧ 5 * @size m C dec ≤ 2*m ∧
      ∀ x, (∀ y, C y → C (y+x)) ∨ C (multiple x 3) ∨
        (C (multiple x 4) ∧ C (multiple x 6)) := by
  classical
  obtain ⟨y,hy⟩ := dbl
  letI : NeZero m := ⟨by have := y.isLt; omega⟩
  have hc := subset_apart sf hy
  have per := period_five sf big hc (x := y) rfl
  refine ⟨apart S, inferInstance, fun _ h => subset_apart sf h,
    five_bound _ (apart_free S big) hc per, ?_⟩
  intro x
  rcases classify sf big hc per x with e|h
  · left
    exact fun z hz => (e z).mpr (by rwa [Fin.add_zero])
  · exact .inr h

#print axioms large_sum_free

/-! ## Excluding the large link

The exceptional class of density 2/5 cannot invalidate the bound.
At most m/40 elements of C can be missing from A. Every pair of
hits must use a missing element of C at one of 3x, 4x and 6x. -/

private theorem double_in_large (A S : Fin m → Prop) [DecidablePred A] [DecidablePred S]
    (sub : ∀ x, S x → A x) (big : 3*m < 8*size S)
    (low : m%2 = 0 → (odds m).length ≤ 3*oddMissing A 1) :
    ∃ y, S (y+y) := by
  apply Classical.byContradiction
  intro bad
  have need (x : Fin m) (h : S x) : m%2=0 ∧ x.val%2=1 := by
    have hx := x.isLt
    have ev (z : Nat) (small : z < m) (eq : (z+z)%m = x.val) : False := by
      let y : Fin m := ⟨z,small⟩
      have id : y+y = x := Fin.ext eq
      exact bad ⟨y, id.symm ▸ h⟩
    by_cases p : x.val%2 = 0
    · exact (ev (x.val/2) (by omega) (by rw [show x.val/2+x.val/2=x.val by omega,
        Nat.mod_eq_of_lt hx])).elim
    by_cases even : m%2 = 0
    · exact ⟨even, by omega⟩
    · apply (ev ((x.val+m)/2) (by omega) _).elim
      rw [show (x.val+m)/2+(x.val+m)/2=x.val+m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have nonempty : ∃ x, S x := by
    apply Classical.byContradiction
    intro empty
    have zero (x : Fin m) : mark S x = 0 := if_neg (fun hx => empty ⟨x,hx⟩)
    have eq := congrArg mass (funext zero)
    rw [mark_size, mass_const] at eq
    omega
  obtain ⟨x,hx⟩ := nonempty
  have even := (need x hx).1
  have len := odds_length even (by have := x.isLt; omega)
  have few := low even
  have odd_only (l : List (Fin m)) :
      total l (mark S) + total (l.filter fun y => decide (y.val%2=1)) (miss A) ≤
        (l.filter fun y => decide (y.val%2=1)).length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
      have rule := need a
      have inc := sub a
      by_cases h : S a
      · have p := (rule h).2
        have q := inc h
        simp only [total, List.filter_cons, p, decide_true, if_true, List.length_cons,
          List.map_cons, List.sum_cons, mark, miss, h, q] at ih ⊢
        omega
      · have small := miss_small A a
        simp only [total, List.filter_cons, List.map_cons, List.sum_cons, mark, h, if_false] at ih ⊢
        split <;> (try simp only [List.map_cons, List.sum_cons, List.length_cons]) <;> omega
  have count : mass (mark S) + total (odds m) (miss A) ≤ (odds m).length :=
    odd_only (List.finRange m)
  rw [mark_size] at count
  simp only [oddMissing, one_multiple] at few
  change (odds m).length ≤ 3*total (odds m) (miss A) at few
  omega

private theorem pair_forbidden (A : Fin m → Prop) (free : NoCube A)
    (x : Fin m) (h : pairs A x) : ¬ A (multiple x 3) := by
  rw [thriceF]
  exact fun hz => free x x x ⟨h.1,h.1,h.1,h.2,h.2,h.2,hz⟩

private theorem exclude_large_link (A S : Fin m → Prop) [DecidablePred A] [DecidablePred S]
    (free : NoCube A) (coprime : m%3 ≠ 0)
    (dense : 5*m < 8*size A)
    (low : m%2 = 0 → (odds m).length ≤ 3*oddMissing A 1)
    (sub : ∀ x, S x → A x) (sf : SumFree S) (big : 3*m < 8*size S) :
    False := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨C,dec,inc,small,types⟩ := large_sum_free S sf big (double_in_large A S sub big low)
  let u (y : Fin m) := if C y ∧ ¬ A y then 1 else 0
  have fewer (y : Fin m) : mark S y + u y ≤ mark C y := by
    by_cases h : S y
    · simp [mark, u, h, sub y h, inc y h]
    · by_cases k : C y <;> by_cases l : A y <;> simp [mark, u, h,k,l]
  have holes := mass_le fewer
  rw [mass_plus, mark_size, mark_size] at holes
  have tiny : 40*mass u < m := by omega
  have not_period (x : Fin m) (pair : pairs A x) (period : ∀ y, C y → C (y+x)) :
      False := by
    have point (y : Fin m) : mark S y ≤ u (y+x) + u (y+(x+x)) := by
      by_cases h : S y
      · have k := period y (inc y h)
        have l := period (y+x) k
        rw [add_assoc_fin] at l
        have deny (a : A (y+x)) (b : A (y+(x+x))) : False :=
          free y x x ⟨sub y h,pair.1,pair.1,a,a,pair.2,by rwa [add_assoc_fin]⟩
        by_cases a : A (y+x)
        · have b : ¬ A (y+(x+x)) := deny a
          simp [u,mark,h,k,l,a,b]
        · have yes : u (y+x) = 1 := if_pos ⟨k,a⟩
          rw [yes, show mark S y = 1 from if_pos h]
          omega
      · simp [mark,h]
    have bound := mass_le point
    rw [mark_size, mass_plus, mass_shift, mass_shift] at bound
    omega
  have charge (x : Fin m) :
      mark (pairs A) x ≤ u (multiple x 3) + u (multiple x 4) + u (multiple x 6) := by
    by_cases h : pairs A x
    · rw [show mark (pairs A) x = 1 from if_pos h]
      rcases types x with p|c|⟨d,e⟩
      · exact (not_period x h p).elim
      · rw [show u (multiple x 3) = 1 from if_pos ⟨c,pair_forbidden A free x h⟩]
        omega
      · by_cases h4 : A (multiple x 4)
        · have h2 : pairs A (x+x) := by
            refine ⟨h.2, ?_⟩
            rwa [show 4=2+2 by rfl, multiple_add, twiceF] at h4
          have h6 := pair_forbidden A free _ h2
          rw [← twiceF, multiple_mul] at h6
          rw [show u (multiple x 6) = 1 from if_pos ⟨e,h6⟩]
          omega
        · rw [show u (multiple x 4) = 1 from if_pos ⟨d,h4⟩]
          omega
    · rw [show mark (pairs A) x = 0 from if_neg h]
      exact Nat.zero_le _
  have paid := mass_le charge
  rw [mark_size, mass_plus, mass_plus] at paid
  have b3 := mass_mult 3 u
  rw [three_unit coprime, Nat.one_mul] at b3
  have b4 := Nat.le_trans (mass_mult 4 u)
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide : 0<4) (Nat.gcd_dvd_left 4 m)))
  have g6 : Nat.gcd 6 m ≤ 2 := by
    have h := Nat.gcd_dvd_left 6 m
    have h' := Nat.gcd_dvd_right 6 m
    have l := Nat.le_of_dvd (by decide : 0<6) h
    have k : Nat.gcd 6 m ≠ 3 ∧ Nat.gcd 6 m ≠ 6 := by
      constructor <;> intro hg <;> rw [hg] at h' <;> omega
    have a : Nat.gcd 6 m ≠ 4 := by intro eq; rw [eq] at h; revert h; decide
    have b : Nat.gcd 6 m ≠ 5 := by intro eq; rw [eq] at h; revert h; decide
    omega
  have b6 := Nat.le_trans (mass_mult 6 u) (Nat.mul_le_mul_right _ g6)
  have enough := many_pairs A dense low
  omega

/-- Every projective 3-cube-free subset of a cyclic group of order
    not divisible by 3 has density at most 5/8. Repeated generators
    are allowed. No imported combinatorial results are required. -/
theorem five_eighths (A : Fin m → Prop) [DecidablePred A] (free : NoCube A)
    (coprime : m%3 ≠ 0) : 8 * size A ≤ 5 * m := by
  apply Nat.le_of_not_gt
  intro dense
  have low (even : m%2 = 0) : (odds m).length ≤ 3*oddMissing A 1 := by
    apply Nat.le_of_not_gt
    intro high
    exact Nat.not_le_of_lt dense (high_odd_density A free even coprime high)
  obtain ⟨p,hp,hh,h6⟩ := six_witness A free coprime dense low
  have count := seven_positions A free p hp hh
  exact exclude_large_link A (link A (multiple p 6)) free coprime dense low
    (fun _ h => h.1) (link_free A free _ h6) (by omega)

#print axioms five_eighths

/-! ## Attainment on multiples of eight

The layer construction from Table 1 of arXiv:1810.01225 for d = 3 is the inverse
image of the five residues 1, 3, 4, 5, 7 modulo eight. -/

private def modEight (x : Fin m) : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem modEight_add (dvd : 8 ∣ m) (x y : Fin m) :
    modEight (x+y) = modEight x + modEight y := by
  apply Fin.ext
  change ((x.val+y.val)%m)%8 = (x.val%8 + y.val%8)%8
  rw [Nat.mod_mod_of_dvd _ dvd, Nat.add_mod]

private def baseEight (x : Fin 8) : Prop := x.val%2 = 1 ∨ x.val = 4

private instance baseDec : DecidablePred baseEight := fun x => by
  unfold baseEight
  infer_instance

def extremal (x : Fin m) : Prop := baseEight (modEight x)

instance extremalDec : DecidablePred (@extremal m) := fun x =>
  inferInstanceAs (Decidable (baseEight (modEight x)))

private theorem base_free : NoCube baseEight := by
  unfold NoCube
  decide

private theorem base_run : ∀ y : Fin 8,
    mark baseEight y + mark baseEight (y+1) + mark baseEight (y+2) +
    mark baseEight (y+3) + mark baseEight (y+4) + mark baseEight (y+5) +
    mark baseEight (y+6) + mark baseEight (y+7) = 5 := by decide

/-- The known mod-eight construction gives equality for every positive
    m divisible by 8. This lower bound does not require 3 ∤ m. -/
theorem five_eighths_attained (hm : 0 < m) (dvd : 8 ∣ m) :
    NoCube (@extremal m) ∧ 8 * size (@extremal m) = 5 * m := by
  letI : NeZero m := ⟨by omega⟩
  constructor
  · intro x y z
    unfold extremal
    simp only [modEight_add dvd]
    exact base_free (modEight x) (modEight y) (modEight z)
  · have le := Nat.le_of_dvd hm dvd
    let t (k : Fin 8) : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt le⟩
    have step (x : Fin m) (k : Fin 8) :
        mark extremal (x+t k) = mark baseEight (modEight x+k) := by
      have r : modEight (t k) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      change mark baseEight (modEight (x+t k)) = _
      rw [modEight_add dvd, r]
    have run (x : Fin m) :
        mark extremal x + mark extremal (x+t 1) + mark extremal (x+t 2) +
        mark extremal (x+t 3) + mark extremal (x+t 4) + mark extremal (x+t 5) +
        mark extremal (x+t 6) + mark extremal (x+t 7) = 5 := by
      simp only [step]
      exact base_run (modEight x)
    have sum := congrArg mass (funext run)
    simp only [mass_plus, mass_const, mass_shift, mark_size] at sum
    omega

#print axioms five_eighths_attained

end Sharp

end CubeFree
