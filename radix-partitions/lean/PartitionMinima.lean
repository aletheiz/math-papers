import Init

/-! Bounded partitions in base d. Coefficients are listed least significant first.
The cap is d*r + g - 1. The empty list is the unique representation of zero. -/
namespace Radix

structure Base where
  d : Nat
  r : Nat
  g : Nat
  hd : 1 < d
  hr : 0 < r ∨ g = d
  hg : 0 < g
  gd : g ≤ d

variable (p : Base)

def value (d : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a + d * value d xs

def valid : List Nat → Prop
  | [] => True
  | a :: xs => a < p.d * p.r + p.g ∧ (xs = [] → a ≠ 0) ∧ valid xs

def choices (a : Nat) := if a < p.g then p.r + 1 else p.r

private theorem pos : 0 < p.d := Nat.lt_trans Nat.zero_lt_one p.hd

private def collect {α : Type} (F : Nat → List α) : Nat → List α
  | 0 => []
  | i+1 => collect F i ++ F i

private theorem mem_collect {α : Type} (F : Nat → List α) (x : α) (h : Nat) :
    x ∈ collect F h ↔ ∃ i < h, x ∈ F i := by
  induction h with
  | zero => simp [collect]
  | succ h ih =>
    rw [collect, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨h, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases e : i = h
      · exact Or.inr (e ▸ hx)
      · exact Or.inl ⟨i, by omega, hx⟩

def words (n : Nat) : List (List Nat) :=
  if _ : n = 0 then [[]] else
    collect (fun i => if i ≤ n / p.d then
      (words (n / p.d - i)).map (List.cons (n % p.d + p.d * i)) else [])
      (choices p (n % p.d))
termination_by n
decreasing_by
  have := Nat.div_lt_self (n := n) (by omega) p.hd
  omega

def count (n : Nat) := (words p n).length

private theorem fits (a i : Nat) (ha : a < p.d) :
    a + p.d * i < p.d * p.r + p.g ↔ i < choices p a := by
  have := p.gd
  unfold choices
  rcases Nat.lt_trichotomy i p.r with h|h|h
  · have z := Nat.mul_le_mul_left p.d h
    rw [Nat.mul_succ] at z
    split <;> omega
  · subst i
    split <;> omega
  · have z := Nat.mul_le_mul_left p.d h
    rw [Nat.mul_succ] at z
    split <;> omega

private theorem valid_zero (xs : List Nat) (hv : valid p xs)
    (hz : value p.d xs = 0) : xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [value] at hz
    have he : p.d * value p.d xs = 0 := by omega
    have ht := ih hv.2.2 ((Nat.mul_eq_zero.mp he).resolve_left (Nat.ne_of_gt (pos p)))
    exact False.elim (hv.2.1 ht (by omega))

private theorem digit_split (a b : Nat) :
    (a + p.d * b) % p.d = a % p.d ∧ (a + p.d * b) / p.d = a / p.d + b :=
  ⟨Nat.add_mul_mod_self_left _ _ _, Nat.add_mul_div_left _ _ (pos p)⟩

/-- The enumeration contains precisely the bounded expansions, with no leading zero. -/
theorem mem_words (n : Nat) (xs : List Nat) :
    xs ∈ words p n ↔ valid p xs ∧ value p.d xs = n := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [words]
    split
    next hn =>
      subst n
      constructor
      · simp only [List.mem_singleton]
        rintro rfl
        exact ⟨trivial, rfl⟩
      · rintro ⟨hv, hz⟩
        simp [valid_zero p xs hv hz]
    next hn =>
      rw [mem_collect]
      have low := Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.hd
      have ha := Nat.mod_lt n (pos p)
      constructor
      · rintro ⟨i, hi, hx⟩
        split at hx
        next h =>
          obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hv, he⟩ := (ih _ (by omega) ys).mp hy
          have eq : n % p.d + p.d * i + p.d * value p.d ys = n := by
            rw [Nat.add_assoc, ← Nat.mul_add, he, Nat.add_sub_of_le h, Nat.mod_add_div]
          refine ⟨⟨(fits p _ _ ha).mpr hi, ?_, hv⟩, eq⟩
          intro hz
          subst ys
          simp [value] at eq
          omega
        next => simp at hx
      · rintro ⟨hv, he⟩
        cases xs with
        | nil => simp [value] at he; omega
        | cons a ys =>
          rw [value] at he
          obtain ⟨hm, hq⟩ := digit_split p a (value p.d ys)
          rw [he] at hm hq
          have ht : n / p.d - a / p.d = value p.d ys := by omega
          refine ⟨a / p.d, ?_, ?_⟩
          · rw [hm, ← fits p _ _ (Nat.mod_lt a (pos p)), Nat.mod_add_div]
            exact hv.1
          · rw [if_pos (show a / p.d ≤ n / p.d by omega), hm, Nat.mod_add_div]
            apply List.mem_map.mpr
            exact ⟨ys, (ih (n / p.d - a / p.d) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) low) ys).mpr ⟨hv.2.2, ht.symm⟩, rfl⟩

private theorem separate {α : Type} (F : Nat → List α) (h : Nat)
    (each : ∀ i < h, (F i).Nodup)
    (disjoint : ∀ i j, i < j → j < h → ∀ x ∈ F i, x ∉ F j) :
    (collect F h).Nodup := by
  induction h with
  | zero => simp [collect]
  | succ h ih =>
    rw [collect, List.Nodup, List.pairwise_append]
    refine ⟨ih (fun i hi => each i (by omega))
      (fun i j hij hj => disjoint i j hij (by omega)), each h (by omega), ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨i, hi, hm⟩ := (mem_collect _ _ _).mp hx
    exact disjoint i h hi (by omega) x hm hy

theorem words_nodup (n : Nat) : (words p n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [words]
    split
    · simp
    next hn =>
      have low := Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.hd
      apply separate
      · intro i _
        split
        · exact List.Pairwise.map _ (fun _ _ hn he => hn (List.cons.inj he).2)
            (ih (n / p.d - i) (by omega))
        · simp
      · intro i j hij _ x hx hy
        split at hx <;> try contradiction
        split at hy <;> try contradiction
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, he⟩ := List.mem_map.mp hy
        have hlt := Nat.mul_lt_mul_of_pos_left hij (pos p)
        have := (List.cons.inj he).1
        omega

/-- The sum of the last h counts ending at t, with zero beyond the left edge. -/
def window (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => window t i + if i ≤ t then count p (t-i) else 0

private theorem collected_count (n h : Nat) :
    (collect (fun i => if i ≤ n / p.d then
      (words p (n / p.d - i)).map (List.cons (n % p.d + p.d * i)) else [])
      h).length = window p (n / p.d) h := by
  induction h with
  | zero => rfl
  | succ i ih =>
    rw [collect, List.length_append, ih, window]
    split <;> simp [count]

theorem count_zero : count p 0 = 1 := by
  rw [count, words, dif_pos rfl]
  rfl

private theorem low_window (t : Nat) (ht : ∀ u ≤ t, count p u = 1) (h : Nat) :
    window p t h = min (t+1) h := by
  induction h with
  | zero => simp [window]
  | succ i ih =>
    rw [window, ih, ht _ (Nat.sub_le _ _)]
    split <;> omega

theorem digit (n : Nat) :
    count p n = window p (n / p.d) (choices p (n % p.d)) := by
  by_cases hn : n = 0
  · subst n
    rw [count_zero, Nat.zero_div, low_window]
    · have := p.hr
      have := Nat.mod_lt 0 (pos p)
      unfold choices
      split <;> omega
    · intro u hu
      exact Nat.eq_zero_of_le_zero hu ▸ count_zero p
  · rw [count, words, dif_neg hn, collected_count]

theorem least_digit (t a : Nat) (ha : a < p.d) :
    count p (p.d*t+a) = window p t (choices p a) := by
  rw [digit, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pos p),
    Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem one_digit (a : Nat) (ha : a < p.d) : count p a = 1 := by
  rw [digit, Nat.div_eq_of_lt ha, low_window]
  · have := p.hr
    have := Nat.mod_lt a (pos p)
    unfold choices
    split <;> omega
  · intro u hu
    rw [Nat.eq_zero_of_le_zero hu, count_zero]

/-- Exact counts for every two-digit input. No upper bound on the cap is needed. -/
theorem two_digits (t a : Nat) (ht : t < p.d) (ha : a < p.d) :
    count p (p.d*t+a) = min (t+1) (if a < p.g then p.r+1 else p.r) := by
  rw [least_digit p t a ha, low_window p t
    (fun u hu => one_digit p u (Nat.lt_of_le_of_lt hu ht))]
  rfl

/-- A two-digit minimum, plus the complete test for ties. -/
theorem two_digit_minimum (t a : Nat) (ht : t < p.d) (ha : a < p.d) (hp : 1 ≤ t) :
    let m := min 2 (if p.g = p.d then p.r+1 else p.r)
    count p (p.d + (p.d-1)) = m ∧ m ≤ count p (p.d*t+a) ∧
    (count p (p.d*t+a) = m ↔ t+1 = m ∨ choices p a = m) := by
  have := p.gd
  have := p.hd
  have he := two_digits p 1 (p.d-1) p.hd (by omega)
  rw [Nat.mul_one] at he
  rw [he, two_digits p t a ht ha]
  unfold choices
  dsimp only
  repeat' first | omega | split

#print axioms mem_words
#print axioms words_nodup
#print axioms least_digit
#print axioms two_digit_minimum

/-! The two windows at a power. A digit below g is called long. -/

structure Main : Prop where
  lower : 2 ≤ p.r
  upper : p.r < p.d
  short : p.g < p.d

private theorem front (n k : Nat) (hn : 0 < n) :
    window p n (k+1) = count p n + window p (n-1) k := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [window, ih, window, Nat.add_assoc]
    rw [show n - (k+1) = n-1-k by omega]
    split <;> split <;> omega

private theorem slide (n h : Nat) (hh : 1 ≤ h) (hn : h ≤ n) :
    window p (n-1) h + count p n = window p n h + count p (n-h) := by
  cases h with
  | zero => omega
  | succ k =>
    rw [front p n k (by omega), window, if_pos (by omega),
      show n-1-k = n-(k+1) by omega]
    omega

private theorem monotone_length (n : Nat) :
    window p n p.r ≤ window p n (p.r+1) := by
  rw [window]
  omega

private theorem at_start (t : Nat) :
    count p (p.d*t) = window p t (p.r+1) := by
  simpa only [Nat.add_zero, choices, if_pos p.hg] using least_digit p t 0 (pos p)

private theorem prev (t i : Nat) (ht : 0 < t) (hi : i ≤ p.d) :
    p.d*t - i = p.d*(t-1) + (p.d-i) := by
  have e : p.d * t = p.d * (t-1) + p.d := by
    rw [← Nat.mul_succ, show (t-1).succ = t by omega]
  omega

private theorem at_prev (t i : Nat) (ht : 0 < t) (hi : 0 < i) (hd : i ≤ p.d) :
    count p (p.d*t-i) = window p (t-1) (choices p (p.d-i)) := by
  rw [prev p t i ht hd, least_digit p _ _ (by omega)]

private theorem short_tail (t k : Nat) (ht : 0 < t) (hk : p.g+k ≤ p.d) :
    window p (p.d*t-1) k = k * window p (t-1) p.r := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    have := Nat.mul_le_mul_left p.d (show 1 ≤ t from ht)
    rw [Nat.mul_one] at this
    rw [window, if_pos (by omega), ih (by omega), Nat.succ_mul,
      show p.d*t-1-k = p.d*t-(k+1) by omega, at_prev p t _ ht (by omega) (by omega),
      choices, if_neg (by omega)]

private def Jump (t : Nat) :=
  ∀ h, 2 ≤ h → h ≤ p.d → window p (t-1) h < window p t h

private theorem jump_one : Jump p 1 := by
  intro h hh _
  have e : ∀ u ≤ 1, count p u = 1 :=
    fun u hu => one_digit p u (Nat.lt_of_le_of_lt hu p.hd)
  rw [low_window p 1 e, low_window p (1-1) (fun u hu => e u (by omega))]
  omega

private theorem jump_step (hl : 0 < p.r) (hu : p.r < p.d) (t : Nat) (ht : 0 < t) (j : Jump p t) :
    Jump p (p.d*t) := by
  intro h hh hd
  have he := j (p.r+1) (by omega) hu
  have hx := monotone_length p (t-1)
  have hn := Nat.mul_le_mul_left p.d (show 1 ≤ t from ht)
  rw [Nat.mul_one] at hn
  have e := slide p (p.d*t) h (by omega) (by omega)
  rw [at_start, at_prev p t h ht (by omega) hd, choices] at e
  split at e <;> omega

private theorem jump_pow (hl : 0 < p.r) (hu : p.r < p.d) (j : Nat) : Jump p (p.d^j) := by
  induction j with
  | zero => exact jump_one p
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact jump_step p hl hu _ (Nat.pow_pos (pos p)) ih

private theorem win_ge (n t h : Nat) (ht : h ≤ t+1) (hn : h ≤ n+1)
    (cmp : ∀ i < h, count p (t-i) ≤ count p (n-i)) :
    window p t h ≤ window p n h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [window, window, if_pos (by omega), if_pos (by omega)]
    exact Nat.add_le_add (ih (by omega) (by omega) (fun k hk => cmp k (by omega)))
      (cmp i (by omega))

private theorem win_gt (n t h : Nat) (hh : 0 < h) (ht : h ≤ t+1) (hn : h ≤ n+1)
    (cmp : ∀ i < h, count p (t-i) < count p (n-i)) :
    window p t h < window p n h := by
  cases h with
  | zero => omega
  | succ i =>
    rw [window, window, if_pos (by omega), if_pos (by omega)]
    exact Nat.add_lt_add_of_le_of_lt (win_ge p n t i (by omega) (by omega)
      (fun k hk => Nat.le_of_lt (cmp k (by omega)))) (cmp i (by omega))

/-! If at least r digits are short, a simple invariant controls flat runs. -/

private def Gap (e y h : Nat) := e + h*y ≤ h*e ∧ (e + h*y = h*e ↔ h = 2)

private theorem gap_one (h : Nat) (hh : 2 ≤ h) : Gap 2 1 h := by
  unfold Gap
  rw [Nat.mul_one, Nat.mul_two]
  omega

private theorem gap_next (r e y h : Nat) (hr : 2 ≤ r) (hh : r ≤ h) (hyp : Gap e y h) :
    Gap (e+r*y) (r*y) h := by
  have hy := Nat.mul_le_mul_right y hh
  unfold Gap at *
  rw [Nat.mul_add h e (r*y)]
  by_cases hs : h = 2
  · have : r = h := by omega
    subst r
    omega
  · omega

private theorem powers_next (m : Main p) (t : Nat) (ht : 0 < t) (hr : p.g+p.r ≤ p.d) :
    window p (p.d*t) (p.r+1) = window p t (p.r+1) + p.r * window p (t-1) p.r ∧
    window p (p.d*t-1) p.r = p.r * window p (t-1) p.r ∧
    window p (p.d*t) p.r + window p (t-1) p.r = window p (p.d*t) (p.r+1) := by
  have hl := m.lower
  have hn := Nat.mul_le_mul_left p.d (show 1 ≤ t from ht)
  rw [Nat.mul_one] at hn
  refine ⟨?_, short_tail p t p.r ht hr, ?_⟩
  · rw [front p _ _ (by omega), at_start, short_tail p t _ ht hr]
  · rw [window, if_pos (by omega), at_prev p t _ ht (by omega) (by omega),
      choices, if_neg (by omega)]

private theorem gap_pow (m : Main p) (j h : Nat) (hh : p.r ≤ h) (hr : p.g+p.r ≤ p.d) :
    Gap (window p (p.d^j) (p.r+1)) (window p (p.d^j-1) p.r) h := by
  have hl := m.lower
  induction j with
  | zero =>
    rw [Nat.pow_zero, low_window p 1 (fun u hu => one_digit p u (Nat.lt_of_le_of_lt hu p.hd)),
      low_window p (1-1) (fun u hu => one_digit p u (Nat.lt_of_le_of_lt (by omega) p.hd)),
      show min (1+1) (p.r+1) = 2 by omega, show min (1-1+1) p.r = 1 by omega]
    exact gap_one h (by omega)
  | succ j ih =>
    have e := powers_next p m (p.d^j) (Nat.pow_pos (pos p)) hr
    rw [Nat.pow_succ, Nat.mul_comm, e.1, e.2.1]
    exact gap_next _ _ _ _ hl hh ih

private theorem flat_bound (m : Main p) (j h : Nat) (hh : p.r ≤ h) (hs : p.g+h ≤ p.d) :
    window p (p.d*(p.d^j)) h ≤ h * window p (p.d^j) p.r ∧
    (window p (p.d*(p.d^j)) h = h * window p (p.d^j) p.r ↔ 0 < j ∧ h = 2) := by
  have hl := m.lower
  have ht := Nat.pow_pos (pos p) (n := j)
  have he : window p (p.d*(p.d^j)) h + window p (p.d^j-1) p.r =
      window p (p.d^j) (p.r+1) + h * window p (p.d^j-1) p.r := by
    cases h with
    | zero => omega
    | succ k =>
      rw [front p _ _ (Nat.mul_pos (pos p) ht), at_start, short_tail p _ _ ht (by omega),
        Nat.succ_mul, Nat.add_assoc]
  cases j with
  | zero =>
    rw [Nat.pow_zero, low_window p 1 (fun u hu => one_digit p u (Nat.lt_of_le_of_lt hu p.hd)),
      low_window p (1-1) (fun u hu => one_digit p u (Nat.lt_of_le_of_lt (by omega) p.hd)),
      show min (1+1) (p.r+1) = 2 by omega, show min (1-1+1) p.r = 1 by omega, Nat.mul_one] at he
    rw [Nat.pow_zero, Nat.mul_one, low_window p 1 (fun u hu => one_digit p u (Nat.lt_of_le_of_lt hu p.hd)),
      show min (1+1) p.r = 2 by omega, Nat.mul_two]
    omega
  | succ j =>
    rw [Nat.pow_succ, Nat.mul_comm (p.d^j)] at he ⊢
    obtain ⟨e,y,b⟩ := powers_next p m (p.d^j) (Nat.pow_pos (pos p)) (by omega)
    have gap := gap_pow p m j h hh (by omega)
    unfold Gap at gap
    rw [e, y] at he
    rw [e] at b
    have card := congrArg (fun z => h*z) b
    dsimp only at card
    rw [Nat.mul_add, Nat.mul_add] at card
    omega

/-! Compare a window with the one ending at d*T, taking T to be a power. -/

private def Lower (T : Nat) :=
  ∀ t, T ≤ t → t < p.d*T → ∀ h, p.r ≤ h → h ≤ p.r+1 → window p T h ≤ window p t h

private theorem lower_one (m : Main p) : Lower p 1 := by
  intro t ht hu h hh _
  have := m.lower
  rw [Nat.mul_one] at hu
  rw [low_window p 1 (fun u h' => one_digit p u (Nat.lt_of_le_of_lt h' p.hd)),
      low_window p t (fun u h' => one_digit p u (Nat.lt_of_le_of_lt h' hu))]
  omega

private theorem lower_digit (T t a : Nat) (low : Lower p T) (ht : T ≤ t) (hu : t < p.d*T)
    (ha : a < p.d) : window p T (choices p a) ≤ count p (p.d*t+a) := by
  rw [least_digit p t a ha]
  apply low t ht hu <;> unfold choices <;> split <;> omega

private theorem strict_digit (m : Main p) (T t a i : Nat) (hT : 0 < T)
    (low : Lower p T) (jump : Jump p T) (ht : T ≤ t) (hu : t < p.d*T)
    (hi : 0 < i) (ha : a+i ≤ p.d) :
    count p (p.d*T-i) < count p (p.d*t+a) := by
  have hl := m.lower
  have hd := m.upper
  have h := lower_digit p T t a low ht hu (by omega)
  have hs := jump p.r hl (by omega)
  have he := jump (p.r+1) (by omega) hd
  have hx := monotone_length p T
  rw [at_prev p T _ hT hi (by omega)]
  unfold choices at h ⊢
  split at h <;> split <;> omega

private theorem earlier_block (m : Main p) (T t k : Nat) (hT : 0 < T)
    (low : Lower p T) (jump : Jump p T) (ht : T < t) (hu : t < p.d*T)
    (hk : k < p.d) (hp : 0 < k) :
    window p (p.d*T-1) k < window p (p.d*t-1) k := by
  have h1 := Nat.mul_le_mul_left p.d (show 1 ≤ T from hT)
  have h2 := Nat.mul_le_mul_left p.d (show 1 ≤ t by omega)
  rw [Nat.mul_one] at h1 h2
  apply win_gt p _ _ _ hp (by omega) (by omega)
  intro i hi
  rw [show p.d*T-1-i = p.d*T-(i+1) by omega, show p.d*t-1-i = p.d*t-(i+1) by omega,
    prev p t _ (by omega) (by omega)]
  exact strict_digit p m T (t-1) _ _ hT low jump (by omega) (by omega) (by omega) (by omega)

private theorem break_window (n h a : Nat) (hn : h ≤ n+1) (ha : a ≤ h) :
    window p n h = window p n a + window p (n-a) (h-a) := by
  suffices ∀ b, a+b ≤ n+1 → window p n (a+b) = window p n a + window p (n-a) b by
    simpa only [Nat.add_sub_of_le ha] using this (h-a) (by omega)
  intro b
  induction b with
  | zero => simp [window]
  | succ b ih =>
    intro hl
    rw [← Nat.add_assoc, window, ih (by omega), window, if_pos (by omega), if_pos (by omega),
      Nat.add_assoc, show n-(a+b) = n-a-b by omega]

private theorem multiple (m : Main p) (T t h : Nat) (hT : 0 < T)
    (low : Lower p T) (jump : Jump p T) (ht : T ≤ t) (hu : t < p.d*T)
    (hh : 0 < h) (hd : h ≤ p.d) :
    window p (p.d*T) h ≤ window p (p.d*t) h ∧
    (window p (p.d*T) h = window p (p.d*t) h → t = T ∨ h = 1) := by
  cases h with
  | zero => omega
  | succ k =>
    rw [front p _ _ (Nat.mul_pos (pos p) hT),
      front p _ _ (Nat.mul_pos (pos p) (Nat.lt_of_lt_of_le hT ht)), at_start, at_start]
    have he := low t ht hu (p.r+1) (by omega) (by omega)
    by_cases eq : t = T
    · subst t
      omega
    by_cases ez : k = 0
    · subst k
      rw [show window p (p.d*T-1) 0 = 0 by rfl, show window p (p.d*t-1) 0 = 0 by rfl]
      omega
    have := earlier_block p m T t k hT low jump (by omega) hu (by omega) (by omega)
    omega

/-- Pair the a terms after the multiple with the a oldest terms of the reference
    window. For each pair the actual digit is at most the reference digit. -/
private theorem crosses (m : Main p) (T t a h : Nat) (hT : 0 < T)
    (low : Lower p T) (jump : Jump p T) (ht : T ≤ t) (hu : t < p.d*T)
    (ha : a < h) (hd : h ≤ p.d) (hp : 0 < a) :
    window p (p.d*T) h < window p (p.d*t+a) h := by
  have h1 := Nat.mul_le_mul_left p.d (show 1 ≤ T from hT)
  have h2 := Nat.mul_le_mul_left p.d (show 1 ≤ t by omega)
  rw [Nat.mul_one] at h1 h2
  have z := (multiple p m T t (h-a) hT low jump ht hu (by omega) (by omega)).1
  have e : window p (p.d*T-(h-a)) a < window p (p.d*t+a) a := by
    apply win_gt p _ _ _ hp (by omega) (by omega)
    intro i hi
    rw [show p.d*T-(h-a)-i = p.d*T-(h-a+i) by omega,
      show p.d*t+a-i = p.d*t+(a-i) by omega]
    exact strict_digit p m T t _ _ hT low jump ht hu (by omega) (by omega)
  rw [break_window p (p.d*T) h (h-a) (by omega) (by omega),
    break_window p (p.d*t+a) h a (by omega) (by omega),
    Nat.add_sub_cancel, show h-(h-a) = a by omega]
  omega

/-- A window wholly in one block, with at least one long digit. -/
private theorem mixed (m : Main p) (T t a k : Nat) (hT : 0 < T)
    (low : Lower p T) (jump : Jump p T) (ht : T ≤ t) (hu : t < p.d*T)
    (ha : a < p.d) (hk : 0 < k) (hka : k ≤ a) (hl : a-k < p.g) :
    window p (p.d*T) (k+1) < window p (p.d*t+a) (k+1) := by
  have h1 := Nat.mul_le_mul_left p.d (show 1 ≤ T from hT)
  rw [Nat.mul_one] at h1
  have e : window p (p.d*T-1) k < window p (p.d*t+a) k := by
    apply win_gt p _ _ _ hk (by omega) (by omega)
    intro i hi
    rw [show p.d*T-1-i = p.d*T-(i+1) by omega,
      show p.d*t+a-i = p.d*t+(a-i) by omega]
    exact strict_digit p m T t _ _ hT low jump ht hu (by omega) (by omega)
  have z := lower_digit p T t (a-k) low ht hu (by omega)
  rw [choices, if_pos hl] at z
  rw [front p _ _ (by omega), window, if_pos (by omega), at_start,
    show p.d*t+a-k = p.d*t+(a-k) by omega]
  omega

private theorem flat (t a h : Nat) (ha : a < p.d) (hs : p.g+h ≤ a+1) :
    window p (p.d*t+a) h = h * window p t p.r := by
  induction h with
  | zero => simp [window]
  | succ k ih =>
    rw [window, if_pos (by omega), ih (by omega), Nat.succ_mul,
      show p.d*t+a-k = p.d*t+(a-k) by omega, least_digit p t _ (by omega),
      choices, if_neg (by omega)]

private theorem compare_digit (m : Main p) (j t a h : Nat) (low : Lower p (p.d^j))
    (ht : p.d^j ≤ t) (hu : t < p.d*p.d^j) (ha : a < p.d) (hh : p.r ≤ h) (hr : h ≤ p.r+1) :
    window p (p.d*p.d^j) h ≤ window p (p.d*t+a) h ∧
    (window p (p.d*p.d^j) h = window p (p.d*t+a) h ↔
      (t = p.d^j ∧ a = 0) ∨
      (0 < j ∧ h = 2 ∧ p.g < a ∧ window p (p.d^j) p.r = window p t p.r)) := by
  have hl := m.lower
  have hd := m.upper
  have hg := p.hg
  have ht0 := Nat.pow_pos (pos p) (n := j)
  have jump := jump_pow p (by omega) hd j
  by_cases hz : a = 0
  · subst a
    rw [Nat.add_zero]
    obtain ⟨e,eq⟩ := multiple p m _ t h ht0 low jump ht hu (by omega) (by omega)
    refine ⟨e, ?_⟩
    by_cases u : t = p.d^j
    · subst t
      omega
    · omega
  by_cases hc : a < h
  · have := crosses p m _ t a h ht0 low jump ht hu hc (by omega) (by omega)
    omega
  by_cases hs : p.g+h ≤ a+1
  · have le := low t ht hu p.r (by omega) (by omega)
    have b := flat_bound p m j h hh (by omega)
    rw [flat p t a h ha hs]
    have mul := Nat.mul_le_mul_left h le
    have iff : h * window p (p.d^j) p.r = h * window p t p.r ↔
        window p (p.d^j) p.r = window p t p.r :=
      ⟨Nat.eq_of_mul_eq_mul_left (by omega), congrArg (fun z => h*z)⟩
    omega
  · cases h with
    | zero => omega
    | succ k =>
      have := mixed p m _ t a k ht0 low jump ht hu ha (by omega) (by omega) (by omega)
      omega

private theorem quotient (T n : Nat) (hn : p.d*T ≤ n) (hu : n < p.d*(p.d*T)) :
    T ≤ n/p.d ∧ n/p.d < p.d*T := by
  rw [Nat.mul_comm p.d T] at hn
  rw [Nat.mul_comm p.d (p.d*T)] at hu
  exact ⟨Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge hn ((Nat.div_lt_iff_lt_mul (pos p)).mp h)),
    (Nat.div_lt_iff_lt_mul (pos p)).mpr hu⟩

private theorem compare_step (m : Main p) (j n h : Nat) (low : Lower p (p.d^j))
    (hn : p.d^(j+1) ≤ n) (hu : n < p.d*p.d^(j+1)) (hh : p.r ≤ h) (hr : h ≤ p.r+1) :
    window p (p.d^(j+1)) h ≤ window p n h ∧
    (window p (p.d^(j+1)) h = window p n h ↔ n = p.d^(j+1) ∨
      (0 < j ∧ h = 2 ∧ p.g < n%p.d ∧ window p (p.d^j) p.r = window p (n/p.d) p.r)) := by
  rw [Nat.pow_succ, Nat.mul_comm (p.d^j)] at hn hu ⊢
  obtain ⟨ht, ht'⟩ := quotient p _ _ hn hu
  have e := compare_digit p m j (n/p.d) (n%p.d) h low ht ht' (Nat.mod_lt n (pos p)) hh hr
  rw [Nat.add_comm (p.d*(n/p.d)), Nat.mod_add_div] at e
  have eq : n/p.d = p.d^j ∧ n%p.d = 0 ↔ n = p.d*p.d^j := by
    constructor
    · rintro ⟨h1,h2⟩
      have z := Nat.mod_add_div n p.d
      rw [h1, h2, Nat.zero_add] at z
      exact z.symm
    · intro h1
      subst n
      exact ⟨Nat.mul_div_cancel_left _ (pos p), Nat.mul_mod_right _ _⟩
  rw [eq] at e
  exact e

private theorem lower_pow (m : Main p) (j : Nat) : Lower p (p.d^j) := by
  induction j with
  | zero => exact lower_one p m
  | succ j ih =>
    intro n hn hu h hh hr
    exact (compare_step p m j n h ih hn hu hh hr).1

/-- The short window ties at a power or, for r = 2, after appending any digit
    strictly above g to a previous tie. The recursion stops at the two-digit block. -/
def tie : Nat → Nat → Prop
  | 0, _ => False
  | j+1, t => t = p.d^(j+1) ∨ (p.r = 2 ∧ p.g < t%p.d ∧ tie j (t/p.d))

theorem window_minimum (m : Main p) (j n : Nat) (hj : 0 < j)
    (hn : p.d^j ≤ n) (hu : n < p.d*p.d^j) :
    window p (p.d^j) p.r ≤ window p n p.r ∧
    (window p (p.d^j) p.r = window p n p.r ↔ tie p j n) := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    obtain ⟨le,eq⟩ := compare_step p m j n p.r (lower_pow p m j) hn hu (by omega) (by omega)
    refine ⟨le, ?_⟩
    rw [eq, tie]
    by_cases hz : j = 0
    · subst j
      simp [tie]
    · rw [Nat.pow_succ, Nat.mul_comm (p.d^j)] at hn hu
      obtain ⟨h1,h2⟩ := quotient p _ _ hn hu
      rw [(ih _ (by omega) h1 h2).2, and_iff_right (show 0 < j by omega)]

#print axioms window_minimum

private theorem first_term (t h : Nat) (hh : 0 < h) :
    count p t ≤ window p t h := by
  cases h with
  | zero => omega
  | succ k =>
    by_cases hz : t = 0
    · subst t
      rw [count_zero, low_window p 0 (by intro u hu; rw [Nat.eq_zero_of_le_zero hu, count_zero])]
      omega
    · rw [front p _ _ (by omega)]
      omega

theorem positive (n : Nat) : 0 < count p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz, count_zero]
      omega
    · have hl := ih (n/p.d) (Nat.div_lt_self (by omega) p.hd)
      rw [digit]
      apply Nat.lt_of_lt_of_le hl (first_term p _ _ _)
      have := p.hr
      have := Nat.mod_lt n (pos p)
      unfold choices
      split <;> omega

private theorem long_strict (m : Main p) (j : Nat) (hj : 0 < j) :
    window p (p.d^j) p.r < window p (p.d^j) (p.r+1) := by
  have hu := m.upper
  cases j with
  | zero => omega
  | succ l =>
    have ht := Nat.mul_le_mul_left p.d (show 1 ≤ p.d^l from Nat.pow_pos (pos p))
    rw [Nat.mul_one] at ht
    rw [Nat.pow_succ, Nat.mul_comm, window, if_pos (by omega)]
    exact Nat.lt_add_of_pos_right (positive p _)

/-- In the main range, for every block with at least three digits, the least
    count occurs at d^(j+1)+g. The equivalence specifies every minimizing index. -/
theorem block_minimum (m : Main p) (j n : Nat) (hj : 0 < j)
    (hn : p.d^(j+1) ≤ n) (hu : n < p.d^(j+2)) :
    let x := p.d^(j+1)+p.g
    p.d^(j+1) ≤ x ∧ x < p.d^(j+2) ∧ count p x ≤ count p n ∧
      (count p x = count p n ↔ p.g ≤ n%p.d ∧ tie p j (n/p.d)) := by
  have hl := p.hd
  have hs := m.short
  have he : p.d^(j+2) = p.d*(p.d*p.d^j) := by
    rw [Nat.pow_succ, Nat.mul_comm _ p.d, Nat.pow_succ, Nat.mul_comm _ p.d]
  rw [he] at hu ⊢
  rw [Nat.pow_succ, Nat.mul_comm (p.d^j)] at hn ⊢
  obtain ⟨ht, ht'⟩ := quotient p _ _ hn hu
  have hz := Nat.mul_le_mul_left p.d (show p.d^j+1 ≤ p.d*p.d^j by omega)
  rw [Nat.mul_succ] at hz
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rw [least_digit p _ _ hs, choices, if_neg (Nat.lt_irrefl _), digit p n, choices]
  split
  · have h := lower_pow p m j _ ht ht' (p.r+1) (by omega) (by omega)
    have := long_strict p m j hj
    omega
  next h =>
    rw [and_iff_right (Nat.le_of_not_lt h)]
    exact window_minimum p m j _ hj ht ht'

#print axioms block_minimum

/-! Boundary ranges. The smallest cap allows just the ordinary expansion.
When r=1 a nonleading digit below g gives at least two choices. -/

theorem ordinary (hr : p.r = 0) (n : Nat) : count p n = 1 := by
  have hg := p.hr.resolve_left (by omega)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, count_zero]
    · have e := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.hd)
      rw [digit, choices, hg, if_pos (Nat.mod_lt n (pos p)), hr]
      simp [window, e]

def high : Nat → Nat → Prop
  | 0, _ => True
  | j+1, n => p.g ≤ n%p.d ∧ high j (n/p.d)

private theorem bounds (j n : Nat) (hn : p.d^(j+1) ≤ n) (hu : n < p.d^(j+2)) :
    p.d^j ≤ n/p.d ∧ n/p.d < p.d^(j+1) := by
  rw [Nat.pow_succ, Nat.mul_comm (p.d^j)] at hn ⊢
  rw [Nat.pow_succ, Nat.mul_comm _ p.d, Nat.pow_succ, Nat.mul_comm (p.d^j)] at hu
  exact quotient p _ _ hn hu

theorem single (hr : p.r = 1) (j n : Nat) (hn : p.d^j ≤ n) (hu : n < p.d^(j+1)) :
    count p n = 1 ↔ high p j n := by
  induction j generalizing n with
  | zero => simp [high, one_digit p n (by simpa using hu)]
  | succ j ih =>
    obtain ⟨h1,h2⟩ := bounds p j n hn hu
    have hq := Nat.lt_of_lt_of_le (Nat.pow_pos (pos p)) h1
    have hp := positive p (n/p.d)
    have hs := positive p (n/p.d-1)
    rw [high, ← ih _ h1 h2, digit p n, choices, hr]
    split
    · simp only [window, if_pos (show 1 ≤ n/p.d from hq), if_pos (Nat.zero_le _),
        Nat.sub_zero]
      omega
    · simp only [window, if_pos (Nat.zero_le _), Nat.sub_zero]
      omega

private theorem last_bounds (j : Nat) :
    p.d^j ≤ p.d^(j+1)-1 ∧ p.d^(j+1)-1 < p.d^(j+1) := by
  have h := Nat.mul_lt_mul_of_pos_left p.hd (Nat.pow_pos (pos p) (n := j))
  rw [Nat.mul_one] at h
  rw [Nat.pow_succ]
  omega

theorem single_attained (hr : p.r = 1) (hs : p.g < p.d) (j : Nat) :
    count p (p.d^(j+1)-1) = 1 := by
  induction j with
  | zero =>
    apply one_digit
    have := p.hd
    simpa using (last_bounds p 0).2
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ p.d, at_prev p _ _ (Nat.pow_pos (pos p))
      (by omega) (pos p), choices, if_neg (by omega), hr]
    simp [window, ih]

/-! With g=d, all digits in a block have the same count. -/

private theorem same (hg : p.g = p.d) (n : Nat) :
    count p n = window p (n/p.d) (p.r+1) := by
  rw [digit, choices, hg, if_pos (Nat.mod_lt _ (pos p))]

private theorem same_step (hg : p.g = p.d) (hr : 0 < p.r) (hd : p.r < p.d)
    (j n : Nat) (hn : p.d^(j+1) < n) (hu : n < p.d^(j+2))
    (low : ∀ u, p.d^j ≤ u → u < p.d^(j+1) →
      window p (p.d^j) (p.r+1) ≤ window p u (p.r+1)) :
    window p (p.d^(j+1)) (p.r+1) < window p n (p.r+1) := by
  have z := Nat.mul_le_mul_left p.d (show 1 ≤ p.d^j from Nat.pow_pos (pos p))
  rw [Nat.mul_one, Nat.mul_comm p.d, ← Nat.pow_succ] at z
  change p.d ≤ p.d^(j+1) at z
  have after (u : Nat) (h1 : p.d^(j+1) ≤ u) (h2 : u < p.d^(j+2)) :
      window p (p.d^j) (p.r+1) ≤ count p u := by
    rw [same p hg]
    exact low _ (bounds p j u h1 h2).1 (bounds p j u h1 h2).2
  have before (i : Nat) (h1 : 0 < i) (h2 : i ≤ p.d) :
      count p (p.d^(j+1)-i) = window p (p.d^j-1) (p.r+1) := by
    rw [Nat.pow_succ, Nat.mul_comm, at_prev p _ _ (Nat.pow_pos (pos p)) h1 h2, choices,
      hg, if_pos (by omega)]
  have jump := jump_pow p hr hd j (p.r+1) (by omega) hd
  have lower (u : Nat) (h1 : p.d^(j+1) ≤ u+p.d) (h2 : u < p.d^(j+2)) :
      window p (p.d^j-1) (p.r+1) ≤ count p u := by
    by_cases h : p.d^(j+1) ≤ u
    · exact Nat.le_trans (Nat.le_of_lt jump) (after u h h2)
    · have e := before (p.d^(j+1)-u) (by omega) (by omega)
      rw [show p.d^(j+1)-(p.d^(j+1)-u) = u by omega] at e
      exact Nat.le_of_eq e.symm
  have a : count p (p.d^(j+1)) ≤ count p n := by
    have e := after n (by omega) hu
    rw [Nat.pow_succ, Nat.mul_comm, at_start]
    exact e
  have b : count p (p.d^(j+1)-1) < count p (n-1) := by
    rw [before _ (by omega) (by omega)]
    exact Nat.lt_of_lt_of_le jump (after _ (by omega) (by omega))
  have c : window p (p.d^(j+1)-1-1) (p.r-1) ≤ window p (n-1-1) (p.r-1) := by
    apply win_ge p _ _ _ (by omega) (by omega)
    intro i hi
    rw [show p.d^(j+1)-1-1-i = p.d^(j+1)-(i+2) by omega,
      before _ (by omega) (by omega)]
    exact lower _ (by omega) (by omega)
  have cut (u : Nat) (h : 1 < u) :
      window p u (p.r+1) = count p u + (count p (u-1) + window p (u-1-1) (p.r-1)) := by
    have e := front p (u-1) (p.r-1) (by omega)
    rw [Nat.sub_add_cancel hr] at e
    rw [front p u _ (by omega), e]
  rw [cut _ (by omega), cut n (by omega)]
  omega

private theorem same_low (hg : p.g = p.d) (hr : 0 < p.r) (hd : p.r < p.d)
    (j n : Nat) (hn : p.d^j ≤ n) (hu : n < p.d^(j+1)) :
    window p (p.d^j) (p.r+1) ≤ window p n (p.r+1) := by
  induction j generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn ⊢
    rw [Nat.pow_one] at hu
    rw [low_window p 1 (fun u ht => one_digit p u (Nat.lt_of_le_of_lt ht p.hd)),
      low_window p n (fun u ht => one_digit p u (Nat.lt_of_le_of_lt ht hu))]
    omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hn with he | hl
    · rw [he]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (same_step p hg hr hd j n hl hu ih)

theorem uniform_minimum (hg : p.g = p.d) (hr : 0 < p.r) (hd : p.r < p.d)
    (j n : Nat) (hj : 0 < j) (hn : p.d^(j+1) ≤ n) (hu : n < p.d^(j+2)) :
    count p (p.d^(j+1)) ≤ count p n ∧
    (count p (p.d^(j+1)) = count p n ↔ n < p.d^(j+1)+p.d) := by
  obtain ⟨h1,h2⟩ := bounds p j n hn hu
  have hh : n < p.d^(j+1) + p.d ↔ n/p.d < p.d^j+1 := by
    rw [Nat.div_lt_iff_lt_mul (pos p), Nat.succ_mul, Nat.pow_succ]
  rw [hh, Nat.pow_succ, Nat.mul_comm, at_start, same p hg]
  refine ⟨same_low p hg hr hd j _ h1 h2, ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with he | hl
  · rw [he]
    simp
  · cases j with
    | zero => omega
    | succ j =>
      have z := same_step p hg hr hd j _ hl h2 (same_low p hg hr hd j)
      omega

#print axioms ordinary
#print axioms single
#print axioms single_attained
#print axioms uniform_minimum
end Radix
