import Ooc.Bound
/-
A fast test for optical orthogonal codes.

For three different pulses x, y, z of a word, in every order, take the two delays x → y and x → z.
If no such pair of delays appears twice in the whole list, the list is an (n, 4, 2) code: `isCode_of_check`.
-/
namespace Ooc

/-- Three of the four pulses of a word, in every order. -/
def triples : List Nat → List (Nat × Nat × Nat)
  | [a, b, c, d] =>
    [(a, b, c), (a, b, d), (a, c, b), (a, c, d), (a, d, b), (a, d, c), (b, a, c), (b, a, d), (b, c, a), (b, c, d), (b, d, a), (b, d, c),
     (c, a, b), (c, a, d), (c, b, a), (c, b, d), (c, d, a), (c, d, b), (d, a, b), (d, a, c), (d, b, a), (d, b, c), (d, c, a), (d, c, b)]
  | _ => []

/-- The two delays `x → y` and `x → z`, written as one number. -/
def key (n : Nat) (p : Nat × Nat × Nat) : Nat := dif n p.1 p.2.1 * n + dif n p.1 p.2.2

def keys (n : Nat) (w : List Nat) : List Nat := (triples w).map (key n)

/-- Reads the numbers one by one; `m` has a bit 1 for each number already seen. -/
def scan : Nat → List Nat → Bool
  | _, [] => true
  | m, k :: l => Nat.beq (Nat.land 1 (Nat.shiftRight m k)) 0 && scan (Nat.lor m (Nat.pow 2 k)) l

def wordOk (n : Nat) : List Nat → Bool
  | [a, b, c, d] => Nat.blt a b && Nat.blt b c && Nat.blt c d && Nat.blt d n
  | _ => false

def check (n : Nat) (C : List (List Nat)) : Bool := C.all (wordOk n) && scan 0 (C.flatMap (keys n))

theorem free_eq (m k : Nat) : Nat.beq (Nat.land 1 (Nat.shiftRight m k)) 0 = !m.testBit k := by
  show Nat.beq (1 &&& (m >>> k)) 0 = !(1 &&& (m >>> k) != 0)
  cases (1 &&& (m >>> k)) <;> rfl

theorem scan_spec : ∀ (l : List Nat) (m : Nat), scan m l = true → l.Nodup ∧ ∀ k ∈ l, m.testBit k = false
  | [], _, _ => by simp
  | k :: l, m, h => by
    rw [scan, free_eq, Bool.and_eq_true] at h
    have ih := scan_spec l _ h.2
    have bit : ∀ j ∈ l, m.testBit j = false ∧ (2 ^ k).testBit j = false := fun j hj => by
      have := ih.2 j hj
      rw [show Nat.lor m (Nat.pow 2 k) = m ||| 2 ^ k from rfl, Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this
    refine ⟨List.nodup_cons.2 ⟨fun hk => ?_, ih.1⟩, fun j hj => ?_⟩
    · have := (bit k hk).2
      rw [Nat.testBit_two_pow_self] at this; cases this
    · rcases List.mem_cons.1 hj with rfl | hj
      · simpa using h.1
      · exact (bit j hj).1

theorem inj_of_nodup_map {α : Type} {f : α → Nat} : ∀ {l : List α}, (l.map f).Nodup → ∀ {p q : α}, p ∈ l → q ∈ l → f p = f q → p = q
  | a :: l, h, p, q, hp, hq, e => by
    rw [List.map_cons] at h
    have h := List.nodup_cons.1 h
    rcases List.mem_cons.1 hp with p1 | p1 <;> rcases List.mem_cons.1 hq with q1 | q1
    · rw [p1, q1]
    · exact absurd (List.mem_map.2 ⟨q, q1, by rw [← e, p1]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨p, p1, by rw [e, q1]⟩) h.1
    · exact inj_of_nodup_map h.2 p1 q1 e

theorem mem_triples {w : List Nat} (h : w.length = 4) {x y z : Nat} (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : (x, y, z) ∈ triples w := by
  match w, h with
  | [a, b, c, d], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl xy | exact absurd rfl xz | exact absurd rfl yz | simp [triples]

theorem shift_ne {n x t : Nat} (hx : x < n) (h0 : 0 < t) (h1 : t < n) : (x + t) % n ≠ x := by
  by_cases h : x + t < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem shift_inj {n x y t : Nat} (hx : x < n) (hy : y < n) (h : x ≠ y) : (x + t) % n ≠ (y + t) % n := fun e => by
  have h1 := dif_pos hx hy h
  rw [← dif_shift (t := t) hx, ← e] at h1
  unfold dif at h1
  rw [show (x + t) % n + n - (x + t) % n = n by omega, Nat.mod_self] at h1
  omega

/-- Three common pulses give the same number in both words. -/
theorem meet {n t : Nat} {w w' : List Nat} (hw : w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n) (hw' : w'.length = 4)
    (h : 3 ≤ common (shift n t w) w') : ∃ p ∈ triples w, ∃ q ∈ triples w', key n p = key n q ∧ q.1 = (p.1 + t) % n ∧ p.1 < n := by
  unfold common shift at h
  rw [List.filter_map, List.length_map] at h
  have nd : (w.filter ((fun x => decide (x ∈ w')) ∘ fun x => (x + t) % n)).Nodup := hw.2.1.filter _
  have mem : ∀ x ∈ w.filter ((fun x => decide (x ∈ w')) ∘ fun x => (x + t) % n), x ∈ w ∧ (x + t) % n ∈ w' := fun x hx => by
    simpa using List.mem_filter.1 hx
  match w.filter ((fun x => decide (x ∈ w')) ∘ fun x => (x + t) % n), h, nd, mem with
  | x :: y :: z :: l, _, nd, mem =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨⟨xy, xz, _⟩, ⟨yz, _⟩, _⟩ := nd
    have X := mem x (by simp); have Y := mem y (by simp); have Z := mem z (by simp)
    have lx := hw.2.2 x X.1; have ly := hw.2.2 y Y.1; have lz := hw.2.2 z Z.1
    refine ⟨(x, y, z), mem_triples hw.1 X.1 Y.1 Z.1 xy xz yz, ((x + t) % n, (y + t) % n, (z + t) % n),
      mem_triples hw' X.2 Y.2 Z.2 (shift_inj lx ly xy) (shift_inj lx lz xz) (shift_inj ly lz yz), ?_, rfl, lx⟩
    simp only [key]; rw [dif_shift lx, dif_shift lx]

theorem word_of_ok {n : Nat} {w : List Nat} (h : wordOk n w = true) : w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := by
  match w, h with
  | [a, b, c, d], h =>
    simp only [wordOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ab, bc⟩, cd⟩, dn⟩ := h
    have ab : a < b := Nat.le_of_ble_eq_true ab
    have bc : b < c := Nat.le_of_ble_eq_true bc
    have cd : c < d := Nat.le_of_ble_eq_true cd
    have dn : d < n := Nat.le_of_ble_eq_true dn
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega

theorem isCode_of_nodup {n : Nat} {C : List (List Nat)} (word : ∀ w ∈ C, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n)
    (nd : (C.flatMap (keys n)).Nodup) : IsCode n C := by
  have nd := List.pairwise_flatMap.1 nd
  refine ⟨word, fun w hw t t0 tn => ?_, nd.2.imp_of_mem fun {w w'} hw hw' H t _ => ?_⟩
  · refine Nat.le_of_not_lt fun c => ?_
    obtain ⟨p, hp, q, hq, e, e1, l⟩ := meet (word w hw) (word w hw).1 c
    have := inj_of_nodup_map (nd.1 w hw) hp hq e
    subst this
    exact shift_ne l t0 tn e1.symm
  · refine Nat.le_of_not_lt fun c => ?_
    obtain ⟨p, hp, q, hq, e, _⟩ := meet (word w hw) (word w' hw').1 c
    exact H _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_map.2 ⟨q, hq, rfl⟩) e

theorem isCode_of_check {n : Nat} {C : List (List Nat)} (h : check n C = true) : IsCode n C := by
  rw [check, Bool.and_eq_true, List.all_eq_true] at h
  exact isCode_of_nodup (fun w hw => word_of_ok (h.1 w hw)) (scan_spec _ _ h.2).1

end Ooc
