/-
  Large sets of Kirkman triple systems of orders 57 and 87
  16 December 2026. Lean 4.37.0 and its standard library.
  Check this self-contained file with: lean Kirkman.lean

  The statement is IsLKTS. The general proof is verify_sound. The last
  declarations give the two starter tables and the joint existence result.
  The statement below uses literal incidences in lists. The bit masks and
  directed differences used to certify a starter occur only in the proof.
-/
import Std

namespace Kirkman

abbrev Trio := Nat × Nat × Nat
abbrev Day := List Trio
abbrev Schedule := List Day

def people (t : Trio) : List Nat := [t.1, t.2.1, t.2.2]

def together (x y : Nat) (t : Trio) : Bool :=
  (people t).contains x && (people t).contains y

def together3 (x y z : Nat) (t : Trio) : Bool :=
  together x y t && (people t).contains z

/-- One schedule. Each day partitions the people, and each pair meets once. -/
def IsKTS (v : Nat) (w : Schedule) : Prop :=
  w.length = (v - 1) / 2 ∧
  (∀ d ∈ w, d.length = v / 3 ∧ (d.flatMap people).Perm (List.range v)) ∧
  (∀ x y : Nat, x < y → y < v → w.flatten.countP (together x y) = 1)

/-- A large set. Each unordered triple occurs exactly once across all schedules. -/
def IsLKTS (v : Nat) (W : List Schedule) : Prop :=
  W.length = v - 2 ∧
  (∀ w ∈ W, IsKTS v w) ∧
  (∀ x y z : Nat, x < y → y < z → z < v →
    W.flatten.flatten.countP (together3 x y z) = 1)

section Masks

/-- Bit i is set exactly when i occurs. The length test in 'complete' is essential. -/
def marks : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| marks xs

def complete (n : Nat) (xs : List Nat) : Bool :=
  xs.length == n && marks xs == (1 <<< n) - 1

theorem bit_marks (xs : List Nat) (i : Nat) :
    (marks xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [marks]
  | cons a t ih =>
    simp [marks, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih, eq_comm (a := a)]

theorem perm_of_cover {as bs : List Nat} (nd : as.Nodup) (h : as ⊆ bs)
    (hl : as.length = bs.length) : bs.Perm as := by
  induction as generalizing bs with
  | nil => have hb : bs = [] := List.length_eq_zero_iff.mp hl.symm; simp [hb]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    have hab : a ∈ bs := h (List.mem_cons_self ..)
    refine (List.perm_cons_erase hab).trans (.cons a (ih ht ?_ ?_))
    · intro x hx
      have hx' : x ≠ a := by intro e; subst x; contradiction
      exact (List.mem_erase_of_ne hx').mpr (h (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem hab, ← hl, List.length_cons, Nat.add_sub_cancel]

theorem complete_perm {n : Nat} {xs : List Nat} (h : complete n xs = true) :
    xs.Perm (List.range n) := by
  simp only [complete, Bool.and_eq_true, beq_iff_eq] at h
  refine perm_of_cover List.nodup_range ?_ (by simp [h.1])
  intro i hi
  rw [← bit_marks, h.2, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (List.mem_range.mp hi)

abbrev Pair := Nat × Nat

/-- Invalid inputs receive a code outside the square. -/
def encode (n : Nat) (p : Pair) : Nat :=
  if p.1 < n ∧ p.2 < n then p.1 + n * p.2 else n * n

/-- The diagonal is not required. In the anchored test the two axes are
    excluded as well. Fill those cells once before testing the square. -/
def padding (n : Nat) (anchored : Bool) : List Pair :=
  (List.range n).flatMap fun i =>
    if anchored && i != 0 then [(i,i), (0,i), (i,0)] else [(i,i)]

def grid (n : Nat) (anchored : Bool) (ps : List Pair) : Bool :=
  complete (n*n) ((ps ++ padding n anchored).map (encode n))

theorem code_lt {n x y : Nat} (hx : x < n) (hy : y < n) :
    x + n * y < n * n := by
  have h := Nat.mul_le_mul_left n hy
  rw [Nat.mul_succ] at h
  omega

theorem code_eq {n x y : Nat} (hx : x < n) (hy : y < n) (p : Pair) :
    encode n p = x + n * y ↔ p = (x,y) := by
  rcases p with ⟨a,b⟩
  constructor
  · unfold encode
    simp only
    split
    · rename_i h
      intro e
      have eh := congrArg (fun k => k % n) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h.1] at eh
      have eh' := congrArg (fun k => k / n) e
      simp only [Nat.add_mul_div_left _ _ (y := n) (by omega : 0 < n), Nat.div_eq_of_lt hx,
        Nat.div_eq_of_lt h.1, Nat.zero_add] at eh'
      exact Prod.ext eh eh'
    · have := code_lt hx hy
      omega
  · intro e; cases e
    simp [encode, hx, hy]

theorem grid_count {n x y : Nat} {a : Bool} {ps : List Pair}
    (h : grid n a ps = true) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (hnz : a = true → x ≠ 0 ∧ y ≠ 0) : ps.count (x,y) = 1 := by
  have e := (complete_perm h).count_eq (x + n*y)
  rw [List.count_range, ite_eq_left (code_lt hx hy)] at e
  have ce : ((ps ++ padding n a).map (encode n)).count (x + n*y) =
      (ps ++ padding n a).count (x,y) := by
    rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
    apply List.countP_congr
    intro p _
    simp only [Function.comp_apply, beq_iff_eq, code_eq hx hy]
  have hout : (x,y) ∉ padding n a := by
    intro hm
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
    split at hi <;> simp at hi <;> grind
  rw [ce, List.count_append, List.count_eq_zero_of_not_mem hout, Nat.add_zero] at e
  exact e

end Masks

section Rotation

/-- Addition and subtraction modulo q on labels below q.
    Labels q and q+1 (and any larger inputs) are fixed. -/
def turn (q k i : Nat) : Nat :=
  if i < q then (if i+k < q then i+k else i+k-q) else i

def back (q k i : Nat) : Nat :=
  if i < q then (if k ≤ i then i-k else q+i-k) else i

def move (q k : Nat) (t : Trio) : Trio :=
  (turn q k t.1, turn q k t.2.1, turn q k t.2.2)

def rotate (q k : Nat) (w : Schedule) : Schedule := w.map (List.map (move q k))

def develop (q : Nat) (w : Schedule) : List Schedule :=
  (List.range q).map (fun k => rotate q k w)

variable {q k i j a b c x y z : Nat}

theorem turn_back (hk : k < q) (x : Nat) : turn q k (back q k x) = x := by
  unfold turn back
  (repeat' split) <;> omega

theorem back_turn (hk : k < q) (x : Nat) : back q k (turn q k x) = x := by
  unfold back turn
  (repeat' split) <;> omega

theorem turn_eq (hk : k < q) : turn q k i = j ↔ i = back q k j := by
  constructor
  · rintro rfl; exact (back_turn hk i).symm
  · rintro rfl; exact turn_back hk j

theorem back_ne (hk : k < q) (h : i ≠ j) : back q k i ≠ back q k j := by
  intro e
  apply h
  rw [← turn_back hk i, e, turn_back hk]

theorem back_lt_iff (hk : k < q) (i : Nat) :
    back q k i < q+2 ↔ i < q+2 := by
  unfold back
  (repeat' split) <;> omega

theorem back_lt (hk : k < q) (hi : i < q) : back q k i < q := by
  unfold back
  (repeat' split) <;> omega

theorem back_nz (hx : x < q) (h : x ≠ y) : back q x y ≠ 0 := by
  unfold back
  (repeat' split) <;> omega

theorem turn_range (hk : k < q) :
    ((List.range (q+2)).map (turn q k)).Perm (List.range (q+2)) := by
  rw [List.perm_iff_count]
  intro m
  rw [List.count_eq_countP, List.countP_map]
  have e : (List.range (q+2)).countP ((fun x => x == m) ∘ turn q k) =
      (List.range (q+2)).count (back q k m) := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro a _
    simp [turn_eq hk]
  simp only [e, List.count_range, back_lt_iff hk]

/-- When a becomes x, the other labels have identical offsets to the anchor. -/
theorem offset (hk : k < q) (ha : a < q) (b : Nat) :
    back q (turn q k a) (turn q k b) = back q a b := by
  unfold back turn
  simp only [ite_eq_left ha]
  (repeat' split) <;> omega

theorem anchor_match (hx : x < q) (hk : k < q) :
    turn q k a = x ↔ a < q ∧ k = back q a x := by
  unfold turn back
  (repeat' split) <;> omega

theorem other_match (hk : k < q) (ha : a < q) (he : turn q k a = x) :
    turn q k b = y ↔ back q a b = back q x y := by
  have hx : x < q := by rw [← he]; unfold turn; (repeat' split) <;> omega
  rw [← offset hk ha b, he]
  exact ⟨fun e => congrArg _ e, fun e => by
    rw [← turn_back hx (turn q k b), e, turn_back hx]⟩

end Rotation

section Incidences

def arcs (t : Trio) : List Pair :=
  let (a,b,c) := t
  [(a,b),(a,c),(b,a),(b,c),(c,a),(c,b)]

def orders (t : Trio) : List Trio :=
  let (a,b,c) := t
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

variable {q k x y z : Nat} {d : Day} {w : Schedule}

theorem day_distinct (h : (d.flatMap people).Perm (List.range (q+2))) :
    ∀ t ∈ d, (people t).Nodup := by
  have hn := h.symm.nodup List.nodup_range
  clear h
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    intro t ht
    rcases List.mem_cons.mp ht with e | e
    · exact e.symm ▸ hn.1
    · exact ih hn.2.1 _ e

theorem arcs_one (t : Trio) (hd : (people t).Nodup) (hne : x ≠ y) :
    (arcs t).count (x,y) = if together x y t then 1 else 0 := by
  rcases t with ⟨a,b,c⟩
  simp [people] at hd
  simp [arcs, together, people, List.count_cons]
  grind

theorem orders_one (t : Trio) (hd : (people t).Nodup) (hxy : x < y) (hyz : y < z) :
    (orders t).count (x,y,z) = if together3 x y z t then 1 else 0 := by
  rcases t with ⟨a,b,c⟩
  simp [people] at hd
  simp [orders, together3, together, people, List.count_cons]
  grind

theorem pair_total (ts : List Trio) (hd : ∀ t ∈ ts, (people t).Nodup) (hne : x ≠ y) :
    ts.countP (together x y) = (ts.flatMap arcs).count (x,y) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.countP_cons, List.flatMap_cons, List.count_append, arcs_one t (hd _ (by simp)) hne,
        ih (fun u hu => hd u (by simp [hu])), Nat.add_comm]

theorem trio_total (ts : List Trio) (hd : ∀ t ∈ ts, (people t).Nodup) (hxy : x < y) (hyz : y < z) :
    ts.countP (together3 x y z) = (ts.flatMap orders).count (x,y,z) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.countP_cons, List.flatMap_cons, List.count_append,
        orders_one t (hd _ (by simp)) hxy hyz, ih (fun u hu => hd u (by simp [hu])), Nat.add_comm]

theorem moved_day (hk : k < q) (h : (d.flatMap people).Perm (List.range (q+2))) :
    ((d.map (move q k)).flatMap people).Perm (List.range (q+2)) := by
  have e := (h.map (turn q k)).trans (turn_range hk)
  rw [List.map_flatMap] at e
  rw [List.flatMap_map]
  exact e

theorem moved_arcs (q k : Nat) (w : Schedule) :
    ((rotate q k w).flatten.flatMap arcs) =
    (w.flatten.flatMap arcs).map (fun p => (turn q k p.1, turn q k p.2)) := by
  unfold rotate
  rw [← List.map_flatten, List.flatMap_map, List.map_flatMap]
  rfl

theorem moved_orders (q k : Nat) (w : Schedule) :
    ((rotate q k w).flatten.flatMap orders) = (w.flatten.flatMap orders).map (move q k) := by
  unfold rotate
  rw [← List.map_flatten, List.flatMap_map, List.map_flatMap]
  rfl

theorem moved_pair_count (hk : k < q) (ps : List Pair) (x y : Nat) :
    (ps.map (fun p => (turn q k p.1, turn q k p.2))).count (x,y) =
    ps.count (back q k x, back q k y) := by
  rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  rintro ⟨a,b⟩ _
  simp [turn_eq hk]

end Incidences

section Anchors

/-- Keep the orders with a finite first label, and subtract that label
    from the other two. The fixed points pass through unchanged. -/
def anchor (q : Nat) (t : Trio) : Option Pair :=
  if t.1 < q then some (back q t.1 t.2.1, back q t.1 t.2.2) else none

variable {q k x y z : Nat}

/-- A target with finite first label specifies the translating shift uniquely. -/
theorem event (hx : x < q) (hk : k < q) (t : Trio) :
    move q k t = (x,y,z) ↔
      k = back q t.1 x ∧ anchor q t = some (back q x y, back q x z) := by
  obtain ⟨a,b,c⟩ := t
  simp only [move, Prod.mk.injEq, anchor]
  by_cases ha : a < q
  · rw [ite_eq_left ha, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨e,u,v⟩
      exact ⟨((anchor_match hx hk).mp e).2,
        (other_match hk ha e).mp u, (other_match hk ha e).mp v⟩
    · rintro ⟨e,u,v⟩
      have ht := (anchor_match hx hk).mpr ⟨ha,e⟩
      exact ⟨ht, (other_match hk ha ht).mpr u, (other_match hk ha ht).mpr v⟩
  · simp [ha, anchor_match hx hk]

theorem event_count (hx : x < q) (t : Trio) (y z : Nat) :
    ((List.range q).map (fun k => move q k t)).count (x,y,z) =
    if anchor q t == some (back q x y, back q x z) then 1 else 0 := by
  rw [List.count_eq_countP, List.countP_map]
  by_cases h : anchor q t = some (back q x y, back q x z)
  · have ha : t.1 < q := by unfold anchor at h; split at h <;> simp_all
    have ec : (List.range q).count (back q t.1 x) = 1 := by
      simp [List.count_range, back_lt ha hx]
    simp only [h, beq_self_eq_true, ite_true]
    refine Eq.trans ?_ ec
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro k hk
    simp [event hx (List.mem_range.mp hk), h]
  · simp only [beq_iff_eq, h, ite_false]
    rw [List.countP_eq_zero]
    intro k hk
    simp [event hx (List.mem_range.mp hk), h]

theorem split_count (ks : List Nat) (t u : Trio) (ts : List Trio) (q : Nat) :
    (ks.flatMap (fun k => (t :: ts).map (move q k))).count u =
    (ks.map (fun k => move q k t)).count u +
    (ks.flatMap (fun k => ts.map (move q k))).count u := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons] at ih
    simp only [List.flatMap_cons, List.map_cons, List.count_append, List.count_cons, ih]
    omega

theorem anchor_count (hx : x < q) (ts : List Trio) (y z : Nat) :
    ((List.range q).flatMap (fun k => ts.map (move q k))).count (x,y,z) =
      (ts.filterMap (anchor q)).count (back q x y, back q x z) := by
  rw [List.count_filterMap]
  induction ts with
  | nil => exact List.count_eq_zero_of_not_mem (by simp)
  | cons t ts ih =>
    rw [split_count, event_count hx, ih, List.countP_cons, Nat.add_comm]

theorem development_orders (q : Nat) (w : Schedule) :
    ((develop q w).flatten.flatten.flatMap orders) =
    (List.range q).flatMap (fun k => (w.flatten.flatMap orders).map (move q k)) := by
  have eqn (W : List Schedule) :
      W.flatten.flatten.flatMap orders = W.flatMap (fun s => s.flatten.flatMap orders) := by
    induction W with
    | nil => rfl
    | cons s W ih => simp [List.flatten_append, ih]
  rw [eqn, develop, List.flatMap_map]
  simp only [moved_orders]

end Anchors

/-- The small certificate. The result of this function is proved sufficient
    for the full incidence statement by 'verify_sound'. -/
def verify (q : Nat) (w : Schedule) : Bool :=
  w.length == (q+1)/2 &&
  w.all (fun d => d.length == (q+2)/3 && complete (q+2) (d.flatMap people)) &&
  grid (q+2) false (w.flatten.flatMap arcs) &&
  grid (q+2) true ((w.flatten.flatMap orders).filterMap (anchor q))

theorem verify_sound {q : Nat} {w : Schedule} (h : verify q w = true) :
    IsLKTS (q+2) (develop q w) := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨len,days⟩,pairs⟩,triples⟩ := h
  have hw : ∀ s ∈ develop q w, IsKTS (q+2) s := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    replace hk := List.mem_range.mp hk
    have hd : ∀ d ∈ rotate q k w, d.length = (q+2)/3 ∧
        (d.flatMap people).Perm (List.range (q+2)) := by
      intro d hm
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      exact ⟨by rw [List.length_map, (days _ he).1], moved_day hk (complete_perm (days _ he).2)⟩
    refine ⟨by simp [rotate, len], hd, ?_⟩
    intro x y hxy hy
    have hn : ∀ t ∈ (rotate q k w).flatten, (people t).Nodup := by
      intro t ht
      obtain ⟨d,hm,hmem⟩ := List.mem_flatten.mp ht
      exact day_distinct (hd _ hm).2 t hmem
    rw [pair_total _ hn (Nat.ne_of_lt hxy), moved_arcs, moved_pair_count hk]
    exact grid_count pairs ((back_lt_iff hk x).mpr (Nat.lt_trans hxy hy))
      ((back_lt_iff hk y).mpr hy) (back_ne hk (Nat.ne_of_lt hxy)) (by simp)
  refine ⟨by simp [develop], hw, ?_⟩
  intro x y z hxy hyz hz
  have hx : x < q := by omega
  have hn : ∀ t ∈ (develop q w).flatten.flatten, (people t).Nodup := by
    intro t ht
    obtain ⟨d,hd,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨s,hs,hd⟩ := List.mem_flatten.mp hd
    exact day_distinct ((hw _ hs).2.1 _ hd).2 t ht
  rw [trio_total _ hn hxy hyz, development_orders, anchor_count hx]
  exact grid_count triples ((back_lt_iff hx y).mpr (Nat.lt_trans hyz hz))
    ((back_lt_iff hx z).mpr hz) (back_ne hx (Nat.ne_of_lt hyz))
    (fun _ => ⟨back_nz hx (Nat.ne_of_lt hxy), back_nz hx (by omega)⟩)


/-- One explicit schedule on labels 0 through 56. -/
def starter57 : Schedule := [
  [(0,1,54), (2,22,31), (3,10,42), (4,21,30), (5,7,43), (6,16,38),
   (8,15,32), (9,20,26), (11,18,36), (12,48,50), (13,45,52), (14,27,56),
   (17,39,49), (19,37,44), (23,40,47), (24,33,53), (25,34,51), (28,41,55),
   (29,35,46)],
  [(0,2,53), (1,27,55), (3,8,44), (4,19,32), (5,13,37), (6,15,34),
   (7,14,24), (9,22,39), (10,20,25), (11,47,52), (12,17,26), (16,33,46),
   (18,42,50), (21,40,49), (23,36,51), (28,54,56), (29,38,43), (30,35,45),
   (31,41,48)],
  [(0,3,52), (1,24,30), (2,13,40), (4,23,28), (5,17,33), (6,12,37),
   (7,41,56), (8,16,21), (9,11,35), (10,19,26), (14,48,55), (15,42,53),
   (18,43,49), (20,44,46), (22,38,50), (25,31,54), (27,32,51), (29,36,45),
   (34,39,47)],
  [(0,4,51), (1,10,44), (2,7,46), (3,13,39), (5,21,29), (6,14,35),
   (8,19,28), (9,48,53), (11,45,54), (12,18,25), (15,17,23), (16,42,52),
   (20,41,49), (22,24,56), (26,34,50), (27,36,47), (30,37,43), (31,33,55),
   (32,38,40)],
  [(0,5,50), (1,53,56), (2,54,55), (3,22,30), (4,9,42), (6,20,29),
   (7,21,27), (8,10,37), (11,12,32), (13,46,51), (14,17,19), (15,16,24),
   (18,45,47), (23,43,44), (25,33,52), (26,35,49), (28,34,48), (31,39,40),
   (36,38,41)],
  [(0,6,49), (1,25,29), (2,15,38), (3,19,33), (4,14,47), (5,45,55),
   (7,16,32), (8,41,51), (9,18,28), (10,50,56), (11,20,24), (12,34,42),
   (13,21,43), (17,40,53), (22,36,52), (23,39,48), (26,30,54), (27,37,46),
   (31,35,44)],
  [(0,7,48), (1,19,35), (2,25,28), (3,18,34), (4,10,41), (5,12,38),
   (6,9,40), (8,23,24), (11,22,55), (13,16,26), (14,45,51), (15,46,49),
   (17,43,50), (20,36,54), (21,37,52), (27,30,53), (29,39,42), (31,32,47),
   (33,44,56)],
  [(0,8,47), (1,18,46), (2,10,43), (3,4,48), (5,24,26), (6,21,28),
   (7,51,52), (9,37,54), (11,14,30), (12,45,53), (13,19,23), (15,20,56),
   (16,17,22), (25,41,44), (27,34,49), (29,31,50), (32,36,42), (33,38,39),
   (35,40,55)],
  [(0,9,46), (1,31,34), (2,4,49), (3,17,35), (5,14,36), (6,51,53),
   (7,15,33), (8,11,26), (10,18,27), (12,13,30), (16,23,55), (19,41,50),
   (20,38,52), (21,24,54), (22,40,48), (25,42,43), (28,37,45), (29,44,47),
   (32,39,56)],
  [(0,10,45), (1,8,36), (2,24,29), (3,6,46), (4,7,34), (5,18,32),
   (9,49,52), (11,38,56), (12,15,28), (13,20,22), (14,16,25), (17,44,55),
   (19,47,54), (21,48,51), (23,37,50), (26,31,53), (27,40,43), (30,39,41),
   (33,35,42)],
  [(0,11,44), (1,14,40), (2,17,36), (3,24,28), (4,6,45), (5,16,34),
   (7,23,25), (8,18,29), (9,13,33), (10,49,51), (12,20,55), (15,41,54),
   (19,38,53), (21,39,50), (22,42,46), (26,37,47), (27,31,52), (30,32,48),
   (35,43,56)],
  [(0,12,43), (1,5,49), (2,16,37), (3,23,29), (4,15,36), (6,50,54),
   (7,13,35), (8,14,33), (9,21,25), (10,24,55), (11,17,27), (18,39,53),
   (19,40,51), (20,42,48), (22,41,47), (26,32,52), (28,38,44), (30,34,46),
   (31,45,56)],
  [(0,13,42), (1,3,51), (2,9,44), (4,52,54), (5,23,27), (6,8,31),
   (7,18,30), (10,12,33), (11,46,53), (14,15,26), (16,19,20), (17,21,56),
   (22,43,45), (24,47,49), (25,37,48), (28,32,50), (29,40,41), (34,38,55),
   (35,36,39)],
  [(0,14,41), (1,4,50), (2,8,45), (3,20,32), (5,51,54), (6,22,27),
   (7,12,36), (9,34,56), (10,47,53), (11,15,29), (13,17,25), (16,18,31),
   (19,43,48), (21,46,55), (23,35,52), (24,37,39), (26,40,44), (28,33,49),
   (30,38,42)],
  [(0,15,40), (1,11,43), (2,51,56), (3,25,27), (4,53,55), (5,19,31),
   (6,10,39), (7,22,26), (8,13,34), (9,14,32), (12,44,54), (16,45,49),
   (17,18,20), (21,42,47), (23,41,46), (24,36,50), (28,30,52), (29,33,48),
   (35,37,38)],
  [(0,16,39), (1,6,33), (2,23,30), (3,11,41), (4,13,38), (5,10,40),
   (7,20,28), (8,46,56), (9,47,55), (12,19,24), (14,44,52), (15,45,50),
   (17,42,51), (18,21,26), (22,49,54), (25,32,53), (27,35,48), (29,34,37),
   (31,36,43)],
  [(0,17,38), (1,26,28), (2,12,41), (3,49,55), (4,20,31), (5,8,42),
   (6,52,56), (7,11,37), (9,16,30), (10,22,23), (13,47,50), (14,43,53),
   (15,19,21), (18,44,48), (24,35,51), (25,39,46), (27,29,54), (32,33,45),
   (34,36,40)],
  [(0,18,37), (1,9,12), (2,26,27), (3,5,47), (4,16,35), (6,17,32),
   (7,19,55), (8,50,52), (10,15,30), (11,13,31), (14,22,34), (20,39,51),
   (21,33,41), (23,38,49), (24,42,44), (25,40,45), (28,29,53), (36,48,56),
   (43,46,54)],
  [(0,19,36), (1,20,23), (2,5,48), (3,9,43), (4,17,29), (6,24,25),
   (7,50,53), (8,39,55), (10,11,34), (12,46,52), (13,14,28), (15,18,22),
   (16,47,56), (21,44,45), (26,38,51), (27,41,42), (30,31,49), (32,35,54),
   (33,37,40)],
  [(0,20,35), (1,42,45), (2,21,32), (3,26,56), (4,12,39), (5,22,28),
   (6,18,41), (7,8,40), (9,17,24), (10,13,54), (11,19,25), (14,37,49),
   (15,47,48), (16,43,51), (23,34,53), (27,33,50), (29,52,55), (30,36,44),
   (31,38,46)],
  [(0,21,34), (1,22,32), (2,18,35), (3,7,45), (4,24,27), (5,11,39),
   (6,13,36), (8,9,38), (10,48,52), (12,14,29), (15,25,55), (16,44,50),
   (17,46,47), (19,42,49), (20,37,53), (23,33,54), (26,41,43), (28,31,51),
   (30,40,56)],
  [(0,22,33), (1,7,47), (2,19,34), (3,14,38), (4,25,26), (5,15,35),
   (6,43,55), (8,48,54), (9,23,45), (10,32,46), (11,16,28), (12,49,56),
   (13,18,24), (17,41,52), (20,40,50), (21,36,53), (27,39,44), (29,30,51),
   (31,37,42)],
  [(0,23,32), (1,13,41), (2,3,50), (4,37,56), (5,52,53), (6,11,48),
   (7,44,49), (8,17,30), (9,15,31), (10,21,35), (12,16,27), (14,42,54),
   (18,51,55), (19,22,29), (20,34,45), (24,40,46), (25,38,47), (26,33,36),
   (28,39,43)],
  [(0,24,31), (1,16,48), (2,11,42), (3,12,40), (4,5,46), (6,23,26),
   (7,39,54), (8,22,25), (9,50,51), (10,17,28), (13,44,53), (14,20,21),
   (15,43,52), (18,19,56), (27,38,45), (29,32,49), (30,33,47), (34,35,41),
   (36,37,55)],
  [(0,25,30), (1,15,39), (2,20,33), (3,21,31), (4,8,43), (5,6,44),
   (7,10,38), (9,19,27), (11,49,50), (12,47,51), (13,29,56), (14,18,23),
   (16,40,54), (17,45,48), (22,35,53), (24,34,52), (26,42,55), (28,36,46),
   (32,37,41)],
  [(0,26,29), (1,21,38), (2,14,39), (3,15,37), (4,22,44), (5,25,56),
   (6,7,42), (8,20,27), (9,10,36), (11,33,51), (12,23,31), (13,48,49),
   (16,41,53), (17,34,54), (18,40,52), (19,45,46), (24,32,43), (28,35,47),
   (30,50,55)],
  [(0,27,28), (1,17,37), (2,6,47), (3,16,36), (4,11,40), (5,20,30),
   (7,9,29), (8,49,53), (10,14,31), (12,21,22), (13,32,55), (15,44,51),
   (18,38,54), (19,39,52), (23,42,56), (24,41,45), (25,35,50), (26,46,48),
   (33,34,43)],
  [(0,55,56), (1,2,52), (3,53,54), (4,18,33), (5,9,41), (6,19,30),
   (7,17,31), (8,12,35), (10,16,29), (11,21,23), (13,15,27), (14,46,50),
   (20,43,47), (22,37,51), (24,38,48), (25,36,49), (26,39,45), (28,40,42),
   (32,34,44)]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified57 : verify 55 starter57 = true := by decide +kernel

theorem constructed57 : IsLKTS 57 (develop 55 starter57) :=
  verify_sound certified57

theorem exists_LKTS_57 : ∃ W, IsLKTS 57 W :=
  ⟨_, constructed57⟩

#print axioms exists_LKTS_57


/-- One explicit schedule on labels 0 through 86. -/
def starter87 : Schedule := [
  [(0,1,84), (2,29,54), (3,6,76), (4,19,62), (5,8,72), (7,20,58),
   (9,79,82), (10,32,43), (11,37,86), (12,33,40), (13,77,80), (14,30,41),
   (15,24,46), (16,22,47), (17,18,50), (21,28,36), (23,66,81), (25,26,34),
   (27,65,78), (31,56,83), (35,67,68), (38,63,69), (39,61,70), (42,53,75),
   (44,55,71), (45,52,73), (48,74,85), (49,57,64), (51,59,60)],
  [(0,2,83), (1,8,76), (3,33,49), (4,20,61), (5,13,67), (6,39,40),
   (7,10,68), (9,77,84), (11,26,48), (12,15,58), (14,16,55), (17,75,78),
   (18,72,80), (19,28,38), (21,23,41), (22,31,32), (24,65,81), (25,35,85),
   (27,70,73), (29,34,42), (30,69,71), (36,52,82), (37,59,74), (43,51,56),
   (44,62,64), (45,46,79), (47,57,66), (50,60,86), (53,54,63)],
  [(0,3,82), (1,57,62), (2,67,85), (4,32,83), (5,6,74), (7,54,64),
   (8,29,33), (9,52,59), (10,15,60), (11,79,80), (12,46,77), (13,44,73),
   (14,40,48), (16,63,76), (17,27,51), (18,49,86), (19,24,47), (20,30,35),
   (21,26,38), (22,34,39), (23,28,84), (25,70,75), (31,66,68), (36,53,81),
   (37,45,71), (41,61,78), (42,56,72), (43,58,69), (50,55,65)],
  [(0,4,81), (1,39,45), (2,11,72), (3,30,52), (5,16,64), (6,12,67),
   (7,15,63), (8,28,49), (9,26,50), (10,37,38), (13,74,83), (14,23,31),
   (17,25,43), (18,73,79), (19,32,34), (20,24,41), (21,69,80), (22,70,78),
   (27,29,85), (33,55,82), (35,59,76), (36,57,77), (40,46,84), (42,60,68),
   (44,61,65), (47,48,75), (51,53,66), (54,62,71), (56,58,86)],
  [(0,5,80), (1,24,60), (2,30,53), (3,54,79), (4,38,43), (6,31,82),
   (7,32,81), (8,37,40), (9,34,47), (10,13,62), (11,28,46), (12,21,52),
   (14,27,44), (15,20,50), (16,26,73), (17,29,49), (18,69,83), (19,33,67),
   (22,51,86), (23,72,75), (25,61,84), (35,65,70), (36,66,78), (39,57,74),
   (41,58,71), (42,76,85), (45,48,77), (55,56,59), (63,64,68)],
  [(0,6,79), (1,52,67), (2,38,45), (3,13,69), (4,24,57), (5,34,46),
   (7,25,53), (8,22,55), (9,10,66), (11,12,62), (14,42,49), (15,26,44),
   (16,72,82), (17,20,48), (18,33,84), (19,75,76), (21,29,35), (23,73,74),
   (27,31,86), (28,61,81), (30,63,77), (32,60,78), (36,43,71), (37,65,68),
   (39,51,80), (40,47,83), (41,59,70), (50,56,64), (54,58,85)],
  [(0,7,78), (1,28,56), (2,6,77), (3,11,71), (4,40,41), (5,75,85),
   (8,25,52), (9,42,54), (10,80,86), (12,18,55), (13,22,50), (14,74,82),
   (15,19,51), (16,21,48), (17,32,36), (20,26,39), (23,24,38), (27,60,83),
   (29,57,84), (30,67,73), (31,43,76), (33,58,79), (34,66,70), (35,63,72),
   (37,64,69), (44,45,81), (46,59,65), (47,61,62), (49,53,68)],
  [(0,8,77), (1,13,66), (2,42,51), (3,4,78), (5,20,60), (6,36,73),
   (7,49,69), (9,23,53), (10,30,45), (11,63,81), (12,14,24), (15,35,86),
   (16,19,84), (17,46,72), (18,44,68), (21,27,37), (22,62,76), (25,65,80),
   (26,28,31), (29,43,83), (32,56,82), (33,50,70), (34,48,58), (38,61,71),
   (39,64,67), (40,55,75), (41,47,85), (52,74,79), (54,57,59)],
  [(0,9,76), (1,5,79), (2,31,52), (3,24,58), (4,10,71), (6,80,84),
   (7,38,40), (8,17,60), (11,15,59), (12,25,48), (13,21,46), (14,75,81),
   (16,20,49), (18,30,37), (19,42,44), (22,28,35), (23,33,39), (26,70,74),
   (27,61,82), (29,64,77), (32,66,72), (34,53,85), (36,65,69), (41,56,68),
   (43,54,73), (45,47,78), (50,57,63), (51,62,67), (55,83,86)],
  [(0,10,75), (1,30,54), (2,35,48), (3,18,34), (4,28,53), (5,14,66),
   (6,68,86), (7,39,79), (8,12,65), (9,16,60), (11,36,38), (13,26,41),
   (15,27,43), (17,22,81), (19,71,80), (20,73,77), (21,24,40), (23,44,63),
   (25,69,76), (29,67,74), (31,55,84), (32,46,57), (33,59,78), (37,50,83),
   (42,58,70), (45,61,64), (47,51,82), (49,72,85), (52,56,62)],
  [(0,11,74), (1,16,78), (2,23,60), (3,20,45), (4,22,69), (5,32,48),
   (6,24,55), (7,8,70), (9,33,43), (10,26,49), (12,39,84), (13,71,81),
   (14,17,64), (15,18,52), (19,31,35), (21,72,77), (25,62,83), (27,41,67),
   (28,44,58), (29,63,86), (30,61,79), (34,38,68), (36,59,75), (37,53,80),
   (40,65,82), (42,46,47), (50,54,66), (51,73,76), (56,57,85)],
  [(0,12,73), (1,9,75), (2,24,59), (3,14,68), (4,36,45), (5,33,47),
   (6,22,57), (7,18,60), (8,27,50), (10,76,84), (11,23,51), (13,30,42),
   (15,31,39), (16,53,86), (17,71,82), (19,29,37), (20,21,44), (25,67,78),
   (26,61,83), (28,63,79), (32,69,85), (34,62,74), (35,58,77), (38,52,80),
   (40,49,81), (41,64,65), (43,55,72), (46,54,70), (48,56,66)],
  [(0,13,72), (1,20,64), (2,40,43), (3,31,51), (4,11,70), (5,9,71),
   (6,32,47), (7,23,55), (8,18,59), (10,29,46), (12,16,57), (14,76,80),
   (15,74,81), (17,33,35), (19,25,41), (21,65,84), (22,27,36), (24,37,85),
   (26,67,77), (28,69,73), (30,62,78), (34,54,82), (38,53,79), (39,56,75),
   (42,45,83), (44,60,66), (48,61,86), (49,58,63), (50,52,68)],
  [(0,14,71), (1,42,77), (2,27,56), (3,44,83), (4,33,48), (5,10,70),
   (6,38,41), (7,59,86), (8,43,84), (9,18,58), (11,19,55), (12,23,50),
   (13,31,36), (15,75,80), (16,24,45), (17,67,76), (20,68,82), (21,78,81),
   (22,26,37), (25,28,32), (29,39,52), (30,66,74), (34,64,72), (35,62,73),
   (40,61,69), (46,63,85), (47,49,79), (51,54,65), (53,57,60)],
  [(0,15,70), (1,35,49), (2,21,62), (3,27,55), (4,9,72), (5,37,43),
   (6,10,69), (7,22,56), (8,24,53), (11,20,54), (12,28,45), (13,33,64),
   (14,25,46), (16,75,79), (17,34,44), (18,23,29), (19,68,83), (26,76,78),
   (30,58,82), (31,65,74), (32,38,86), (36,67,84), (39,60,71), (40,57,73),
   (41,51,63), (42,48,80), (47,77,81), (50,59,61), (52,66,85)],
  [(0,16,69), (1,12,22), (2,9,74), (3,32,50), (4,21,60), (5,18,62),
   (6,30,49), (7,33,45), (8,19,58), (10,28,47), (11,76,83), (13,59,85),
   (14,20,51), (15,29,41), (17,31,37), (23,67,80), (24,39,42), (25,64,81),
   (26,72,86), (27,66,77), (34,65,71), (35,53,82), (36,55,79), (38,57,75),
   (40,52,78), (43,46,61), (44,56,70), (48,54,68), (63,73,84)],
  [(0,17,68), (1,47,72), (2,22,61), (3,23,59), (4,77,86), (5,36,44),
   (6,28,51), (7,35,43), (8,81,85), (9,31,45), (10,11,64), (12,20,53),
   (13,38,84), (14,15,56), (16,30,39), (18,19,48), (21,74,75), (24,63,83),
   (25,27,33), (26,62,82), (29,70,71), (32,65,73), (34,57,79), (37,66,67),
   (40,54,76), (41,49,80), (42,50,78), (46,55,69), (52,58,60)],
  [(0,18,67), (1,3,81), (2,19,64), (4,82,84), (5,29,51), (6,21,58),
   (7,30,48), (8,79,83), (9,27,49), (10,22,53), (11,35,39), (12,72,76),
   (13,25,47), (14,26,45), (15,16,54), (17,28,40), (20,62,85), (23,65,86),
   (24,44,52), (31,69,70), (32,63,75), (33,60,77), (34,56,80), (36,61,68),
   (37,55,78), (38,59,73), (41,43,66), (42,57,71), (46,50,74)],
  [(0,19,66), (1,17,86), (2,39,44), (3,26,56), (4,30,51), (5,7,73),
   (6,9,70), (8,20,57), (10,33,42), (11,27,47), (12,78,80), (13,18,54),
   (14,21,50), (15,76,79), (16,32,37), (22,23,40), (24,25,36), (28,65,77),
   (29,59,82), (31,67,72), (34,55,81), (35,64,71), (38,58,74), (41,46,83),
   (43,52,75), (45,62,63), (48,53,69), (49,60,61), (68,84,85)],
  [(0,20,65), (1,33,51), (2,50,84), (3,40,42), (4,8,73), (5,27,53),
   (6,25,54), (7,14,19), (9,13,63), (10,36,39), (11,18,61), (12,17,56),
   (15,55,66), (16,67,70), (21,68,76), (22,71,77), (23,64,85), (24,72,74),
   (26,29,30), (28,34,78), (31,60,79), (32,58,80), (35,52,83), (37,41,57),
   (38,44,48), (43,45,82), (46,49,75), (47,59,69), (62,81,86)],
  [(0,21,64), (1,25,59), (2,4,79), (3,28,85), (5,38,42), (6,81,83),
   (7,11,67), (8,23,54), (9,32,44), (10,24,51), (12,30,43), (13,20,52),
   (14,35,36), (15,22,48), (16,29,40), (17,73,80), (18,74,78), (19,27,39),
   (26,60,84), (31,62,77), (33,65,72), (34,61,75), (37,63,70), (41,53,76),
   (45,56,69), (46,58,66), (47,55,68), (49,50,71), (57,82,86)],
  [(0,22,63), (1,14,70), (2,17,66), (3,10,72), (4,5,76), (6,34,45),
   (7,16,62), (8,9,68), (11,30,44), (12,59,64), (13,75,82), (15,71,84),
   (18,25,42), (19,50,85), (20,27,38), (21,49,83), (23,69,78), (24,26,35),
   (28,39,86), (29,53,73), (31,48,57), (32,61,77), (33,56,81), (36,54,80),
   (37,46,52), (40,51,79), (41,55,74), (43,60,67), (47,58,65)],
  [(0,23,62), (1,6,63), (2,37,81), (3,43,64), (4,13,68), (5,15,65),
   (7,44,74), (8,32,45), (9,28,48), (10,25,50), (11,16,58), (12,41,82),
   (14,29,47), (17,79,84), (18,26,46), (19,49,52), (20,70,80), (21,22,42),
   (24,30,31), (27,57,76), (33,36,86), (34,67,69), (35,60,75), (38,66,83),
   (39,59,72), (40,53,77), (51,78,85), (54,55,61), (56,71,73)],
  [(0,24,61), (1,15,69), (2,46,86), (3,5,77), (4,14,67), (6,20,59),
   (7,21,57), (8,80,82), (9,78,83), (10,35,40), (11,31,73), (12,27,81),
   (13,16,51), (17,39,85), (18,28,64), (19,30,36), (22,74,84), (23,25,37),
   (26,65,79), (29,58,68), (32,49,55), (33,66,71), (34,43,63), (38,56,76),
   (41,42,52), (44,54,72), (45,50,75), (47,53,70), (48,60,62)],
  [(0,25,60), (1,38,46), (2,76,82), (3,9,73), (4,7,29), (5,23,57),
   (6,48,65), (8,35,42), (10,14,61), (11,13,56), (12,32,51), (15,30,40),
   (16,68,81), (17,19,59), (18,36,85), (20,37,79), (21,31,33), (22,41,72),
   (24,71,75), (26,63,66), (27,69,74), (28,62,80), (34,52,86), (39,58,83),
   (43,50,77), (44,47,84), (45,55,70), (49,54,67), (53,64,78)],
  [(0,26,59), (1,11,68), (2,16,33), (3,39,53), (4,49,66), (5,30,50),
   (6,13,61), (7,46,82), (8,38,64), (9,17,69), (10,27,48), (12,19,86),
   (14,72,84), (15,28,42), (18,76,81), (20,25,40), (21,73,85), (22,29,44),
   (23,34,83), (24,67,79), (31,71,78), (32,41,62), (35,55,80), (36,56,63),
   (37,58,75), (43,57,70), (45,60,65), (47,54,74), (51,52,77)],
  [(0,27,58), (1,23,61), (2,18,65), (3,36,46), (4,25,56), (5,26,54),
   (6,8,71), (7,28,50), (9,22,64), (10,12,63), (11,34,40), (13,19,53),
   (14,77,79), (15,21,32), (16,17,52), (20,67,83), (24,62,84), (29,66,75),
   (30,70,85), (31,59,80), (33,68,69), (35,57,78), (37,47,76), (38,60,72),
   (39,49,82), (41,48,81), (42,55,73), (43,44,86), (45,51,74)],
  [(0,28,57), (1,21,43), (2,14,69), (3,8,74), (4,6,75), (5,39,41),
   (7,12,66), (9,20,56), (10,79,81), (11,77,82), (13,17,55), (15,33,37),
   (16,71,83), (18,32,35), (19,73,78), (22,25,38), (23,26,36), (24,27,34),
   (29,65,76), (30,68,72), (31,40,85), (42,64,84), (44,46,80), (45,54,86),
   (47,60,63), (48,52,70), (49,59,62), (50,53,67), (51,58,61)],
  [(0,29,56), (1,36,48), (2,12,71), (3,21,61), (4,26,55), (5,17,63),
   (6,35,44), (7,31,47), (8,69,86), (9,25,51), (10,23,52), (11,32,42),
   (13,15,57), (14,73,83), (16,77,85), (18,27,40), (19,20,46), (22,68,80),
   (24,64,82), (28,70,72), (30,59,81), (33,62,75), (34,60,76), (37,49,84),
   (38,54,78), (39,65,66), (41,50,79), (43,53,74), (45,58,67)],
  [(0,30,55), (1,10,74), (2,36,47), (3,25,57), (4,15,85), (5,35,45),
   (6,18,66), (7,37,51), (8,13,34), (9,67,86), (11,75,84), (12,44,79),
   (14,52,54), (16,31,38), (17,41,77), (19,70,81), (20,23,42), (21,63,71),
   (22,24,49), (26,27,32), (28,60,82), (29,69,72), (33,61,76), (39,68,73),
   (40,50,80), (43,62,65), (46,56,78), (48,64,83), (53,58,59)],
  [(0,31,54), (1,26,58), (2,34,49), (3,22,60), (4,17,74), (5,19,61),
   (6,15,64), (7,76,77), (8,44,78), (9,12,29), (10,65,85), (11,33,41),
   (13,35,37), (14,28,43), (16,27,42), (18,38,39), (20,75,86), (21,70,79),
   (23,30,32), (24,66,80), (25,63,82), (36,51,83), (40,59,71), (45,57,68),
   (46,73,81), (47,56,67), (48,50,72), (52,69,84), (53,55,62)],
  [(0,32,53), (1,37,82), (2,8,75), (3,48,84), (4,12,34), (5,25,55),
   (6,16,43), (7,9,24), (10,77,83), (11,29,45), (13,76,86), (14,57,65),
   (15,38,49), (17,21,47), (18,31,41), (19,22,54), (20,28,71), (23,27,35),
   (26,33,85), (30,60,80), (36,64,70), (39,63,78), (40,56,74), (42,69,79),
   (44,59,67), (46,51,68), (50,58,62), (52,72,81), (61,66,73)],
  [(0,33,52), (1,4,80), (2,20,63), (3,37,62), (5,81,84), (6,26,53),
   (7,17,61), (8,10,67), (9,30,46), (11,43,85), (12,35,38), (13,14,58),
   (15,34,36), (16,28,41), (18,75,77), (19,21,45), (22,65,83), (23,48,82),
   (24,68,78), (25,29,31), (27,71,72), (32,59,79), (39,55,76), (40,64,66),
   (42,74,86), (44,57,69), (47,50,73), (49,51,70), (54,56,60)],
  [(0,34,51), (1,40,44), (2,26,57), (3,16,66), (4,31,50), (5,12,68),
   (6,7,72), (8,15,62), (9,37,39), (10,17,58), (11,21,53), (13,78,79),
   (14,33,38), (18,24,43), (19,69,82), (20,29,36), (22,73,75), (23,70,77),
   (25,30,86), (27,63,80), (28,59,83), (32,64,74), (35,54,81), (41,45,84),
   (42,61,67), (46,48,76), (47,52,71), (49,56,65), (55,60,85)],
  [(0,35,50), (1,31,53), (2,15,68), (3,7,75), (4,42,59), (5,11,69),
   (6,23,56), (8,36,41), (9,19,57), (10,78,82), (12,61,85), (13,27,45),
   (14,34,37), (16,74,80), (17,70,83), (18,20,47), (21,25,39), (22,30,33),
   (24,73,86), (26,43,81), (28,66,76), (29,62,79), (32,54,84), (38,65,67),
   (40,58,72), (44,49,77), (46,60,64), (48,51,71), (52,55,63)],
  [(0,36,49), (1,34,50), (2,5,78), (3,29,38), (4,37,44), (6,14,85),
   (7,80,83), (8,11,66), (9,15,61), (10,21,54), (12,26,47), (13,39,43),
   (16,18,56), (17,23,45), (19,74,77), (20,32,33), (22,46,67), (24,70,76),
   (25,72,73), (27,28,30), (31,64,75), (35,51,84), (40,62,68), (41,60,69),
   (42,81,82), (48,59,63), (52,53,65), (55,57,58), (71,79,86)],
  [(0,37,48), (1,18,71), (2,28,55), (3,17,65), (4,39,47), (5,24,56),
   (6,33,46), (7,26,52), (8,14,63), (9,35,41), (10,16,59), (11,25,49),
   (12,54,69), (13,32,40), (15,77,78), (19,23,43), (20,31,34), (21,67,82),
   (22,79,85), (27,68,75), (29,61,80), (30,57,83), (36,60,74), (38,51,81),
   (42,62,66), (44,50,76), (45,53,72), (58,64,73), (70,84,86)],
  [(0,38,47), (1,19,65), (2,10,73), (3,41,86), (4,27,54), (5,28,52),
   (6,29,50), (7,36,42), (8,26,51), (9,21,55), (11,14,60), (12,75,83),
   (13,24,48), (15,17,53), (16,23,46), (18,22,45), (20,66,84), (25,71,74),
   (30,64,76), (31,58,81), (32,68,70), (33,57,80), (34,59,77), (35,56,79),
   (37,61,72), (39,62,69), (40,63,67), (43,49,78), (44,82,85)],
  [(0,39,46), (1,2,32), (3,12,70), (4,18,63), (5,22,58), (6,37,42),
   (7,71,85), (8,21,56), (9,11,65), (10,31,44), (13,23,49), (14,78,86),
   (15,73,82), (16,34,35), (17,30,38), (19,26,40), (20,74,76), (24,28,33),
   (25,68,77), (27,64,79), (29,60,81), (36,62,72), (41,54,75), (43,47,80),
   (45,59,66), (48,55,67), (50,51,69), (52,57,61), (53,83,84)],
  [(0,40,45), (1,83,85), (2,7,41), (3,15,67), (4,52,64), (5,31,49),
   (6,17,62), (8,30,47), (9,80,81), (10,19,56), (11,24,50), (12,13,60),
   (14,32,39), (16,25,44), (18,70,82), (20,22,43), (21,66,86), (23,68,79),
   (26,69,75), (27,59,84), (28,37,54), (29,48,78), (33,34,73), (35,61,74),
   (36,58,76), (38,55,77), (42,63,65), (46,53,71), (51,57,72)],
  [(0,41,44), (1,7,27), (2,13,70), (3,35,47), (4,16,65), (5,40,86),
   (6,19,60), (8,31,46), (9,14,62), (10,18,57), (11,22,52), (12,36,37),
   (15,72,83), (17,26,42), (20,69,81), (21,30,34), (23,71,76), (24,29,32),
   (25,66,79), (28,67,75), (33,63,74), (38,50,82), (39,54,77), (43,59,68),
   (45,80,85), (48,49,73), (51,55,64), (53,56,61), (58,78,84)],
  [(0,42,43), (1,41,73), (2,3,80), (4,23,58), (5,82,83), (6,11,78),
   (7,34,84), (8,39,48), (9,38,85), (10,20,55), (12,49,74), (13,28,29),
   (14,22,59), (15,25,45), (16,36,50), (17,24,54), (18,21,51), (19,72,79),
   (26,68,71), (27,46,62), (30,65,75), (31,61,63), (32,52,76), (33,44,53),
   (35,66,69), (37,56,77), (40,60,70), (47,64,86), (57,67,81)],
  [(0,85,86), (1,29,55), (2,25,58), (3,19,63), (4,35,46), (5,21,59),
   (6,27,52), (7,13,65), (8,16,61), (9,36,40), (10,34,41), (11,17,57),
   (12,31,42), (14,18,53), (15,23,47), (20,72,78), (22,66,82), (24,69,77),
   (26,64,80), (28,68,74), (30,56,84), (32,67,71), (33,54,83), (37,60,73),
   (38,62,70), (39,50,81), (43,48,79), (44,51,75), (45,49,76)]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified87 : verify 85 starter87 = true := by decide +kernel

theorem constructed87 : IsLKTS 87 (develop 85 starter87) :=
  verify_sound certified87

theorem exists_LKTS_87 : ∃ W, IsLKTS 87 W :=
  ⟨_, constructed87⟩

#print axioms exists_LKTS_87

/-- Both orders have a single schedule that generates the entire large set
    by cyclic relabelling of all but two of the points. -/
theorem two_cyclic_constructions :
    ∃ A B : Schedule, IsLKTS 57 (develop 55 A) ∧ IsLKTS 87 (develop 85 B) :=
  ⟨starter57, starter87, constructed57, constructed87⟩

#print axioms two_cyclic_constructions

end Kirkman
