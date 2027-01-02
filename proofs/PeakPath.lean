/-!
Binary exceptional paths in research/boards/slot_peak.md.

A public path is read left to right. Internally p and w are stored
last letter first, so a marked w is a suffix of p. A view is the
actual finite tree of colors. A policy sees only the step and that
tree. The initial step deletes the observed bit by normalization.

The proof concerns the marked-path family. The counting duality and
the proof that all large extremizers have this shape are separate.
-/

namespace PeakPath

abbrev Word := List Bool

/-- For a path in forward order, every nonempty proper border must
    be preceded by the root bit. -/
def Borders (path : Word) (r : Bool) :=
  ∀ (u : Word) (b : Bool) (v : Word), path = u ++ b::v →
    v ≠ [] → v <+: path → b = r

def Good (p : Word) (r : Bool) :=
  ∀ (v : Word) (b : Bool) (u : Word), p = v ++ b::u →
    v ≠ [] → v <:+ p → b = r

theorem reverse_border (path : Word) (r : Bool) :
    Good path.reverse r ↔ Borders path r := by
  constructor
  · intro g u b v eq nv hv
    apply g v.reverse b u.reverse
    · simp [eq,List.reverse_append]
    · simpa using nv
    · exact List.reverse_suffix.mpr hv
  intro g v b u eq nv hv
  apply g u.reverse b v.reverse
  · have e := congrArg List.reverse eq
    simpa [List.reverse_append] using e
  · simpa using nv
  · simpa using (List.reverse_prefix.mpr hv)

variable {p u v w s : Word} {r b : Bool} {t n : Nat}

theorem unique_suffix (hu : u <:+ p) (hv : v <:+ p) (len : u.length = v.length) :
    u = v := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc⟩ := hv
  have eq := ha.trans hc.symm
  apply List.append_inj_right eq
  have := congrArg List.length eq
  simp only [List.length_append] at this
  omega

theorem nested (hv : v <:+ p) (len : s.length ≤ v.length) :
    s <:+ p ↔ s <:+ v := by
  constructor
  · intro hs
    have suffix := List.drop_suffix (v.length-s.length) v
    have eq := unique_suffix hs (suffix.trans hv) (by rw [List.length_drop]; omega)
    rw [eq]
    exact suffix
  exact fun h => h.trans hv

theorem suffix_append (s u v : Word) :
    (s ++ u) <:+ (v ++ u) ↔ s <:+ v := by
  constructor
  · rintro ⟨a,eq⟩
    rw [← List.append_assoc] at eq
    exact ⟨a,List.append_cancel_right eq⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,(List.append_assoc _ _ _).symm⟩

def color (p : Word) (r : Bool) : Word → Bool
  | [] => r
  | b::w => if b::w <:+ p then !b else b

inductive View where
  | tip (c : Bool)
  | node (c : Bool) (zero one : View)
  deriving DecidableEq

def view (p : Word) (r : Bool) : Nat → Word → View
  | 0, w => .tip (color p r w)
  | t+1, w => .node (color p r w) (view p r t (false::w)) (view p r t (true::w))

theorem view_eq (p : Word) (r : Bool) (t : Nat) (u v : Word) :
    view p r t u = view p r t v ↔
      ∀ s : Word, s.length ≤ t → color p r (s++u) = color p r (s++v) := by
  induction t generalizing u v with
  | zero =>
    simp [view]
  | succ t ih =>
    simp only [view,View.node.injEq,ih]
    constructor
    · rintro ⟨here,zero,one⟩ s len
      rcases List.eq_nil_or_concat s with rfl|⟨a,b,rfl⟩
      · exact here
      rw [List.concat_eq_append,List.append_assoc,List.append_assoc]
      rw [List.concat_eq_append,List.length_append] at len
      cases b
      · exact zero a (by simp at len; omega)
      · exact one a (by simp at len; omega)
    intro h
    have child (b : Bool) (a : Word) (len : a.length ≤ t) :
        color p r (a ++ b::u) = color p r (a ++ b::v) := by
      have := h (a++[b]) (by simp [len])
      simpa using this
    exact ⟨h [] (by simp),child false,child true⟩

theorem marked_color (yes : b::w <:+ p) : color p r (b::w) = !b :=
  if_pos yes

theorem off_color (no : ¬ b::w <:+ p) : color p r (b::w) = b :=
  if_neg no

theorem flipped_iff : color p r (b::w) ≠ b ↔ b::w <:+ p := by
  by_cases h : b::w <:+ p
  · simp [marked_color h,h]
  · simp [off_color h,h]

/-- At the last possible step for deleting b, the marked node and
    the root collide exactly when the remaining segment is a border
    and its preceding letter differs from the root. -/
theorem collision (path : p = v ++ b::u) :
    view p r v.length (b::u) = view p r v.length [] ↔
      ((!b) = r ∧ v <:+ p) := by
  have mark : b::u <:+ p := ⟨v,path.symm⟩
  rw [view_eq]
  constructor
  · intro same
    have head := same [] (by simp)
    simp only [List.nil_append,marked_color mark] at head
    refine ⟨head,?_⟩
    have tail := same v (Nat.le_refl _)
    rw [List.append_nil] at tail
    cases v with
    | nil => exact List.nil_suffix
    | cons c w =>
      rw [List.cons_append] at path tail
      have full : c::(w++b::u) <:+ p := path ▸ List.suffix_rfl
      apply (flipped_iff (r := r)).mp
      rw [← tail]
      exact (flipped_iff (r := r)).mpr full
  · rintro ⟨head,border⟩ s len
    rw [List.append_nil]
    cases s with
    | nil => simpa [marked_color mark,color,mark] using head
    | cons c w =>
      have eq : (c::w ++ b::u) <:+ p ↔ c::w <:+ p := by
        conv => lhs; rw [path,suffix_append]
        exact (nested border len).symm
      rw [List.cons_append] at eq
      simp only [List.cons_append,color,eq]

theorem no_tight_collision : Good p r ↔
    ∀ (v : Word) (b : Bool) (u : Word), p = v ++ b::u → v ≠ [] →
      view p r v.length (b::u) ≠ view p r v.length [] := by
  constructor
  · intro g v b u eq nv same
    obtain ⟨bit,border⟩ := (collision eq).mp same
    have := g v b u eq nv border
    cases b <;> simp_all
  intro no v b u eq nv border
  by_cases ok : b = r
  · exact ok
  have bit : (!b) = r := by cases b <;> cases r <;> simp_all
  exact False.elim (no v b u eq nv ((collision eq).mpr ⟨bit,border⟩))

/-- Every nonterminal marked prefix has a marked child. -/
theorem child (mark : w <:+ p) (room : w.length < p.length) :
    ∃ b : Bool, b::w <:+ p := by
  obtain ⟨v,rfl⟩ := mark
  rcases List.eq_nil_or_concat v with rfl|⟨s,b,rfl⟩
  · simp at room
  exact ⟨b,s,by rw [List.concat_eq_append,List.append_assoc]; rfl⟩

theorem off_child (off : ¬ w <:+ p) (b : Bool) : ¬ b::w <:+ p :=
  fun h => off ((List.suffix_append [b] w).trans h)

def View.top : View → Bool
  | .tip c => c
  | .node c _ _ => c

theorem top_view (p : Word) (r : Bool) (t : Nat) (w : Word) :
    (view p r t w).top = color p r w := by cases t <;> rfl

def plain : View → Bool
  | .tip _ => true
  | .node _ z o => (!z.top && o.top)

theorem plain_iff (room : w.length < p.length) :
    plain (view p r (t+1) w) = true ↔ ¬ w <:+ p := by
  rw [view,plain,top_view,top_view]
  by_cases mark : w <:+ p
  · obtain ⟨b,h⟩ := child mark room
    cases b
    · simp [mark,marked_color h]
    · simp [mark,marked_color h]
  · simp [mark,off_color (off_child mark false),off_color (off_child mark true)]

abbrev Policy := Nat → View → Option Bool

/-- The normalized initial decision is forced. At later steps the
    policy may delete a matching bit or wait. -/
def action (p : Word) (r : Bool) (d : Policy) (t : Nat) (w : Word) :=
  if t = 0 then some (color p r w) else d t (view p r t w)

/-- Remaining steps, elapsed steps, current word. A mismatched decision
    admits no branch, and an overlong word has no defined signature. -/
def run (p : Word) (r : Bool) (d : Policy) : Nat → Nat → Word → Prop
  | 0, _, w => w = []
  | n+1, t, w => w.length ≤ n+1 ∧
      ((action p r d t w = none ∧ run p r d n (t+1) w) ∨
        ∃ b v, w = b::v ∧ action p r d t w = some b ∧ run p r d n (t+1) v)

def Retains (p : Word) (r : Bool) (d : Policy) :=
  ∀ w : Word, w.length ≤ p.length → ¬ w <:+ p → run p r d p.length 0 w

variable {d : Policy}

theorem room_needed (ok : run p r d n t w) : w.length ≤ n := by
  cases n with
  | zero => change w = [] at ok; simp [ok]
  | succ n => exact ok.1

theorem first_step :
    run p r d (n+1) 0 (b::w) ↔
      (b::w).length ≤ n+1 ∧ ¬ b::w <:+ p ∧ run p r d n 1 w := by
  rw [run]
  by_cases mark : b::w <:+ p
  · cases b <;> simp [action,marked_color mark,mark]
  · cases b <;> simp [action,off_color mark,mark,eq_comm]

theorem marked_lost (mark : w <:+ p) (pos : 0 < p.length) :
    ¬ run p r d p.length 0 w := by
  cases len : p.length with
  | zero => omega
  | succ n =>
    cases w with
    | nil => simp [run,action]
    | cons b w => exact fun ok => (first_step.mp ok).2.1 mark

/-- Once empty, a surviving word forces blanks at every remaining step. -/
theorem root_wait (ok : run p r d n t []) (j : Nat) (lo : t ≤ j) (hi : j < t+n) :
    action p r d j [] = none := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [run] at ok
    rcases ok.2 with ⟨here,rest⟩|⟨_,_,eq,_⟩
    · by_cases eq : j = t
      · exact eq.symm ▸ here
      exact ih rest (by omega) (by omega)
    · contradiction

/-- Binary branching supplies a word of any positive extension length
    outside the exceptional path. -/
theorem off_at (p w : Word) (n : Nat) (pos : 0 < n) :
    ∃ s : Word, s.length = n ∧ ¬ (s++w) <:+ p := by
  let tail := List.replicate (n-1) false
  have len (b : Bool) : (b::tail).length = n := by
    simp only [List.length_cons,tail,List.length_replicate]
    omega
  by_cases mark : (false::tail ++ w) <:+ p
  · refine ⟨true::tail,len _,fun yes => ?_⟩
    have eq := unique_suffix mark yes (by simp)
    simp at eq
  exact ⟨false::tail,len _,mark⟩

theorem blanks (works : Retains p r d) (lo : 0 < t) (hi : t < p.length) :
    action p r d t [] = none := by
  obtain ⟨s,one,off⟩ := off_at p [] 1 (by decide)
  rw [List.append_nil] at off
  have ok := works s (by omega) off
  cases s with
  | nil => simp at one
  | cons b w =>
    have empty : w = [] := by simpa using one
    subst w
    cases len : p.length with
    | zero => omega
    | succ n =>
      rw [len] at ok
      exact root_wait (first_step.mp ok).2.2 t (by omega) (by omega)

theorem forced (ok : run p r d (w.length+1) t (b::w)) :
    action p r d t (b::w) = some b ∧ run p r d w.length (t+1) w := by
  rw [run] at ok
  rcases ok.2 with ⟨_,rest⟩|⟨a,u,eq,act,rest⟩
  · have := room_needed rest
    simp at this
    omega
  · cases eq
    exact ⟨act,rest⟩

theorem tight_action (s : Word)
    (ok : run p r d (s ++ b::w).length t (s ++ b::w)) :
    action p r d (t+s.length) (b::w) = some b := by
  induction s generalizing t with
  | nil => exact (forced ok).1
  | cons a s ih =>
    have rest := ih (forced ok).2
    rw [List.length_cons,show t+(s.length+1) = t+1+s.length by omega]
    exact rest

theorem necessary (works : Retains p r d) : Good p r := by
  apply no_tight_collision.mpr
  intro v b u path nv same
  have len : p.length = v.length + (b::u).length := by rw [path,List.length_append]
  have pos : 0 < v.length := by
    have ne := mt List.length_eq_zero.mp nv
    omega
  have root := blanks works pos (by simp only [List.length_cons] at len; omega)
  obtain ⟨s,eq,off⟩ := off_at p (b::u) v.length pos
  have full : (s ++ b::u).length = p.length := by rw [List.length_append,eq,len]
  have ok := works _ (Nat.le_of_eq full) off
  have ok' : run p r d (s ++ b::u).length 0 (s ++ b::u) := by rw [full]; exact ok
  have forcedNow := tight_action s ok'
  rw [Nat.zero_add,eq] at forcedNow
  simp only [action,if_neg (Nat.ne_of_gt pos),same] at root forcedNow
  rw [root] at forcedNow
  contradiction

/-- A computable policy. Wait on the root signature. Else inspect the
    two children to decide whether the incoming bit was flipped. -/
def decode (p : Word) (r : Bool) : Policy := fun t a =>
  if a = view p r t [] then none
  else some (if plain a then a.top else !a.top)

theorem wait_empty (p : Word) (r : Bool) (t : Nat) :
    action p r (decode p r) (t+1) [] = none := by simp [action,decode]

theorem decision (room : (b::w).length < p.length) :
    action p r (decode p r) (t+1) (b::w) =
      if view p r (t+1) (b::w) = view p r (t+1) [] then none else some b := by
  simp only [action,Nat.succ_ne_zero,if_false,decode,plain_iff room,top_view]
  by_cases mark : b::w <:+ p
  · simp [mark,marked_color mark]
  · simp [mark,off_color mark]

/-- When no slack remains, every positive node differs from the root.
    For an unmarked node this already follows from its first children. -/
theorem deadline (g : Good p r) (len : p.length = t+1+(b::w).length) :
    view p r (t+1) (b::w) ≠ view p r (t+1) [] := by
  intro same
  have marked : b::w <:+ p := by
    by_cases m : b::w <:+ p
    · exact m
    have node := (plain_iff (r := r) (t := t) (w := b::w) (p := p) (by omega)).mpr m
    rw [same] at node
    exact False.elim ((plain_iff (by simp; omega)).mp node List.nil_suffix)
  obtain ⟨v,hv⟩ := marked
  have size : v.length = t+1 := by rw [← hv,List.length_append] at len; omega
  have nonempty : v ≠ [] := fun e => by rw [e] at size; simp at size
  have no := no_tight_collision.mp g v b w hv.symm nonempty
  rw [size] at no
  exact no same

/-- A stronger invariant than survival from the start. After step zero
    every word that still fits can be finished, even a marked prefix. -/
theorem finishes (g : Good p r) (time : p.length = t+1+n) (fits : w.length ≤ n) :
    run p r (decode p r) n (t+1) w := by
  induction n generalizing w t with
  | zero =>
    exact List.length_eq_zero.mp (by omega)
  | succ n ih =>
    rw [run]
    refine ⟨fits,?_⟩
    cases w with
    | nil =>
      exact .inl ⟨wait_empty p r t,ih (by omega) (by simp)⟩
    | cons b w =>
      have step := decision (r := r) (t := t) (p := p) (w := w) (b := b) (by omega)
      by_cases same : view p r (t+1) (b::w) = view p r (t+1) []
      · rw [if_pos same] at step
        have slack : (b::w).length ≤ n := by
          by_cases e : (b::w).length = n+1
          · exact False.elim (deadline g (by omega) same)
          · omega
        exact .inl ⟨step,ih (by omega) slack⟩
      rw [if_neg same] at step
      exact .inr ⟨b,w,rfl,step,ih (by omega) (by simpa using fits)⟩

theorem sufficient (g : Good p r) : Retains p r (decode p r) := by
  intro w fits off
  cases w with
  | nil => exact False.elim (off List.nil_suffix)
  | cons b w =>
    cases len : p.length with
    | zero => simp [len] at fits
    | succ n =>
      rw [len] at fits
      exact first_step.mpr ⟨fits,off,finishes g (by omega) (by simpa using fits)⟩

theorem policy_iff (p : Word) (r : Bool) :
    (∃ d, Retains p r d) ↔ Good p r :=
  ⟨fun ⟨_,works⟩ => necessary works,fun g => ⟨decode p r,sufficient g⟩⟩

/-- The public test uses forward words. At every positive horizon it
    asks for exactly the words off the exceptional path to survive. -/
def Exact (path : Word) (r : Bool) (d : Policy) :=
  ∀ w : Word, w.length ≤ path.length →
    (run path.reverse r d path.length 0 w.reverse ↔ ¬ w <+: path)

theorem exact_iff (path : Word) (r : Bool) (d : Policy) (pos : 0 < path.length) :
    Exact path r d ↔ Retains path.reverse r d := by
  constructor
  · intro accepted w fits off
    have yes := (accepted w.reverse (by simpa using fits)).mpr (by
      simpa only [← List.reverse_suffix,List.reverse_reverse] using off)
    simpa using yes
  intro works w fits
  rw [← List.reverse_suffix]
  have valid : w.reverse.length ≤ path.reverse.length := by simpa using fits
  have high : 0 < path.reverse.length := by simpa using pos
  constructor
  · intro yes mark
    exact marked_lost (r := r) (d := d) mark high (by simpa using yes)
  · intro off
    simpa using works w.reverse valid off

theorem binary_criterion (path : Word) (r : Bool) (pos : 0 < path.length) :
    (∃ d, Exact path r d) ↔ Borders path r := by
  simp only [exact_iff path r _ pos,policy_iff,reverse_border]

theorem canonical_iff (path : Word) (r : Bool) (pos : 0 < path.length) :
    Exact path r (decode path.reverse r) ↔ Borders path r := by
  rw [exact_iff path r _ pos,← reverse_border]
  exact ⟨necessary,sufficient⟩

/-! Executable replay, loss certificate and border test. -/

def replay (p : Word) (r : Bool) (d : Policy) : Nat → Nat → Word → Bool
  | 0, _, w => w.isEmpty
  | n+1, t, w =>
    decide (w.length ≤ n+1) &&
      match action p r d t w with
      | none => replay p r d n (t+1) w
      | some b =>
        match w with
        | [] => false
        | a::v => decide (a = b) && replay p r d n (t+1) v

theorem replay_iff (p : Word) (r : Bool) (d : Policy) (n t : Nat) (w : Word) :
    replay p r d n t w = true ↔ run p r d n t w := by
  induction n generalizing t w with
  | zero => exact List.isEmpty_iff
  | succ n ih =>
    rw [replay,run,Bool.and_eq_true,decide_eq_true_eq]
    apply and_congr_right
    intro _
    cases act : action p r d t w with
    | none => simp [ih]
    | some b =>
      cases w with
      | nil => simp
      | cons a v =>
        cases a <;> cases b <;> simp [ih,eq_comm]

def losses : Word → List Word
  | [] => [[]]
  | b::w => (b::w) :: losses w

theorem losses_mem (p w : Word) : w ∈ losses p ↔ w <:+ p := by
  induction p with
  | nil => simp [losses,List.suffix_nil]
  | cons a p ih => rw [losses,List.mem_cons,ih,List.suffix_cons_iff]

theorem losses_count (p : Word) :
    (losses p).Nodup ∧ (losses p).length = p.length+1 := by
  induction p with
  | nil => simp [losses]
  | cons b p ih =>
    have notin : ¬ b::p <:+ p := by
      intro mark
      have := mark.length_le
      simp at this
      omega
    simp [losses,losses_mem,notin,ih]

theorem exact_losses {path : Word} (good : Borders path r) (pos : 0 < path.length)
    (w : Word) (fits : w.length ≤ path.length) :
    replay path.reverse r (decode path.reverse r) path.length 0 w.reverse = false ↔
      w.reverse ∈ losses path.reverse := by
  rw [Bool.eq_false_iff,ne_eq,replay_iff,(canonical_iff path r pos).mpr good w fits,
    losses_mem,List.reverse_suffix]
  simp

def scan (path : Word) (r : Bool) : Word → Bool
  | [] => true
  | b::v => decide (v ≠ [] → v <+: path → b = r) && scan path r v

theorem scan_iff (path : Word) (r : Bool) (w : Word) :
    scan path r w = true ↔ ∀ (u : Word) (b : Bool) (v : Word),
      w = u ++ b::v → v ≠ [] → v <+: path → b = r := by
  induction w with
  | nil =>
    refine ⟨?_,fun _ => rfl⟩
    intro _ u b v eq
    cases u <;> contradiction
  | cons c w ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩ u b v eq
      cases u with
      | nil =>
        change c::w = b::v at eq
        cases eq
        exact head
      | cons a u =>
        exact tail u b v (List.cons.inj eq).2
    intro all
    exact ⟨all [] c w rfl,fun u b v eq =>
      all (c::u) b v (by simp [eq])⟩

def borderCheck (path : Word) (r : Bool) := scan path r path

theorem checked (path : Word) (r : Bool) (pos : 0 < path.length) :
    borderCheck path r = true ↔ ∃ d, Exact path r d := by
  rw [binary_criterion path r pos]
  exact scan_iff path r path

/-! Small exact counts for normalized root false. -/

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => ((words n).map (List.cons false)) ++ ((words n).map (List.cons true))

theorem words_mem (n : Nat) (w : Word) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem words_unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_append]
    refine ⟨ih.map _ (fun _ _ h e => h (List.cons.inj e).2),
      ih.map _ (fun _ _ h e => h (List.cons.inj e).2),?_⟩
    intro a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    simp

def winners (n : Nat) (r : Bool) := (words n).filter (fun w => borderCheck w r)

theorem enumerate (n : Nat) (pos : 0 < n) (r : Bool) :
    (winners n r).Nodup ∧
    ∀ w, w ∈ winners n r ↔ w.length = n ∧ ∃ d, Exact w r d := by
  refine ⟨List.Pairwise.filter _ (words_unique n),?_⟩
  intro w
  rw [winners,List.mem_filter,words_mem]
  apply and_congr_right
  intro len
  exact checked w r (by omega)

/-- At horizon four the count concerns only the path family. -/
theorem four : (winners 4 false).length = 11 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem census :
    (winners 5 false).length = 21 ∧ (winners 6 false).length = 39 ∧
    (winners 7 false).length = 78 ∧ (winners 8 false).length = 151 := by decide

/-- Swapping both button names and both colors preserves the test. -/
def swap (w : Word) := w.map Bool.not

theorem involutive (w : Word) : swap (swap w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (!(!b)) :: swap (swap w) = b :: w
    rw [ih,Bool.not_not]

theorem exchange (good : Borders p r) : Borders (swap p) (!r) := by
  intro u b v eq nv pref
  have split : p = swap u ++ (!b)::swap v := by
    rw [← involutive p,eq]
    simp only [swap,List.map_append,List.map_cons]
  have positive : swap v ≠ [] := by simpa [swap] using nv
  have start : swap v <+: p := by
    obtain ⟨w,ew⟩ := pref
    refine ⟨swap w,?_⟩
    rw [← involutive p,← ew]
    simp only [swap,List.map_append]
  have bit := good _ _ _ split positive start
  rw [← bit,Bool.not_not]

theorem swap_iff (p : Word) (r : Bool) :
    Borders (swap p) (!r) ↔ Borders p r := by
  refine ⟨?_,exchange⟩
  intro good
  simpa only [involutive,Bool.not_not] using exchange good

end PeakPath
