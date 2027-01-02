-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CornerSlope
/-!
When a shortest blind script proves its own eventual price, for
research/tilt/round_price.md. Append to CornerSlope.lean and check with
Lean 4.12 and --stdin.

A round is a list of different forward calls. If a script repeats one round
often enough and is safe against K lost calls, then with n more copies it is
safe against K+n. The forward calls may be split over several rounds played
one after the other. Every further loss then costs exactly one call for each
axis, so one script fixes the price for all larger budgets.
-/
namespace RoundPrice
open CornerSlope

variable {S C : Type} {step : S → C → S} {goal x y z : S} {A u v w ρ : List C}
variable {D K n m i j k : Nat}

/-! ## Plays -/

/-- From x the script w may end at y after exactly m lost calls. -/
inductive Play (step : S → C → S) : S → List C → S → Nat → Prop
  | done {x} : Play step x [] x 0
  | hit {x c w y m} : Play step (step x c) w y m → Play step x (c::w) y m
  | miss {x c w y m} : Play step x w y m → Play step x (c::w) y (m+1)

theorem play_of (sub : v.Sublist w) :
    ∀ x, Play step x w (run step x v) (w.length-v.length) := by
  induction sub with
  | slnil => exact fun _ => .done
  | @cons v w c sub ih =>
    intro x
    have := sub.length_le
    rw [List.length_cons,Nat.succ_sub this]
    exact .miss (ih x)
  | cons₂ c _ ih =>
    intro x
    rw [List.length_cons,List.length_cons,Nat.succ_sub_succ]
    exact .hit (ih _)

theorem of_play (h : Play step x w y m) :
    ∃ v, v.Sublist w ∧ v.length+m = w.length ∧ run step x v = y := by
  induction h with
  | done => exact ⟨[],.slnil,rfl,rfl⟩
  | @hit x c w y m _ ih =>
    obtain ⟨v,sub,len,e⟩ := ih
    exact ⟨c::v,sub.cons₂ c,by rw [List.length_cons,List.length_cons]; omega,e⟩
  | @miss x c w y m _ ih =>
    obtain ⟨v,sub,len,e⟩ := ih
    exact ⟨v,sub.cons c,by rw [List.length_cons]; omega,e⟩

theorem robust_iff : Robust step goal k w ↔ ∀ x y m, Play step x w y m → m ≤ k → y = goal := by
  constructor
  · intro h x y m p le
    obtain ⟨v,sub,len,rfl⟩ := of_play p
    exact h x v sub (by omega)
  intro h x v sub len
  exact h x _ _ (play_of sub x) (by omega)

theorem join (p : Play step x u z i) (q : Play step z v y j) : Play step x (u++v) y (i+j) := by
  induction p with
  | done => rw [Nat.zero_add]; exact q
  | hit _ ih => exact .hit (ih q)
  | miss _ ih =>
    rw [Nat.add_right_comm]
    exact .miss (ih q)

theorem cut (p : Play step x (u++v) y m) :
    ∃ z i j, Play step x u z i ∧ Play step z v y j ∧ i+j = m := by
  induction u generalizing x m with
  | nil => exact ⟨x,0,m,.done,p,Nat.zero_add _⟩
  | cons c u ih =>
    cases p with
    | hit p =>
      obtain ⟨z,i,j,a,b,e⟩ := ih p
      exact ⟨z,i,j,.hit a,b,e⟩
    | miss p =>
      obtain ⟨z,i,j,a,b,e⟩ := ih p
      exact ⟨z,i+1,j,.miss a,b,by omega⟩

/-- A set of states which the calls of w never leave. -/
def Closed (step : S → C → S) (V : S → Prop) (w : List C) := ∀ x, V x → ∀ c ∈ w, V (step x c)

theorem stay {V : S → Prop} (closed : Closed step V w) (p : Play step x w y m) (hx : V x) : V y := by
  induction p with
  | done => exact hx
  | @hit x c _ _ _ _ ih =>
    exact ih (fun x h c mem => closed x h c (List.mem_cons_of_mem _ mem))
      (closed x hx c (List.mem_cons_self _ _))
  | miss _ ih => exact ih (fun x h c mem => closed x h c (List.mem_cons_of_mem _ mem)) hx

/-! ## One round removed -/

/-- During forward calls the bead comes closer to the goal or never moves. If
it never moves, a loss was paid as soon as one call could have moved it. -/
theorem still (r : Descent step A D) (sub : w ⊆ A) (p : Play step x w y m) :
    r.rank y < r.rank x ∨ y = x ∧ ∀ c ∈ w, step x c ≠ x → 1 ≤ m := by
  induction p with
  | done => exact .inr ⟨rfl,fun _ h => absurd h (List.not_mem_nil _)⟩
  | @hit x c w y m _ ih =>
    have tail : w ⊆ A := fun _ h => sub (List.mem_cons_of_mem _ h)
    by_cases e : step x c = x
    · rcases ih tail with lt|⟨eq,pay⟩
      · exact .inl (by rw [e] at lt; exact lt)
      rw [e] at eq pay
      refine .inr ⟨eq,fun a ha ne => ?_⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact absurd e ne
      exact pay a ha ne
    have lt := r.less c (sub (List.mem_cons_self _ _)) x e
    rcases ih tail with l|⟨eq,_⟩
    · exact .inl (Nat.lt_trans l lt)
    exact .inl (eq ▸ lt)
  | @miss x c w y m _ ih =>
    rcases ih (fun _ h => sub (List.mem_cons_of_mem _ h)) with l|⟨eq,_⟩
    · exact .inl l
    exact .inr ⟨eq,fun _ _ _ => Nat.succ_le_succ (Nat.zero_le _)⟩

/-- A state which is not clear keeps a useful call in the round. -/
def Live (step : S → C → S) (V W : S → Prop) (ρ : List C) :=
  ∀ x, V x → ¬ W x → ∃ c ∈ ρ, step x c ≠ x

theorem shorten (r : Descent step A D) (sub : ρ ⊆ A) (p : Play step x (rounds ρ (j+1)) y m)
    (le : r.rank x ≤ j) : ∃ i, Play step x (rounds ρ j) y i ∧ i ≤ m ∧
      ∀ V W, Closed step V ρ → Closed step W ρ → Live step V W ρ → V x → ¬ W y → i+1 ≤ m := by
  induction j generalizing x m with
  | zero =>
    obtain ⟨z,a,b,f,q,rfl⟩ := cut p
    rcases still r sub f with lt|⟨rfl,pay⟩
    · omega
    refine ⟨b,q,Nat.le_add_left _ _,fun V W _ _ live hx ny => ?_⟩
    have nx : ¬ W z := fun h => ny (stay (by
      intro x _ c mem; exact absurd mem (List.not_mem_nil _)) q h)
    obtain ⟨c,hc,ne⟩ := live z hx nx
    have := pay c hc ne
    omega
  | succ j ih =>
    obtain ⟨z,a,b,f,q,rfl⟩ := cut (u:=ρ) p
    rcases still r sub f with lt|⟨rfl,pay⟩
    · obtain ⟨i,q',low,strict⟩ := ih q (by omega)
      refine ⟨a+i,join f q',by omega,fun V W hV hW live hx ny => ?_⟩
      have := strict V W hV hW live (stay hV f hx) ny
      omega
    refine ⟨b,q,Nat.le_add_left _ _,fun V W _ hW live hx ny => ?_⟩
    have all : Closed step W (rounds ρ (j+1)) := fun x h c mem => hW x h c (rounds_sub ρ _ mem)
    obtain ⟨c,hc,ne⟩ := live z hx (fun h => ny (stay all q h))
    have := pay c hc ne
    omega

theorem shorten_all (r : Descent step A D) (sub : ρ ⊆ A) (le : D ≤ j) (n : Nat)
    (p : Play step x (rounds ρ (j+n)) y m) : ∃ i, Play step x (rounds ρ j) y i ∧ i ≤ m ∧
      ∀ V W, Closed step V ρ → Closed step W ρ → Live step V W ρ → V x → ¬ W y → i+n ≤ m := by
  induction n generalizing m with
  | zero => exact ⟨m,p,Nat.le_refl _,fun _ _ _ _ _ _ _ => Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨a,p',la,sa⟩ := shorten r sub (j:=j+n) p (by have := r.bound x; omega)
    obtain ⟨b,q,lb,sb⟩ := ih p'
    refine ⟨b,q,Nat.le_trans lb la,fun V W hV hW live hx ny => ?_⟩
    have := sa V W hV hW live hx ny
    have := sb V W hV hW live hx ny
    omega

/-! ## Scripts built from rounds -/

/-- A round, how often it is played, the calls after it, and the states where
this round has nothing left to do. -/
structure Stage (S C : Type) where
  round : List C
  times : Nat
  next : List C
  clear : S → Prop

/-- The script with n more copies of every round. -/
def script (n : Nat) : List (Stage S C) → List C
  | [] => []
  | s::l => rounds s.round (s.times+n) ++ (s.next ++ script n l)

/-- V lists the states which may occur before the next round if all earlier
rounds did their work. After the last stage only the goal is left. -/
def Good (step : S → C → S) (goal : S) : (S → Prop) → List (Stage S C) → Prop
  | V, [] => ∀ x, V x → x = goal
  | V, s::l => Closed step V s.round ∧ Closed step s.clear s.round ∧
      Live step V s.clear s.round ∧ Closed step (fun x => V x ∧ s.clear x) s.next ∧
      Good step goal (fun x => V x ∧ s.clear x) l

def Long (A : List C) (D : Nat) (l : List (Stage S C)) := ∀ s ∈ l, s.round ⊆ A ∧ D ≤ s.times

def breadth (l : List (Stage S C)) := (l.map fun s => s.round.length).foldr (· + ·) 0

theorem script_length (n : Nat) (l : List (Stage S C)) :
    (script n l).length = (script 0 l).length + breadth l*n := by
  induction l with
  | nil => simp [script,breadth]
  | cons s l ih =>
    have e : breadth (s::l) = s.round.length + breadth l := rfl
    rw [script,script,e]
    simp only [List.length_append,rounds_length]
    rw [ih,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_zero]
    omega

theorem weak (r : Descent step A D) {l : List (Stage S C)} (long : Long A D l)
    (p : Play step x (script n l) y m) : ∃ i, Play step x (script 0 l) y i ∧ i ≤ m := by
  induction l generalizing x m with
  | nil => exact ⟨m,p,Nat.le_refl _⟩
  | cons s l ih =>
    obtain ⟨sub,le⟩ := long s (List.mem_cons_self _ _)
    obtain ⟨z,a,bc,f,q,rfl⟩ := cut p
    obtain ⟨z',b,c,g,t,rfl⟩ := cut q
    obtain ⟨a',p',la,_⟩ := shorten_all r sub le n f
    obtain ⟨c',t',lc⟩ := ih (fun s h => long s (List.mem_cons_of_mem _ h)) t
    exact ⟨a'+(b+c'),join p' (join g t'),by omega⟩

theorem strong (r : Descent step A D) {l : List (Stage S C)} (long : Long A D l)
    {V : S → Prop} (good : Good step goal V l) (hx : V x) (off : y ≠ goal)
    (p : Play step x (script n l) y m) : ∃ i, Play step x (script 0 l) y i ∧ i+n ≤ m := by
  induction l generalizing x m V with
  | nil =>
    cases p
    exact absurd (good _ hx) off
  | cons s l ih =>
    obtain ⟨hV,hW,live,after,rest⟩ := good
    obtain ⟨sub,le⟩ := long s (List.mem_cons_self _ _)
    have tail : Long A D l := fun s h => long s (List.mem_cons_of_mem _ h)
    obtain ⟨z,a,bc,f,q,rfl⟩ := cut p
    obtain ⟨z',b,c,g,t,rfl⟩ := cut q
    obtain ⟨a',p',la,gain⟩ := shorten_all r sub le n f
    have all : Closed step V (rounds s.round (s.times+n)) :=
      fun _ h c mem => hV _ h c (rounds_sub _ _ mem)
    by_cases clear : s.clear z
    · have home := stay (V:=fun x => V x ∧ s.clear x) after g ⟨stay all f hx,clear⟩
      obtain ⟨c',t',lc⟩ := ih tail rest home t
      exact ⟨a'+(b+c'),join p' (join g t'),by omega⟩
    have := gain V s.clear hV hW live hx clear
    obtain ⟨c',t',lc⟩ := weak r tail t
    exact ⟨a'+(b+c'),join p' (join g t'),by omega⟩

/-- n more copies of every round survive n more losses. -/
theorem extend (r : Descent step A D) {l : List (Stage S C)} (long : Long A D l)
    (good : Good step goal (fun _ => True) l) (h : Robust step goal K (u ++ script 0 l)) (n : Nat) :
    Robust step goal (K+n) (u ++ script n l) := by
  rw [robust_iff] at h ⊢
  intro x y m p le
  apply Classical.byContradiction
  intro off
  obtain ⟨z,a,b,f,q,rfl⟩ := cut p
  obtain ⟨i,q',low⟩ := strong r long good trivial off q
  exact off (h x y (a+i) (join f q') (by omega))

/-! ## The price -/

theorem trimmed (b : Corner step goal A) (h : Robust step goal k w) (le : j ≤ k) :
    ∃ u, Robust step goal j u ∧ u.length + A.length*(k-j) = w.length := by
  letI := Classical.typeDecidableEq C
  obtain ⟨u,_,hu,len,_⟩ := cascade b h le
  exact ⟨u,hu,len⟩

/-- A script of this form bounds the price at every budget. -/
theorem price_le (b : Corner step goal A) (r : Descent step A D) {l : List (Stage S C)}
    (long : Long A D l) (good : Good step goal (fun _ => True) l) (wide : breadth l = A.length)
    (h : Robust step goal K (u ++ script 0 l)) {c : Nat}
    (len : (u ++ script 0 l).length = A.length*K + c) (k : Nat) :
    ∃ w, Robust step goal k w ∧ w.length = A.length*k + c := by
  have big := extend r long good h k
  obtain ⟨w,hw,lw⟩ := trimmed b big (Nat.le_add_left k K)
  refine ⟨w,hw,?_⟩
  rw [List.length_append] at len
  rw [List.length_append,script_length,wide,Nat.add_sub_cancel] at lw
  have : A.length*K + w.length = A.length*K + (A.length*k + c) := by omega
  exact Nat.add_left_cancel this

/-- The stopping rule. Let some script of this form have length d*K+c and let
d*J+c be the least length at a budget J. Then d*k+c is the least length at
every budget k from J on. -/
theorem certified (b : Corner step goal A) (r : Descent step A D) {l : List (Stage S C)}
    (long : Long A D l) (good : Good step goal (fun _ => True) l) (wide : breadth l = A.length)
    (h : Robust step goal K (u ++ script 0 l)) {c J : Nat}
    (len : (u ++ script 0 l).length = A.length*K + c)
    (best : ∀ w, Robust step goal J w → A.length*J + c ≤ w.length) (le : J ≤ k) :
    Shortest step goal k (A.length*k + c) := by
  refine ⟨price_le b r long good wide h len k,fun w hw => ?_⟩
  obtain ⟨v,hv,lv⟩ := trimmed b hw le
  have := best v hv
  have e : A.length*k = A.length*J + A.length*(k-J) := by
    rw [← Nat.mul_add,Nat.add_sub_cancel' le]
  omega

end RoundPrice
#print axioms RoundPrice.certified
