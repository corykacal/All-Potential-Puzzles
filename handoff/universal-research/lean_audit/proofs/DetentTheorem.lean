/-!
The fewest adjustable readings with few positions and a short travel,
research/tracks/detents.md. Append to MeterProduct.lean.

A trial is a nonempty set of labels. Every reading gives each label a whole number
of ticks and offers a few positions. It passes a trial when the ticks of its labels
do not exceed the chosen position. Whatever downward closed family of trials is
requested, some choice of positions must admit exactly this family.

MeterProduct.lean treats one reading that excludes the members of a given chain.
Here every exact set of readings gives a partition of all trials into such chains,
one for each reading, and every cover by chains gives readings. So the fewest
readings are the fewest chains that pass the product test. For four and five labels
the answer is worked out.
-/
namespace DetentTheorem
open MeterProduct

variable {A : Type} [DecidableEq A]

/-- Every request can be met by choosing one position on each reading. -/
def Selects {r : Nat} (L : List A) (w : Fin r → A → Nat) (pos : Fin r → List Nat) : Prop :=
  ∀ allowed : Trial A → Prop,
    (∀ s t : Trial A, (∃ x, s x = true) → (∀ a, s a = true → t a = true) → allowed t → allowed s) →
    ∃ setting : Fin r → Nat, (∀ i, setting i ∈ pos i) ∧
      ∀ t, (∃ x, t x = true) → ((∀ i, score (w i) L t ≤ setting i) ↔ allowed t)

/-- At most k positions on every reading and at most Q ticks in all. -/
def Works (L : List A) (k Q r : Nat) : Prop :=
  ∃ (w : Fin r → A → Nat) (pos : Fin r → List Nat),
    (∀ i, (pos i).length ≤ k ∧ total (w i) L ≤ Q) ∧ Selects L w pos

/-- A chain of sets, given by the labels that each step adds, and the labels that it
never uses. -/
def Chain (L : List A) (k Q : Nat) (bs : List (List A)) (out : List A) : Prop :=
  Strict bs ∧ (labels out bs).Perm L ∧ bs.length + 1 ≤ k ∧ product bs ≤ Q + 1

/-- The trial is a member of the chain. -/
def On (bs : List (List A)) (t : Trial A) : Prop := ∃ f ∈ faces [] bs, pick f = t

/-- Every trial is in some chain. -/
def Cover (L : List A) (k Q r : Nat) : Prop :=
  ∃ (bs : Fin r → List (List A)) (out : Fin r → List A), (∀ i, Chain L k Q (bs i) (out i)) ∧
    ∀ t, (∃ x, t x = true) → ∃ i, On (bs i) t

/-- Every trial is in exactly one chain. -/
def Partition (L : List A) (k Q r : Nat) : Prop :=
  ∃ (bs : Fin r → List (List A)) (out : Fin r → List A), (∀ i, Chain L k Q (bs i) (out i)) ∧
    ∀ t, (∃ x, t x = true) → ∃ i, On (bs i) t ∧ ∀ j, On (bs j) t → j = i

/-! ## Scores -/

section Scores
omit [DecidableEq A]

theorem total_perm (w : A → Nat) {xs ys : List A} (h : xs.Perm ys) : total w xs = total w ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (w x + ·) ih
  | swap x y l => exact Nat.add_left_comm _ _ _
  | trans _ _ a b => exact a.trans b

theorem score_perm (w : A → Nat) {xs ys : List A} (h : xs.Perm ys) : score w xs = score w ys :=
  funext fun _ => total_perm _ h

theorem score_mono (w : A → Nat) (xs : List A) {s t : Trial A} (h : ∀ a, s a = true → t a = true) :
    score w xs s ≤ score w xs t := by
  apply total_le
  intro a
  cases e : s a with
  | false => exact Nat.zero_le _
  | true =>
    show (if true then w a else 0) ≤ if t a then w a else 0
    rw [h a e]
    exact Nat.le_refl _

theorem score_none (w : A → Nat) (xs : List A) {t : Trial A} (h : ¬ ∃ x, t x = true) :
    score w xs t = 0 := none_in w fun a _ => by
  cases e : t a with
  | false => rfl
  | true => exact (h ⟨a,e⟩).elim

theorem filter_perm (f : A → Bool) (l : List A) :
    (l.filter f ++ l.filter fun a => !f a).Perm l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases e : f a with
    | true =>
      rw [List.filter_cons_of_pos e,List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]
      exact ih.cons a
    | false =>
      rw [List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true),
        List.filter_cons_of_pos (by rw [e]; rfl)]
      exact List.perm_middle.trans (ih.cons a)

end Scores

/-! ## The trials of one reading form a chain -/

omit [DecidableEq A] in
theorem least {P : Trial A → Prop} (g : Trial A → Nat) (h : ∃ F, P F) :
    ∃ F, P F ∧ ∀ G, P G → g F ≤ g G := by
  obtain ⟨F,hF⟩ := h
  have : ∀ n F, P F → g F ≤ n → ∃ F, P F ∧ ∀ G, P G → g F ≤ g G := by
    intro n
    induction n with
    | zero => exact fun F hF le => ⟨F,hF,fun G _ => Nat.le_trans le (Nat.zero_le _)⟩
    | succ n ih =>
      intro F hF le
      by_cases y : ∃ G, P G ∧ g G ≤ n
      · obtain ⟨G,hG,le⟩ := y
        exact ih G hG le
      refine ⟨F,hF,fun G hG => Nat.le_of_not_lt fun lt => y ⟨G,hG,by omega⟩⟩
  exact this (g F) F hF (Nat.le_refl _)

/-- Put the trials that a reading can exclude into one chain, smallest first. -/
theorem arrange {g : Trial A → Nat} {positions : List Nat} (all : ∃ c ∈ positions, ∀ t, g t ≤ c)
    (S : Trial A → Prop)
    (cut : ∀ F, S F → ∃ c ∈ positions, ∀ t : Trial A, c < g t ↔ ∀ a, F a = true → t a = true) :
    ∀ n (outside p : List A), outside.length = n → (p ++ outside).Nodup →
      (∀ a, a ∈ p ++ outside) → ∃ bs out, Strict bs ∧ (labels out bs).Perm outside ∧
        Supports g positions p bs ∧ (∀ f ∈ faces p bs, S (pick f)) ∧
        ∀ F, S F → (∀ a ∈ p, F a = true) → (∃ a, F a = true ∧ a ∉ p) →
          ∃ f ∈ faces p bs, pick f = F := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro outside p size nd every
    by_cases more : ∃ F, S F ∧ (∀ a ∈ p, F a = true) ∧ ∃ a, F a = true ∧ a ∉ p
    · obtain ⟨F,⟨hS,old,x,hx,new⟩,small⟩ := least g more
      let b := outside.filter F
      let rest := outside.filter fun a => !F a
      have part : (b ++ rest).Perm outside := filter_perm F outside
      have mem : ∀ a, a ∈ p ++ b ↔ F a = true := by
        intro a
        rw [List.mem_append]
        constructor
        · rintro (h|h)
          · exact old a h
          exact (List.mem_filter.mp h).2
        intro h
        rcases List.mem_append.mp (every a) with k|k
        · exact .inl k
        exact .inr (List.mem_filter.mpr ⟨k,h⟩)
      have inb : x ∈ b := by
        rcases List.mem_append.mp ((mem x).mpr hx) with k|k
        · exact (new k).elim
        exact k
      have face : pick (p ++ b) = F := by
        funext a
        show decide (a ∈ p ++ b) = F a
        cases e : F a with
        | true => exact decide_eq_true ((mem a).mpr e)
        | false => exact decide_eq_false fun h => by rw [(mem a).mp h] at e; exact nomatch e
      have whole : ((p ++ b) ++ rest).Perm (p ++ outside) := by
        rw [List.append_assoc]
        exact part.append_left p
      have shorter : rest.length < n := by
        have := part.length_eq
        rw [List.length_append] at this
        have := List.length_pos_of_mem inb
        omega
      obtain ⟨bs,out,strict,perm,sup,sound,full⟩ := ih rest.length shorter rest (p ++ b) rfl
        (whole.nodup_iff.mpr nd) fun a => whole.mem_iff.mpr (every a)
      obtain ⟨c,hc,cutF⟩ := cut F hS
      refine ⟨b::bs,out,?_,(perm.append_left b).trans part,⟨⟨c,hc,fun t => ?_⟩,sup⟩,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · exact ⟨x,inb⟩
        exact strict d hd
      · rw [cutF]
        exact ⟨fun h a ha => h a ((mem a).mp ha),fun h a ha => h a ((mem a).mpr ha)⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · rw [face]; exact hS
        exact sound f hf
      intro G hG low up
      by_cases eq : G = F
      · exact ⟨p ++ b,List.mem_cons_self _ _,face.trans eq.symm⟩
      have bigger : ∀ a, F a = true → G a = true := by
        apply Classical.byContradiction
        intro no
        have a : ¬ c < g G := fun h => no ((cutF G).mp h)
        have b := (cutF F).mpr fun _ h => h
        have := small G ⟨hG,low,up⟩
        omega
      have extra : ∃ a, G a = true ∧ a ∉ p ++ b := by
        apply Classical.byContradiction
        intro no
        apply eq
        funext a
        cases e : F a with
        | true => exact bigger a e
        | false =>
          cases k : G a with
          | false => rfl
          | true =>
            exact (no ⟨a,k,fun h => by rw [(mem a).mp h] at e; exact nomatch e⟩).elim
      obtain ⟨f,hf,e⟩ := full G hG (fun a ha => bigger a ((mem a).mp ha)) extra
      exact ⟨f,List.mem_cons_of_mem _ hf,e⟩
    refine ⟨[],outside,fun _ h => (nomatch h),.refl _,all,fun _ h => (nomatch h),fun F hF a b => ?_⟩
    exact (more ⟨F,hF,a,b⟩).elim

/-! ## The theorem -/

section Main
variable {L : List A} (nd : L.Nodup) (every : ∀ a, a ∈ L)
include nd every

theorem needs {k Q r : Nat} (h : Works L k Q r) : Partition L k Q r := by
  obtain ⟨w,pos,limits,sel⟩ := h
  have all : ∀ i, ∃ c ∈ pos i, ∀ t, score (w i) L t ≤ c := by
    intro i
    obtain ⟨setting,ok,pass⟩ := sel (fun _ => True) fun _ _ _ _ _ => trivial
    refine ⟨setting i,ok i,fun t => ?_⟩
    by_cases some : ∃ x, t x = true
    · exact (pass t some).mpr trivial i
    rw [score_none _ _ some]
    exact Nat.zero_le _
  -- ask for all trials that do not contain F
  have one : ∀ F : {F : Trial A // ∃ x, F x = true}, ∃ i, ∃ c ∈ pos i, ∀ t : Trial A,
      c < score (w i) L t ↔ ∀ a, F.val a = true → t a = true := by
    rintro ⟨F,x,hx⟩
    obtain ⟨setting,ok,pass⟩ := sel (fun t => ¬ ∀ a, F a = true → t a = true)
      fun s t _ sub no h => no fun a ha => sub a (h a ha)
    have : ∃ i, setting i < score (w i) L F := by
      apply Classical.byContradiction
      intro no
      exact (pass F ⟨x,hx⟩).mp (fun i => Nat.le_of_not_lt fun h => no ⟨i,h⟩) fun _ h => h
    obtain ⟨i,lt⟩ := this
    refine ⟨i,setting i,ok i,fun t => ⟨fun high => ?_,fun h =>
      Nat.lt_of_lt_of_le lt (score_mono _ _ h)⟩⟩
    apply Classical.byContradiction
    intro no
    by_cases some : ∃ x, t x = true
    · exact Nat.not_lt.mpr ((pass t some).mpr no i) high
    rw [score_none _ _ some] at high
    exact Nat.not_lt_zero _ high
  obtain ⟨f,hf⟩ := Classical.skolem.mp one
  have chains : ∀ i, ∃ bs out, Strict bs ∧ (labels out bs).Perm L ∧
      Supports (score (w i) L) (pos i) [] bs ∧
      (∀ g ∈ faces [] bs, ∃ h, f ⟨pick g,h⟩ = i) ∧
      ∀ F, (∃ h, f ⟨F,h⟩ = i) → (∀ a ∈ ([] : List A), F a = true) → (∃ a, F a = true ∧ a ∉ []) →
        ∃ g ∈ faces [] bs, pick g = F := fun i =>
    arrange (all i) (fun F => ∃ h, f ⟨F,h⟩ = i) (fun F ⟨h,e⟩ => e ▸ hf ⟨F,h⟩) L.length L [] rfl nd every
  obtain ⟨bs,chains⟩ := Classical.skolem.mp chains
  obtain ⟨out,chains⟩ := Classical.skolem.mp chains
  refine ⟨bs,out,fun i => ?_,fun t some => ?_⟩
  · obtain ⟨strict,perm,sup,_,_⟩ := chains i
    rw [← score_perm (w i) perm] at sup
    have fits := (feasible_iff strict (perm.nodup_iff.mpr nd) k Q).mp
      ⟨w i,pos i,(limits i).1,by rw [total_perm _ perm]; exact (limits i).2,sup⟩
    exact ⟨strict,perm,fits⟩
  refine ⟨f ⟨t,some⟩,?_,?_⟩
  · obtain ⟨x,hx⟩ := some
    exact (chains _).2.2.2.2 t ⟨⟨x,hx⟩,rfl⟩ (fun _ h => nomatch h) ⟨x,hx,List.not_mem_nil _⟩
  rintro j ⟨g,hg,rfl⟩
  obtain ⟨_,e⟩ := (chains j).2.2.2.1 g hg
  exact e.symm

omit every in
theorem builds {k Q r : Nat} (h : Cover L k Q r) : Works L k Q r := by
  obtain ⟨bs,out,chains,cover⟩ := h
  have one : ∀ i, ∃ (w : A → Nat) (pos : List Nat), pos.length ≤ k ∧
      total w (labels (out i) (bs i)) ≤ Q ∧
      Supports (score w (labels (out i) (bs i))) pos [] (bs i) := fun i =>
    (feasible_iff (chains i).1 ((chains i).2.1.nodup_iff.mpr nd) k Q).mpr (chains i).2.2
  obtain ⟨w,one⟩ := Classical.skolem.mp one
  obtain ⟨pos,one⟩ := Classical.skolem.mp one
  refine ⟨w,pos,fun i => ⟨(one i).1,?_⟩,fun allowed down => ?_⟩
  · rw [← total_perm _ (chains i).2.1]
    exact (one i).2.1
  have := program (fun i => score (w i) (labels (out i) (bs i))) pos bs (fun i => (one i).2.2)
    (fun t some => by
      obtain ⟨i,f,hf,e⟩ := cover t some
      exact ⟨i,f,hf,e⟩) allowed (fun f t sub some ok => down (pick f) t (by
        obtain ⟨x,hx⟩ := some
        exact ⟨x,decide_eq_true hx⟩) (fun a ha => sub a (of_decide_eq_true ha)) ok)
    fun i => (chains i).1
  obtain ⟨setting,ok,pass⟩ := this
  refine ⟨setting,ok,fun t some => ?_⟩
  rw [← pass t some]
  exact forall_congr' fun i => by
    show score (w i) L t ≤ _ ↔ score (w i) (labels (out i) (bs i)) t ≤ _
    rw [score_perm (w i) (chains i).2.1]

/-- The fewest readings are the fewest chains that pass the product test. -/
theorem readings (k Q r : Nat) : Works L k Q r ↔ Partition L k Q r := by
  refine ⟨needs nd every,fun h => builds nd ?_⟩
  obtain ⟨bs,out,chains,cover⟩ := h
  exact ⟨bs,out,chains,fun t some => by
    obtain ⟨i,on,_⟩ := cover t some
    exact ⟨i,on⟩⟩

end Main

/-! ## Counting -/

section Counting
variable {X : Type}

theorem nodup_le {l m : List X} (nd : l.Nodup) (h : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (h x (List.mem_cons_self _ _))
    have := ih (m := s ++ t) nd fun y hy => by
      have := h y (List.mem_cons_of_mem _ hy)
      rw [List.mem_append,List.mem_cons] at this
      rw [List.mem_append]
      rcases this with k|rfl|k
      · exact .inl k
      · exact (no hy).elim
      exact .inr k
    rw [List.length_append] at this
    rw [List.length_append,List.length_cons,List.length_cons]
    omega

def copies : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (copies n).map Fin.succ

theorem mem_copies : ∀ {n : Nat} (h : Fin n), h ∈ copies n
  | n+1,h => by
    cases h using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ h => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (mem_copies h))

theorem copies_length : ∀ n, (copies n).length = n
  | 0 => rfl
  | n+1 => by rw [copies,List.length_cons,List.length_map,copies_length n]

theorem all_used {n : Nat} {l : List (Fin n)} (nd : l.Nodup) (size : n ≤ l.length) (i : Fin n) :
    i ∈ l := by
  apply Classical.byContradiction
  intro no
  have := nodup_le (List.nodup_cons.mpr ⟨no,nd⟩) fun x _ => mem_copies x
  rw [List.length_cons,copies_length] at this
  omega

theorem bind_length {Y : Type} (f : X → List Y) {m : Nat} (h : ∀ x, (f x).length ≤ m) (l : List X) :
    (l.bind f).length ≤ l.length * m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.bind_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h x
    omega

/-- All parts of a list. -/
def parts : List X → List (List X)
  | [] => [[]]
  | a::l => parts l ++ (parts l).map (a :: ·)

theorem mem_parts (f : X → Bool) (l : List X) : l.filter f ∈ parts l := by
  induction l with
  | nil => exact List.mem_cons_self _ _
  | cons a l ih =>
    rw [parts,List.mem_append]
    cases e : f a with
    | true => exact .inr (by rw [List.filter_cons_of_pos e]; exact List.mem_map_of_mem _ ih)
    | false => exact .inl (by
        rw [List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]; exact ih)

end Counting

/-! ## Members of a chain -/

section Members

omit [DecidableEq A] in
theorem labels_out (out : List A) (bs : List (List A)) : labels out bs = labels [] bs ++ out := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [labels,labels,ih,List.append_assoc]

omit [DecidableEq A] in
theorem labels_append (as bs : List (List A)) :
    labels [] (as ++ bs) = labels [] as ++ labels [] bs := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,labels,labels,ih,List.append_assoc]

omit [DecidableEq A] in
theorem product_append (as bs : List (List A)) : product (as ++ bs) = product as * product bs := by
  induction as with
  | nil => exact (Nat.one_mul _).symm
  | cons a as ih => rw [List.cons_append,product,product,ih,Nat.mul_assoc]

omit [DecidableEq A] in
/-- A chain that adds m labels has product at least m + 1. -/
theorem product_floor (bs : List (List A)) : (labels [] bs).length + 1 ≤ product bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [labels,List.length_append,product]
    have := Nat.mul_le_mul_left (b.length+1) ih
    rw [Nat.mul_add,Nat.succ_mul,Nat.mul_one] at this
    omega

omit [DecidableEq A] in
theorem faces_length (p : List A) (bs : List (List A)) : (faces p bs).length = bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => rw [faces,List.length_cons,List.length_cons,ih]

omit [DecidableEq A] in
/-- A member consists of the first steps of its chain. -/
theorem faces_split {p f : List A} {bs : List (List A)} (h : f ∈ faces p bs) :
    ∃ as cs, bs = as ++ cs ∧ f = p ++ labels [] as := by
  induction bs generalizing p with
  | nil => exact nomatch h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[b],bs,rfl,by rw [labels,labels,List.append_nil]⟩
    obtain ⟨as,cs,rfl,rfl⟩ := ih h
    exact ⟨b::as,cs,rfl,by rw [labels,List.append_assoc]⟩

theorem on_split {bs : List (List A)} {t : Trial A} (h : On bs t) :
    ∃ as cs, bs = as ++ cs ∧ pick (labels [] as) = t := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨as,cs,e',rfl⟩ := faces_split hf
  exact ⟨as,cs,e',e⟩

theorem pick_iff {f : List A} {a : A} : pick f a = true ↔ a ∈ f := decide_eq_true_iff _

/-- Two members of one chain are comparable. -/
theorem nested_members {bs : List (List A)} {s t : Trial A} (a : On bs s) (b : On bs t) :
    (∀ x, s x = true → t x = true) ∨ ∀ x, t x = true → s x = true := by
  obtain ⟨as,cs,e,rfl⟩ := on_split a
  obtain ⟨as',cs',e',rfl⟩ := on_split b
  rcases List.append_eq_append_iff.mp (e.symm.trans e') with ⟨z,rfl,_⟩|⟨z,rfl,_⟩
  · refine .inl fun x hx => ?_
    rw [pick_iff,labels_append] at *
    exact List.mem_append_left _ hx
  refine .inr fun x hx => ?_
  rw [pick_iff,labels_append] at *
  exact List.mem_append_left _ hx

end Members

/-! ## Consequences -/

section Consequences
variable {L : List A} {k Q r : Nat}

/-- Pairwise incomparable trials need separate readings. With equally many readings
every chain contains one of the trials. -/
theorem level {bs : Fin r → List (List A)}
    (cover : ∀ t : Trial A, (∃ x, t x = true) → ∃ i, On (bs i) t) {T : List (List A)} (nd : T.Nodup)
    (nonempty : ∀ f ∈ T, f ≠ []) (apart : ∀ f ∈ T, ∀ g ∈ T, (∀ a ∈ f, a ∈ g) → f = g) :
    T.length ≤ r ∧ (r ≤ T.length → ∀ i, ∃ f ∈ T, On (bs i) (pick f)) := by
  have one : ∀ f : {f // f ∈ T}, ∃ i, On (bs i) (pick f.val) := by
    rintro ⟨f,hf⟩
    cases f with
    | nil => exact (nonempty _ hf rfl).elim
    | cons x f => exact cover _ ⟨x,pick_iff.mpr (List.mem_cons_self _ _)⟩
  obtain ⟨c,hc⟩ := Classical.skolem.mp one
  have inj : ∀ f g, c f = c g → f = g := by
    intro f g e
    have a := hc f
    have b := hc g
    rw [e] at a
    rcases nested_members a b with h|h
    · exact Subtype.ext (apart _ f.property _ g.property fun a ha => pick_iff.mp (h a (pick_iff.mpr ha)))
    exact (Subtype.ext (apart _ g.property _ f.property fun a ha =>
      pick_iff.mp (h a (pick_iff.mpr ha)))).symm
  have nodup : (T.attach.map c).Nodup := by
    have : (T.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact nd
    exact List.pairwise_map.mpr ((List.pairwise_map.mp this).imp fun ne e =>
      ne (congrArg Subtype.val (inj _ _ e)))
  have size : (T.attach.map c).length = T.length := by rw [List.length_map,List.length_attach]
  constructor
  · have := nodup_le nodup fun i _ => mem_copies i
    rw [size,copies_length] at this
    exact this
  intro le i
  obtain ⟨f,_,e⟩ := List.mem_map.mp (all_used nodup (by rw [size]; exact le) i)
  exact ⟨f.val,f.property,e ▸ hc f⟩

/-- With k positions a reading excludes at most k - 1 trials. -/
theorem room (h : Partition L k Q r) {U : List (List A)} (nonempty : ∀ f ∈ U, f ≠ [])
    (apart : U.Pairwise fun f g => pick f ≠ pick g) : U.length ≤ r * (k-1) := by
  obtain ⟨bs,_,chains,cover⟩ := h
  have := nodup_le (m := (copies r).bind fun i => (faces [] (bs i)).map pick)
    (List.pairwise_map.mpr apart) fun t ht => by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      have some : ∃ x, pick f x = true := by
        cases f with
        | nil => exact (nonempty _ hf rfl).elim
        | cons x f => exact ⟨x,pick_iff.mpr (List.mem_cons_self _ _)⟩
      obtain ⟨i,⟨g,hg,e⟩,_⟩ := cover _ some
      exact List.mem_bind.mpr ⟨i,mem_copies i,List.mem_map.mpr ⟨g,hg,e⟩⟩
  rw [List.length_map] at this
  refine Nat.le_trans this (Nat.le_trans (bind_length _ (m := k-1) (fun i => ?_) _) ?_)
  · rw [List.length_map,faces_length]
    have := (chains i).2.2.1
    omega
  rw [copies_length]
  exact Nat.le_refl _

variable (nd : L.Nodup) (every : ∀ a, a ∈ L)
include nd

omit [DecidableEq A] in
theorem chain_nodup {bs : List (List A)} {out : List A} (h : Chain L k Q bs out) {as cs : List (List A)}
    (e : bs = as ++ cs) : (labels [] as).Nodup := by
  have := h.2.1.nodup_iff.mpr nd
  rw [labels_out,e,labels_append] at this
  exact (List.pairwise_append.mp (List.pairwise_append.mp this).1).1

/-- The number of labels of a member, read from its steps. -/
theorem member_size {bs : List (List A)} {out : List A} (h : Chain L k Q bs out)
    {as cs : List (List A)} (e : bs = as ++ cs) {f : List A} (nf : f.Nodup)
    (same : pick (labels [] as) = pick f) : (labels [] as).length = f.length := by
  have na := chain_nodup nd h e
  have mem : ∀ a, a ∈ labels [] as ↔ a ∈ f := fun a => by
    rw [← pick_iff,← pick_iff (f := f),same]
  exact Nat.le_antisymm (nodup_le na fun a => (mem a).mp) (nodup_le nf fun a => (mem a).mpr)

include every

/-- Readings exist at all exactly when the travel allows one tick for each label and
there are two positions. -/
theorem possible (some : L ≠ []) : (∃ r, Works L k Q r) ↔ L.length ≤ Q ∧ 2 ≤ k := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨bs,out,chains,cover⟩ := needs nd every h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L some
    obtain ⟨i,on,_⟩ := cover (pick L) ⟨x,pick_iff.mpr hx⟩
    obtain ⟨as,cs,e,same⟩ := on_split on
    have size := member_size nd (chains i) e nd same
    have floor := product_floor (bs i)
    obtain ⟨_,_,low,high⟩ := chains i
    have : (labels [] as).length ≤ (labels [] (bs i)).length := by
      rw [e,labels_append,List.length_append]
      exact Nat.le_add_right _ _
    have : 1 ≤ (bs i).length := by
      cases k : bs i with
      | nil =>
        rw [k] at e
        have := (List.nil_eq_append.mp e).1
        subst this
        have := List.length_pos_of_mem hx
        have : 0 = L.length := size
        omega
      | cons => exact Nat.le_add_left 1 _
    omega
  rintro ⟨big,two⟩
  -- one chain for each nonempty set
  let U := (parts L).filter fun f => !f.isEmpty
  have hU : ∀ i : Fin U.length, U.get i ≠ [] := fun i e => by
    have := (List.mem_filter.mp (List.get_mem U i.val i.isLt)).2
    rw [show U.get ⟨i.val,i.isLt⟩ = [] from e] at this
    exact nomatch this
  refine ⟨U.length,builds nd ⟨fun i => [L.filter (pick (U.get i))],
    fun i => L.filter fun a => !pick (U.get i) a,fun i => ⟨?_,?_,two,?_⟩,?_⟩⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hU i)
    exact ⟨x,List.mem_filter.mpr ⟨every x,pick_iff.mpr hx⟩⟩
  · exact filter_perm _ L
  · show ((L.filter _).length + 1) * 1 ≤ Q + 1
    have := List.length_filter_le (pick (U.get i)) L
    omega
  rintro t ⟨x,hx⟩
  have inside : L.filter t ∈ U := by
    refine List.mem_filter.mpr ⟨mem_parts t L,?_⟩
    cases e : L.filter t with
    | nil => exact nomatch e ▸ List.mem_filter.mpr ⟨every x,hx⟩
    | cons => rfl
  obtain ⟨i,lt,e⟩ := List.getElem_of_mem inside
  refine ⟨⟨i,lt⟩,_,List.mem_cons_self _ _,?_⟩
  funext a
  show decide (a ∈ [] ++ L.filter (pick (U.get ⟨i,lt⟩))) = t a
  rw [show U.get ⟨i,lt⟩ = L.filter t from e]
  cases k : t a with
  | true => exact decide_eq_true (List.mem_filter.mpr ⟨every a,pick_iff.mpr (List.mem_filter.mpr ⟨every a,k⟩)⟩)
  | false =>
    refine decide_eq_false fun h => ?_
    have := (List.mem_filter.mp (pick_iff.mp (List.mem_filter.mp h).2)).2
    rw [k] at this
    exact nomatch this

end Consequences

/-! ## Four and five labels -/

/-- The masks of the note as chains of blocks, and the labels that are never used. -/
def chains4 : List (List (List (Fin 4)) × List (Fin 4)) :=
  [([[0,1],[2,3]],[]),([[1],[2],[3]],[0]),([[0],[3],[2]],[1]),([[3],[1],[0]],[2]),
   ([[2],[0],[1]],[3]),([[2,3]],[0,1])]

def chains5 : List (List (List (Fin 5)) × List (Fin 5)) :=
  [([[0,1],[2],[3,4]],[]),([[1],[2],[3],[4]],[0]),([[0],[2],[3],[4]],[1]),
   ([[4],[0],[1],[3]],[2]),([[2],[4],[0],[1]],[3]),([[3],[0],[1],[2]],[4]),
   ([[2,3],[4]],[0,1]),([[1,3],[4]],[0,2]),([[3,4],[0]],[1,2]),([[1,4],[2]],[0,3])]

/-- Checks for a printed list of chains. -/
def Good (n k Q : Nat) (C : List (List (List (Fin n)) × List (Fin n))) (L : List (Fin n)) : Prop :=
  (∀ c ∈ C, (∀ b ∈ c.1, b ≠ []) ∧ (labels c.2 c.1).Perm L ∧ c.1.length + 1 ≤ k ∧ product c.1 ≤ Q+1) ∧
  ∀ f ∈ parts L, f ≠ [] → ∃ c ∈ C, ∃ g ∈ faces [] c.1, ∀ a ∈ L, pick g a = pick f a

instance (n k Q : Nat) (C : List (List (List (Fin n)) × List (Fin n))) (L : List (Fin n)) :
    Decidable (Good n k Q C L) := by unfold Good; infer_instance

theorem good {n k Q : Nat} {C : List (List (List (Fin n)) × List (Fin n))} {L : List (Fin n)}
    (nd : L.Nodup) (every : ∀ a, a ∈ L) (h : Good n k Q C L) : Works L k Q C.length := by
  refine builds nd ⟨fun i => (C.get i).1,fun i => (C.get i).2,fun i => ?_,fun t some => ?_⟩
  · obtain ⟨a,b⟩ := h.1 _ (List.get_mem C i.val i.isLt)
    exact ⟨fun d hd => List.exists_mem_of_ne_nil d (a d hd),b⟩
  obtain ⟨x,hx⟩ := some
  obtain ⟨c,hc,g,hg,e⟩ := h.2 _ (mem_parts t L) fun e => nomatch e ▸ List.mem_filter.mpr ⟨every x,hx⟩
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem hc
  refine ⟨⟨i,lt⟩,g,hg,funext fun a => ?_⟩
  rw [e a (every a)]
  cases k : t a with
  | true => exact pick_iff.mpr (List.mem_filter.mpr ⟨every a,k⟩)
  | false =>
    refine decide_eq_false fun h => ?_
    have := (List.mem_filter.mp h).2
    rw [k] at this
    exact nomatch this

/-- All nonempty sets of labels, with a decidable proof that they differ. -/
theorem crowd {n k Q r : Nat} {L : List (Fin n)} (h : Partition L k Q r)
    (apart : ((parts L).filter fun f => !f.isEmpty).Pairwise fun f g => ¬ ∀ a, pick f a = pick g a) :
    ((parts L).filter fun f => !f.isEmpty).length ≤ r * (k-1) := by
  refine room h (fun f hf e => ?_) (apart.imp fun ne e => ne fun a => congrFun e a)
  have := (List.mem_filter.mp hf).2
  rw [e] at this
  exact nomatch this

def pairs4 : List (List (Fin 4)) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]

def pairs5 : List (List (Fin 5)) := [[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]]
def triples5 : List (List (Fin 5)) :=
  [[0,1,2],[0,1,3],[0,1,4],[0,2,3],[0,2,4],[0,3,4],[1,2,3],[1,2,4],[1,3,4],[2,3,4]]

/-- Four labels need six readings. Six are enough exactly with four positions and
eight ticks, and no surplus of one allowance makes up for the other. -/
theorem four (k Q : Nat) : (∀ r, Works [0,1,2,(3 : Fin 4)] k Q r → 6 ≤ r) ∧
    (Works [0,1,2,(3 : Fin 4)] k Q 6 ↔ 4 ≤ k ∧ 8 ≤ Q) := by
  have nd : [0,1,2,(3 : Fin 4)].Nodup := by decide
  have every : ∀ a : Fin 4, a ∈ [0,1,2,3] := by decide
  have p1 : pairs4.Nodup := by decide
  have p2 : ∀ f ∈ pairs4, f ≠ [] := by decide
  have p3 : ∀ f ∈ pairs4, ∀ g ∈ pairs4, (∀ a ∈ f, a ∈ g) → f = g := by decide
  have p4 : ∀ f ∈ pairs4, f.Nodup ∧ f.length = 2 := by decide
  constructor
  · intro r h
    obtain ⟨bs,_,_,cover⟩ := needs nd every h
    exact (level (fun t some => by
      obtain ⟨i,on,_⟩ := cover t some
      exact ⟨i,on⟩) p1 p2 p3).1
  constructor
  · intro h
    have part := needs nd every h
    constructor
    · have : 15 ≤ 6 * (k-1) := crowd part (by decide)
      omega
    obtain ⟨bs,out,chains,cover⟩ := part
    obtain ⟨i,on,_⟩ := cover (pick [0,1,2,3]) ⟨0,by decide⟩
    obtain ⟨f,hf,on'⟩ := (level (fun t some => by
      obtain ⟨i,on,_⟩ := cover t some
      exact ⟨i,on⟩) p1 p2 p3).2 (Nat.le_refl _) i
    obtain ⟨as,cs,e,same⟩ := on_split on
    obtain ⟨as',cs',e',same'⟩ := on_split on'
    have s := member_size nd (chains i) e nd same
    have s' := member_size nd (chains i) e' (p4 f hf).1 same'
    rw [(p4 f hf).2] at s'
    have whole : (labels [] (bs i)).length = (labels [] as').length + (labels [] cs').length := by
      rw [e',labels_append,List.length_append]
    have more : (labels [] as).length ≤ (labels [] (bs i)).length := by
      rw [e,labels_append,List.length_append]
      exact Nat.le_add_right _ _
    have s : (labels [] as).length = 4 := s
    have a := product_floor as'
    have b := product_floor cs'
    have high := (chains i).2.2.2
    rw [e',product_append] at high
    have := Nat.mul_le_mul (show 3 ≤ product as' by omega) (show 3 ≤ product cs' by omega)
    omega
  rintro ⟨a,b⟩
  have h : Good 4 4 8 chains4 [0,1,2,3] := by decide
  exact good nd every ⟨fun c hc => ⟨(h.1 c hc).1,(h.1 c hc).2.1,Nat.le_trans (h.1 c hc).2.2.1 a,
    Nat.le_trans (h.1 c hc).2.2.2 (Nat.succ_le_succ b)⟩,h.2⟩

/-- Five labels need ten readings. Ten are enough exactly with five positions and
seventeen ticks. -/
theorem five (k Q : Nat) : (∀ r, Works [0,1,2,3,(4 : Fin 5)] k Q r → 10 ≤ r) ∧
    (Works [0,1,2,3,(4 : Fin 5)] k Q 10 ↔ 5 ≤ k ∧ 17 ≤ Q) := by
  have nd : [0,1,2,3,(4 : Fin 5)].Nodup := by decide
  have every : ∀ a : Fin 5, a ∈ [0,1,2,3,4] := by decide
  have p1 : pairs5.Nodup := by decide
  have p2 : ∀ f ∈ pairs5, f ≠ [] := by decide
  have p3 : ∀ f ∈ pairs5, ∀ g ∈ pairs5, (∀ a ∈ f, a ∈ g) → f = g := by decide
  have p4 : ∀ f ∈ pairs5, f.Nodup ∧ f.length = 2 := by decide
  have t1 : triples5.Nodup := by decide
  have t2 : ∀ f ∈ triples5, f ≠ [] := by decide
  have t3 : ∀ f ∈ triples5, ∀ g ∈ triples5, (∀ a ∈ f, a ∈ g) → f = g := by decide
  have t4 : ∀ f ∈ triples5, f.Nodup ∧ f.length = 3 := by decide
  constructor
  · intro r h
    obtain ⟨bs,_,_,cover⟩ := needs nd every h
    exact (level (fun t some => by
      obtain ⟨i,on,_⟩ := cover t some
      exact ⟨i,on⟩) p1 p2 p3).1
  constructor
  · intro h
    have part := needs nd every h
    constructor
    · have : 31 ≤ 10 * (k-1) := crowd part (by decide)
      omega
    obtain ⟨bs,out,chains,cover⟩ := part
    have cover' : ∀ t : Trial (Fin 5), (∃ x, t x = true) → ∃ i, On (bs i) t := fun t some => by
      obtain ⟨i,on,_⟩ := cover t some
      exact ⟨i,on⟩
    obtain ⟨i,on⟩ := cover' (pick [0,1,2,3,4]) ⟨0,by decide⟩
    obtain ⟨f,hf,onf⟩ := (level cover' p1 p2 p3).2 (Nat.le_refl _) i
    obtain ⟨g,hg,ong⟩ := (level cover' t1 t2 t3).2 (Nat.le_refl _) i
    obtain ⟨as,cs,e,same⟩ := on_split on
    obtain ⟨af,cf,ef,samef⟩ := on_split onf
    obtain ⟨ag,cg,eg,sameg⟩ := on_split ong
    have s : (labels [] as).length = 5 := member_size nd (chains i) e nd same
    have sf := member_size nd (chains i) ef (p4 f hf).1 samef
    have sg := member_size nd (chains i) eg (t4 g hg).1 sameg
    rw [(p4 f hf).2] at sf
    rw [(t4 g hg).2] at sg
    have more : (labels [] as).length ≤ (labels [] (bs i)).length := by
      rw [e,labels_append,List.length_append]
      exact Nat.le_add_right _ _
    have whole : (labels [] (bs i)).length = (labels [] ag).length + (labels [] cg).length := by
      rw [eg,labels_append,List.length_append]
    have high := (chains i).2.2.2
    -- the pair comes before the triple
    rcases List.append_eq_append_iff.mp (ef.symm.trans eg) with ⟨z,ez,_⟩|⟨z,ez,_⟩
    · rw [eg,ez,product_append,product_append] at high
      have split := sg
      rw [ez,labels_append,List.length_append] at split
      have a := product_floor af
      have b := product_floor z
      have c := product_floor cg
      have := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ product af by omega) (show 2 ≤ product z by omega))
        (show 3 ≤ product cg by omega)
      omega
    rw [ez,labels_append,List.length_append] at sf
    omega
  rintro ⟨a,b⟩
  have h : Good 5 5 17 chains5 [0,1,2,3,4] := by decide
  exact good nd every ⟨fun c hc => ⟨(h.1 c hc).1,(h.1 c hc).2.1,Nat.le_trans (h.1 c hc).2.2.1 a,
    Nat.le_trans (h.1 c hc).2.2.2 (Nat.succ_le_succ b)⟩,h.2⟩

end DetentTheorem
