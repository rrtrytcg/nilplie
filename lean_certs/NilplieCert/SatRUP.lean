namespace NilplieCert.SatRUP

/-!
# NilplieCert.SatRUP — Zero-Dependency, Zero-Axiom RUP UNSAT Verifier & Soundness

Strictly zero imports (compatible with `prelude` + `import Init.Core` standalone profiles),
zero Mathlib, no holes, no unsafe/compiler-trusted tactics, no choice/propext/quotient axioms.
-/

inductive Pos where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos

def Pos.succ : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (Pos.succ p)

def Pos.beq : Pos → Pos → Bool
  | .xH, .xH => true
  | .xO a, .xO b => Pos.beq a b
  | .xI a, .xI b => Pos.beq a b
  | _, _ => false

theorem Pos.beq_eq_true (p q : Pos) (h : Pos.beq p q = true) : p = q := by
  induction p generalizing q with
  | xH =>
    cases q with
    | xH => rfl
    | xO _ => cases h
    | xI _ => cases h
  | xO a ih =>
    cases q with
    | xH => cases h
    | xO b => exact congrArg Pos.xO (ih b h)
    | xI _ => cases h
  | xI a ih =>
    cases q with
    | xH => cases h
    | xO _ => cases h
    | xI b => exact congrArg Pos.xI (ih b h)

theorem Pos.beq_eq_false (p q : Pos) (h : Pos.beq p q = false) : p ≠ q := by
  induction p generalizing q with
  | xH =>
    cases q with
    | xH => cases h
    | xO _ => intro heq; cases heq
    | xI _ => intro heq; cases heq
  | xO a ih =>
    cases q with
    | xH => intro heq; cases heq
    | xO b =>
      intro heq
      have hab : a = b := by cases heq; rfl
      exact ih b h hab
    | xI _ => intro heq; cases heq
  | xI a ih =>
    cases q with
    | xH => intro heq; cases heq
    | xO _ => intro heq; cases heq
    | xI b =>
      intro heq
      have hab : a = b := by cases heq; rfl
      exact ih b h hab

def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

private theorem boolEq_eq_true {a b : Bool} (h : boolEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem boolEq_eq_false_ne {a b : Bool} (h : boolEq a b = false) : a = !b := by
  cases a <;> cases b <;> first | rfl | cases h

inductive Lit where
  | pos : Pos → Lit
  | neg : Pos → Lit

def litVar : Lit → Pos
  | .pos v => v
  | .neg v => v

def litPol : Lit → Bool
  | .pos _ => true
  | .neg _ => false

def evalLit (ρ : Pos → Bool) : Lit → Bool
  | .pos v => ρ v
  | .neg v => !(ρ v)

def evalClause (ρ : Pos → Bool) : List Lit → Bool
  | [] => false
  | l :: ls => evalLit ρ l || evalClause ρ ls

def evalFormula (ρ : Pos → Bool) : List (List Lit) → Bool
  | [] => true
  | c :: cs => evalClause ρ c && evalFormula ρ cs

private theorem bool_or_eq_false_l {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_or_eq_false_r {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_or_eq_true_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · cases b
    · cases h
    · exact Or.inr rfl
  · exact Or.inl rfl

private theorem bool_and_eq_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_and_eq_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_or_true_r (a : Bool) : (a || true) = true := by
  cases a <;> rfl

inductive Trie (α : Type) where
  | empty : Trie α
  | node : Option α → Trie α → Trie α → Trie α

namespace Trie

def lookup {α : Type} : Trie α → Pos → Option α
  | .empty, _ => none
  | .node v _ _, .xH => v
  | .node _ l _, .xO p => lookup l p
  | .node _ _ r, .xI p => lookup r p

def insert {α : Type} : Trie α → Pos → α → Trie α
  | .empty, .xH, x => .node (some x) .empty .empty
  | .empty, .xO p, x => .node none (insert .empty p x) .empty
  | .empty, .xI p, x => .node none .empty (insert .empty p x)
  | .node _ l r, .xH, x => .node (some x) l r
  | .node v l r, .xO p, x => .node v (insert l p x) r
  | .node v l r, .xI p, x => .node v l (insert r p x)

def delete {α : Type} : Trie α → Pos → Trie α
  | .empty, _ => .empty
  | .node _ l r, .xH => .node none l r
  | .node v l r, .xO p => .node v (delete l p) r
  | .node v l r, .xI p => .node v l (delete r p)

theorem lookup_empty {α : Type} (p : Pos) :
    lookup (.empty : Trie α) p = none := rfl

private theorem lookup_insert_empty_eq {α : Type} (p : Pos) (x : α) :
    lookup (insert (.empty : Trie α) p x) p = some x := by
  induction p with
  | xH => rfl
  | xO p' ih => exact ih
  | xI p' ih => exact ih

theorem lookup_insert_eq {α : Type} (t : Trie α) (p : Pos) (x : α) :
    lookup (insert t p x) p = some x := by
  induction t generalizing p with
  | empty => exact lookup_insert_empty_eq p x
  | node v l r ihl ihr =>
    cases p with
    | xH => rfl
    | xO p' => exact ihl p'
    | xI p' => exact ihr p'

private theorem lookup_insert_empty_ne {α : Type} (p q : Pos) (x : α) (hne : p ≠ q) :
    lookup (insert (.empty : Trie α) p x) q = none := by
  induction p generalizing q with
  | xH =>
    cases q with
    | xH => exact False.elim (hne rfl)
    | xO _ => rfl
    | xI _ => rfl
  | xO p' ih =>
    cases q with
    | xH => rfl
    | xO q' => exact ih q' (fun heq => hne (congrArg Pos.xO heq))
    | xI _ => rfl
  | xI p' ih =>
    cases q with
    | xH => rfl
    | xO _ => rfl
    | xI q' => exact ih q' (fun heq => hne (congrArg Pos.xI heq))

theorem lookup_insert_ne {α : Type} (t : Trie α) (p q : Pos) (x : α) (hne : p ≠ q) :
    lookup (insert t p x) q = lookup t q := by
  induction t generalizing p q with
  | empty => exact lookup_insert_empty_ne p q x hne
  | node v l r ihl ihr =>
    cases p with
    | xH =>
      cases q with
      | xH => exact False.elim (hne rfl)
      | xO _ => rfl
      | xI _ => rfl
    | xO p' =>
      cases q with
      | xH => rfl
      | xO q' => exact ihl p' q' (fun heq => hne (congrArg Pos.xO heq))
      | xI _ => rfl
    | xI p' =>
      cases q with
      | xH => rfl
      | xO _ => rfl
      | xI q' => exact ihr p' q' (fun heq => hne (congrArg Pos.xI heq))

theorem lookup_delete_eq {α : Type} (t : Trie α) (p : Pos) :
    lookup (delete t p) p = none := by
  induction t generalizing p with
  | empty => rfl
  | node v l r ihl ihr =>
    cases p with
    | xH => rfl
    | xO p' => exact ihl p'
    | xI p' => exact ihr p'

theorem lookup_delete_ne {α : Type} (t : Trie α) (p q : Pos) (hne : p ≠ q) :
    lookup (delete t p) q = lookup t q := by
  induction t generalizing p q with
  | empty => rfl
  | node v l r ihl ihr =>
    cases p with
    | xH =>
      cases q with
      | xH => exact False.elim (hne rfl)
      | xO _ => rfl
      | xI _ => rfl
    | xO p' =>
      cases q with
      | xH => rfl
      | xO q' => exact ihl p' q' (fun heq => hne (congrArg Pos.xO heq))
      | xI _ => rfl
    | xI p' =>
      cases q with
      | xH => rfl
      | xO _ => rfl
      | xI q' => exact ihr p' q' (fun heq => hne (congrArg Pos.xI heq))

end Trie

def AllSat (ρ : Pos → Bool) (db : Trie (List Lit)) : Prop :=
  ∀ id c, db.lookup id = some c → evalClause ρ c = true

def agrees (ρ : Pos → Bool) (a : Trie Bool) : Prop :=
  ∀ v b, a.lookup v = some b → ρ v = b

theorem agrees_empty (ρ : Pos → Bool) : agrees ρ .empty :=
  fun _ _ h => nomatch h

theorem agrees_insert (ρ : Pos → Bool) (a : Trie Bool) (v : Pos) (b : Bool)
    (ha : agrees ρ a) (hρ : ρ v = b) :
    agrees ρ (a.insert v b) := by
  intro w bw hw
  cases h : Pos.beq v w with
  | true =>
    have hvw : v = w := Pos.beq_eq_true v w h
    subst hvw
    rw [Trie.lookup_insert_eq] at hw
    cases hw
    exact hρ
  | false =>
    have hne : v ≠ w := Pos.beq_eq_false v w h
    rw [Trie.lookup_insert_ne a v w b hne] at hw
    exact ha w bw hw

theorem evalLit_eq_pol (ρ : Pos → Bool) (l : Lit) :
    evalLit ρ l = boolEq (ρ (litVar l)) (litPol l) := by
  cases l with
  | pos v =>
    change ρ v = boolEq (ρ v) true
    cases ρ v <;> rfl
  | neg v =>
    change (!ρ v) = boolEq (ρ v) false
    cases ρ v <;> rfl

/-- Build a partial assignment falsifying every literal in `c`.
    Returns `none` if `c` is a tautology (contains complementary literals). -/
def seedAssignment (a : Trie Bool) : List Lit → Option (Trie Bool)
  | [] => some a
  | l :: ls =>
    match a.lookup (litVar l) with
    | some b =>
      match boolEq b (litPol l) with
      | true => none
      | false => seedAssignment a ls
    | none =>
      seedAssignment (a.insert (litVar l) (!(litPol l))) ls

theorem seedAssignment_sound (ρ : Pos → Bool) (a : Trie Bool) (c : List Lit)
    (ha : agrees ρ a) :
    match seedAssignment a c with
    | none => evalClause ρ c = true
    | some a' => evalClause ρ c = false → agrees ρ a' := by
  induction c generalizing a with
  | nil =>
    intro _
    exact ha
  | cons l ls ih =>
    change match
        (match a.lookup (litVar l) with
         | some b =>
           match boolEq b (litPol l) with
           | true => none
           | false => seedAssignment a ls
         | none => seedAssignment (a.insert (litVar l) (!(litPol l))) ls) with
      | none => (evalLit ρ l || evalClause ρ ls) = true
      | some a' => (evalLit ρ l || evalClause ρ ls) = false → agrees ρ a'
    cases hlu : a.lookup (litVar l) with
    | some b =>
      dsimp only
      have hρv : ρ (litVar l) = b := ha (litVar l) b hlu
      cases hpol : boolEq b (litPol l) with
      | true =>
        dsimp only
        rw [evalLit_eq_pol, hρv, hpol]
        rfl
      | false =>
        dsimp only
        have hstep := ih a ha
        cases hres : seedAssignment a ls with
        | none =>
          rw [hres] at hstep
          dsimp only
          rw [hstep]
          exact bool_or_true_r (evalLit ρ l)
        | some a' =>
          rw [hres] at hstep
          dsimp only
          intro hf
          exact hstep (bool_or_eq_false_r hf)
    | none =>
      dsimp only
      cases hres : seedAssignment (a.insert (litVar l) (!(litPol l))) ls with
      | none =>
        cases hρb : boolEq (ρ (litVar l)) (litPol l) with
        | true =>
          change (evalLit ρ l || evalClause ρ ls) = true
          rw [evalLit_eq_pol, hρb]
          rfl
        | false =>
          have hρneg : ρ (litVar l) = !(litPol l) := boolEq_eq_false_ne hρb
          have ha' : agrees ρ (a.insert (litVar l) (!(litPol l))) :=
            agrees_insert ρ a (litVar l) (!(litPol l)) ha hρneg
          have hs := ih (a.insert (litVar l) (!(litPol l))) ha'
          rw [hres] at hs
          change (evalLit ρ l || evalClause ρ ls) = true
          rw [hs]
          exact bool_or_true_r (evalLit ρ l)
      | some a' =>
        intro hf
        have hlf : evalLit ρ l = false := bool_or_eq_false_l hf
        have hlsf : evalClause ρ ls = false := bool_or_eq_false_r hf
        rw [evalLit_eq_pol] at hlf
        have hρneg : ρ (litVar l) = !(litPol l) := boolEq_eq_false_ne hlf
        have ha' : agrees ρ (a.insert (litVar l) (!(litPol l))) :=
          agrees_insert ρ a (litVar l) (!(litPol l)) ha hρneg
        have hs := ih (a.insert (litVar l) (!(litPol l))) ha'
        rw [hres] at hs
        exact hs hlsf

inductive EvalHintRes where
  | satisfied : EvalHintRes
  | conflict : EvalHintRes
  | unit : Lit → EvalHintRes
  | multi : EvalHintRes

def evalHintAux (a : Trie Bool) : List Lit → Option Lit → EvalHintRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    match a.lookup (litVar l) with
    | some b =>
      match boolEq b (litPol l) with
      | true => .satisfied
      | false => evalHintAux a ls acc
    | none =>
      match acc with
      | none => evalHintAux a ls (some l)
      | some _ => .multi

def evalHintClause (a : Trie Bool) (c : List Lit) : EvalHintRes :=
  evalHintAux a c none

private theorem evalHintAux_some_ne_conflict (a : Trie Bool) (ls : List Lit) (w : Lit) :
    evalHintAux a ls (some w) ≠ EvalHintRes.conflict := by
  induction ls with
  | nil => intro h; cases h
  | cons l' ls' ih =>
    change (match a.lookup (litVar l') with
      | some b =>
        match boolEq b (litPol l') with
        | true => EvalHintRes.satisfied
        | false => evalHintAux a ls' (some w)
      | none => EvalHintRes.multi) ≠ EvalHintRes.conflict
    cases a.lookup (litVar l') with
    | some b =>
      dsimp only
      cases boolEq b (litPol l') with
      | true => dsimp only; intro h; cases h
      | false => dsimp only; exact ih
    | none => dsimp only; intro h; cases h

private theorem evalHintAux_some_unit_eq (a : Trie Bool) (ls : List Lit) (w u : Lit)
    (h : evalHintAux a ls (some w) = EvalHintRes.unit u) : u = w := by
  induction ls with
  | nil =>
    cases h
    rfl
  | cons l' ls' ih =>
    change (match a.lookup (litVar l') with
      | some b =>
        match boolEq b (litPol l') with
        | true => EvalHintRes.satisfied
        | false => evalHintAux a ls' (some w)
      | none => EvalHintRes.multi) = EvalHintRes.unit u at h
    cases hlu : a.lookup (litVar l') with
    | some b =>
      rw [hlu] at h
      dsimp only at h
      cases hpol : boolEq b (litPol l') with
      | true => rw [hpol] at h; dsimp only at h; cases h
      | false => rw [hpol] at h; dsimp only at h; exact ih h
    | none =>
      rw [hlu] at h; dsimp only at h; cases h

theorem evalHintAux_sound (ρ : Pos → Bool) (a : Trie Bool) (c : List Lit) (acc : Option Lit)
    (ha : agrees ρ a) :
    (evalHintAux a c acc = EvalHintRes.conflict → evalClause ρ c = false) ∧
    (∀ u, evalHintAux a c acc = EvalHintRes.unit u →
      evalClause ρ c = true →
      match acc with
      | none => evalLit ρ u = true
      | some w => evalLit ρ u = true ∧ u = w) := by
  induction c generalizing acc with
  | nil =>
    cases acc with
    | none =>
      exact ⟨fun _ => rfl, fun _ h => nomatch h⟩
    | some _ =>
      exact And.intro (fun h => nomatch h) (fun _ _ hsat => nomatch hsat)
  | cons l ls ih =>
    change ((match a.lookup (litVar l) with
      | some b =>
        match boolEq b (litPol l) with
        | true => EvalHintRes.satisfied
        | false => evalHintAux a ls acc
      | none =>
        match acc with
        | none => evalHintAux a ls (some l)
        | some _ => EvalHintRes.multi) = EvalHintRes.conflict → (evalLit ρ l || evalClause ρ ls) = false) ∧
      (∀ u, (match a.lookup (litVar l) with
        | some b =>
          match boolEq b (litPol l) with
          | true => EvalHintRes.satisfied
          | false => evalHintAux a ls acc
        | none =>
          match acc with
          | none => evalHintAux a ls (some l)
          | some _ => EvalHintRes.multi) = EvalHintRes.unit u →
        (evalLit ρ l || evalClause ρ ls) = true →
        match acc with
        | none => evalLit ρ u = true
        | some w => evalLit ρ u = true ∧ u = w)
    cases hlu : a.lookup (litVar l) with
    | some b =>
      dsimp only
      have hρv : ρ (litVar l) = b := ha (litVar l) b hlu
      cases hpol : boolEq b (litPol l) with
      | true =>
        dsimp only
        exact And.intro (fun h => nomatch h) (fun _ h => nomatch h)
      | false =>
        dsimp only
        have hlf : evalLit ρ l = false := by
          rw [evalLit_eq_pol, hρv, hpol]
        have hstep := ih acc
        refine ⟨?_, ?_⟩
        · intro hc
          rw [hlf, hstep.1 hc]
          rfl
        · intro u hu hsat
          rw [hlf] at hsat
          exact hstep.2 u hu hsat
    | none =>
      dsimp only
      cases acc with
      | none =>
        dsimp only
        have hstep := ih (some l)
        refine ⟨?_, ?_⟩
        · intro hc
          exact False.elim (evalHintAux_some_ne_conflict a ls l hc)
        · intro u hu hsat
          have heq : u = l := evalHintAux_some_unit_eq a ls l u hu
          subst heq
          cases bool_or_eq_true_cases hsat with
          | inl hl => exact hl
          | inr hls => exact (hstep.2 u hu hls).1
      | some _ =>
        dsimp only
        exact And.intro (fun h => nomatch h) (fun _ h => nomatch h)

theorem evalHintClause_conflict (ρ : Pos → Bool) (a : Trie Bool) (c : List Lit)
    (ha : agrees ρ a) (h : evalHintClause a c = .conflict) :
    evalClause ρ c = false :=
  (evalHintAux_sound ρ a c none ha).1 h

theorem evalHintClause_unit (ρ : Pos → Bool) (a : Trie Bool) (c : List Lit) (u : Lit)
    (ha : agrees ρ a) (h : evalHintClause a c = .unit u) (hsat : evalClause ρ c = true) :
    evalLit ρ u = true :=
  (evalHintAux_sound ρ a c none ha).2 u h hsat

def checkHints (db : Trie (List Lit)) (a : Trie Bool) : List Pos → Bool
  | [] => false
  | cid :: rest =>
    match db.lookup cid with
    | none => false
    | some hc =>
      match evalHintClause a hc with
      | .conflict => true
      | .unit u => checkHints db (a.insert (litVar u) (litPol u)) rest
      | _ => false

theorem checkHints_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (a : Trie Bool)
    (hints : List Pos) (hdb : AllSat ρ db) (ha : agrees ρ a)
    (h : checkHints db a hints = true) : False := by
  induction hints generalizing a with
  | nil => cases h
  | cons cid rest ih =>
    change (match db.lookup cid with
      | none => false
      | some hc =>
        match evalHintClause a hc with
        | .conflict => true
        | .unit u => checkHints db (a.insert (litVar u) (litPol u)) rest
        | _ => false) = true at h
    cases hlu : db.lookup cid with
    | none => rw [hlu] at h; dsimp only at h; cases h
    | some hc =>
      rw [hlu] at h
      dsimp only at h
      have hsat : evalClause ρ hc = true := hdb cid hc hlu
      cases hev : evalHintClause a hc with
      | satisfied => rw [hev] at h; dsimp only at h; cases h
      | multi => rw [hev] at h; dsimp only at h; cases h
      | conflict =>
        have hf := evalHintClause_conflict ρ a hc ha hev
        rw [hsat] at hf
        cases hf
      | unit u =>
        rw [hev] at h
        dsimp only at h
        have hu : evalLit ρ u = true := evalHintClause_unit ρ a hc u ha hev hsat
        rw [evalLit_eq_pol] at hu
        have hρu : ρ (litVar u) = litPol u := boolEq_eq_true hu
        exact ih (a.insert (litVar u) (litPol u)) (agrees_insert ρ a (litVar u) (litPol u) ha hρu) h

def checkRUP (db : Trie (List Lit)) (clause : List Lit) (hints : List Pos) : Bool :=
  match seedAssignment .empty clause with
  | none => true
  | some a0 => checkHints db a0 hints

theorem checkRUP_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (clause : List Lit)
    (hints : List Pos) (hdb : AllSat ρ db) (h : checkRUP db clause hints = true) :
    evalClause ρ clause = true := by
  change (match seedAssignment .empty clause with
    | none => true
    | some a0 => checkHints db a0 hints) = true at h
  have hs := seedAssignment_sound ρ .empty clause (agrees_empty ρ)
  cases hseed : seedAssignment .empty clause with
  | none =>
    rw [hseed] at hs
    exact hs
  | some a0 =>
    rw [hseed] at hs h
    cases hcl : evalClause ρ clause with
    | true => rfl
    | false => exact False.elim (checkHints_sound ρ db a0 hints hdb (hs hcl) h)

inductive RUPAction where
  | add : Pos → List Lit → List Pos → RUPAction
  | del : List Pos → RUPAction

def deleteIds (db : Trie (List Lit)) : List Pos → Trie (List Lit)
  | [] => db
  | id :: ids => deleteIds (db.delete id) ids

theorem allSat_deleteIds (ρ : Pos → Bool) (db : Trie (List Lit)) (ids : List Pos)
    (hdb : AllSat ρ db) : AllSat ρ (deleteIds db ids) := by
  induction ids generalizing db with
  | nil => exact hdb
  | cons id rest ih =>
    apply ih
    intro q c hlu
    cases h : Pos.beq id q with
    | true =>
      have heq : id = q := Pos.beq_eq_true id q h
      subst heq
      rw [Trie.lookup_delete_eq] at hlu
      cases hlu
    | false =>
      have hne : id ≠ q := Pos.beq_eq_false id q h
      rw [Trie.lookup_delete_ne db id q hne] at hlu
      exact hdb q c hlu

theorem allSat_insert (ρ : Pos → Bool) (db : Trie (List Lit)) (id : Pos) (c : List Lit)
    (hdb : AllSat ρ db) (hc : evalClause ρ c = true) : AllSat ρ (db.insert id c) := by
  intro q cq hlu
  cases h : Pos.beq id q with
  | true =>
    have heq : id = q := Pos.beq_eq_true id q h
    subst heq
    rw [Trie.lookup_insert_eq] at hlu
    cases hlu
    exact hc
  | false =>
    have hne : id ≠ q := Pos.beq_eq_false id q h
    rw [Trie.lookup_insert_ne db id q c hne] at hlu
    exact hdb q cq hlu

def loadFormulaAux (db : Trie (List Lit)) (nextId : Pos) : List (List Lit) → Trie (List Lit)
  | [] => db
  | c :: cs => loadFormulaAux (db.insert nextId c) (Pos.succ nextId) cs

def loadFormula (F : List (List Lit)) : Trie (List Lit) :=
  loadFormulaAux .empty .xH F

theorem loadFormulaAux_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (nextId : Pos)
    (F : List (List Lit)) (hdb : AllSat ρ db) (hF : evalFormula ρ F = true) :
    AllSat ρ (loadFormulaAux db nextId F) := by
  induction F generalizing db nextId with
  | nil => exact hdb
  | cons c cs ih =>
    exact ih (db.insert nextId c) (Pos.succ nextId)
      (allSat_insert ρ db nextId c hdb (bool_and_eq_true_l hF)) (bool_and_eq_true_r hF)

theorem loadFormula_sound (ρ : Pos → Bool) (F : List (List Lit)) (hF : evalFormula ρ F = true) :
    AllSat ρ (loadFormula F) :=
  loadFormulaAux_sound ρ .empty .xH F (fun _ _ h => nomatch h) hF

def replayActions (db : Trie (List Lit)) : List RUPAction → Bool
  | [] => false
  | .del ids :: rest => replayActions (deleteIds db ids) rest
  | .add id clause hints :: rest =>
    match checkRUP db clause hints with
    | true =>
      match clause with
      | [] => true
      | _ => replayActions (db.insert id clause) rest
    | false => false

theorem replayActions_sound (ρ : Pos → Bool) (db : Trie (List Lit)) (actions : List RUPAction)
    (hdb : AllSat ρ db) (h : replayActions db actions = true) : False := by
  induction actions generalizing db with
  | nil => cases h
  | cons act rest ih =>
    cases act with
    | del ids =>
      exact ih (deleteIds db ids) (allSat_deleteIds ρ db ids hdb) h
    | add id clause hints =>
      cases hrup : checkRUP db clause hints with
      | true =>
        have hcl : evalClause ρ clause = true := checkRUP_sound ρ db clause hints hdb hrup
        cases clause with
        | nil => cases hcl
        | cons l ls =>
          have h' : replayActions (db.insert id (l :: ls)) rest = true := by
            unfold replayActions at h
            rw [hrup] at h
            exact h
          exact ih (db.insert id (l :: ls)) (allSat_insert ρ db id (l :: ls) hdb hcl) h'
      | false =>
        unfold replayActions at h
        rw [hrup] at h
        cases h

def verifyRUPRefutation (F : List (List Lit)) (proof : List RUPAction) : Bool :=
  replayActions (loadFormula F) proof

/-- Main constructive, ZERO-AXIOM soundness theorem for RUP-only refutation proofs. -/
theorem verifyRUPRefutation_sound (F : List (List Lit)) (proof : List RUPAction)
    (h : verifyRUPRefutation F proof = true) :
    ∀ ρ : Pos → Bool, evalFormula ρ F = false := by
  intro ρ
  cases hF : evalFormula ρ F with
  | false => rfl
  | true =>
    exact False.elim (replayActions_sound ρ (loadFormula F) proof (loadFormula_sound ρ F hF) h)

/-! ## Zero-Axiom Tseitin & Lex-Leader Symmetry-Breaking Bridge Lemmas -/

private theorem tseitin_and_bool (a b c : Bool) :
    ((!a || (!b || (c || false))) = true ∧
     (a || (!c || false)) = true ∧
     (b || (!c || false)) = true) ↔ c = (a && b) := by
  cases a <;> cases b <;> cases c
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, h2, _⟩ => nomatch h2) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, h2, _⟩ => nomatch h2) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, _, h3⟩ => nomatch h3) (fun h => nomatch h)
  · exact Iff.intro (fun ⟨h1, _, _⟩ => nomatch h1) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)

private theorem tseitin_xor2_bool (a b c : Bool) :
    ((!a || (!b || (!c || false))) = true ∧
     (!a || (b || (c || false))) = true ∧
     (a || (!b || (c || false))) = true ∧
     (a || (b || (!c || false))) = true) ↔ c = Bool.xor a b := by
  cases a <;> cases b <;> cases c
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, _, _, h4⟩ => nomatch h4) (fun h => nomatch h)
  · exact Iff.intro (fun ⟨_, _, h3, _⟩ => nomatch h3) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, h2, _, _⟩ => nomatch h2) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨h1, _, _, _⟩ => nomatch h1) (fun h => nomatch h)

private theorem tseitin_xor3_bool (a b c z : Bool) :
    ((a || (b || (c || (!z || false)))) = true ∧
     (a || (!b || (!c || (!z || false)))) = true ∧
     (!a || (b || (!c || (!z || false)))) = true ∧
     (!a || (!b || (c || (!z || false)))) = true ∧
     (!a || (!b || (!c || (z || false)))) = true ∧
     (!a || (b || (c || (z || false)))) = true ∧
     (a || (!b || (c || (z || false)))) = true ∧
     (a || (b || (!c || (z || false)))) = true) ↔
    z = Bool.xor (Bool.xor a b) c := by
  cases a <;> cases b <;> cases c <;> cases z
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨h1, _, _, _, _, _, _, _⟩ => nomatch h1) (fun h => nomatch h)
  · exact Iff.intro (fun ⟨_, _, _, _, _, _, _, h8⟩ => nomatch h8) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, _, _, _, _, _, h7, _⟩ => nomatch h7) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, h2, _, _, _, _, _, _⟩ => nomatch h2) (fun h => nomatch h)
  · exact Iff.intro (fun ⟨_, _, _, _, _, h6, _, _⟩ => nomatch h6) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, _, h3, _, _, _, _, _⟩ => nomatch h3) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact Iff.intro (fun ⟨_, _, _, h4, _, _, _, _⟩ => nomatch h4) (fun h => nomatch h)
  · exact Iff.intro (fun ⟨_, _, _, _, h5, _, _, _⟩ => nomatch h5) (fun h => nomatch h)
  · exact Iff.intro (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem tseitin_and_sound (ρ : Pos → Bool) (x y z : Pos) :
    (evalClause ρ [.neg x, .neg y, .pos z] = true ∧
     evalClause ρ [.pos x, .neg z] = true ∧
     evalClause ρ [.pos y, .neg z] = true) ↔
    ρ z = (ρ x && ρ y) :=
  tseitin_and_bool (ρ x) (ρ y) (ρ z)

theorem tseitin_xor2_sound (ρ : Pos → Bool) (x y z : Pos) :
    (evalClause ρ [.neg x, .neg y, .neg z] = true ∧
     evalClause ρ [.neg x, .pos y, .pos z] = true ∧
     evalClause ρ [.pos x, .neg y, .pos z] = true ∧
     evalClause ρ [.pos x, .pos y, .neg z] = true) ↔
    ρ z = Bool.xor (ρ x) (ρ y) :=
  tseitin_xor2_bool (ρ x) (ρ y) (ρ z)

theorem tseitin_xor3_sound (ρ : Pos → Bool) (a b c z : Pos) :
    (evalClause ρ [.pos a, .pos b, .pos c, .neg z] = true ∧
     evalClause ρ [.pos a, .neg b, .neg c, .neg z] = true ∧
     evalClause ρ [.neg a, .pos b, .neg c, .neg z] = true ∧
     evalClause ρ [.neg a, .neg b, .pos c, .neg z] = true ∧
     evalClause ρ [.neg a, .neg b, .neg c, .pos z] = true ∧
     evalClause ρ [.neg a, .pos b, .pos c, .pos z] = true ∧
     evalClause ρ [.pos a, .neg b, .pos c, .pos z] = true ∧
     evalClause ρ [.pos a, .pos b, .neg c, .pos z] = true) ↔
    ρ z = Bool.xor (Bool.xor (ρ a) (ρ b)) (ρ c) :=
  tseitin_xor3_bool (ρ a) (ρ b) (ρ c) (ρ z)

def lexLeBits : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match boolEq a b with
    | true => lexLeBits as bs
    | false => !a && b

theorem lexLeBits_refl (xs : List Bool) : lexLeBits xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> exact ih

theorem lexLeBits_total (xs ys : List Bool) :
    lexLeBits xs ys = true ∨ lexLeBits ys xs = true := by
  induction xs generalizing ys with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inr rfl
    | cons y ys =>
      cases x <;> cases y
      · exact ih ys
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ih ys

theorem lexLeBits_trans {xs ys zs : List Bool}
    (h1 : lexLeBits xs ys = true) (h2 : lexLeBits ys zs = true) :
    lexLeBits xs zs = true := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs =>
        cases x <;> cases y <;> cases z
        · exact ih h1 h2
        · rfl
        · cases h2
        · rfl
        · cases h1
        · cases h1
        · cases h2
        · exact ih h1 h2

def IsLexSorted : List (List Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => lexLeBits a b = true ∧ IsLexSorted (b :: rest)

def AdjSwapInv (P : List (List Bool) → Prop) : Prop :=
  ∀ (pre : List (List Bool)) (a b : List Bool) (post : List (List Bool)),
    P (pre ++ a :: b :: post) → P (pre ++ b :: a :: post)

private def insertSorted (x : List Bool) : List (List Bool) → List (List Bool)
  | [] => [x]
  | y :: ys =>
    match lexLeBits x y with
    | true => x :: y :: ys
    | false => y :: insertSorted x ys

private def insertionSortLex : List (List Bool) → List (List Bool)
  | [] => []
  | x :: xs => insertSorted x (insertionSortLex xs)

private theorem insertSorted_sorted (x : List Bool) (ys : List (List Bool))
    (hy : IsLexSorted ys) : IsLexSorted (insertSorted x ys) := by
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    change IsLexSorted (match lexLeBits x y with
      | true => x :: y :: ys
      | false => y :: insertSorted x ys)
    cases hxy : lexLeBits x y with
    | true => exact ⟨hxy, hy⟩
    | false =>
      have hyx : lexLeBits y x = true := by
        cases lexLeBits_total x y with
        | inl h => rw [h] at hxy; cases hxy
        | inr h => exact h
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        have hrec := ih hy.2
        change IsLexSorted (match lexLeBits x z with
          | true => x :: z :: zs
          | false => z :: insertSorted x zs) at hrec
        change IsLexSorted (y :: match lexLeBits x z with
          | true => x :: z :: zs
          | false => z :: insertSorted x zs)
        cases hxz : lexLeBits x z with
        | true =>
          rw [hxz] at hrec
          exact ⟨hyx, hrec⟩
        | false =>
          rw [hxz] at hrec
          exact ⟨hy.1, hrec⟩

private theorem insertionSortLex_sorted (xs : List (List Bool)) :
    IsLexSorted (insertionSortLex xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertSorted_sorted x (insertionSortLex xs) ih

private theorem my_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem my_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem insertSorted_preserves (P : List (List Bool) → Prop) (hinv : AdjSwapInv P)
    (pre : List (List Bool)) (x : List Bool) (ys : List (List Bool))
    (hp : P (pre ++ x :: ys)) : P (pre ++ insertSorted x ys) := by
  induction ys generalizing pre with
  | nil => exact hp
  | cons y ys ih =>
    change P (pre ++ match lexLeBits x y with
      | true => x :: y :: ys
      | false => y :: insertSorted x ys)
    cases lexLeBits x y with
    | true => exact hp
    | false =>
      have hsw : P (pre ++ y :: x :: ys) := hinv pre x y ys hp
      have hrew : (pre ++ [y]) ++ x :: ys = pre ++ y :: x :: ys := by
        rw [my_append_assoc]; rfl
      rw [← hrew] at hsw
      have hstep := ih (pre ++ [y]) hsw
      have hrew2 : (pre ++ [y]) ++ insertSorted x ys = pre ++ y :: insertSorted x ys := by
        rw [my_append_assoc]; rfl
      rw [hrew2] at hstep
      exact hstep

private theorem insertionSortLex_preserves (P : List (List Bool) → Prop) (hinv : AdjSwapInv P)
    (pre : List (List Bool)) (xs : List (List Bool))
    (hp : P (pre ++ xs)) : P (pre ++ insertionSortLex xs) := by
  induction xs generalizing pre with
  | nil => exact hp
  | cons x xs ih =>
    have hrew : (pre ++ [x]) ++ xs = pre ++ x :: xs := by
      rw [my_append_assoc]; rfl
    rw [← hrew] at hp
    have htail := ih (pre ++ [x]) hp
    have hrew2 : (pre ++ [x]) ++ insertionSortLex xs = pre ++ x :: insertionSortLex xs := by
      rw [my_append_assoc]; rfl
    rw [hrew2] at htail
    exact insertSorted_preserves P hinv pre x (insertionSortLex xs) htail

/-- Zero-axiom constructive lex-leader symmetry-breaking soundness. -/
theorem exists_lex_sorted_perm (P : List (List Bool) → Prop) (hinv : AdjSwapInv P) :
    (∃ xs, P xs) → ∃ xs, P xs ∧ IsLexSorted xs := by
  intro ⟨xs, hxs⟩
  refine ⟨insertionSortLex xs, ?_, insertionSortLex_sorted xs⟩
  exact insertionSortLex_preserves P hinv [] xs hxs

end NilplieCert.SatRUP
