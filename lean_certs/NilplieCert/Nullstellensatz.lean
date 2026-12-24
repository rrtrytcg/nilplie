prelude
import Init.Core

/-!
# NilplieCert.Nullstellensatz — Zero-Axiom Sparse Multivariate Polynomial & Hilbert Nullstellensatz Kernel

Self-contained, zero-Mathlib, zero-`Nat`, zero-`Int`, zero-axiom (`[]`)
sparse multivariate polynomial normalizer and universal Hilbert Nullstellensatz
soundness proofs over any abstract commutative ring `CommRing α`.

Compatible with both `lake build` inside `NilplieCert` and standalone
`prelude` + `import Init.Core` 5-kernel paranoid verification.
-/

namespace NilplieCert.Nullstellensatz

/-! ## 1. Binary Positive Integers (`Pos`) and Signed Integers (`ZInt`) -/

inductive Ord3 where
  | lt : Ord3
  | eq : Ord3
  | gt : Ord3

inductive Pos where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos

def Pos.succ : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (Pos.succ p)

mutual
def Pos.add : Pos → Pos → Pos
  | .xH, q => Pos.succ q
  | .xO p, .xH => .xI p
  | .xO p, .xO q => .xO (Pos.add p q)
  | .xO p, .xI q => .xI (Pos.add p q)
  | .xI p, .xH => .xO (Pos.succ p)
  | .xI p, .xO q => .xI (Pos.add p q)
  | .xI p, .xI q => .xO (Pos.addCarry p q)

def Pos.addCarry : Pos → Pos → Pos
  | .xH, q => Pos.succ (Pos.succ q)
  | .xO p, .xH => .xO (Pos.succ p)
  | .xO p, .xO q => .xI (Pos.add p q)
  | .xO p, .xI q => .xO (Pos.addCarry p q)
  | .xI p, .xH => .xI (Pos.succ p)
  | .xI p, .xO q => .xO (Pos.addCarry p q)
  | .xI p, .xI q => .xI (Pos.addCarry p q)
end

def Pos.mul : Pos → Pos → Pos
  | .xH, q => q
  | .xO p, q => .xO (Pos.mul p q)
  | .xI p, q => Pos.add q (.xO (Pos.mul p q))

def Pos.cmpAux : Ord3 → Pos → Pos → Ord3
  | acc, .xH, .xH => acc
  | _, .xH, .xO _ => .lt
  | _, .xH, .xI _ => .lt
  | _, .xO _, .xH => .gt
  | _, .xI _, .xH => .gt
  | acc, .xO p, .xO q => Pos.cmpAux acc p q
  | _, .xO p, .xI q => Pos.cmpAux .lt p q
  | _, .xI p, .xO q => Pos.cmpAux .gt p q
  | acc, .xI p, .xI q => Pos.cmpAux acc p q

def Pos.cmp (a b : Pos) : Ord3 := Pos.cmpAux .eq a b

mutual
private theorem Pos.cmpAux_lt_ne : ∀ (p q : Pos), Pos.cmpAux .lt p q ≠ .eq
  | .xH, .xH, h => nomatch h
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => Pos.cmpAux_lt_ne p q h
  | .xO p, .xI q, h => Pos.cmpAux_lt_ne p q h
  | .xI p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xI p, .xI q, h => Pos.cmpAux_lt_ne p q h

private theorem Pos.cmpAux_gt_ne : ∀ (p q : Pos), Pos.cmpAux .gt p q ≠ .eq
  | .xH, .xH, h => nomatch h
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xO p, .xI q, h => Pos.cmpAux_lt_ne p q h
  | .xI p, .xO q, h => Pos.cmpAux_gt_ne p q h
  | .xI p, .xI q, h => Pos.cmpAux_gt_ne p q h
end

private theorem Pos.cmpAux_eq : ∀ (p q : Pos), Pos.cmpAux .eq p q = .eq → p = q
  | .xH, .xH, _ => rfl
  | .xH, .xO _, h => nomatch h
  | .xH, .xI _, h => nomatch h
  | .xO _, .xH, h => nomatch h
  | .xI _, .xH, h => nomatch h
  | .xO p, .xO q, h => congrArg Pos.xO (Pos.cmpAux_eq p q h)
  | .xO p, .xI q, h => False.elim (Pos.cmpAux_lt_ne p q h)
  | .xI p, .xO q, h => False.elim (Pos.cmpAux_gt_ne p q h)
  | .xI p, .xI q, h => congrArg Pos.xI (Pos.cmpAux_eq p q h)

theorem Pos.cmp_eq {a b : Pos} (h : Pos.cmp a b = .eq) : a = b :=
  Pos.cmpAux_eq a b h

/-- `predDouble p = 2*p - 1`. -/
def Pos.predDouble : Pos → Pos
  | .xH => .xH
  | .xO p => .xI (Pos.predDouble p)
  | .xI p => .xI (.xO p)

inductive ZInt where
  | zero : ZInt
  | pos : Pos → ZInt
  | neg : Pos → ZInt

def ZInt.negOp : ZInt → ZInt
  | .zero => .zero
  | .pos p => .neg p
  | .neg p => .pos p

def ZInt.zdouble : ZInt → ZInt
  | .zero => .zero
  | .pos p => .pos (.xO p)
  | .neg p => .neg (.xO p)

def ZInt.zdoubleSucc : ZInt → ZInt
  | .zero => .pos .xH
  | .pos p => .pos (.xI p)
  | .neg p => .neg (Pos.predDouble p)

def ZInt.zdoublePred : ZInt → ZInt
  | .zero => .neg .xH
  | .pos p => .pos (Pos.predDouble p)
  | .neg p => .neg (.xI p)

def ZInt.subPos : Pos → Pos → ZInt
  | .xH, .xH => .zero
  | .xH, .xO q => .neg (Pos.predDouble q)
  | .xH, .xI q => .neg (.xO q)
  | .xO p, .xH => .pos (Pos.predDouble p)
  | .xO p, .xO q => ZInt.zdouble (ZInt.subPos p q)
  | .xO p, .xI q => ZInt.zdoublePred (ZInt.subPos p q)
  | .xI p, .xH => .pos (.xO p)
  | .xI p, .xO q => ZInt.zdoubleSucc (ZInt.subPos p q)
  | .xI p, .xI q => ZInt.zdouble (ZInt.subPos p q)

def ZInt.add : ZInt → ZInt → ZInt
  | .zero, y => y
  | x, .zero => x
  | .pos p, .pos q => .pos (Pos.add p q)
  | .neg p, .neg q => .neg (Pos.add p q)
  | .pos p, .neg q => ZInt.subPos p q
  | .neg p, .pos q => ZInt.subPos q p

def ZInt.mul : ZInt → ZInt → ZInt
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos p, .pos q => .pos (Pos.mul p q)
  | .pos p, .neg q => .neg (Pos.mul p q)
  | .neg p, .pos q => .neg (Pos.mul p q)
  | .neg p, .neg q => .pos (Pos.mul p q)

def ZInt.isNonZero : ZInt → Bool
  | .zero => false
  | .pos _ => true
  | .neg _ => true

def ZInt.beq : ZInt → ZInt → Bool
  | .zero, .zero => true
  | .pos p, .pos q => match Pos.cmp p q with | .eq => true | _ => false
  | .neg p, .neg q => match Pos.cmp p q with | .eq => true | _ => false
  | _, _ => false

theorem ZInt.beq_eq_true : ∀ {a b : ZInt}, ZInt.beq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .pos p, .pos q, h => by
    cases hc : Pos.cmp p q with
    | eq => exact congrArg ZInt.pos (Pos.cmp_eq hc)
    | lt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
  | .neg p, .neg q, h => by
    cases hc : Pos.cmp p q with
    | eq => exact congrArg ZInt.neg (Pos.cmp_eq hc)
    | lt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp p q with | .eq => true | _ => false) = true := h
      rw [hc] at h0; cases h0

/-! ## 2. Abstract Commutative Ring Interface & Constructive Homomorphisms -/

structure CommRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingLaws

variable {α : Type} (R : CommRing α)

theorem CR_add_zero (a : α) : R.add a R.zero = a :=
  Eq.trans (R.add_comm a R.zero) (R.zero_add a)

theorem CR_add_right_neg (a : α) : R.add a (R.neg a) = R.zero :=
  Eq.trans (R.add_comm a (R.neg a)) (R.add_left_neg a)

theorem CR_mul_one (a : α) : R.mul a R.one = a :=
  Eq.trans (R.mul_comm a R.one) (R.one_mul a)

theorem CR_right_distrib (a b c : α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) :=
  Eq.trans (R.mul_comm (R.add a b) c)
    (Eq.trans (R.left_distrib c a b)
      (Eq.trans (congrArg (fun x => R.add x (R.mul c b)) (R.mul_comm c a))
        (congrArg (fun x => R.add (R.mul a c) x) (R.mul_comm c b))))

theorem CR_add_left_cancel {a b c : α} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem CR_add_right_cancel {a b c : α} (h : R.add a c = R.add b c) : a = b :=
  CR_add_left_cancel R (Eq.trans (R.add_comm c a) (Eq.trans h (R.add_comm b c)))

theorem CR_mul_zero (a : α) : R.mul a R.zero = R.zero :=
  CR_add_left_cancel R (a := R.mul a R.zero)
    (Eq.trans (Eq.symm (R.left_distrib a R.zero R.zero))
      (Eq.trans (congrArg (R.mul a) (R.zero_add R.zero))
        (Eq.symm (CR_add_zero R (R.mul a R.zero)))))

theorem CR_zero_mul (a : α) : R.mul R.zero a = R.zero :=
  Eq.trans (R.mul_comm R.zero a) (CR_mul_zero R a)

theorem CR_neg_unique {a b : α} (h : R.add a b = R.zero) : a = R.neg b :=
  CR_add_right_cancel R (Eq.trans h (Eq.symm (R.add_left_neg b)))

theorem CR_neg_zero : R.neg R.zero = R.zero :=
  Eq.symm (CR_neg_unique R (R.zero_add R.zero))

theorem CR_neg_neg (a : α) : R.neg (R.neg a) = a :=
  Eq.symm (CR_neg_unique R (CR_add_right_neg R a))

theorem CR_neg_add (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply Eq.symm
  apply CR_neg_unique R
  rw [R.add_assoc, R.add_comm a b, ← R.add_assoc (R.neg b) b a, R.add_left_neg, R.zero_add,
      R.add_left_neg]

theorem CR_neg_mul_left (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply CR_neg_unique R
  rw [← CR_right_distrib R (R.neg a) a b, R.add_left_neg, CR_zero_mul R]

theorem CR_neg_mul_right (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) :=
  Eq.trans (R.mul_comm a (R.neg b))
    (Eq.trans (CR_neg_mul_left R b a) (congrArg R.neg (R.mul_comm b a)))

theorem CR_neg_mul_neg (a b : α) : R.mul (R.neg a) (R.neg b) = R.mul a b :=
  Eq.trans (CR_neg_mul_left R a (R.neg b))
    (Eq.trans (congrArg R.neg (CR_neg_mul_right R a b)) (CR_neg_neg R (R.mul a b)))

private theorem CR_add_swap (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d,
      ← R.add_assoc a c (R.add b d)]

private theorem CR_double_add (a b : α) :
    R.add (R.add a b) (R.add a b) = R.add (R.add a a) (R.add b b) :=
  CR_add_swap R a b a b

private theorem CR_add_comm_left (a b c : α) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

end RingLaws

def evalPos {α : Type} (R : CommRing α) : Pos → α
  | .xH => R.one
  | .xO p => R.add (evalPos R p) (evalPos R p)
  | .xI p => R.add R.one (R.add (evalPos R p) (evalPos R p))

def evalZInt {α : Type} (R : CommRing α) : ZInt → α
  | .zero => R.zero
  | .pos p => evalPos R p
  | .neg p => R.neg (evalPos R p)

section EvalNum

variable {α : Type} (R : CommRing α)

theorem evalPos_succ : ∀ (p : Pos), evalPos R (Pos.succ p) = R.add R.one (evalPos R p)
  | .xH => rfl
  | .xO _ => rfl
  | .xI p => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add R.one (R.add R.one (R.add (evalPos R p) (evalPos R p)))
    rw [evalPos_succ p, CR_double_add R, R.add_assoc]

mutual
theorem evalPos_add : ∀ (p q : Pos),
    evalPos R (Pos.add p q) = R.add (evalPos R p) (evalPos R q)
  | .xH, q => evalPos_succ R q
  | .xO p, .xH => R.add_comm R.one (evalPos R (.xO p))
  | .xO p, .xO q => by
    change R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R q) (evalPos R q))
    rw [evalPos_add p q, CR_double_add R]
  | .xO p, .xI q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add R.one (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_add p q, CR_double_add R, CR_add_comm_left R]
  | .xI p, .xH => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) R.one
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc, R.add_comm R.one]
  | .xI p, .xO q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) (R.add (evalPos R q) (evalPos R q))
    rw [evalPos_add p q, CR_double_add R, ← R.add_assoc]
  | .xI p, .xI q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
            (R.add R.one (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, CR_add_swap R]

theorem evalPos_addCarry : ∀ (p q : Pos),
    evalPos R (Pos.addCarry p q) = R.add R.one (R.add (evalPos R p) (evalPos R q))
  | .xH, q => by
    change evalPos R (Pos.succ (Pos.succ q)) = R.add R.one (R.add R.one (evalPos R q))
    rw [evalPos_succ R (Pos.succ q), evalPos_succ R q]
  | .xO p, .xH => by
    change R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p)) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p)) R.one)
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc,
        R.add_comm R.one (R.add (evalPos R p) (evalPos R p))]
  | .xO p, .xO q => by
    change R.add R.one (R.add (evalPos R (Pos.add p q)) (evalPos R (Pos.add p q))) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_add p q, CR_double_add R]
  | .xO p, .xI q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add R.one (R.add (R.add (evalPos R p) (evalPos R p))
                         (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, R.add_assoc,
        CR_add_comm_left R R.one (R.add (evalPos R p) (evalPos R p))]
  | .xI p, .xH => by
    change R.add R.one (R.add (evalPos R (Pos.succ p)) (evalPos R (Pos.succ p))) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) R.one)
    rw [evalPos_succ R p, CR_double_add R, R.add_assoc R.one R.one,
        R.add_comm R.one (R.add R.one (R.add (evalPos R p) (evalPos R p)))]
  | .xI p, .xO q => by
    change R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q)) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
                         (R.add (evalPos R q) (evalPos R q)))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, R.add_assoc,
        ← R.add_assoc R.one (R.add (evalPos R p) (evalPos R p))]
  | .xI p, .xI q => by
    change R.add R.one (R.add (evalPos R (Pos.addCarry p q)) (evalPos R (Pos.addCarry p q))) =
      R.add R.one (R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
                         (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalPos_addCarry p q, CR_double_add R, CR_double_add R, CR_add_swap R]
end

theorem evalPos_mul : ∀ (p q : Pos),
    evalPos R (Pos.mul p q) = R.mul (evalPos R p) (evalPos R q)
  | .xH, q => Eq.symm (R.one_mul (evalPos R q))
  | .xO p, q => by
    change R.add (evalPos R (Pos.mul p q)) (evalPos R (Pos.mul p q)) =
      R.mul (R.add (evalPos R p) (evalPos R p)) (evalPos R q)
    rw [evalPos_mul p q, ← CR_right_distrib R]
  | .xI p, q => by
    change evalPos R (Pos.add q (.xO (Pos.mul p q))) =
      R.mul (R.add R.one (R.add (evalPos R p) (evalPos R p))) (evalPos R q)
    rw [evalPos_add R q (.xO (Pos.mul p q)), CR_right_distrib R, R.one_mul]
    change R.add (evalPos R q) (R.add (evalPos R (Pos.mul p q)) (evalPos R (Pos.mul p q))) =
      R.add (evalPos R q) (R.mul (R.add (evalPos R p) (evalPos R p)) (evalPos R q))
    rw [evalPos_mul p q, ← CR_right_distrib R]

theorem evalPos_predDouble : ∀ (p : Pos),
    R.add (evalPos R (Pos.predDouble p)) R.one = R.add (evalPos R p) (evalPos R p)
  | .xH => rfl
  | .xO p => by
    change R.add (R.add R.one (R.add (evalPos R (Pos.predDouble p)) (evalPos R (Pos.predDouble p)))) R.one =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble p, R.add_comm R.one, R.add_assoc]
    exact Eq.symm (CR_double_add R (evalPos R (Pos.predDouble p)) R.one)
  | .xI p => by
    change R.add (R.add R.one (R.add (evalPos R (.xO p)) (evalPos R (.xO p)))) R.one =
      R.add (R.add R.one (evalPos R (.xO p))) (R.add R.one (evalPos R (.xO p)))
    rw [R.add_comm _ R.one, ← R.add_assoc, ← CR_double_add R]

theorem evalZInt_neg : ∀ (x : ZInt), evalZInt R (ZInt.negOp x) = R.neg (evalZInt R x)
  | .zero => Eq.symm (CR_neg_zero R)
  | .pos _ => rfl
  | .neg p => Eq.symm (CR_neg_neg R (evalPos R p))

theorem evalZInt_zdouble : ∀ (x : ZInt),
    evalZInt R (ZInt.zdouble x) = R.add (evalZInt R x) (evalZInt R x)
  | .zero => Eq.symm (R.zero_add R.zero)
  | .pos _ => rfl
  | .neg p => CR_neg_add R (evalPos R p) (evalPos R p)

theorem evalZInt_zdoubleSucc : ∀ (x : ZInt),
    evalZInt R (ZInt.zdoubleSucc x) = R.add R.one (R.add (evalZInt R x) (evalZInt R x))
  | .zero => by
    change R.one = R.add R.one (R.add R.zero R.zero)
    rw [R.zero_add, CR_add_zero R]
  | .pos _ => rfl
  | .neg p => by
    change R.neg (evalPos R (Pos.predDouble p)) =
      R.add R.one (R.add (R.neg (evalPos R p)) (R.neg (evalPos R p)))
    apply CR_add_left_cancel R (a := R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble R p, R.add_comm (evalPos R (Pos.predDouble p)) R.one, R.add_assoc,
        CR_add_right_neg R, CR_add_zero R]
    rw [← CR_neg_add R, CR_add_comm_left R, R.add_comm R.one (evalPos R (Pos.predDouble p)),
        evalPos_predDouble R p, CR_add_right_neg R, CR_add_zero R]

theorem evalZInt_zdoublePred : ∀ (x : ZInt),
    evalZInt R (ZInt.zdoublePred x) = R.add (R.neg R.one) (R.add (evalZInt R x) (evalZInt R x))
  | .zero => by
    change R.neg R.one = R.add (R.neg R.one) (R.add R.zero R.zero)
    rw [R.zero_add, CR_add_zero R]
  | .pos p => by
    change evalPos R (Pos.predDouble p) = R.add (R.neg R.one) (R.add (evalPos R p) (evalPos R p))
    rw [← evalPos_predDouble R p, R.add_comm (evalPos R (Pos.predDouble p)) R.one,
        ← R.add_assoc, R.add_left_neg, R.zero_add]
  | .neg p => by
    change R.neg (R.add R.one (R.add (evalPos R p) (evalPos R p))) =
      R.add (R.neg R.one) (R.add (R.neg (evalPos R p)) (R.neg (evalPos R p)))
    rw [CR_neg_add R, CR_neg_add R]

theorem evalZInt_subPos : ∀ (p q : Pos),
    evalZInt R (ZInt.subPos p q) = R.add (evalPos R p) (R.neg (evalPos R q))
  | .xH, .xH => Eq.symm (CR_add_right_neg R R.one)
  | .xH, .xO q => by
    change R.neg (evalPos R (Pos.predDouble q)) =
      R.add R.one (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [← evalPos_predDouble R q, R.add_comm (evalPos R (Pos.predDouble q)) R.one,
        CR_neg_add R, ← R.add_assoc, CR_add_right_neg R, R.zero_add]
  | .xH, .xI q => by
    change R.neg (evalPos R (.xO q)) = R.add R.one (R.neg (R.add R.one (evalPos R (.xO q))))
    rw [CR_neg_add R, ← R.add_assoc, CR_add_right_neg R, R.zero_add]
  | .xO p, .xH => by
    change evalPos R (Pos.predDouble p) = R.add (evalPos R (.xO p)) (R.neg R.one)
    rw [show evalPos R (.xO p) = R.add (evalPos R p) (evalPos R p) from rfl,
        ← evalPos_predDouble R p, R.add_assoc, CR_add_right_neg R, CR_add_zero R]
  | .xO p, .xO q => by
    change evalZInt R (ZInt.zdouble (ZInt.subPos p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [evalZInt_zdouble R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R]
  | .xO p, .xI q => by
    change evalZInt R (ZInt.zdoublePred (ZInt.subPos p q)) =
      R.add (R.add (evalPos R p) (evalPos R p)) (R.neg (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalZInt_zdoublePred R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R,
        CR_add_comm_left R (R.neg R.one), ← CR_neg_add R]
  | .xI p, .xH => by
    change evalPos R (.xO p) = R.add (R.add R.one (evalPos R (.xO p))) (R.neg R.one)
    rw [R.add_comm R.one (evalPos R (.xO p)), R.add_assoc, CR_add_right_neg R, CR_add_zero R]
  | .xI p, .xO q => by
    change evalZInt R (ZInt.zdoubleSucc (ZInt.subPos p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p))) (R.neg (R.add (evalPos R q) (evalPos R q)))
    rw [evalZInt_zdoubleSucc R, evalZInt_subPos p q, CR_double_add R, ← CR_neg_add R,
        ← R.add_assoc]
  | .xI p, .xI q => by
    change evalZInt R (ZInt.zdouble (ZInt.subPos p q)) =
      R.add (R.add R.one (R.add (evalPos R p) (evalPos R p)))
            (R.neg (R.add R.one (R.add (evalPos R q) (evalPos R q))))
    rw [evalZInt_zdouble R, evalZInt_subPos p q,
        CR_neg_add R R.one (R.add (evalPos R q) (evalPos R q)),
        CR_add_swap R R.one (R.add (evalPos R p) (evalPos R p)) (R.neg R.one),
        CR_add_right_neg R, R.zero_add,
        CR_double_add R, ← CR_neg_add R]

theorem evalZInt_add : ∀ (x y : ZInt),
    evalZInt R (ZInt.add x y) = R.add (evalZInt R x) (evalZInt R y)
  | .zero, y => Eq.symm (R.zero_add (evalZInt R y))
  | .pos p, .zero => Eq.symm (CR_add_zero R (evalPos R p))
  | .neg p, .zero => Eq.symm (CR_add_zero R (R.neg (evalPos R p)))
  | .pos p, .pos q => evalPos_add R p q
  | .neg p, .neg q => Eq.trans (congrArg R.neg (evalPos_add R p q)) (CR_neg_add R _ _)
  | .pos p, .neg q => evalZInt_subPos R p q
  | .neg p, .pos q => Eq.trans (evalZInt_subPos R q p) (R.add_comm _ _)

theorem evalZInt_mul : ∀ (x y : ZInt),
    evalZInt R (ZInt.mul x y) = R.mul (evalZInt R x) (evalZInt R y)
  | .zero, y => Eq.symm (CR_zero_mul R (evalZInt R y))
  | .pos p, .zero => Eq.symm (CR_mul_zero R (evalPos R p))
  | .neg p, .zero => Eq.symm (CR_mul_zero R (R.neg (evalPos R p)))
  | .pos p, .pos q => evalPos_mul R p q
  | .pos p, .neg q =>
    Eq.trans (congrArg R.neg (evalPos_mul R p q)) (Eq.symm (CR_neg_mul_right R _ _))
  | .neg p, .pos q =>
    Eq.trans (congrArg R.neg (evalPos_mul R p q)) (Eq.symm (CR_neg_mul_left R _ _))
  | .neg p, .neg q =>
    Eq.trans (evalPos_mul R p q) (Eq.symm (CR_neg_mul_neg R _ _))

end EvalNum

/-! ## 3. Sparse Multivariate Polynomials & Constructive Soundness -/

abbrev Mon : Type := List Pos
abbrev Poly : Type := List (Mon × ZInt)

def monInsert (x : Pos) : Mon → Mon
  | List.nil => List.cons x List.nil
  | List.cons y ys =>
    match Pos.cmp x y with
    | .gt => List.cons y (monInsert x ys)
    | _ => List.cons x (List.cons y ys)

def monMul : Mon → Mon → Mon
  | List.nil, m2 => m2
  | List.cons x xs, m2 => monInsert x (monMul xs m2)

def monCmp : Mon → Mon → Ord3
  | List.nil, List.nil => .eq
  | List.nil, List.cons _ _ => .lt
  | List.cons _ _, List.nil => .gt
  | List.cons x xs, List.cons y ys =>
    match Pos.cmp x y with
    | .eq => monCmp xs ys
    | .lt => .lt
    | .gt => .gt

theorem monCmp_eq : ∀ {m1 m2 : Mon}, monCmp m1 m2 = .eq → m1 = m2
  | List.nil, List.nil, _ => rfl
  | List.nil, List.cons _ _, h => nomatch h
  | List.cons _ _, List.nil, h => nomatch h
  | List.cons x xs, List.cons y ys, h => by
    cases hc : Pos.cmp x y with
    | eq =>
      have hxs : monCmp xs ys = .eq := by
        have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
        rw [hc] at h0; exact h0
      rw [Pos.cmp_eq hc, monCmp_eq hxs]
    | lt =>
      have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp x y with | .eq => monCmp xs ys | .lt => .lt | .gt => .gt) = .eq := h
      rw [hc] at h0; cases h0

def polyInsertNZ (m : Mon) (c : ZInt) : Poly → Poly
  | List.nil => List.cons (Prod.mk m c) List.nil
  | List.cons (Prod.mk m' c') rest =>
    match monCmp m m' with
    | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
    | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
    | .eq =>
      match ZInt.isNonZero (ZInt.add c c') with
      | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
      | false => rest

def polyInsert (m : Mon) (c : ZInt) (p : Poly) : Poly :=
  match ZInt.isNonZero c with
  | false => p
  | true => polyInsertNZ m c p

def polyAdd : Poly → Poly → Poly
  | List.nil, q => q
  | List.cons (Prod.mk m c) rest, q => polyInsert m c (polyAdd rest q)

def polyMulTerm (m : Mon) (c : ZInt) : Poly → Poly
  | List.nil => List.nil
  | List.cons (Prod.mk m' c') rest =>
    polyInsert (monMul m m') (ZInt.mul c c') (polyMulTerm m c rest)

def polyMul : Poly → Poly → Poly
  | List.nil, _ => List.nil
  | List.cons (Prod.mk m c) rest, q =>
    polyAdd (polyMulTerm m c q) (polyMul rest q)

def polyLinComb : List Poly → List Poly → Poly
  | List.cons h hs, List.cons f fs => polyAdd (polyMul h f) (polyLinComb hs fs)
  | _, _ => List.nil

def monBeq : Mon → Mon → Bool
  | List.nil, List.nil => true
  | List.cons x xs, List.cons y ys =>
    match Pos.cmp x y with
    | .eq => monBeq xs ys
    | _ => false
  | _, _ => false

theorem monBeq_eq_true : ∀ {m1 m2 : Mon}, monBeq m1 m2 = true → m1 = m2
  | List.nil, List.nil, _ => rfl
  | List.cons x xs, List.cons y ys, h => by
    cases hc : Pos.cmp x y with
    | eq =>
      have hxs : monBeq xs ys = true := by
        have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
        rw [hc] at h0; exact h0
      rw [Pos.cmp_eq hc, monBeq_eq_true hxs]
    | lt =>
      have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
      rw [hc] at h0; cases h0
    | gt =>
      have h0 : (match Pos.cmp x y with | .eq => monBeq xs ys | _ => false) = true := h
      rw [hc] at h0; cases h0

def polyBeq : Poly → Poly → Bool
  | List.nil, List.nil => true
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2 =>
    match monBeq m1 m2 with
    | true =>
      match ZInt.beq c1 c2 with
      | true => polyBeq r1 r2
      | false => false
    | false => false
  | _, _ => false

theorem polyBeq_eq_true : ∀ {p q : Poly}, polyBeq p q = true → p = q
  | List.nil, List.nil, _ => rfl
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2, h => by
    cases hm : monBeq m1 m2 with
    | false =>
      have h0 : (match monBeq m1 m2 with | true => _ | false => false) = true := h
      rw [hm] at h0; cases h0
    | true =>
      cases hc : ZInt.beq c1 c2 with
      | false =>
        have h0 :
            (match monBeq m1 m2 with
             | true => match ZInt.beq c1 c2 with | true => polyBeq r1 r2 | false => false
             | false => false) = true := h
        rw [hm, hc] at h0; cases h0
      | true =>
        have h0 :
            (match monBeq m1 m2 with
             | true => match ZInt.beq c1 c2 with | true => polyBeq r1 r2 | false => false
             | false => false) = true := h
        rw [hm, hc] at h0
        rw [monBeq_eq_true hm, ZInt.beq_eq_true hc, polyBeq_eq_true h0]

def evalMon {α : Type} (R : CommRing α) (ρ : Pos → α) : Mon → α
  | List.nil => R.one
  | List.cons x xs => R.mul (ρ x) (evalMon R ρ xs)

def evalPoly {α : Type} (R : CommRing α) (ρ : Pos → α) : Poly → α
  | List.nil => R.zero
  | List.cons (Prod.mk m c) rest => R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)

inductive AllPolyZero {α : Type} (R : CommRing α) (ρ : Pos → α) : List Poly → Prop where
  | nil : AllPolyZero R ρ List.nil
  | cons : ∀ {f : Poly} {fs : List Poly},
      evalPoly R ρ f = R.zero → AllPolyZero R ρ fs → AllPolyZero R ρ (List.cons f fs)

section EvalPoly

variable {α : Type} (R : CommRing α) (ρ : Pos → α)

theorem evalMon_monInsert (x : Pos) : ∀ (m : Mon),
    evalMon R ρ (monInsert x m) = R.mul (ρ x) (evalMon R ρ m)
  | List.nil => rfl
  | List.cons y ys => by
    cases hc : Pos.cmp x y with
    | lt =>
      have hdef : monInsert x (List.cons y ys) = List.cons x (List.cons y ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]; rfl
    | eq =>
      have hdef : monInsert x (List.cons y ys) = List.cons x (List.cons y ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]; rfl
    | gt =>
      have hdef : monInsert x (List.cons y ys) = List.cons y (monInsert x ys) := by
        change (match Pos.cmp x y with | .gt => List.cons y (monInsert x ys) | _ => List.cons x (List.cons y ys)) = _
        rw [hc]
      rw [hdef]
      change R.mul (ρ y) (evalMon R ρ (monInsert x ys)) =
        R.mul (ρ x) (R.mul (ρ y) (evalMon R ρ ys))
      rw [evalMon_monInsert x ys, ← R.mul_assoc, R.mul_comm (ρ y) (ρ x), R.mul_assoc]

theorem evalMon_monMul : ∀ (m1 m2 : Mon),
    evalMon R ρ (monMul m1 m2) = R.mul (evalMon R ρ m1) (evalMon R ρ m2)
  | List.nil, m2 => Eq.symm (R.one_mul (evalMon R ρ m2))
  | List.cons x xs, m2 => by
    change evalMon R ρ (monInsert x (monMul xs m2)) =
      R.mul (R.mul (ρ x) (evalMon R ρ xs)) (evalMon R ρ m2)
    rw [evalMon_monInsert R ρ x (monMul xs m2), evalMon_monMul xs m2, ← R.mul_assoc]

private theorem isNonZero_false_eval : ∀ (c : ZInt), ZInt.isNonZero c = false → evalZInt R c = R.zero
  | .zero, _ => rfl
  | .pos _, h => nomatch h
  | .neg _, h => nomatch h

theorem evalPoly_polyInsertNZ (m : Mon) (c : ZInt) : ∀ (p : Poly),
    evalPoly R ρ (polyInsertNZ m c p) = R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ p)
  | List.nil => rfl
  | List.cons (Prod.mk m' c') rest => by
    cases hc : monCmp m m' with
    | lt =>
      have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
          List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest) := by
        change (match monCmp m m' with
          | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
          | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
          | .eq => match ZInt.isNonZero (ZInt.add c c') with
            | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
            | false => rest) = _
        rw [hc]
      rw [hdef]; rfl
    | gt =>
      have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
          List.cons (Prod.mk m' c') (polyInsertNZ m c rest) := by
        change (match monCmp m m' with
          | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
          | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
          | .eq => match ZInt.isNonZero (ZInt.add c c') with
            | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
            | false => rest) = _
        rw [hc]
      rw [hdef]
      change R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ (polyInsertNZ m c rest)) =
        R.add (R.mul (evalZInt R c) (evalMon R ρ m))
              (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
      rw [evalPoly_polyInsertNZ m c rest, CR_add_comm_left R]
    | eq =>
      have hm : m = m' := monCmp_eq hc
      cases hs : ZInt.isNonZero (ZInt.add c c') with
      | true =>
        have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) =
            List.cons (Prod.mk m' (ZInt.add c c')) rest := by
          change (match monCmp m m' with
            | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
            | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
            | .eq => match ZInt.isNonZero (ZInt.add c c') with
              | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
              | false => rest) = _
          rw [hc, hs]
        rw [hdef, hm]
        change R.add (R.mul (evalZInt R (ZInt.add c c')) (evalMon R ρ m')) (evalPoly R ρ rest) =
          R.add (R.mul (evalZInt R c) (evalMon R ρ m'))
                (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
        rw [evalZInt_add R, CR_right_distrib R, R.add_assoc]
      | false =>
        have hdef : polyInsertNZ m c (List.cons (Prod.mk m' c') rest) = rest := by
          change (match monCmp m m' with
            | .lt => List.cons (Prod.mk m c) (List.cons (Prod.mk m' c') rest)
            | .gt => List.cons (Prod.mk m' c') (polyInsertNZ m c rest)
            | .eq => match ZInt.isNonZero (ZInt.add c c') with
              | true => List.cons (Prod.mk m' (ZInt.add c c')) rest
              | false => rest) = _
          rw [hc, hs]
        rw [hdef, hm]
        have hsz : R.add (evalZInt R c) (evalZInt R c') = R.zero := by
          rw [← evalZInt_add R]; exact isNonZero_false_eval R _ hs
        change evalPoly R ρ rest =
          R.add (R.mul (evalZInt R c) (evalMon R ρ m'))
                (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
        rw [← R.add_assoc, ← CR_right_distrib R, hsz, CR_zero_mul R, R.zero_add]

theorem evalPoly_polyInsert (m : Mon) (c : ZInt) (p : Poly) :
    evalPoly R ρ (polyInsert m c p) = R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ p) := by
  cases hz : ZInt.isNonZero c with
  | false =>
    have hdef : polyInsert m c p = p := by unfold polyInsert; rw [hz]
    rw [hdef, isNonZero_false_eval R c hz, CR_zero_mul R, R.zero_add]
  | true =>
    have hdef : polyInsert m c p = polyInsertNZ m c p := by unfold polyInsert; rw [hz]
    rw [hdef, evalPoly_polyInsertNZ R ρ m c p]

theorem evalPoly_polyAdd : ∀ (p q : Poly),
    evalPoly R ρ (polyAdd p q) = R.add (evalPoly R ρ p) (evalPoly R ρ q)
  | List.nil, q => Eq.symm (R.zero_add (evalPoly R ρ q))
  | List.cons (Prod.mk m c) rest, q => by
    change evalPoly R ρ (polyInsert m c (polyAdd rest q)) =
      R.add (R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)) (evalPoly R ρ q)
    rw [evalPoly_polyInsert R ρ, evalPoly_polyAdd rest q, ← R.add_assoc]

theorem evalPoly_polyMulTerm (m : Mon) (c : ZInt) : ∀ (q : Poly),
    evalPoly R ρ (polyMulTerm m c q) = R.mul (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ q)
  | List.nil => Eq.symm (CR_mul_zero R _)
  | List.cons (Prod.mk m' c') rest => by
    change evalPoly R ρ (polyInsert (monMul m m') (ZInt.mul c c') (polyMulTerm m c rest)) =
      R.mul (R.mul (evalZInt R c) (evalMon R ρ m))
            (R.add (R.mul (evalZInt R c') (evalMon R ρ m')) (evalPoly R ρ rest))
    rw [evalPoly_polyInsert R ρ, evalZInt_mul R, evalMon_monMul R ρ,
        evalPoly_polyMulTerm m c rest, R.left_distrib]
    have hm4 :
        R.mul (R.mul (evalZInt R c) (evalZInt R c')) (R.mul (evalMon R ρ m) (evalMon R ρ m')) =
        R.mul (R.mul (evalZInt R c) (evalMon R ρ m)) (R.mul (evalZInt R c') (evalMon R ρ m')) := by
      rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (evalZInt R c'),
          R.mul_comm (evalZInt R c') (evalMon R ρ m), R.mul_assoc (evalMon R ρ m)]
    rw [hm4]

theorem evalPoly_polyMul : ∀ (p q : Poly),
    evalPoly R ρ (polyMul p q) = R.mul (evalPoly R ρ p) (evalPoly R ρ q)
  | List.nil, q => Eq.symm (CR_zero_mul R (evalPoly R ρ q))
  | List.cons (Prod.mk m c) rest, q => by
    change evalPoly R ρ (polyAdd (polyMulTerm m c q) (polyMul rest q)) =
      R.mul (R.add (R.mul (evalZInt R c) (evalMon R ρ m)) (evalPoly R ρ rest)) (evalPoly R ρ q)
    rw [evalPoly_polyAdd R ρ, evalPoly_polyMulTerm R ρ, evalPoly_polyMul rest q,
        ← CR_right_distrib R]

theorem evalPoly_linComb_zero : ∀ (hs fs : List Poly),
    AllPolyZero R ρ fs → evalPoly R ρ (polyLinComb hs fs) = R.zero
  | List.nil, List.nil, _ => rfl
  | List.nil, List.cons _ _, _ => rfl
  | List.cons _ _, List.nil, _ => rfl
  | List.cons h hs, List.cons f fs, AllPolyZero.cons hf hfs => by
    change evalPoly R ρ (polyAdd (polyMul h f) (polyLinComb hs fs)) = R.zero
    rw [evalPoly_polyAdd R ρ, evalPoly_polyMul R ρ, hf, CR_mul_zero R,
        evalPoly_linComb_zero hs fs hfs, R.zero_add]

/-! ## 4. Universal Hilbert Nullstellensatz & Scaled Ideal Membership Theorems -/

/-- Theorem 1: Universal Hilbert Nullstellensatz over any commutative ring `R` with `c · 1_R ≠ 0`. -/
theorem nullstellensatz_z_sound
    (c : ZInt) (hs fs : List Poly)
    (hcheck : polyBeq (polyLinComb hs fs) (List.cons (Prod.mk List.nil c) List.nil) = true)
    (hc_ne : evalZInt R c ≠ R.zero) :
    AllPolyZero R ρ fs → False := by
  intro hzero
  have heq : polyLinComb hs fs = List.cons (Prod.mk List.nil c) List.nil := polyBeq_eq_true hcheck
  have h1 : evalPoly R ρ (polyLinComb hs fs) = R.zero := evalPoly_linComb_zero R ρ hs fs hzero
  rw [heq] at h1
  have h2 : evalZInt R c = R.zero := by
    change R.add (R.mul (evalZInt R c) R.one) R.zero = R.zero at h1
    rw [CR_mul_one R, CR_add_zero R] at h1
    exact h1
  exact hc_ne h2

/-- Theorem 2: Universal characteristic-`p` Hilbert Nullstellensatz over any ring with `p · 1_R = 0` and `1_R ≠ 0`. -/
theorem nullstellensatz_mod_p_sound
    (p : Pos) (hs fs : List Poly) (q : Poly)
    (hchar : evalPos R p = R.zero)
    (hone_ne : R.one ≠ R.zero)
    (hcheck :
      polyBeq
        (polyAdd (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil (.pos p)) List.nil) q))
        (List.cons (Prod.mk List.nil (.pos .xH)) List.nil) = true) :
    AllPolyZero R ρ fs → False := by
  intro hzero
  have heq := polyBeq_eq_true hcheck
  have hp0 : evalPoly R ρ (List.cons (Prod.mk List.nil (.pos p)) List.nil) = R.zero := by
    change R.add (R.mul (evalPos R p) R.one) R.zero = R.zero
    rw [hchar, CR_zero_mul R, R.zero_add]
  have hsum :
      evalPoly R ρ
        (polyAdd (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil (.pos p)) List.nil) q)) =
      R.zero := by
    rw [evalPoly_polyAdd R ρ, evalPoly_linComb_zero R ρ hs fs hzero, R.zero_add,
        evalPoly_polyMul R ρ, hp0, CR_zero_mul R]
  rw [heq] at hsum
  have h10 : R.one = R.zero := by
    change R.add (R.mul R.one R.one) R.zero = R.zero at hsum
    rw [R.one_mul, CR_add_zero R] at hsum
    exact hsum
  exact hone_ne h10

/-- Theorem 3: Scaled ideal membership (`∑ h_i f_i = c · g`). -/
theorem ideal_membership_sound
    (c : ZInt) (g : Poly) (hs fs : List Poly)
    (hcheck : polyBeq (polyLinComb hs fs) (polyMul (List.cons (Prod.mk List.nil c) List.nil) g) = true) :
    AllPolyZero R ρ fs → R.mul (evalZInt R c) (evalPoly R ρ g) = R.zero := by
  intro hzero
  have heq := polyBeq_eq_true hcheck
  have h1 : evalPoly R ρ (polyLinComb hs fs) = R.zero := evalPoly_linComb_zero R ρ hs fs hzero
  rw [heq, evalPoly_polyMul R ρ] at h1
  change R.mul (R.add (R.mul (evalZInt R c) R.one) R.zero) (evalPoly R ρ g) = R.zero at h1
  rw [CR_mul_one R, CR_add_zero R] at h1
  exact h1

end EvalPoly

end NilplieCert.Nullstellensatz
