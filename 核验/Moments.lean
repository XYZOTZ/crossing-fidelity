import Std

/- 第 18 页的五点分布。把复数的实部、虚部都写成整数，
   概率直接以 8 为分母。相等的下标表示同一个随机变量。 -/
namespace Moments

abbrev G := Int × Int

def plus (a b : G) : G := (a.1 + b.1, a.2 + b.2)
def mul (a b : G) : G := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
def conj (a : G) : G := (a.1, -a.2)
def pow (a : G) : Nat → G
  | 0 => (1,0)
  | n+1 => mul a (pow a n)

def average8 (f : G → G) : G :=
  plus (mul (4,0) (f (0,0)))
    (plus (plus (f (1,1)) (f (1,-1))) (plus (f (-1,1)) (f (-1,-1))))

def moment8 (p q : Nat) : G :=
  average8 (fun z => mul (pow z p) (pow (conj z) q))

theorem law :
    moment8 0 0 = (8,0) ∧ moment8 1 0 = (0,0) ∧ moment8 2 0 = (0,0) ∧
    moment8 1 1 = (8,0) ∧ moment8 2 2 = (16,0) := by decide

section Pairing
variable {I : Type} [DecidableEq I]

def piece (a b c d i : I) : G :=
  moment8 ((if i = a then 1 else 0)+(if i = d then 1 else 0))
          ((if i = b then 1 else 0)+(if i = c then 1 else 0))

-- 同一字母只计一次矩。未使用的独立变量贡献权重 8，保持公共分母 8^4。
def joint4096 (a b c d : I) : G :=
  mul (mul (piece a b c d a) (if b = a then (8,0) else piece a b c d b))
      (mul (if c = a ∨ c = b then (8,0) else piece a b c d c)
           (if d = a ∨ d = b ∨ d = c then (8,0) else piece a b c d d))

def pairs (a b c d : I) : Nat :=
  (if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0)

set_option maxHeartbeats 1500000 in
theorem fourth (a b c d : I) :
    joint4096 a b c d = (4096 * (pairs a b c d : Int), 0) := by
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;>
    simp_all [joint4096, piece, pairs, eq_comm] <;> rfl

end Pairing

#print axioms fourth

section Contraction

-- 任意可交换的加法。取复数和 w(i,j,s,t) = B(i,j) 乘 B(s,t) 的共轭即可。
class SumLaws (V : Type) [Zero V] [Add V] : Prop where
  zeroAdd : ∀ a : V, 0 + a = a
  addZero : ∀ a : V, a + 0 = a
  exchange : ∀ a b c d : V, (a+b)+(c+d) = (a+c)+(b+d)

variable {V I R : Type} [Zero V] [Add V] [SumLaws V]

def total (xs : List I) (f : I → V) : V := (xs.map f).sum

theorem zeroTotal (xs : List I) : total xs (fun _ => (0 : V)) = (0:V) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 0 + total xs (fun _ => (0:V)) = (0:V)
    rw [SumLaws.zeroAdd, ih]

theorem sumAdd (xs : List I) (f g : I → V) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => exact (SumLaws.addZero (0:V)).symm
  | cons a xs ih =>
    change (f a + g a) + total xs (fun i => f i + g i) =
      (f a + total xs f) + (g a + total xs g)
    rw [ih, SumLaws.exchange]

variable [DecidableEq I]

theorem selected (xs : List I) (nd : xs.Nodup) (i : I) (f : I → V) :
    total xs (fun j => if i = j then f j else 0) = (if i ∈ xs then f i else 0) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨na,rest⟩ := List.nodup_cons.mp nd
    change (if i = a then f a else 0) + total xs (fun j => if i = j then f j else 0)
      = (if i ∈ a::xs then f i else 0)
    rw [ih rest]
    by_cases eq : i = a
    · subst i
      simp [na, SumLaws.addZero]
    · simp [eq, SumLaws.zeroAdd]

structure Indices (I : Type) where
  xs : List I
  nd : xs.Nodup
  all : ∀ i : I, i ∈ xs

def over (xs : Indices I) (f : I → V) : V := total xs.xs f

theorem dropIndex (xs : Indices I) (i : I) (f : I → V) :
    over xs (fun j => if i = j then f j else 0) = f i := by
  unfold over
  rw [selected xs.xs xs.nd i f, if_pos (xs.all i)]

omit [DecidableEq I] in
theorem overZero (xs : Indices I) : over xs (fun _ => (0:V)) = 0 :=
  zeroTotal xs.xs

omit [DecidableEq I] in
theorem overAdd (xs : Indices I) (f g : I → V) :
    over xs (fun i => f i + g i) = over xs f + over xs g :=
  sumAdd xs.xs f g

omit [DecidableEq I] in
theorem pull (xs : Indices I) (p : Prop) [Decidable p] (f : I → V) :
    over xs (fun i => if p then f i else 0) = if p then over xs f else 0 := by
  by_cases h : p <;> simp [h, overZero]

omit [Add V] [SumLaws V] in
theorem iteAnd (p q : Prop) [Decidable p] [Decidable q] (v : V) :
    (if p ∧ q then v else 0) = (if p then if q then v else 0 else 0) := by
  by_cases h : p <;> simp [h]

variable [DecidableEq R]

def pairTerm (a b c d : R × I) (w : V) : V :=
  (if a = b ∧ c = d then w else 0) + (if a = c ∧ b = d then w else 0)

-- 将两个配对的贡献分别写成双重和。任意行数、列数与复系数均适用。
theorem rowContraction (xs : Indices I) (u v : R) (w : I → I → I → I → V) :
    (over xs fun i => over xs fun j => over xs fun s => over xs fun t =>
      pairTerm (u,i) (v,j) (u,s) (v,t) (w i j s t)) =
    (if u = v then (over xs fun i => over xs fun s => w i i s s) else 0) +
      (over xs fun i => over xs fun j => w i j i j) := by
  by_cases h : u = v
  · subst v
    simp only [pairTerm, Prod.mk.injEq, true_and, overAdd, iteAnd, pull,
      dropIndex, if_true]
  · simp only [pairTerm, Prod.mk.injEq, h, false_and, true_and, if_false,
      SumLaws.zeroAdd, iteAnd, pull, dropIndex]

def copies (w : V) : Nat → V
  | 0 => 0
  | n+1 => w + copies w n

-- 用实际分布的四阶矩计算每项的重数。fourth 已经证明虚部为零。
def contribution (a b c d : R × I) (w : V) : V :=
  copies w ((joint4096 a b c d).1.toNat / 4096)

theorem asPairs (a b c d : R × I) (w : V) :
    contribution a b c d w = pairTerm a b c d w := by
  unfold contribution pairTerm
  rw [fourth]
  unfold pairs
  split <;> split <;> simp [copies, SumLaws.zeroAdd, SumLaws.addZero]

-- 首项是行数份 |Tr B|^2，第二项是行数平方份的矩阵平方范数。
theorem contraction (rs : Indices R) (xs : Indices I) (w : I → I → I → I → V) :
    (over rs fun u => over rs fun v =>
      over xs fun i => over xs fun j => over xs fun s => over xs fun t =>
      contribution (u,i) (v,j) (u,s) (v,t) (w i j s t)) =
    (over rs fun _ => over xs fun i => over xs fun s => w i i s s) +
    (over rs fun _ => over rs fun _ => over xs fun i => over xs fun j => w i j i j) := by
  simp only [asPairs, rowContraction, overAdd, dropIndex]

end Contraction

#print axioms contraction

end Moments
