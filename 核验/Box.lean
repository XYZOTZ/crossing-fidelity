import Std

/- 对应研究稿的译码引理。只需 Lean 自带的标准库。
   输入和输出可以采用不同的字母表。编码函数允许随位置任意变化。 -/
namespace Box

section Recursion

variable {T A : Type}

def iter (step : (T → A) → T → A) (seed : T → A) : Nat → T → A
  | 0 => seed
  | n + 1 => step (iter step seed n)

-- 每个位置只读取高度严格较小的位置。迭代足够多次以后，该位置的值保持不变。
theorem stable (h : T → Nat) (step : (T → A) → T → A) (seed : T → A)
    (lower : ∀ t f g, (∀ s, h s < h t → f s = g s) → step f t = step g t)
    (n m : Nat) (t : T) (hn : h t < n) (hm : h t < m) :
    iter step seed n t = iter step seed m t := by
  induction n generalizing m t with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [iter]
      apply lower
      intro s hs
      exact ih m s (by omega) (by omega)

theorem uniqueSolution (h : T → Nat) (step : (T → A) → T → A) (seed : T → A)
    (lower : ∀ t f g, (∀ s, h s < h t → f s = g s) → step f t = step g t) :
    ∃ f, f = step f ∧ ∀ g, g = step g → g = f := by
  let sol : T → A := fun t => iter step seed (h t + 1) t
  have fixed : sol = step sol := by
    funext t
    change step (iter step seed (h t)) t = step sol t
    apply lower
    intro s hs
    exact stable h step seed lower (h t) (h s + 1) s hs (by omega)
  refine ⟨sol, fixed, ?_⟩
  intro g hg
  have agree : ∀ n t, h t < n → g t = iter step seed n t := by
    intro n
    induction n with
    | zero => intro t ht; omega
    | succ n ih =>
      intro t ht
      exact (congrFun hg t).trans (lower t g (iter step seed n) fun s hs =>
        ih s (by omega))
  funext t
  exact agree (h t + 1) t (by omega)

end Recursion

section Lattice

variable {K : Type} [DecidableEq K]

def active (c : K → Int) (ks : List K) : Int :=
  (ks.map c).sum

-- 从 t 到 s 移动一个输入方向并逆向移动一个输出方向。
-- 在输入轴集合上求和，s 的坐标和严格更大。
theorem increases (c d : K → Int) (i j : K) (ks : List K)
    (hi : i ∈ ks) (hj : j ∉ ks)
    (move : ∀ k, d k = c k + (if k = i then 1 else 0) - (if k = j then 1 else 0)) :
    active c ks < active d ks := by
  have weak : ∀ as : List K, j ∉ as → active c as ≤ active d as := by
    intro as
    induction as with
    | nil => simp [active]
    | cons a as ih =>
      intro h
      have haj : a ≠ j := fun e => h (e ▸ List.mem_cons_self)
      have rest := ih fun e => h (List.mem_cons_of_mem a e)
      have head := move a
      simp only [if_neg haj] at head
      change c a + active c as ≤ d a + active d as
      split at head <;> omega
  induction ks with
  | nil => simp at hi
  | cons a as ih =>
    have haj : a ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    have tailj : j ∉ as := fun e => hj (List.mem_cons_of_mem a e)
    have head := move a
    simp only [if_neg haj] at head
    change c a + active c as < d a + active d as
    by_cases eq : a = i
    · simp only [if_pos eq] at head
      have rest := weak as tailj
      omega
    · simp only [if_neg eq] at head
      have hi' : i ∈ as := (List.mem_cons.mp hi).resolve_left (Ne.symm eq)
      have rest := ih hi' tailj
      omega

end Lattice

section Network

variable {T U I O K : Type} [DecidableEq K]
variable {X : I → Type} {Y : O → Type}

-- 先从主表输入求得流向检查表的字母，再由检查表取回主表需要的字母。
-- prev z j = none 时，这个字母直接来自边界。边上的置换可以并入两个函数。
def update
    (encode : T → ((i : I) → X i) → ((j : O) → Y j))
    (decode : U → ((j : O) → Y j) → ((i : I) → X i))
    (addr : T → I → U) (prev : U → O → Option T)
    (boundary : U → (j : O) → Y j)
    (f : T → (i : I) → X i) (t : T) (i : I) : X i :=
  decode (addr t i) (fun j =>
    match prev (addr t i) j with
    | none => boundary (addr t i) j
    | some s => encode s (f s) j) i

theorem uniqueDecoding
    (encode : T → ((i : I) → X i) → ((j : O) → Y j))
    (decode : U → ((j : O) → Y j) → ((i : I) → X i))
    (addr : T → I → U) (prev : U → O → Option T)
    (boundary : U → (j : O) → Y j) (seed : T → (i : I) → X i)
    (coord : T → K → Int) (inside : I → K) (outside : O → K)
    (ks : List K) (top : Int)
    (hi : ∀ i, inside i ∈ ks) (hj : ∀ j, outside j ∉ ks)
    (bound : ∀ t, active (coord t) ks ≤ top)
    (move : ∀ t i j s, prev (addr t i) j = some s → ∀ k,
      coord s k = coord t k + (if k = inside i then 1 else 0)
        - (if k = outside j then 1 else 0)) :
    ∃ f, f = update encode decode addr prev boundary f ∧
      ∀ g, g = update encode decode addr prev boundary g → g = f := by
  let h := fun t => (top - active (coord t) ks).toNat
  apply uniqueSolution h _ seed
  intro t f g eq
  funext i
  unfold update
  apply congrArg (fun v => decode (addr t i) v i)
  funext j
  cases e : prev (addr t i) j with
  | none => rfl
  | some s =>
    have gt := increases (coord t) (coord s) (inside i) (outside j) ks
      (hi i) (hj j) (move t i j s e)
    have lt : h s < h t := by
      have ub := bound s
      unfold h
      omega
    exact congrArg (fun v => encode s v j) (eq s lt)

end Network

#print axioms uniqueDecoding

end Box
