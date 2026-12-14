import Std

/- 每一对端点可以有自己的字母表。即使原记录没有覆盖全部输入，
   每个字母增加一个来源标记以后，任意一种横向选取都给出双射。 -/
namespace Completion

variable {I : Type} {A : I → Type}

abbrev Row (A : I → Type) := (i : I) → Bool → A i
abbrev Word (A : I → Type) := (i : I) → A i
abbrev Tagged (A : I → Type) := fun i => Bool × A i

def read (r : Row A) (s : I → Bool) : Word A := fun i => r i (s i)
def duplicate (w : Word A) : Row A := fun i _ => w i

def marked (r : Row A) (s : I → Bool) : Word (Tagged A) :=
  fun i => (s i, r i (s i))
def swap (r : Row A) (s : I → Bool) : Row (Tagged A) :=
  fun i b => (s i ^^ b, r i (s i ^^ b))
def flip (s t : I → Bool) : I → Bool := fun i => s i ^^ t i

def partialTable (C : Row A → Prop) :=
  ∀ r q, C r → C q → ∀ s, read r s = read q s → r = q

def present (C : Row A → Prop) (w : Word (Tagged A)) :=
  ∃ r s, C r ∧ marked r s = w

def complete (C : Row A → Prop) (z : Row (Tagged A)) :=
  (∃ r s, C r ∧ swap r s = z) ∨
  (∃ w, ¬present C w ∧ duplicate w = z)

theorem flip_twice (s t : I → Bool) : flip (flip s t) t = s := by
  funext i
  simp only [flip]
  cases s i <;> cases t i <;> rfl

theorem read_swap (r : Row A) (s t : I → Bool) :
    read (swap r s) t = marked r (flip s t) := by rfl

theorem marked_injective (C : Row A → Prop) (good : partialTable C)
    (r q : Row A) (hr : C r) (hq : C q) (s t : I → Bool)
    (e : marked r s = marked q t) : r = q ∧ s = t := by
  have est : s = t := by
    funext i
    exact congrArg Prod.fst (congrFun e i)
  subst t
  refine ⟨good r q hr hq s ?_, rfl⟩
  funext i
  exact congrArg Prod.snd (congrFun e i)

-- 原表嵌入后保留每一条记录。
theorem includes (C : Row A → Prop) (r : Row A) (hr : C r) :
    complete C (fun i b => (b, r i b)) := by
  left
  refine ⟨r, fun _ => false, hr, ?_⟩
  funext i b
  cases b <;> rfl

theorem surjective (C : Row A → Prop) (t : I → Bool) (w : Word (Tagged A)) :
    ∃ z, complete C z ∧ read z t = w := by
  by_cases hp : present C w
  · obtain ⟨r, s, hr, e⟩ := hp
    refine ⟨swap r (flip s t), Or.inl ⟨r, flip s t, hr, rfl⟩, ?_⟩
    rw [read_swap, flip_twice, e]
  · exact ⟨duplicate w, Or.inr ⟨w, hp, rfl⟩, rfl⟩

theorem injective (C : Row A → Prop) (good : partialTable C) :
    partialTable (complete C) := by
  intro a b ha hb t e
  rcases ha with ⟨r, s, hr, rfl⟩ | ⟨u, hu, rfl⟩
  · rcases hb with ⟨q, v, hq, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [read_swap, read_swap] at e
      obtain ⟨er, es⟩ := marked_injective C good r q hr hq _ _ e
      have sv : s = v := by
        have eq := congrArg (fun f => flip f t) es
        simpa only [flip_twice] using eq
      rw [er, sv]
    · exact False.elim (hw ⟨r, flip s t, hr, e⟩)
  · rcases hb with ⟨q, v, hq, rfl⟩ | ⟨w, hw, rfl⟩
    · exact False.elim (hu ⟨q, flip v t, hq, e.symm⟩)
    · exact congrArg duplicate (show u = w from e)

theorem completeTable (C : Row A → Prop) (good : partialTable C)
    (t : I → Bool) (w : Word (Tagged A)) :
    ∃ z, complete C z ∧ read z t = w ∧
       ∀ y, complete C y → read y t = w → y = z := by
  obtain ⟨z, hz, e⟩ := surjective C t w
  exact ⟨z, hz, e, fun y hy ey => injective C good y z hy hz t (ey.trans e.symm)⟩

#print axioms includes
#print axioms completeTable

end Completion
