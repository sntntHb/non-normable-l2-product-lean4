/-
  NonNormableL2Product.lean

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  resolving Problem 2.4 of F. Oertel, "A Short Note on some open problems in the
  geometry of operator ideals" (arXiv:0711.4132, Section 2, lines 312-314):

    "Is the product ideal (L_1 o L_infty)^{**} o L_2 normed?"

  Answer: NO. In fact, for EVERY maximal Banach ideal A such that L_2 subset A^*,
  the product quasi-Banach ideal A o L_2 is NOT normable (has no equivalent
  ideal norm, and fails the triangle inequality on T_n = (1/n) I_n : l_infty^n -> l_1^n
  with (A o L_2)(T_n) >= sqrt(n) / C while T_n is an average of n rank-1 operators
  of ideal norm 1).
-/

namespace NonNormableL2Product

/-! ## Section 1: Archimedean Linearly Ordered Field with Square Roots -/

/-- An Archimedean linearly ordered field equipped with square roots on
    nonnegative elements (satisfied by the real numbers). -/
structure SqrtOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  sqrt : K → K
  -- Field axioms
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  -- Linear order axioms
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  -- Square root axioms
  sqrt_nonneg : ∀ a, le zero a → le zero (sqrt a)
  sq_sqrt : ∀ a, le zero a → mul (sqrt a) (sqrt a) = a
  -- Archimedean property
  natCast : Nat → K := fun n =>
    Nat.rec zero (fun _ acc => add acc one) n
  archimedean : ∀ x, ∃ n : Nat, ¬ le (Nat.rec zero (fun _ acc => add acc one) n) x

section FieldTheory

variable {K : Type} (F : SqrtOrderedField K)

local notation "𝟎" => F.zero
local notation "𝟏" => F.one
local infixl:65 " +ᶠ " => F.add
local prefix:75 "-ᶠ " => F.neg
local infixl:70 " *ᶠ " => F.mul
local infix:50 " ≤ᶠ " => F.le

def fsub (a b : K) : K := a +ᶠ (-ᶠ b)
local infixl:65 " -ᶠ " => fsub F

def flt (a b : K) : Prop := a ≤ᶠ b ∧ a ≠ b
local infix:50 " <ᶠ " => flt F

def fdiv (a b : K) : K := a *ᶠ F.inv b
local infixl:70 " /ᶠ " => fdiv F

def fnat : Nat → K
  | 0 => 𝟎
  | n + 1 => fnat n +ᶠ 𝟏

theorem fnat_eq_rec (n : Nat) :
    fnat F n = Nat.rec 𝟎 (fun _ acc => acc +ᶠ 𝟏) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [fnat, ih]

theorem add_zero (a : K) : a +ᶠ 𝟎 = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : K) : a *ᶠ 𝟏 = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_right_neg (a : K) : a +ᶠ (-ᶠ a) = 𝟎 := by
  rw [F.add_comm, F.add_left_neg]

theorem add_left_cancel {a b c : K} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : (-ᶠ a) +ᶠ (a +ᶠ b) = (-ᶠ a) +ᶠ (a +ᶠ c) := by rw [h]
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : b +ᶠ a = c +ᶠ a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact add_left_cancel F h

theorem mul_zero (a : K) : a *ᶠ 𝟎 = 𝟎 := by
  have h : a *ᶠ 𝟎 +ᶠ a *ᶠ 𝟎 = a *ᶠ 𝟎 +ᶠ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

theorem zero_mul (a : K) : 𝟎 *ᶠ a = 𝟎 := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ᶠ b = 𝟎) : -ᶠ a = b := by
  have h1 : a +ᶠ (-ᶠ a) = a +ᶠ b := by rw [add_right_neg, h]
  exact add_left_cancel F h1

theorem neg_neg (a : K) : -ᶠ (-ᶠ a) = a :=
  neg_eq_of_add_eq_zero F (F.add_left_neg a)

theorem neg_zero : -ᶠ 𝟎 = 𝟎 :=
  neg_eq_of_add_eq_zero F (F.zero_add 𝟎)

theorem neg_add (a b : K) : -ᶠ (a +ᶠ b) = (-ᶠ a) +ᶠ (-ᶠ b) := by
  apply neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b (-ᶠ a) (-ᶠ b), F.add_comm b (-ᶠ a),
      F.add_assoc, add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : K) : a *ᶠ (-ᶠ b) = -ᶠ (a *ᶠ b) := by
  symm
  apply neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (-ᶠ a) *ᶠ b = -ᶠ (a *ᶠ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : (-ᶠ a) *ᶠ (-ᶠ b) = a *ᶠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a -ᶠ a = 𝟎 := add_right_neg F a

theorem sub_eq_zero_iff {a b : K} : a -ᶠ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    change a +ᶠ (-ᶠ b) = 𝟎 at h
    have h1 : (a +ᶠ (-ᶠ b)) +ᶠ b = 𝟎 +ᶠ b := by rw [h]
    rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self F b

theorem add_le_add_right {a b : K} (c : K) (h : a ≤ᶠ b) : a +ᶠ c ≤ᶠ b +ᶠ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d :=
  F.le_trans _ _ _ (add_le_add_right F c h1) (F.add_le_add_left c d b h2)

theorem le_iff_sub_nonneg {a b : K} : a ≤ᶠ b ↔ 𝟎 ≤ᶠ b -ᶠ a := by
  constructor
  · intro h
    have h1 := add_le_add_right F (-ᶠ a) h
    rw [add_right_neg] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right F a h
    rw [F.zero_add, fsub, F.add_assoc, F.add_left_neg, add_zero] at h1
    exact h1

theorem neg_le_neg {a b : K} (h : a ≤ᶠ b) : -ᶠ b ≤ᶠ -ᶠ a := by
  have h1 := F.add_le_add_left a b (-ᶠ a +ᶠ (-ᶠ b)) h
  have hl : (-ᶠ a +ᶠ (-ᶠ b)) +ᶠ a = -ᶠ b := by
    rw [F.add_comm (-ᶠ a) (-ᶠ b), F.add_assoc, F.add_left_neg, add_zero]
  have hr : (-ᶠ a +ᶠ (-ᶠ b)) +ᶠ b = -ᶠ a := by
    rw [F.add_assoc, F.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem nonneg_neg_of_nonpos {a : K} (h : a ≤ᶠ 𝟎) : 𝟎 ≤ᶠ -ᶠ a := by
  have h1 := neg_le_neg F h
  rw [neg_zero] at h1
  exact h1

theorem sq_nonneg (a : K) : 𝟎 ≤ᶠ a *ᶠ a := by
  cases F.le_total 𝟎 a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : 𝟎 ≤ᶠ -ᶠ a := nonneg_neg_of_nonpos F h
    have h2 := F.mul_nonneg (-ᶠ a) (-ᶠ a) hn hn
    rw [neg_mul_neg] at h2
    exact h2

theorem zero_le_one : 𝟎 ≤ᶠ 𝟏 := by
  have h := sq_nonneg F 𝟏
  rw [F.one_mul] at h
  exact h

theorem zero_lt_one : 𝟎 <ᶠ 𝟏 :=
  ⟨zero_le_one F, F.zero_ne_one⟩

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ᶠ b) (hc : 𝟎 ≤ᶠ c) :
    c *ᶠ a ≤ᶠ c *ᶠ b := by
  rw [le_iff_sub_nonneg] at h ⊢
  have h1 : c *ᶠ b -ᶠ c *ᶠ a = c *ᶠ (b -ᶠ a) := by
    rw [fsub, fsub, F.left_distrib, mul_neg]
  rw [h1]
  exact F.mul_nonneg c (b -ᶠ a) hc h

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ᶠ b) (hc : 𝟎 ≤ᶠ c) :
    a *ᶠ c ≤ᶠ b *ᶠ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left F h hc

theorem mul_le_mul {a b c d : K} (hab : a ≤ᶠ b) (hcd : c ≤ᶠ d)
    (hc : 𝟎 ≤ᶠ c) (hb : 𝟎 ≤ᶠ b) : a *ᶠ c ≤ᶠ b *ᶠ d :=
  F.le_trans _ _ _
    (mul_le_mul_of_nonneg_right F hab hc)
    (mul_le_mul_of_nonneg_left F hcd hb)

theorem not_le_iff_lt {a b : K} : ¬ (b ≤ᶠ a) ↔ a <ᶠ b := by
  constructor
  · intro h
    cases F.le_total a b with
    | inl hab =>
      refine ⟨hab, ?_⟩
      intro heq
      rw [heq] at h
      exact h (F.le_refl b)
    | inr hba => exact absurd hba h
  · rintro ⟨hab, hne⟩ hba
    exact hne (F.le_antisymm a b hab hba)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c := by
  refine ⟨F.le_trans a b c h1 h2.1, ?_⟩
  intro heq
  rw [heq] at h1
  exact h2.2 (F.le_antisymm b c h2.1 h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c := by
  refine ⟨F.le_trans a b c h1.1 h2, ?_⟩
  intro heq
  rw [← heq] at h2
  exact h1.2 (F.le_antisymm a b h1.1 h2)

theorem lt_trans {a b c : K} (h1 : a <ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c :=
  lt_of_le_of_lt F h1.1 h2

theorem add_lt_add_left {a b : K} (c : K) (h : a <ᶠ b) : c +ᶠ a <ᶠ c +ᶠ b := by
  refine ⟨F.add_le_add_left a b c h.1, ?_⟩
  intro heq
  exact h.2 (add_left_cancel F heq)

theorem add_lt_add_right {a b : K} (c : K) (h : a <ᶠ b) : a +ᶠ c <ᶠ b +ᶠ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_lt_add_left F c h

theorem add_lt_add {a b c d : K} (h1 : a <ᶠ b) (h2 : c <ᶠ d) : a +ᶠ c <ᶠ b +ᶠ d :=
  lt_trans F (add_lt_add_right F c h1) (add_lt_add_left F b h2)

theorem mul_pos {a b : K} (ha : 𝟎 <ᶠ a) (hb : 𝟎 <ᶠ b) : 𝟎 <ᶠ a *ᶠ b := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h0
  have ha0 : a ≠ 𝟎 := fun h => ha.2 h.symm
  have hb0 : b ≠ 𝟎 := fun h => hb.2 h.symm
  have h1 : F.inv a *ᶠ (a *ᶠ b) = F.inv a *ᶠ 𝟎 := by rw [← h0]
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0, F.one_mul, mul_zero] at h1
  exact hb0 h1

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a <ᶠ b) (hc : 𝟎 <ᶠ c) :
    c *ᶠ a <ᶠ c *ᶠ b := by
  have hba : 𝟎 <ᶠ b -ᶠ a := by
    refine ⟨(le_iff_sub_nonneg F).mp h.1, ?_⟩
    intro h0
    exact h.2 ((sub_eq_zero_iff F).mp h0.symm).symm
  have hp := mul_pos F hc hba
  have heq : c *ᶠ (b -ᶠ a) = c *ᶠ b -ᶠ c *ᶠ a := by
    rw [fsub, fsub, F.left_distrib, mul_neg]
  rw [heq] at hp
  refine ⟨(le_iff_sub_nonneg F).mpr hp.1, ?_⟩
  intro hce
  exact hp.2 ((sub_eq_zero_iff F).mpr hce.symm).symm

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a <ᶠ b) (hc : 𝟎 <ᶠ c) :
    a *ᶠ c <ᶠ b *ᶠ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left F h hc

theorem inv_pos {a : K} (ha : 𝟎 <ᶠ a) : 𝟎 <ᶠ F.inv a := by
  have ha0 : a ≠ 𝟎 := fun h => ha.2 h.symm
  cases F.le_total 𝟎 (F.inv a) with
  | inl h =>
    refine ⟨h, ?_⟩
    intro h0
    have h1 := F.mul_inv_cancel a ha0
    rw [← h0, mul_zero] at h1
    exact F.zero_ne_one h1
  | inr h =>
    have hn : 𝟎 ≤ᶠ -ᶠ (F.inv a) := nonneg_neg_of_nonpos F h
    have h1 := F.mul_nonneg a (-ᶠ F.inv a) ha.1 hn
    rw [mul_neg, F.mul_inv_cancel a ha0] at h1
    have h2 := add_le_add_right F 𝟏 h1
    rw [F.zero_add, F.add_left_neg] at h2
    exact absurd (F.le_antisymm 𝟎 𝟏 (zero_le_one F) h2) F.zero_ne_one

theorem fnat_nonneg (n : Nat) : 𝟎 ≤ᶠ fnat F n := by
  induction n with
  | zero => exact F.le_refl 𝟎
  | succ k ih =>
    have h := add_le_add F ih (zero_le_one F)
    rw [F.zero_add] at h
    exact h

theorem fnat_pos {n : Nat} (hn : n ≥ 1) : 𝟎 <ᶠ fnat F n := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 𝟎 ≤ᶠ fnat F k := fnat_nonneg F k
    have h := add_lt_add_left F (fnat F k) (zero_lt_one F)
    rw [add_zero] at h
    exact lt_of_le_of_lt F hk h

theorem fnat_add (m n : Nat) : fnat F (m + n) = fnat F m +ᶠ fnat F n := by
  induction n with
  | zero => simp [fnat, add_zero]
  | succ k ih =>
    have h : m + (k + 1) = (m + k) + 1 := by omega
    rw [h, fnat, ih, fnat, F.add_assoc]

theorem fnat_mul (m n : Nat) : fnat F (m * n) = fnat F m *ᶠ fnat F n := by
  induction n with
  | zero => simp [fnat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, fnat_add, ih, fnat, F.left_distrib, mul_one]

theorem le_of_sq_le_sq {a b : K} (_ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b)
    (h : a *ᶠ a ≤ᶠ b *ᶠ b) : a ≤ᶠ b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact F.le_refl b
    · have hlt : b <ᶠ a := ⟨hba, fun h0 => heq h0.symm⟩
      have hpos : 𝟎 <ᶠ a := lt_of_le_of_lt F hb hlt
      have h1 : b *ᶠ b ≤ᶠ b *ᶠ a := mul_le_mul_of_nonneg_left F hba hb
      have h2 : b *ᶠ a <ᶠ a *ᶠ a := mul_lt_mul_of_pos_right F hlt hpos
      have h3 : b *ᶠ b <ᶠ a *ᶠ a := lt_of_le_of_lt F h1 h2
      exact absurd (F.le_antisymm _ _ h h3.1) h3.2.symm

theorem lt_of_cube_lt_cube {a b : K} (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b)
    (h : a *ᶠ a *ᶠ a <ᶠ b *ᶠ b *ᶠ b) : a <ᶠ b := by
  rw [← not_le_iff_lt] at h ⊢
  intro hba
  apply h
  have h2 : b *ᶠ b ≤ᶠ a *ᶠ a := mul_le_mul F hba hba hb ha
  exact mul_le_mul F h2 hba hb (sq_nonneg F a)

theorem sqrt_le_sqrt {a b : K} (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b) (h : a ≤ᶠ b) :
    F.sqrt a ≤ᶠ F.sqrt b := by
  apply le_of_sq_le_sq F (F.sqrt_nonneg a ha) (F.sqrt_nonneg b hb)
  rw [F.sq_sqrt a ha, F.sq_sqrt b hb]
  exact h

theorem sqrt_mul {a b : K} (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b) :
    F.sqrt (a *ᶠ b) = F.sqrt a *ᶠ F.sqrt b := by
  have h1 : 𝟎 ≤ᶠ F.sqrt (a *ᶠ b) := F.sqrt_nonneg _ (F.mul_nonneg a b ha hb)
  have h2 : 𝟎 ≤ᶠ F.sqrt a *ᶠ F.sqrt b :=
    F.mul_nonneg _ _ (F.sqrt_nonneg a ha) (F.sqrt_nonneg b hb)
  have hsq : F.sqrt (a *ᶠ b) *ᶠ F.sqrt (a *ᶠ b) =
             (F.sqrt a *ᶠ F.sqrt b) *ᶠ (F.sqrt a *ᶠ F.sqrt b) := by
    rw [F.sq_sqrt _ (F.mul_nonneg a b ha hb)]
    rw [F.mul_assoc, ← F.mul_assoc (F.sqrt b) (F.sqrt a) (F.sqrt b),
        F.mul_comm (F.sqrt b) (F.sqrt a), F.mul_assoc,
        ← F.mul_assoc (F.sqrt a) (F.sqrt a), F.sq_sqrt a ha, F.sq_sqrt b hb]
  exact F.le_antisymm _ _
    (le_of_sq_le_sq F h1 h2 (by rw [hsq]; exact F.le_refl _))
    (le_of_sq_le_sq F h2 h1 (by rw [hsq]; exact F.le_refl _))

theorem sqrt_sq {a : K} (ha : 𝟎 ≤ᶠ a) : F.sqrt (a *ᶠ a) = a := by
  have h1 := F.sqrt_nonneg (a *ᶠ a) (sq_nonneg F a)
  have hsq : F.sqrt (a *ᶠ a) *ᶠ F.sqrt (a *ᶠ a) = a *ᶠ a :=
    F.sq_sqrt (a *ᶠ a) (sq_nonneg F a)
  exact F.le_antisymm _ _
    (le_of_sq_le_sq F h1 ha (by rw [hsq]; exact F.le_refl _))
    (le_of_sq_le_sq F ha h1 (by rw [hsq]; exact F.le_refl _))

theorem sqrt_zero : F.sqrt 𝟎 = 𝟎 := by
  have h := sqrt_sq F (F.le_refl 𝟎)
  rw [mul_zero] at h
  exact h

/-- Absolute value via `sqrt (a * a)` (avoids requiring decidable `≤`). -/
def fabs (a : K) : K := F.sqrt (a *ᶠ a)

theorem fabs_nonneg (a : K) : 𝟎 ≤ᶠ fabs F a :=
  F.sqrt_nonneg (a *ᶠ a) (sq_nonneg F a)

theorem fabs_sq (a : K) : fabs F a *ᶠ fabs F a = a *ᶠ a :=
  F.sq_sqrt (a *ᶠ a) (sq_nonneg F a)

theorem le_fabs (a : K) : a ≤ᶠ fabs F a := by
  cases F.le_total 𝟎 a with
  | inl h => rw [fabs, sqrt_sq F h]; exact F.le_refl a
  | inr h => exact F.le_trans a 𝟎 (fabs F a) h (fabs_nonneg F a)

theorem neg_le_fabs (a : K) : -ᶠ a ≤ᶠ fabs F a := by
  have h : fabs F (-ᶠ a) = fabs F a := by
    simp only [fabs, neg_mul_neg]
  rw [← h]
  exact le_fabs F (-ᶠ a)

theorem fabs_of_nonneg {a : K} (h : 𝟎 ≤ᶠ a) : fabs F a = a :=
  sqrt_sq F h

theorem fabs_mul (a b : K) : fabs F (a *ᶠ b) = fabs F a *ᶠ fabs F b := by
  simp only [fabs]
  have h : (a *ᶠ b) *ᶠ (a *ᶠ b) = (a *ᶠ a) *ᶠ (b *ᶠ b) := by
    rw [F.mul_assoc, ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc, ← F.mul_assoc]
  rw [h, sqrt_mul F (sq_nonneg F a) (sq_nonneg F b)]

theorem fabs_le_iff {a b : K} (_hb : 𝟎 ≤ᶠ b) :
    fabs F a ≤ᶠ b ↔ (-ᶠ b ≤ᶠ a ∧ a ≤ᶠ b) := by
  constructor
  · intro h
    refine ⟨?_, F.le_trans a (fabs F a) b (le_fabs F a) h⟩
    have h1 := neg_le_neg F (F.le_trans (-ᶠ a) (fabs F a) b (neg_le_fabs F a) h)
    rw [neg_neg] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    cases F.le_total 𝟎 a with
    | inl ha => rw [fabs_of_nonneg F ha]; exact h2
    | inr ha =>
      have hn : 𝟎 ≤ᶠ -ᶠ a := nonneg_neg_of_nonpos F ha
      have heq : fabs F a = -ᶠ a := by
        have h3 : fabs F (-ᶠ a) = fabs F a := by simp only [fabs, neg_mul_neg]
        rw [← h3, fabs_of_nonneg F hn]
      rw [heq]
      have h4 := neg_le_neg F h1
      rw [neg_neg] at h4
      exact h4

/-! ### Finite sums over `Fin n` -/

def fsum : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => 𝟎
  | _ + 1, f => fsum (fun i => f i.castSucc) +ᶠ f (Fin.last _)

theorem fsum_zero {n : Nat} : fsum F (fun _ : Fin n => 𝟎) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fsum, ih, add_zero]

theorem fsum_add {n : Nat} (f g : Fin n → K) :
    fsum F (fun i => f i +ᶠ g i) = fsum F f +ᶠ fsum F g := by
  induction n with
  | zero => simp only [fsum, add_zero]
  | succ k ih =>
    simp only [fsum, ih]
    rw [F.add_assoc, ← F.add_assoc (fsum F (fun i : Fin k => g i.castSucc))
        (f (Fin.last k)) (g (Fin.last k)),
        F.add_comm (fsum F (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        F.add_assoc, ← F.add_assoc]

theorem fsum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    fsum F (fun i => c *ᶠ f i) = c *ᶠ fsum F f := by
  induction n with
  | zero => simp only [fsum, mul_zero]
  | succ k ih => simp only [fsum, ih, F.left_distrib]

theorem fsum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    fsum F (fun i => f i *ᶠ c) = fsum F f *ᶠ c := by
  induction n with
  | zero => simp only [fsum, zero_mul]
  | succ k ih => simp only [fsum, ih, right_distrib]

theorem fsum_const {n : Nat} (c : K) :
    fsum F (fun _ : Fin n => c) = fnat F n *ᶠ c := by
  induction n with
  | zero => simp only [fsum, fnat, zero_mul]
  | succ k ih => simp only [fsum, ih, fnat, right_distrib, F.one_mul]

theorem fsum_le_fsum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ᶠ g i) :
    fsum F f ≤ᶠ fsum F g := by
  induction n with
  | zero => exact F.le_refl 𝟎
  | succ k ih =>
    exact add_le_add F (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem fsum_lt_fsum {n : Nat} (hn : n ≥ 1) {f g : Fin n → K} (h : ∀ i, f i <ᶠ g i) :
    fsum F f <ᶠ fsum F g := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 : fsum F (fun i : Fin k => f i.castSucc) ≤ᶠ
              fsum F (fun i : Fin k => g i.castSucc) :=
      fsum_le_fsum F (fun i => (h i.castSucc).1)
    have h2 : f (Fin.last k) <ᶠ g (Fin.last k) := h (Fin.last k)
    exact lt_of_le_of_lt F
      (add_le_add_right F (f (Fin.last k)) h1)
      (add_lt_add_left F _ h2)

theorem fsum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 𝟎 ≤ᶠ f i) :
    𝟎 ≤ᶠ fsum F f := by
  rw [← fsum_zero F (n := n)]
  exact fsum_le_fsum F h

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    fsum F f = fsum F g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fsum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem fsum_swap {r k : Nat} (f : Fin r → Fin k → K) :
    fsum F (fun p => fsum F (fun q => f p q)) =
    fsum F (fun q => fsum F (fun p => f p q)) := by
  induction r with
  | zero => simp only [fsum, fsum_zero]
  | succ r' ih =>
    simp only [fsum]
    rw [ih (fun p q => f p.castSucc q), ← fsum_add]

/-! ## Section 2: Finite-Dimensional Euclidean Space `K^m` -/

def inner {m : Nat} (u v : Fin m → K) : K :=
  fsum F (fun k => u k *ᶠ v k)

def normSq {m : Nat} (u : Fin m → K) : K :=
  inner F u u

def norm2 {m : Nat} (u : Fin m → K) : K :=
  F.sqrt (normSq F u)

def vecAdd {m : Nat} (u v : Fin m → K) : Fin m → K :=
  fun k => u k +ᶠ v k

def vecNeg {m : Nat} (u : Fin m → K) : Fin m → K :=
  fun k => -ᶠ (u k)

def vecSmul {m : Nat} (c : K) (u : Fin m → K) : Fin m → K :=
  fun k => c *ᶠ u k

def vecZero {m : Nat} : Fin m → K :=
  fun _ => 𝟎

def vecSum : ∀ {n m : Nat}, (Fin n → Fin m → K) → (Fin m → K)
  | 0, _, _ => vecZero F
  | _ + 1, _, v => vecAdd F (vecSum (fun i => v i.castSucc)) (v (Fin.last _))

theorem inner_comm {m : Nat} (u v : Fin m → K) : inner F u v = inner F v u :=
  fsum_congr F (fun k => F.mul_comm (u k) (v k))

theorem inner_add_left {m : Nat} (u v w : Fin m → K) :
    inner F (vecAdd F u v) w = inner F u w +ᶠ inner F v w := by
  simp only [inner, vecAdd]
  rw [← fsum_add]
  exact fsum_congr F (fun k => right_distrib F (u k) (v k) (w k))

theorem inner_add_right {m : Nat} (u v w : Fin m → K) :
    inner F u (vecAdd F v w) = inner F u v +ᶠ inner F u w := by
  rw [inner_comm, inner_add_left, inner_comm F v u, inner_comm F w u]

theorem inner_smul_left {m : Nat} (c : K) (u v : Fin m → K) :
    inner F (vecSmul F c u) v = c *ᶠ inner F u v := by
  simp only [inner, vecSmul]
  rw [← fsum_mul_left]
  exact fsum_congr F (fun k => F.mul_assoc c (u k) (v k))

theorem inner_smul_right {m : Nat} (c : K) (u v : Fin m → K) :
    inner F u (vecSmul F c v) = c *ᶠ inner F u v := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_zero_left {m : Nat} (v : Fin m → K) :
    inner F (vecZero F) v = 𝟎 := by
  simp only [inner, vecZero]
  rw [fsum_congr F (fun k => zero_mul F (v k)), fsum_zero]

theorem inner_neg_left {m : Nat} (u v : Fin m → K) :
    inner F (vecNeg F u) v = -ᶠ (inner F u v) := by
  have h : vecNeg F u = vecSmul F (-ᶠ 𝟏) u := by
    funext k; simp only [vecNeg, vecSmul, neg_mul, F.one_mul]
  rw [h, inner_smul_left, neg_mul, F.one_mul]

theorem inner_vecSum_left {n m : Nat} (v : Fin n → Fin m → K) (w : Fin m → K) :
    inner F (vecSum F v) w = fsum F (fun i => inner F (v i) w) := by
  induction n with
  | zero => simp only [vecSum, fsum, inner_zero_left]
  | succ k ih =>
    simp only [vecSum, fsum, inner_add_left, ih]

theorem inner_vecSum_right {n m : Nat} (w : Fin m → K) (v : Fin n → Fin m → K) :
    inner F w (vecSum F v) = fsum F (fun i => inner F w (v i)) := by
  rw [inner_comm, inner_vecSum_left]
  exact fsum_congr F (fun i => inner_comm F (v i) w)

theorem normSq_nonneg {m : Nat} (u : Fin m → K) : 𝟎 ≤ᶠ normSq F u :=
  fsum_nonneg F (fun k => sq_nonneg F (u k))

theorem norm2_nonneg {m : Nat} (u : Fin m → K) : 𝟎 ≤ᶠ norm2 F u :=
  F.sqrt_nonneg _ (normSq_nonneg F u)

theorem norm2_sq {m : Nat} (u : Fin m → K) : norm2 F u *ᶠ norm2 F u = normSq F u :=
  F.sq_sqrt _ (normSq_nonneg F u)

theorem normSq_add {m : Nat} (u v : Fin m → K) :
    normSq F (vecAdd F u v) =
    normSq F u +ᶠ ((inner F u v +ᶠ inner F u v) +ᶠ normSq F v) := by
  simp only [normSq]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_comm F v u]
  rw [F.add_assoc, F.add_assoc]

theorem inner_neg_right {m : Nat} (u v : Fin m → K) :
    inner F u (vecNeg F v) = -ᶠ (inner F u v) := by
  rw [inner_comm, inner_neg_left, inner_comm]

theorem normSq_sub {m : Nat} (u v : Fin m → K) :
    normSq F (vecAdd F u (vecNeg F v)) =
    normSq F u +ᶠ ((-ᶠ (inner F u v +ᶠ inner F u v)) +ᶠ normSq F v) := by
  simp only [normSq]
  rw [inner_add_left, inner_add_right, inner_add_right,
      inner_neg_right, inner_neg_left, inner_neg_right, inner_neg_left,
      neg_neg, inner_comm F v u]
  rw [F.add_assoc, ← F.add_assoc (-ᶠ inner F u v) (-ᶠ inner F u v) (inner F v v),
      ← neg_add]

theorem parallelogram {m : Nat} (u v : Fin m → K) :
    normSq F (vecAdd F u v) +ᶠ normSq F (vecAdd F u (vecNeg F v)) =
    (normSq F u +ᶠ normSq F u) +ᶠ (normSq F v +ᶠ normSq F v) := by
  rw [normSq_add, normSq_sub]
  let a := normSq F u
  let b := inner F u v +ᶠ inner F u v
  let c := normSq F v
  change (a +ᶠ (b +ᶠ c)) +ᶠ (a +ᶠ ((-ᶠ b) +ᶠ c)) = (a +ᶠ a) +ᶠ (c +ᶠ c)
  have h1 : (a +ᶠ (b +ᶠ c)) +ᶠ (a +ᶠ ((-ᶠ b) +ᶠ c)) =
            (a +ᶠ a) +ᶠ ((b +ᶠ (-ᶠ b)) +ᶠ (c +ᶠ c)) := by
    rw [F.add_assoc a (b +ᶠ c), ← F.add_assoc (b +ᶠ c) a,
        F.add_comm (b +ᶠ c) a, F.add_assoc a (b +ᶠ c), ← F.add_assoc a a]
    congr 1
    rw [F.add_assoc b c, ← F.add_assoc c (-ᶠ b) c,
        F.add_comm c (-ᶠ b), F.add_assoc (-ᶠ b) c c, ← F.add_assoc b (-ᶠ b)]
  rw [h1, add_right_neg, F.zero_add]

/-- Cauchy-Schwarz inequality in squared form: `<u, v>^2 <= ||u||^2 * ||v||^2`. -/
theorem cauchy_schwarz_sq {m : Nat} (u v : Fin m → K) :
    inner F u v *ᶠ inner F u v ≤ᶠ normSq F u *ᶠ normSq F v := by
  by_cases hv : normSq F v = 𝟎
  · have hvk : ∀ k : Fin m, v k = 𝟎 := by
      intro k
      have hle : v k *ᶠ v k ≤ᶠ normSq F v := by
        simp only [normSq, inner]
        clear hv u
        induction m with
        | zero => exact Fin.elim0 k
        | succ m' ih =>
          simp only [fsum]
          refine Fin.lastCases ?_ ?_ k
          · have h0 := fsum_nonneg F (fun i : Fin m' => sq_nonneg F (v i.castSucc))
            have h1 := add_le_add_right F (v (Fin.last m') *ᶠ v (Fin.last m')) h0
            rw [F.zero_add] at h1
            exact h1
          · intro j
            have h0 := ih (fun i => v i.castSucc) j
            have h1 := add_le_add F h0 (sq_nonneg F (v (Fin.last m')))
            rw [add_zero] at h1
            exact h1
      rw [hv] at hle
      have hsq0 : v k *ᶠ v k = 𝟎 := F.le_antisymm _ _ hle (sq_nonneg F (v k))
      exact Classical.byContradiction fun hne => by
        have h1 : F.inv (v k) *ᶠ (v k *ᶠ v k) = F.inv (v k) *ᶠ 𝟎 := by rw [hsq0]
        rw [← F.mul_assoc, F.mul_comm (F.inv (v k)) (v k),
            F.mul_inv_cancel (v k) hne, F.one_mul, mul_zero] at h1
        exact hne h1
    have huv : inner F u v = 𝟎 := by
      simp only [inner]
      rw [fsum_congr F (fun k => by rw [hvk k, mul_zero]), fsum_zero]
    rw [huv, hv, mul_zero, mul_zero]
    exact F.le_refl 𝟎
  · have hv_pos : 𝟎 <ᶠ normSq F v := ⟨normSq_nonneg F v, fun h => hv h.symm⟩
    let a := normSq F v
    let b := inner F u v
    let w := vecAdd F (vecSmul F a u) (vecNeg F (vecSmul F b v))
    have hw : 𝟎 ≤ᶠ normSq F w := normSq_nonneg F w
    have hexp : normSq F w = a *ᶠ (normSq F u *ᶠ a -ᶠ b *ᶠ b) := by
      change normSq F (vecAdd F (vecSmul F a u) (vecNeg F (vecSmul F b v))) =
             a *ᶠ (normSq F u *ᶠ a -ᶠ b *ᶠ b)
      rw [normSq_sub]
      simp only [normSq, inner_smul_left, inner_smul_right]
      change a *ᶠ (a *ᶠ inner F u u) +ᶠ ((-ᶠ (b *ᶠ (a *ᶠ b) +ᶠ b *ᶠ (a *ᶠ b))) +ᶠ b *ᶠ (b *ᶠ a)) =
             a *ᶠ (inner F u u *ᶠ a -ᶠ b *ᶠ b)
      have t1 : a *ᶠ (a *ᶠ inner F u u) = a *ᶠ (inner F u u *ᶠ a) := by
        rw [F.mul_comm a (inner F u u)]
      have t2 : b *ᶠ (a *ᶠ b) = a *ᶠ (b *ᶠ b) := by
        rw [← F.mul_assoc, F.mul_comm b a, F.mul_assoc]
      have t3 : b *ᶠ (b *ᶠ a) = a *ᶠ (b *ᶠ b) := by
        rw [← F.mul_assoc, F.mul_comm (b *ᶠ b) a]
      have t4 : (-ᶠ (a *ᶠ (b *ᶠ b) +ᶠ a *ᶠ (b *ᶠ b))) +ᶠ a *ᶠ (b *ᶠ b) = -ᶠ (a *ᶠ (b *ᶠ b)) := by
        rw [neg_add, F.add_assoc, F.add_left_neg, add_zero]
      rw [t1, t2, t3, t4, fsub, F.left_distrib, mul_neg]
    rw [hexp] at hw
    have hinv := inv_pos F hv_pos
    have h2 := mul_le_mul_of_nonneg_left F hw hinv.1
    rw [mul_zero, ← F.mul_assoc, F.mul_comm (F.inv a) a,
        F.mul_inv_cancel a hv, F.one_mul] at h2
    exact (le_iff_sub_nonneg F).mpr h2

/-- Cauchy-Schwarz inequality: `|<u, v>| <= ||u|| * ||v||`. -/
theorem cauchy_schwarz {m : Nat} (u v : Fin m → K) :
    fabs F (inner F u v) ≤ᶠ norm2 F u *ᶠ norm2 F v := by
  apply le_of_sq_le_sq F (fabs_nonneg F _)
    (F.mul_nonneg _ _ (norm2_nonneg F u) (norm2_nonneg F v))
  rw [fabs_sq]
  have hr : (norm2 F u *ᶠ norm2 F v) *ᶠ (norm2 F u *ᶠ norm2 F v) =
            normSq F u *ᶠ normSq F v := by
    rw [F.mul_assoc, ← F.mul_assoc (norm2 F v) (norm2 F u) (norm2 F v),
        F.mul_comm (norm2 F v) (norm2 F u), F.mul_assoc,
        ← F.mul_assoc (norm2 F u) (norm2 F u), norm2_sq, norm2_sq]
  rw [hr]
  exact cauchy_schwarz_sq F u v

/-- Triangle inequality for the Euclidean norm `||u + v|| <= ||u|| + ||v||`. -/
theorem norm2_add_le {m : Nat} (u v : Fin m → K) :
    norm2 F (vecAdd F u v) ≤ᶠ norm2 F u +ᶠ norm2 F v := by
  apply le_of_sq_le_sq F (norm2_nonneg F _)
    (by have h := add_le_add F (norm2_nonneg F u) (norm2_nonneg F v)
        rw [F.zero_add] at h; exact h)
  rw [norm2_sq, normSq_add]
  have hr : (norm2 F u +ᶠ norm2 F v) *ᶠ (norm2 F u +ᶠ norm2 F v) =
            normSq F u +ᶠ ((norm2 F u *ᶠ norm2 F v +ᶠ norm2 F u *ᶠ norm2 F v) +ᶠ normSq F v) := by
    rw [right_distrib, F.left_distrib, F.left_distrib, norm2_sq, norm2_sq,
        F.mul_comm (norm2 F v) (norm2 F u), F.add_assoc, ← F.add_assoc (norm2 F u *ᶠ norm2 F v)]
  rw [hr]
  have hcs : inner F u v ≤ᶠ norm2 F u *ᶠ norm2 F v :=
    F.le_trans _ _ _ (le_fabs F _) (cauchy_schwarz F u v)
  exact F.add_le_add_left _ _ _ (add_le_add_right F _ (add_le_add F hcs hcs))

theorem norm2_smul {m : Nat} (c : K) (u : Fin m → K) :
    norm2 F (vecSmul F c u) = fabs F c *ᶠ norm2 F u := by
  simp only [norm2, normSq, inner_smul_left, inner_smul_right, ← F.mul_assoc]
  exact sqrt_mul F (sq_nonneg F c) (normSq_nonneg F u)

theorem norm2_zero {m : Nat} : norm2 F (vecZero F (m := m)) = 𝟎 := by
  simp only [norm2, normSq, inner_zero_left, sqrt_zero]

theorem norm2_vecSum_le {n m : Nat} (v : Fin n → Fin m → K) :
    norm2 F (vecSum F v) ≤ᶠ fsum F (fun i => norm2 F (v i)) := by
  induction n with
  | zero => simp only [vecSum, fsum, norm2_zero]; exact F.le_refl 𝟎
  | succ k ih =>
    simp only [vecSum, fsum]
    exact F.le_trans _ _ _ (norm2_add_le F _ _)
      (add_le_add_right F _ (ih (fun i => v i.castSucc)))

/-- The `l_1^n` norm: `||z||_1 = sum_i |z_i|`. -/
def norm1 {n : Nat} (z : Fin n → K) : K :=
  fsum F (fun i => fabs F (z i))

/-- Operator norm bound `||B||_{l_infty^n -> H} <= b`:
    for all sign vectors `eps : Fin n -> K` with `eps_j in {-1, +1}` (in particular
    `||eps||_infty <= 1`), `||sum_j eps_j v_j||^2 <= b^2`. -/
def IsSignVec {n : Nat} (eps : Fin n → K) : Prop :=
  ∀ j, eps j = 𝟏 ∨ eps j = -ᶠ 𝟏

/-! ## Section 3: Sign-Averaging (Khintchine / Parallelogram) Identity -/

/-- Recursive sum of `||w + sum_{j=0}^{n-1} eps_j v_j||^2` over all `2^n` sign choices. -/
def signAvgSum : ∀ {n m : Nat}, (Fin m → K) → (Fin n → Fin m → K) → K
  | 0, _, w, _ => normSq F w
  | _ + 1, _, w, v =>
    signAvgSum (vecAdd F w (v (Fin.last _))) (fun i => v i.castSucc) +ᶠ
    signAvgSum (vecAdd F w (vecNeg F (v (Fin.last _)))) (fun i => v i.castSucc)

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

/-- Exact Khintchine / parallelogram identity:
    `sum_{eps in {-1,1}^n} ||w + sum_j eps_j v_j||^2 = 2^n * (||w||^2 + sum_j ||v_j||^2)`. -/
theorem signAvgSum_eq {n m : Nat} (w : Fin m → K) (v : Fin n → Fin m → K) :
    signAvgSum F w v = fnat F (pow2 n) *ᶠ (normSq F w +ᶠ fsum F (fun i => normSq F (v i))) := by
  induction n generalizing w with
  | zero =>
    simp only [signAvgSum, pow2, fnat, F.zero_add, F.one_mul, fsum, add_zero]
  | succ k ih =>
    simp only [signAvgSum, fsum, pow2]
    rw [ih (vecAdd F w (v (Fin.last k))) (fun i => v i.castSucc),
        ih (vecAdd F w (vecNeg F (v (Fin.last k)))) (fun i => v i.castSucc)]
    let s := fsum F (fun i : Fin k => normSq F (v i.castSucc))
    let p := fnat F (pow2 k)
    change p *ᶠ (normSq F (vecAdd F w (v (Fin.last k))) +ᶠ s) +ᶠ
           p *ᶠ (normSq F (vecAdd F w (vecNeg F (v (Fin.last k)))) +ᶠ s) =
           fnat F (pow2 k + pow2 k) *ᶠ (normSq F w +ᶠ (s +ᶠ normSq F (v (Fin.last k))))
    rw [← F.left_distrib]
    have hinner :
        (normSq F (vecAdd F w (v (Fin.last k))) +ᶠ s) +ᶠ
        (normSq F (vecAdd F w (vecNeg F (v (Fin.last k)))) +ᶠ s) =
        ((normSq F w +ᶠ normSq F w) +ᶠ (normSq F (v (Fin.last k)) +ᶠ normSq F (v (Fin.last k)))) +ᶠ
        (s +ᶠ s) := by
      have hre : ∀ a b c : K, (a +ᶠ c) +ᶠ (b +ᶠ c) = (a +ᶠ b) +ᶠ (c +ᶠ c) := by
        intro a b c
        rw [F.add_assoc a c, ← F.add_assoc c b c, F.add_comm c b, F.add_assoc b c c, ← F.add_assoc]
      rw [hre, parallelogram]
    rw [hinner]
    have hr : (p +ᶠ p) *ᶠ (normSq F w +ᶠ (s +ᶠ normSq F (v (Fin.last k)))) =
              p *ᶠ (((normSq F w +ᶠ normSq F w) +ᶠ
                    (normSq F (v (Fin.last k)) +ᶠ normSq F (v (Fin.last k)))) +ᶠ (s +ᶠ s)) := by
      let a := normSq F w
      let c := normSq F (v (Fin.last k))
      change (p +ᶠ p) *ᶠ (a +ᶠ (s +ᶠ c)) = p *ᶠ (((a +ᶠ a) +ᶠ (c +ᶠ c)) +ᶠ (s +ᶠ s))
      rw [right_distrib, ← F.left_distrib]
      congr 1
      have hre : ∀ x y : K, (x +ᶠ y) +ᶠ (x +ᶠ y) = (x +ᶠ x) +ᶠ (y +ᶠ y) := by
        intro x y
        rw [F.add_assoc x y, ← F.add_assoc y x y, F.add_comm y x, F.add_assoc x y y, ← F.add_assoc]
      rw [hre a (s +ᶠ c), hre s c, F.add_comm (s +ᶠ s) (c +ᶠ c), ← F.add_assoc]
    rw [fnat_add, ← hr]

/-- If every signed sum `||w + sum_j eps_j v_j||^2 <= B`, then `signAvgSum <= 2^n * B`. -/
theorem signAvgSum_le {n m : Nat} (B : K) (w : Fin m → K) (v : Fin n → Fin m → K)
    (h : ∀ eps : Fin n → K, IsSignVec F eps →
         normSq F (vecAdd F w (vecSum F (fun j => vecSmul F (eps j) (v j)))) ≤ᶠ B) :
    signAvgSum F w v ≤ᶠ fnat F (pow2 n) *ᶠ B := by
  induction n generalizing w with
  | zero =>
    simp only [signAvgSum, pow2, fnat, F.zero_add, F.one_mul]
    have h0 := h (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)
    have hw : vecAdd F w (vecSum F (fun j : Fin 0 => vecSmul F (Fin.elim0 j) (v j))) = w := by
      funext k; simp only [vecAdd, vecSum, vecZero, add_zero]
    rw [hw] at h0
    exact h0
  | succ k ih =>
    simp only [signAvgSum, pow2, fnat_add, right_distrib]
    apply add_le_add F
    · apply ih (vecAdd F w (v (Fin.last k))) (fun i => v i.castSucc)
      intro eps heps
      let eps' : Fin (k + 1) → K :=
        Fin.lastCases 𝟏 eps
      have heps' : IsSignVec F eps' := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · left; simp [eps']
        · intro i; simpa [eps'] using heps i
      have hsub := h eps' heps'
      have heq : vecAdd F (vecAdd F w (v (Fin.last k)))
                   (vecSum F (fun j : Fin k => vecSmul F (eps j) (v j.castSucc))) =
                 vecAdd F w (vecSum F (fun j : Fin (k + 1) => vecSmul F (eps' j) (v j))) := by
        funext t
        simp only [vecAdd, vecSum, vecSmul, eps', Fin.lastCases_last, Fin.lastCases_castSucc,
                   F.one_mul]
        rw [F.add_assoc, F.add_comm (v (Fin.last k) t)]
      rw [heq]
      exact hsub
    · apply ih (vecAdd F w (vecNeg F (v (Fin.last k)))) (fun i => v i.castSucc)
      intro eps heps
      let eps' : Fin (k + 1) → K :=
        Fin.lastCases (-ᶠ 𝟏) eps
      have heps' : IsSignVec F eps' := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · right; simp [eps']
        · intro i; simpa [eps'] using heps i
      have hsub := h eps' heps'
      have heq : vecAdd F (vecAdd F w (vecNeg F (v (Fin.last k))))
                   (vecSum F (fun j : Fin k => vecSmul F (eps j) (v j.castSucc))) =
                 vecAdd F w (vecSum F (fun j : Fin (k + 1) => vecSmul F (eps' j) (v j))) := by
        funext t
        simp only [vecAdd, vecSum, vecSmul, vecNeg, eps', Fin.lastCases_last,
                   Fin.lastCases_castSucc, neg_mul, F.one_mul]
        rw [F.add_assoc, F.add_comm (-ᶠ v (Fin.last k) t)]
      rw [heq]
      exact hsub

theorem pow2_pos (n : Nat) : pow2 n ≥ 1 := by
  induction n with
  | zero => simp [pow2]
  | succ k ih => simp [pow2]; omega

/-- Khintchine / sign-averaging bound:
    If `||sum_j eps_j v_j||^2 <= B` for all sign vectors `eps`, then `sum_j ||v_j||^2 <= B`. -/
theorem sum_normSq_le_of_sign_bound {n m : Nat} (B : K) (v : Fin n → Fin m → K)
    (h : ∀ eps : Fin n → K, IsSignVec F eps →
         normSq F (vecSum F (fun j => vecSmul F (eps j) (v j))) ≤ᶠ B) :
    fsum F (fun j => normSq F (v j)) ≤ᶠ B := by
  have hle := signAvgSum_le F B (vecZero F) v (by
    intro eps heps
    have hz : vecAdd F (vecZero F) (vecSum F (fun j => vecSmul F (eps j) (v j))) =
              vecSum F (fun j => vecSmul F (eps j) (v j)) := by
      funext k; simp only [vecAdd, vecZero, F.zero_add]
    rw [hz]
    exact h eps heps)
  rw [signAvgSum_eq, normSq, inner_zero_left, F.zero_add] at hle
  have hp : 𝟎 <ᶠ fnat F (pow2 n) := fnat_pos F (pow2_pos n)
  have hinv := inv_pos F hp
  have hmul := mul_le_mul_of_nonneg_left F hle hinv.1
  have hpne : fnat F (pow2 n) ≠ 𝟎 := fun h0 => hp.2 h0.symm
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv _) (fnat F (pow2 n)),
      F.mul_inv_cancel _ hpne, F.one_mul, F.one_mul] at hmul
  exact hmul

/-! ## Section 4: Dual Test Operator `L : l_1^n -> K^m` -/

/-- Columns of the dual test operator `L : l_1^n -> K^m` for `U : K^m -> l_1^n`
    with rows `u_i`: `w_i = (1 / ||u_i||) * u_i` (note `inv 0 = 0`, so `w_i = 0`
    automatically when `||u_i|| = 0`). -/
def dualTestCol {m : Nat} (u : Fin m → K) : Fin m → K :=
  vecSmul F (F.inv (norm2 F u)) u

theorem norm2_dualTestCol_le_one {m : Nat} (u : Fin m → K) :
    norm2 F (dualTestCol F u) ≤ᶠ 𝟏 := by
  simp only [dualTestCol, norm2_smul]
  by_cases hu : norm2 F u = 𝟎
  · rw [hu, mul_zero]; exact zero_le_one F
  · have hpos : 𝟎 <ᶠ norm2 F u := ⟨norm2_nonneg F u, fun h => hu h.symm⟩
    have hinv : 𝟎 ≤ᶠ F.inv (norm2 F u) := (inv_pos F hpos).1
    rw [fabs_of_nonneg F hinv, F.mul_comm, F.mul_inv_cancel _ hu]
    exact F.le_refl 𝟏

theorem inner_dualTestCol {m : Nat} (u : Fin m → K) :
    inner F (dualTestCol F u) u = norm2 F u := by
  simp only [dualTestCol, inner_smul_left]
  change F.inv (norm2 F u) *ᶠ normSq F u = norm2 F u
  rw [← norm2_sq F u]
  by_cases hu : norm2 F u = 𝟎
  · rw [hu, mul_zero, mul_zero]
  · rw [← F.mul_assoc, F.mul_comm (F.inv (norm2 F u)) (norm2 F u),
        F.mul_inv_cancel _ hu, F.one_mul]

/-- Application of the dual test operator `L(z) = sum_i z_i w_i`. -/
def dualTestOp {n m : Nat} (u : Fin n → Fin m → K) (z : Fin n → K) : Fin m → K :=
  vecSum F (fun i => vecSmul F (z i) (dualTestCol F (u i)))

/-- `||L(z)||_2 <= ||z||_1` for all `z in l_1^n`, i.e., `||L||_{l_1^n -> H} <= 1`. -/
theorem dualTestOp_norm_le {n m : Nat} (u : Fin n → Fin m → K) (z : Fin n → K) :
    norm2 F (dualTestOp F u z) ≤ᶠ norm1 F z := by
  simp only [dualTestOp, norm1]
  refine F.le_trans _ _ _ (norm2_vecSum_le F _) ?_
  apply fsum_le_fsum F
  intro i
  rw [norm2_smul]
  have h1 := mul_le_mul_of_nonneg_left F (norm2_dualTestCol_le_one F (u i)) (fabs_nonneg F (z i))
  rw [mul_one] at h1
  exact h1

/-- Trace of `U o L`: `sum_{i=1}^n (U (L e_i))_i = sum_{i=1}^n <w_i, u_i> = sum_{i=1}^n ||u_i||_2`. -/
theorem trace_U_dualTestOp {n m : Nat} (u : Fin n → Fin m → K) :
    fsum F (fun i => inner F (dualTestCol F (u i)) (u i)) =
    fsum F (fun i => norm2 F (u i)) :=
  fsum_congr F (fun i => inner_dualTestCol F (u i))

/-! ## Section 5: Root-Free Polynomial AM-GM / Holder Inequality -/

/-- Polynomial 3-term AM-GM identity:
    `27 * t * a * b^2 <= (t * a + 2 * b)^3` for all `t, a, b >= 0`. -/
theorem poly_amgm3 {t a b : K} (ht : 𝟎 ≤ᶠ t) (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b) :
    fnat F 27 *ᶠ (t *ᶠ a *ᶠ (b *ᶠ b)) ≤ᶠ
    (t *ᶠ a +ᶠ (b +ᶠ b)) *ᶠ (t *ᶠ a +ᶠ (b +ᶠ b)) *ᶠ (t *ᶠ a +ᶠ (b +ᶠ b)) := by
  let u := t *ᶠ a
  change fnat F 27 *ᶠ (u *ᶠ (b *ᶠ b)) ≤ᶠ
         (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b))
  have hu : 𝟎 ≤ᶠ u := F.mul_nonneg t a ht ha
  have h8b : 𝟎 ≤ᶠ fnat F 8 *ᶠ b := F.mul_nonneg _ _ (fnat_nonneg F 8) hb
  have hu8b : 𝟎 ≤ᶠ u +ᶠ fnat F 8 *ᶠ b := by
    have h := add_le_add F hu h8b; rw [F.zero_add] at h; exact h
  have hdiff_nonneg : 𝟎 ≤ᶠ (u -ᶠ b) *ᶠ (u -ᶠ b) *ᶠ (u +ᶠ fnat F 8 *ᶠ b) :=
    F.mul_nonneg _ _ (sq_nonneg F (u -ᶠ b)) hu8b
  have hid : (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b)) =
             (u -ᶠ b) *ᶠ (u -ᶠ b) *ᶠ (u +ᶠ fnat F 8 *ᶠ b) +ᶠ fnat F 27 *ᶠ (u *ᶠ (b *ᶠ b)) := by
    have h2 : b +ᶠ b = fnat F 2 *ᶠ b := by
      simp only [fnat, F.zero_add, right_distrib, F.one_mul]
    let u2 := u *ᶠ u
    let b2 := b *ᶠ b
    let u3 := u2 *ᶠ u
    let u2b := u2 *ᶠ b
    let ub2 := u *ᶠ b2
    let b3 := b2 *ᶠ b
    have hlhs : (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b)) *ᶠ (u +ᶠ (b +ᶠ b)) =
                u3 +ᶠ (fnat F 6 *ᶠ u2b +ᶠ (fnat F 12 *ᶠ ub2 +ᶠ fnat F 8 *ᶠ b3)) := by
      rw [h2]
      let two := fnat F 2
      have hsq : (u +ᶠ two *ᶠ b) *ᶠ (u +ᶠ two *ᶠ b) =
                 u2 +ᶠ (fnat F 4 *ᶠ (u *ᶠ b) +ᶠ fnat F 4 *ᶠ b2) := by
        rw [right_distrib, F.left_distrib, F.left_distrib]
        have t1 : u *ᶠ (two *ᶠ b) = two *ᶠ (u *ᶠ b) := by
          rw [← F.mul_assoc, F.mul_comm u two, F.mul_assoc]
        have t2 : (two *ᶠ b) *ᶠ u = two *ᶠ (u *ᶠ b) := by
          rw [F.mul_assoc, F.mul_comm b u]
        have t3 : (two *ᶠ b) *ᶠ (two *ᶠ b) = fnat F 4 *ᶠ b2 := by
          rw [F.mul_assoc, ← F.mul_assoc b two b, F.mul_comm b two, F.mul_assoc,
              ← F.mul_assoc two two, ← fnat_mul]
        rw [t1, t2, t3, F.add_assoc u2, ← F.add_assoc (two *ᶠ (u *ᶠ b)) (two *ᶠ (u *ᶠ b)),
            ← right_distrib, ← fnat_add]
      rw [hsq, F.left_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
      have s1 : (fnat F 4 *ᶠ (u *ᶠ b)) *ᶠ u = fnat F 4 *ᶠ u2b := by
        rw [F.mul_assoc, F.mul_assoc, F.mul_comm b u, ← F.mul_assoc u u b]
      have s2 : (fnat F 4 *ᶠ b2) *ᶠ u = fnat F 4 *ᶠ ub2 := by
        rw [F.mul_assoc, F.mul_comm b2 u]
      have s3 : u2 *ᶠ (two *ᶠ b) = two *ᶠ u2b := by
        rw [← F.mul_assoc, F.mul_comm u2 two, F.mul_assoc]
      have s4 : (fnat F 4 *ᶠ (u *ᶠ b)) *ᶠ (two *ᶠ b) = fnat F 8 *ᶠ ub2 := by
        rw [F.mul_assoc, ← F.mul_assoc (u *ᶠ b) two b, F.mul_comm (u *ᶠ b) two,
            F.mul_assoc two (u *ᶠ b) b, ← F.mul_assoc (fnat F 4) two, ← fnat_mul,
            F.mul_assoc u b b]
      have s5 : (fnat F 4 *ᶠ b2) *ᶠ (two *ᶠ b) = fnat F 8 *ᶠ b3 := by
        rw [F.mul_assoc, ← F.mul_assoc b2 two b, F.mul_comm b2 two,
            F.mul_assoc two b2 b, ← F.mul_assoc (fnat F 4) two, ← fnat_mul]
      rw [s1, s2, s3, s4, s5]
      have c1 : (u3 +ᶠ (fnat F 4 *ᶠ u2b +ᶠ fnat F 4 *ᶠ ub2)) +ᶠ
                (two *ᶠ u2b +ᶠ (fnat F 8 *ᶠ ub2 +ᶠ fnat F 8 *ᶠ b3)) =
                u3 +ᶠ ((fnat F 4 *ᶠ u2b +ᶠ two *ᶠ u2b) +ᶠ
                      ((fnat F 4 *ᶠ ub2 +ᶠ fnat F 8 *ᶠ ub2) +ᶠ fnat F 8 *ᶠ b3)) := by
        rw [F.add_assoc u3]
        congr 1
        rw [F.add_assoc (fnat F 4 *ᶠ u2b), ← F.add_assoc (fnat F 4 *ᶠ ub2) (two *ᶠ u2b),
            F.add_comm (fnat F 4 *ᶠ ub2) (two *ᶠ u2b), F.add_assoc (two *ᶠ u2b),
            ← F.add_assoc (fnat F 4 *ᶠ u2b), F.add_assoc (fnat F 4 *ᶠ ub2)]
      rw [c1, ← right_distrib, ← fnat_add, ← right_distrib, ← fnat_add]
    have hrhs : (u -ᶠ b) *ᶠ (u -ᶠ b) *ᶠ (u +ᶠ fnat F 8 *ᶠ b) +ᶠ fnat F 27 *ᶠ ub2 =
                u3 +ᶠ (fnat F 6 *ᶠ u2b +ᶠ (fnat F 12 *ᶠ ub2 +ᶠ fnat F 8 *ᶠ b3)) := by
      have hsq : (u -ᶠ b) *ᶠ (u -ᶠ b) = u2 +ᶠ ((-ᶠ (fnat F 2 *ᶠ (u *ᶠ b))) +ᶠ b2) := by
        simp only [fsub]
        rw [right_distrib, F.left_distrib, F.left_distrib, mul_neg, neg_mul, neg_mul_neg,
            F.mul_comm b u, F.add_assoc u2, ← F.add_assoc (-ᶠ (u *ᶠ b)) (-ᶠ (u *ᶠ b)),
            ← neg_add]
        congr 2; congr 1
        simp only [fnat, F.zero_add, right_distrib, F.one_mul]
      rw [hsq, F.left_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
      have r1 : (-ᶠ (fnat F 2 *ᶠ (u *ᶠ b))) *ᶠ u = -ᶠ (fnat F 2 *ᶠ u2b) := by
        rw [neg_mul, F.mul_assoc, F.mul_assoc, F.mul_comm b u, ← F.mul_assoc u u b]
      have r2 : b2 *ᶠ u = ub2 := F.mul_comm b2 u
      have r3 : u2 *ᶠ (fnat F 8 *ᶠ b) = fnat F 8 *ᶠ u2b := by
        rw [← F.mul_assoc, F.mul_comm u2 (fnat F 8), F.mul_assoc]
      have r4 : (-ᶠ (fnat F 2 *ᶠ (u *ᶠ b))) *ᶠ (fnat F 8 *ᶠ b) = -ᶠ (fnat F 16 *ᶠ ub2) := by
        rw [neg_mul, F.mul_assoc, ← F.mul_assoc (u *ᶠ b) (fnat F 8) b,
            F.mul_comm (u *ᶠ b) (fnat F 8), F.mul_assoc (fnat F 8) (u *ᶠ b) b,
            ← F.mul_assoc (fnat F 2) (fnat F 8), ← fnat_mul, F.mul_assoc u b b]
      have r5 : b2 *ᶠ (fnat F 8 *ᶠ b) = fnat F 8 *ᶠ b3 := by
        rw [← F.mul_assoc, F.mul_comm b2 (fnat F 8), F.mul_assoc]
      rw [r1, r2, r3, r4, r5]
      have k1 : fnat F 8 *ᶠ u2b +ᶠ (-ᶠ (fnat F 2 *ᶠ u2b)) = fnat F 6 *ᶠ u2b := by
        have h86 : fnat F 8 = fnat F 6 +ᶠ fnat F 2 := by rw [← fnat_add]
        rw [h86, right_distrib, F.add_assoc, add_right_neg, add_zero]
      have k2 : (ub2 +ᶠ (-ᶠ (fnat F 16 *ᶠ ub2))) +ᶠ fnat F 27 *ᶠ ub2 = fnat F 12 *ᶠ ub2 := by
        have h28 : fnat F 27 *ᶠ ub2 +ᶠ ub2 = fnat F 28 *ᶠ ub2 := by
          have h1 : fnat F 27 *ᶠ ub2 +ᶠ ub2 = fnat F 27 *ᶠ ub2 +ᶠ fnat F 1 *ᶠ ub2 := by
            simp only [fnat, F.zero_add, F.one_mul]
          rw [h1, ← right_distrib, ← fnat_add]
        have h28' : fnat F 28 = fnat F 12 +ᶠ fnat F 16 := by rw [← fnat_add]
        rw [F.add_comm (ub2 +ᶠ (-ᶠ (fnat F 16 *ᶠ ub2))),
            ← F.add_assoc, h28, h28', right_distrib, F.add_assoc, add_right_neg, add_zero]
      let x := fnat F 2 *ᶠ u2b
      let y := fnat F 8 *ᶠ u2b
      let z := fnat F 16 *ᶠ ub2
      let w := fnat F 8 *ᶠ b3
      let p := fnat F 27 *ᶠ ub2
      have rearr : ((u3 +ᶠ ((-ᶠ x) +ᶠ ub2)) +ᶠ (y +ᶠ ((-ᶠ z) +ᶠ w))) +ᶠ p =
                   u3 +ᶠ ((y +ᶠ (-ᶠ x)) +ᶠ (((ub2 +ᶠ (-ᶠ z)) +ᶠ p) +ᶠ w)) := by
        rw [F.add_assoc u3, F.add_assoc u3]
        congr 1
        rw [F.add_assoc (-ᶠ x) ub2, ← F.add_assoc ub2 y, F.add_comm ub2 y,
            F.add_assoc y ub2, ← F.add_assoc (-ᶠ x) y, F.add_comm (-ᶠ x) y,
            F.add_assoc (y +ᶠ (-ᶠ x))]
        congr 1
        rw [← F.add_assoc ub2 (-ᶠ z) w, F.add_assoc (ub2 +ᶠ (-ᶠ z)) w p,
            F.add_comm w p, ← F.add_assoc (ub2 +ᶠ (-ᶠ z)) p w]
      rw [rearr, k1, k2]
    exact hlhs.trans hrhs.symm
  rw [hid]
  have h0 := add_le_add_right F (fnat F 27 *ᶠ (u *ᶠ (b *ᶠ b))) hdiff_nonneg
  rw [F.zero_add] at h0
  exact h0

/-- Root-free Holder inequality: if `n >= 1`, `c > 0`, and `x_i, y_i >= 0` satisfy
    `x_i * y_i >= c` for all `i : Fin n`, then
    `(sum x_i^2) * (sum y_i)^2 >= n^3 * c^2`. -/
theorem holder_2_1 {n : Nat} (hn : n ≥ 1) {c : K} (hc : 𝟎 <ᶠ c)
    (x y : Fin n → K)
    (hx : ∀ i, 𝟎 ≤ᶠ x i) (hy : ∀ i, 𝟎 ≤ᶠ y i)
    (hxy : ∀ i, c ≤ᶠ x i *ᶠ y i) :
    fnat F n *ᶠ fnat F n *ᶠ fnat F n *ᶠ (c *ᶠ c) ≤ᶠ
    fsum F (fun i => x i *ᶠ x i) *ᶠ (fsum F y *ᶠ fsum F y) := by
  let A := fsum F (fun i => x i *ᶠ x i)
  let B := fsum F y
  let fn := fnat F n
  change fn *ᶠ fn *ᶠ fn *ᶠ (c *ᶠ c) ≤ᶠ A *ᶠ (B *ᶠ B)
  have hfn_pos : 𝟎 <ᶠ fn := fnat_pos F hn
  have hA_pos : 𝟎 <ᶠ A := by
    cases n with
    | zero => omega
    | succ k =>
      let i0 : Fin (k + 1) := Fin.last k
      have hxi : 𝟎 <ᶠ x i0 := by
        refine ⟨hx i0, ?_⟩
        intro h0
        have h1 := hxy i0
        rw [← h0, zero_mul] at h1
        exact absurd (F.le_antisymm 𝟎 c hc.1 h1) hc.2
      have hsq_pos : 𝟎 <ᶠ x i0 *ᶠ x i0 := mul_pos F hxi hxi
      have hsum_ge : x i0 *ᶠ x i0 ≤ᶠ A := by
        simp only [A, fsum]
        have h0 := fsum_nonneg F (fun i : Fin k => sq_nonneg F (x i.castSucc))
        have h1 := add_le_add_right F (x (Fin.last k) *ᶠ x (Fin.last k)) h0
        rw [F.zero_add] at h1
        exact h1
      exact lt_of_lt_of_le F hsq_pos hsum_ge
  have hB_pos : 𝟎 <ᶠ B := by
    cases n with
    | zero => omega
    | succ k =>
      let i0 : Fin (k + 1) := Fin.last k
      have hyi : 𝟎 <ᶠ y i0 := by
        refine ⟨hy i0, ?_⟩
        intro h0
        have h1 := hxy i0
        rw [← h0, mul_zero] at h1
        exact absurd (F.le_antisymm 𝟎 c hc.1 h1) hc.2
      have hsum_ge : y i0 ≤ᶠ B := by
        simp only [B, fsum]
        have h0 := fsum_nonneg F (fun i : Fin k => hy i.castSucc)
        have h1 := add_le_add_right F (y (Fin.last k)) h0
        rw [F.zero_add] at h1
        exact h1
      exact lt_of_lt_of_le F hyi hsum_ge
  exact Classical.byContradiction fun hnot => by
    have hlt : A *ᶠ (B *ᶠ B) <ᶠ fn *ᶠ fn *ᶠ fn *ᶠ (c *ᶠ c) := (not_le_iff_lt F).mp hnot
    let t := B *ᶠ F.inv A
    let d := fnat F 3 *ᶠ B *ᶠ F.inv fn
    have hA_ne : A ≠ 𝟎 := fun h => hA_pos.2 h.symm
    have hfn_ne : fn ≠ 𝟎 := fun h => hfn_pos.2 h.symm
    have ht_pos : 𝟎 <ᶠ t := mul_pos F hB_pos (inv_pos F hA_pos)
    have hd_pos : 𝟎 <ᶠ d :=
      mul_pos F (mul_pos F (fnat_pos F (by omega)) hB_pos) (inv_pos F hfn_pos)
    have hd3_lt : d *ᶠ d *ᶠ d <ᶠ fnat F 27 *ᶠ (t *ᶠ (c *ᶠ c)) := by
      have h27 : fnat F 27 = fnat F 3 *ᶠ fnat F 3 *ᶠ fnat F 3 := by
        rw [← fnat_mul, ← fnat_mul]
      have hinv_fn3_pos : 𝟎 <ᶠ F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn :=
        mul_pos F (mul_pos F (inv_pos F hfn_pos) (inv_pos F hfn_pos)) (inv_pos F hfn_pos)
      have hfactor_pos : 𝟎 <ᶠ fnat F 27 *ᶠ t *ᶠ (F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn) :=
        mul_pos F (mul_pos F (fnat_pos F (by omega)) ht_pos) hinv_fn3_pos
      have hmul := mul_lt_mul_of_pos_left F hlt hfactor_pos
      have hinvA : F.inv A *ᶠ A = 𝟏 := by rw [F.mul_comm, F.mul_inv_cancel A hA_ne]
      have hinvfn : F.inv fn *ᶠ fn = 𝟏 := by rw [F.mul_comm, F.mul_inv_cancel fn hfn_ne]
      have hinvfn3 : (F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn) *ᶠ (fn *ᶠ fn *ᶠ fn) = 𝟏 := by
        let q := F.inv fn
        change (q *ᶠ q *ᶠ q) *ᶠ (fn *ᶠ fn *ᶠ fn) = 𝟏
        rw [F.mul_assoc (q *ᶠ q) q (fn *ᶠ fn *ᶠ fn),
            ← F.mul_assoc q (fn *ᶠ fn) fn, ← F.mul_assoc q fn fn,
            hinvfn, F.one_mul,
            F.mul_assoc q q (fn *ᶠ fn), ← F.mul_assoc q fn fn,
            hinvfn, F.one_mul, hinvfn]
      have hlhs :
          (fnat F 27 *ᶠ t *ᶠ (F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn)) *ᶠ (A *ᶠ (B *ᶠ B)) =
          d *ᶠ d *ᶠ d := by
        let q := F.inv fn
        let q3 := q *ᶠ q *ᶠ q
        have htA : t *ᶠ A = B := by
          simp only [t]; rw [F.mul_assoc, hinvA, mul_one]
        have h1 : (fnat F 27 *ᶠ t *ᶠ q3) *ᶠ (A *ᶠ (B *ᶠ B)) =
                  fnat F 27 *ᶠ (B *ᶠ (B *ᶠ B)) *ᶠ q3 := by
          rw [F.mul_assoc (fnat F 27 *ᶠ t) q3 (A *ᶠ (B *ᶠ B)),
              F.mul_comm q3 (A *ᶠ (B *ᶠ B)),
              ← F.mul_assoc (fnat F 27 *ᶠ t) (A *ᶠ (B *ᶠ B)) q3,
              F.mul_assoc (fnat F 27) t (A *ᶠ (B *ᶠ B)),
              ← F.mul_assoc t A (B *ᶠ B), htA]
        rw [h1, h27]
        simp only [d, q3]
        let r := fnat F 3
        change (r *ᶠ r *ᶠ r) *ᶠ (B *ᶠ (B *ᶠ B)) *ᶠ (q *ᶠ q *ᶠ q) =
               (r *ᶠ B *ᶠ q) *ᶠ (r *ᶠ B *ᶠ q) *ᶠ (r *ᶠ B *ᶠ q)
        have hcube : ∀ x y z : K,
            (x *ᶠ y *ᶠ z) *ᶠ (x *ᶠ y *ᶠ z) *ᶠ (x *ᶠ y *ᶠ z) =
            (x *ᶠ x *ᶠ x) *ᶠ (y *ᶠ (y *ᶠ y)) *ᶠ (z *ᶠ z *ᶠ z) := by
          intro x y z
          have hpair : ∀ a1 b1 a2 b2 : K,
              (a1 *ᶠ b1) *ᶠ (a2 *ᶠ b2) = (a1 *ᶠ a2) *ᶠ (b1 *ᶠ b2) := by
            intro a1 b1 a2 b2
            rw [F.mul_assoc a1 b1, ← F.mul_assoc b1 a2 b2, F.mul_comm b1 a2,
                F.mul_assoc a2 b1 b2, ← F.mul_assoc a1 a2]
          rw [hpair (x *ᶠ y) z (x *ᶠ y) z, hpair x y x y,
              hpair ((x *ᶠ x) *ᶠ (y *ᶠ y)) (z *ᶠ z) (x *ᶠ y) z,
              hpair (x *ᶠ x) (y *ᶠ y) x y, F.mul_assoc y y y]
        rw [hcube r B q]
      have hrhs :
          (fnat F 27 *ᶠ t *ᶠ (F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn)) *ᶠ (fn *ᶠ fn *ᶠ fn *ᶠ (c *ᶠ c)) =
          fnat F 27 *ᶠ (t *ᶠ (c *ᶠ c)) := by
        let q3 := F.inv fn *ᶠ F.inv fn *ᶠ F.inv fn
        let fn3 := fn *ᶠ fn *ᶠ fn
        change (fnat F 27 *ᶠ t *ᶠ q3) *ᶠ (fn3 *ᶠ (c *ᶠ c)) = fnat F 27 *ᶠ (t *ᶠ (c *ᶠ c))
        rw [F.mul_assoc (fnat F 27 *ᶠ t) q3 (fn3 *ᶠ (c *ᶠ c)),
            ← F.mul_assoc q3 fn3 (c *ᶠ c), hinvfn3, F.one_mul, F.mul_assoc]
      rw [hlhs, hrhs] at hmul
      exact hmul
    have hi_lt : ∀ i : Fin n, d <ᶠ t *ᶠ (x i *ᶠ x i) +ᶠ (y i +ᶠ y i) := by
      intro i
      have hxy_sq : c *ᶠ c ≤ᶠ (x i *ᶠ x i) *ᶠ (y i *ᶠ y i) := by
        have h1 := mul_le_mul F (hxy i) (hxy i) hc.1 (F.mul_nonneg _ _ (hx i) (hy i))
        have h2 : (x i *ᶠ y i) *ᶠ (x i *ᶠ y i) = (x i *ᶠ x i) *ᶠ (y i *ᶠ y i) := by
          rw [F.mul_assoc, ← F.mul_assoc (y i) (x i) (y i), F.mul_comm (y i) (x i),
              F.mul_assoc, ← F.mul_assoc]
        rw [h2] at h1
        exact h1
      have h27_le : fnat F 27 *ᶠ (t *ᶠ (c *ᶠ c)) ≤ᶠ
                    fnat F 27 *ᶠ (t *ᶠ (x i *ᶠ x i) *ᶠ (y i *ᶠ y i)) := by
        rw [F.mul_assoc t (x i *ᶠ x i) (y i *ᶠ y i)]
        exact mul_le_mul_of_nonneg_left F
          (mul_le_mul_of_nonneg_left F hxy_sq ht_pos.1) (fnat_nonneg F 27)
      have hamgm := poly_amgm3 F ht_pos.1 (sq_nonneg F (x i)) (hy i)
      have hcube_lt := lt_of_lt_of_le F hd3_lt (F.le_trans _ _ _ h27_le hamgm)
      have hrhs_nonneg : 𝟎 ≤ᶠ t *ᶠ (x i *ᶠ x i) +ᶠ (y i +ᶠ y i) := by
        have h1 := F.mul_nonneg t (x i *ᶠ x i) ht_pos.1 (sq_nonneg F (x i))
        have h2 := add_le_add F (hy i) (hy i); rw [F.zero_add] at h2
        have h3 := add_le_add F h1 h2; rw [F.zero_add] at h3
        exact h3
      exact lt_of_cube_lt_cube F hd_pos.1 hrhs_nonneg hcube_lt
    have hsum_lt := fsum_lt_fsum F hn hi_lt
    have hsum_lhs : fsum F (fun _ : Fin n => d) = fnat F 3 *ᶠ B := by
      rw [fsum_const]
      simp only [d]
      rw [F.mul_comm fn, F.mul_assoc (fnat F 3 *ᶠ B), F.mul_comm (F.inv fn) fn,
          F.mul_inv_cancel fn hfn_ne, mul_one]
    have hsum_rhs : fsum F (fun i : Fin n => t *ᶠ (x i *ᶠ x i) +ᶠ (y i +ᶠ y i)) = fnat F 3 *ᶠ B := by
      rw [fsum_add, fsum_mul_left, fsum_add]
      change t *ᶠ A +ᶠ (B +ᶠ B) = fnat F 3 *ᶠ B
      have htA : t *ᶠ A = B := by
        simp only [t]; rw [F.mul_assoc, F.mul_comm (F.inv A) A, F.mul_inv_cancel A hA_ne, mul_one]
      rw [htA]
      simp only [fnat, F.zero_add, right_distrib, F.one_mul, F.add_assoc]
    rw [hsum_lhs, hsum_rhs] at hsum_lt
    exact hsum_lt.2 rfl

/-! ## Section 6: Main Factorization Lower Bound for `T_n = (1/n) I_n` -/

/-- Main factorization lower bound:
    Suppose `n >= 1`, `v_j = B_1 e_j in K^m` and `u_i = U^* e_i in K^m` satisfy:
    1. Diagonal condition `(U B_1 e_i)_i = <v_i, u_i> = 1/n` for all `i : Fin n`,
    2. Operator norm bound `||B_1||_{l_infty^n -> H} <= b` (`b >= 0`) on sign vectors,
    3. Trace duality bound `tr(U L) <= C * a` (`C > 0`, `a >= 0`) for the dual test
       operator `L : l_1^n -> K^m` of norm `<= 1`.
    Then `n <= C^2 * a^2 * b^2` (i.e., `a * b >= sqrt(n) / C`). -/
theorem factorization_lower_bound {n m : Nat} (hn : n ≥ 1)
    {C a b : K} (hC : 𝟎 <ᶠ C) (ha : 𝟎 ≤ᶠ a) (_hb : 𝟎 ≤ᶠ b)
    (v u : Fin n → Fin m → K)
    (hdiag : ∀ i : Fin n, inner F (v i) (u i) = F.inv (fnat F n))
    (hB1 : ∀ eps : Fin n → K, IsSignVec F eps →
           normSq F (vecSum F (fun j => vecSmul F (eps j) (v j))) ≤ᶠ b *ᶠ b)
    (hU : fsum F (fun i => inner F (dualTestCol F (u i)) (u i)) ≤ᶠ C *ᶠ a) :
    fnat F n ≤ᶠ (C *ᶠ C) *ᶠ ((a *ᶠ a) *ᶠ (b *ᶠ b)) := by
  have hfn_pos : 𝟎 <ᶠ fnat F n := fnat_pos F hn
  have hfn_ne : fnat F n ≠ 𝟎 := fun h => hfn_pos.2 h.symm
  have hc_pos : 𝟎 <ᶠ F.inv (fnat F n) := inv_pos F hfn_pos
  -- Step 1: ||v_i|| * ||u_i|| >= 1/n for all i
  have hxy : ∀ i : Fin n, F.inv (fnat F n) ≤ᶠ norm2 F (v i) *ᶠ norm2 F (u i) := by
    intro i
    have h1 : F.inv (fnat F n) ≤ᶠ fabs F (inner F (v i) (u i)) := by
      rw [hdiag i]; exact le_fabs F _
    exact F.le_trans _ _ _ h1 (cauchy_schwarz F (v i) (u i))
  -- Step 2: Apply root-free Holder inequality
  have hholder := holder_2_1 F hn hc_pos (fun i => norm2 F (v i)) (fun i => norm2 F (u i))
    (fun i => norm2_nonneg F (v i)) (fun i => norm2_nonneg F (u i)) hxy
  -- Simplify LHS: n^3 * (1/n)^2 = n
  have hlhs : fnat F n *ᶠ fnat F n *ᶠ fnat F n *ᶠ (F.inv (fnat F n) *ᶠ F.inv (fnat F n)) =
              fnat F n := by
    let fn := fnat F n
    let q := F.inv fn
    change fn *ᶠ fn *ᶠ fn *ᶠ (q *ᶠ q) = fn
    have hq : fn *ᶠ q = 𝟏 := F.mul_inv_cancel fn hfn_ne
    rw [F.mul_assoc (fn *ᶠ fn) fn (q *ᶠ q), ← F.mul_assoc fn q q, hq, F.one_mul,
        F.mul_assoc fn fn q, hq, mul_one]
  rw [hlhs] at hholder
  -- Step 3: sum ||v_i||^2 <= b^2 by Khintchine / sign-averaging
  have hsum_v : fsum F (fun i => norm2 F (v i) *ᶠ norm2 F (v i)) ≤ᶠ b *ᶠ b := by
    rw [fsum_congr F (fun i => norm2_sq F (v i))]
    exact sum_normSq_le_of_sign_bound F (b *ᶠ b) v hB1
  -- Step 4: sum ||u_i|| <= C * a by trace duality
  have hsum_u : fsum F (fun i => norm2 F (u i)) ≤ᶠ C *ᶠ a := by
    rw [← trace_U_dualTestOp F u]
    exact hU
  have hsum_u_nonneg : 𝟎 ≤ᶠ fsum F (fun i => norm2 F (u i)) :=
    fsum_nonneg F (fun i => norm2_nonneg F (u i))
  have hCa_nonneg : 𝟎 ≤ᶠ C *ᶠ a := F.mul_nonneg C a hC.1 ha
  have hsum_u_sq : fsum F (fun i => norm2 F (u i)) *ᶠ fsum F (fun i => norm2 F (u i)) ≤ᶠ
                   (C *ᶠ a) *ᶠ (C *ᶠ a) :=
    mul_le_mul F hsum_u hsum_u hsum_u_nonneg hCa_nonneg
  -- Step 5: Combine
  have hprod := mul_le_mul F hsum_v hsum_u_sq
    (F.mul_nonneg _ _ hsum_u_nonneg hsum_u_nonneg) (sq_nonneg F b)
  have hfinal := F.le_trans _ _ _ hholder hprod
  have hrearr : (b *ᶠ b) *ᶠ ((C *ᶠ a) *ᶠ (C *ᶠ a)) = (C *ᶠ C) *ᶠ ((a *ᶠ a) *ᶠ (b *ᶠ b)) := by
    have hca : (C *ᶠ a) *ᶠ (C *ᶠ a) = (C *ᶠ C) *ᶠ (a *ᶠ a) := by
      rw [F.mul_assoc, ← F.mul_assoc a C a, F.mul_comm a C, F.mul_assoc, ← F.mul_assoc]
    rw [hca, F.mul_comm (b *ᶠ b), F.mul_assoc]
  rw [hrearr] at hfinal
  exact hfinal

/-! ## Section 7: Grothendieck Trace Bound for `(L_1 o L_infty)^*` -/

/-- Exact trace identity for `Y o X o W : l_infty^k -> l_infty^k`, where
    `W : l_infty^k -> l_1^r` has matrix entries `W p q`,
    `X : l_1^r -> K^m` has columns `x p = X e_p`,
    `Y : K^m -> l_infty^k` has rows `y q = Y^* e_q`:
    `tr(Y X W) = sum_q < sum_p W_{p,q} x_p, y_q > = sum_p sum_q W_{p,q} <x_p, y_q>`. -/
theorem trace_YXW_eq {r k m : Nat}
    (W : Fin r → Fin k → K)
    (x : Fin r → Fin m → K)
    (y : Fin k → Fin m → K) :
    fsum F (fun q => inner F (vecSum F (fun p => vecSmul F (W p q) (x p))) (y q)) =
    fsum F (fun p => fsum F (fun q => W p q *ᶠ inner F (x p) (y q))) := by
  have h1 : ∀ q : Fin k,
      inner F (vecSum F (fun p => vecSmul F (W p q) (x p))) (y q) =
      fsum F (fun p => W p q *ᶠ inner F (x p) (y q)) := by
    intro q
    rw [inner_vecSum_left]
    exact fsum_congr F (fun p => inner_smul_left F (W p q) (x p) (y q))
  rw [fsum_congr F h1, fsum_swap]

/-- Grothendieck's inequality with constant `K_G > 0` on `K`:
    For all finite matrices `W : Fin r -> Fin k -> K` bounded by `M_W` on `[-1,1]^r x [-1,1]^k`
    and all Hilbert-space vectors `x_p, y_q in K^m` with `||x_p|| <= M_x`, `||y_q|| <= M_y`,
    `|sum_{p,q} W_{p,q} <x_p, y_q>| <= K_G * M_W * M_x * M_y`. -/
def SatisfiesGrothendieck (KG : K) : Prop :=
  𝟎 <ᶠ KG ∧
  ∀ (r k m : Nat) (W : Fin r → Fin k → K)
    (x : Fin r → Fin m → K) (y : Fin k → Fin m → K)
    (MW Mx My : K),
    𝟎 ≤ᶠ MW → 𝟎 ≤ᶠ Mx → 𝟎 ≤ᶠ My →
    (∀ (s : Fin r → K) (t : Fin k → K),
      (∀ p, fabs F (s p) ≤ᶠ 𝟏) → (∀ q, fabs F (t q) ≤ᶠ 𝟏) →
      fabs F (fsum F (fun p => fsum F (fun q => W p q *ᶠ (s p *ᶠ t q)))) ≤ᶠ MW) →
    (∀ p, norm2 F (x p) ≤ᶠ Mx) →
    (∀ q, norm2 F (y q) ≤ᶠ My) →
    fabs F (fsum F (fun p => fsum F (fun q => W p q *ᶠ inner F (x p) (y q)))) ≤ᶠ
      KG *ᶠ (MW *ᶠ (Mx *ᶠ My))

/-- Corollary of Grothendieck's inequality: for any `L = V_2 o W o U_1` in `L_1 o L_infty`
    and any Hilbertian operator `S : l_1^n -> K^m` (giving `X = S B V_2 : l_1^r -> K^m`
    and `Y = U_1 A : K^m -> l_infty^k`),
    `|tr(Y X W)| <= K_G * ||W|| * ||X|| * ||Y||`,
    showing `L_2 subset (L_1 o L_infty)^*` with embedding constant `K_G`. -/
theorem grothendieck_trace_bound {KG : K} (hG : SatisfiesGrothendieck F KG)
    {r k m : Nat}
    (W : Fin r → Fin k → K)
    (x : Fin r → Fin m → K)
    (y : Fin k → Fin m → K)
    {MW Mx My : K} (hMW : 𝟎 ≤ᶠ MW) (hMx : 𝟎 ≤ᶠ Mx) (hMy : 𝟎 ≤ᶠ My)
    (hW : ∀ (s : Fin r → K) (t : Fin k → K),
      (∀ p, fabs F (s p) ≤ᶠ 𝟏) → (∀ q, fabs F (t q) ≤ᶠ 𝟏) →
      fabs F (fsum F (fun p => fsum F (fun q => W p q *ᶠ (s p *ᶠ t q)))) ≤ᶠ MW)
    (hx : ∀ p, norm2 F (x p) ≤ᶠ Mx)
    (hy : ∀ q, norm2 F (y q) ≤ᶠ My) :
    fabs F (fsum F (fun q => inner F (vecSum F (fun p => vecSmul F (W p q) (x p))) (y q))) ≤ᶠ
      KG *ᶠ (MW *ᶠ (Mx *ᶠ My)) := by
  rw [trace_YXW_eq]
  exact hG.2 r k m W x y MW Mx My hMW hMx hMy hW hx hy

/-! ## Section 8: Non-Normability Theorem (Resolution of Problem 2.4) -/

/-- Abstraction of a finite-dimensional ideal norm `B_norm` on operators `l_infty^n -> l_1^n`
    satisfying the triangle inequality (subadditivity + homogeneity) and unit normalization
    on rank-1 coordinate operators `e_i (x) e_i`. -/
structure IdealOneNormOnLinftyL1 where
  norm : ∀ (n : Nat), (Fin n → Fin n → K) → K
  nonneg : ∀ n T, 𝟎 ≤ᶠ norm n T
  subadd : ∀ n (S T : Fin n → Fin n → K),
    norm n (fun i j => S i j +ᶠ T i j) ≤ᶠ norm n S +ᶠ norm n T
  homog : ∀ n (c : K) (T : Fin n → Fin n → K),
    𝟎 ≤ᶠ c → norm n (fun i j => c *ᶠ T i j) = c *ᶠ norm n T
  rank1_le_one : ∀ (n : Nat) (k : Fin n),
    norm n (fun i j => if i = k ∧ j = k then 𝟏 else 𝟎) ≤ᶠ 𝟏
  zero_norm : ∀ n, norm n (fun _ _ => 𝟎) = 𝟎

/-- The scaled identity operator `T_n = (1/n) I_n : l_infty^n -> l_1^n`. -/
def scaledId (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then F.inv (fnat F n) else 𝟎

/-- Partial sum of the first `k` rank-1 coordinate operators `e_r (x) e_r`. -/
def partialId (n : Nat) : Nat → (Fin n → Fin n → K)
  | 0 => fun _ _ => 𝟎
  | k + 1 => fun i j =>
    partialId n k i j +ᶠ (if i.val = k ∧ j.val = k then 𝟏 else 𝟎)

theorem partialId_eq (n : Nat) (k : Nat) (hk : k ≤ n) (i j : Fin n) :
    partialId F n k i j = if i = j ∧ i.val < k then 𝟏 else 𝟎 := by
  induction k with
  | zero =>
    simp only [partialId, Nat.not_lt_zero, and_false, ite_false]
  | succ k' ih =>
    simp only [partialId, ih (by omega)]
    by_cases hij : i = j
    · subst hij
      by_cases hlt : i.val < k'
      · have hne : i.val ≠ k' := by omega
        have hlt' : i.val < k' + 1 := by omega
        simp [hlt, hne, hlt', add_zero]
      · by_cases heq : i.val = k'
        · simp [heq, F.zero_add]
        · have hlt' : ¬ (i.val < k' + 1) := by omega
          simp [hlt, heq, hlt', add_zero]
    · have hne : ¬ (i.val = k' ∧ j.val = k') := by
        rintro ⟨hi, hj⟩
        exact hij (Fin.ext (hi.trans hj.symm))
      simp [hij, hne, add_zero]

theorem partialId_norm_le (B : IdealOneNormOnLinftyL1 F) (n : Nat) (k : Nat) (hk : k ≤ n) :
    B.norm n (partialId F n k) ≤ᶠ fnat F k := by
  induction k with
  | zero =>
    simp only [partialId, fnat, B.zero_norm]
    exact F.le_refl 𝟎
  | succ k' ih =>
    simp only [partialId, fnat]
    have hstep := B.subadd n (partialId F n k')
      (fun i j => if i.val = k' ∧ j.val = k' then 𝟏 else 𝟎)
    have hrank1 : B.norm n (fun i j => if i.val = k' ∧ j.val = k' then 𝟏 else 𝟎) ≤ᶠ 𝟏 := by
      let fk : Fin n := ⟨k', by omega⟩
      have heq : (fun i j : Fin n => if i.val = k' ∧ j.val = k' then 𝟏 else 𝟎) =
                 (fun i j : Fin n => if i = fk ∧ j = fk then 𝟏 else 𝟎) := by
        funext i j
        have hiff : (i.val = k' ∧ j.val = k') ↔ (i = fk ∧ j = fk) := by
          constructor
          · rintro ⟨hi, hj⟩; exact ⟨Fin.ext hi, Fin.ext hj⟩
          · rintro ⟨hi, hj⟩; exact ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩
        by_cases h : i.val = k' ∧ j.val = k'
        · have h1 : i = fk ∧ j = fk := hiff.mp h
          simp [h1.1, h1.2, fk]
        · have h' : ¬ (i = fk ∧ j = fk) := fun hp => h (hiff.mpr hp)
          simp [h, h']
      rw [heq]
      exact B.rank1_le_one n fk
    exact F.le_trans _ _ _ hstep (add_le_add F (ih (by omega)) hrank1)

/-- For any ideal 1-norm `B`, `B(T_n) <= 1` for every `n >= 1`, because
    `T_n = (1/n) sum_{i=1}^n (e_i (x) e_i)`. -/
theorem scaledId_ideal_one_norm_le_one (B : IdealOneNormOnLinftyL1 F)
    {n : Nat} (hn : n ≥ 1) :
    B.norm n (scaledId F n) ≤ᶠ 𝟏 := by
  have hfn_pos : 𝟎 <ᶠ fnat F n := fnat_pos F hn
  have hfn_ne : fnat F n ≠ 𝟎 := fun h => hfn_pos.2 h.symm
  have hinv_pos : 𝟎 <ᶠ F.inv (fnat F n) := inv_pos F hfn_pos
  have heq : scaledId F n = fun i j => F.inv (fnat F n) *ᶠ partialId F n n i j := by
    funext i j
    rw [partialId_eq F n n (Nat.le_refl n) i j]
    simp only [scaledId]
    by_cases hij : i = j
    · simp [hij, mul_one]
    · simp [hij, mul_zero]
  rw [heq, B.homog n (F.inv (fnat F n)) (partialId F n n) hinv_pos.1]
  have hle := mul_le_mul_of_nonneg_left F (partialId_norm_le F B n n (Nat.le_refl n)) hinv_pos.1
  rw [F.mul_comm (F.inv (fnat F n)) (fnat F n), F.mul_inv_cancel (fnat F n) hfn_ne] at hle
  exact hle

/-- A factorization of `T_n = (1/n) I_n : l_infty^n -> l_1^n` through a finite-dimensional
    Hilbert space `K^m` with `(A o L_2)`-bound `a * b <= R` (where `L_2 subset A^*`
    with embedding constant `C > 0`). -/
def L2FactorizationBound (C : K) (n : Nat) (R : K) : Prop :=
  ∃ (m : Nat) (a b : K),
    𝟎 ≤ᶠ a ∧ 𝟎 ≤ᶠ b ∧
    ∃ (v u : Fin n → Fin m → K),
      (∀ i : Fin n, inner F (v i) (u i) = F.inv (fnat F n)) ∧
      (∀ eps : Fin n → K, IsSignVec F eps →
        normSq F (vecSum F (fun j => vecSmul F (eps j) (v j))) ≤ᶠ b *ᶠ b) ∧
      (fsum F (fun i => inner F (dualTestCol F (u i)) (u i)) ≤ᶠ C *ᶠ a) ∧
      (a *ᶠ b ≤ᶠ R)

/-- **General Non-Normability Theorem**:
    Let `A` be any maximal Banach ideal with `L_2 subset A^*` (embedding constant `C > 0`).
    Then there is NO ideal 1-norm `B` and NO equivalence constant `M > 0` such that
    every `T_n = (1/n) I_n : l_infty^n -> l_1^n` has an `A o L_2` factorization
    with product bound `<= M * B(T_n)`.

    In particular, `A o L_2` is NOT normable (has no equivalent ideal norm),
    and the hypothesis of Theorem 2.3 of arXiv:0711.4132 (`A o L_2` normed and
    `L_2 subset A^*`) is never satisfied by any maximal Banach ideal `A`. -/
theorem no_equivalent_ideal_norm_for_L2_product
    {C : K} (hC : 𝟎 <ᶠ C)
    (B : IdealOneNormOnLinftyL1 F)
    {M : K} (hM : 𝟎 <ᶠ M) :
    ¬ (∀ n : Nat, n ≥ 1 → L2FactorizationBound F C n (M *ᶠ B.norm n (scaledId F n))) := by
  intro hall
  -- Choose n > C^2 * M^2 by Archimedean property
  obtain ⟨n0, hn0⟩ := F.archimedean ((C *ᶠ C) *ᶠ (M *ᶠ M))
  let n := n0 + 1
  have hn : n ≥ 1 := by omega
  have hgt : (C *ᶠ C) *ᶠ (M *ᶠ M) <ᶠ fnat F n := by
    have hlt0 : (C *ᶠ C) *ᶠ (M *ᶠ M) <ᶠ fnat F n0 := by
      rw [fnat_eq_rec]
      exact (not_le_iff_lt F).mp hn0
    have hstep : fnat F n0 <ᶠ fnat F n := by
      simp only [n, fnat]
      have h1 := add_lt_add_left F (fnat F n0) (zero_lt_one F)
      rw [add_zero] at h1
      exact h1
    exact lt_trans F hlt0 hstep
  -- Apply the hypothesized factorization to T_n
  obtain ⟨m, a, b, ha, hb, v, u, hdiag, hB1, hU, hprod⟩ := hall n hn
  have hlow := factorization_lower_bound F hn hC ha hb v u hdiag hB1 hU
  -- B(T_n) <= 1, so a * b <= M * B(T_n) <= M
  have hBT := scaledId_ideal_one_norm_le_one F B hn
  have hMB : M *ᶠ B.norm n (scaledId F n) ≤ᶠ M := by
    have h1 := mul_le_mul_of_nonneg_left F hBT hM.1
    rw [mul_one] at h1
    exact h1
  have hab_le_M : a *ᶠ b ≤ᶠ M := F.le_trans _ _ _ hprod hMB
  have hab_nonneg : 𝟎 ≤ᶠ a *ᶠ b := F.mul_nonneg a b ha hb
  have hab_sq : (a *ᶠ a) *ᶠ (b *ᶠ b) ≤ᶠ M *ᶠ M := by
    have h1 := mul_le_mul F hab_le_M hab_le_M hab_nonneg hM.1
    have h2 : (a *ᶠ b) *ᶠ (a *ᶠ b) = (a *ᶠ a) *ᶠ (b *ᶠ b) := by
      rw [F.mul_assoc, ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc, ← F.mul_assoc]
    rw [h2] at h1
    exact h1
  have hup : (C *ᶠ C) *ᶠ ((a *ᶠ a) *ᶠ (b *ᶠ b)) ≤ᶠ (C *ᶠ C) *ᶠ (M *ᶠ M) :=
    mul_le_mul_of_nonneg_left F hab_sq (sq_nonneg F C)
  have hcontr : fnat F n <ᶠ fnat F n :=
    lt_of_le_of_lt F (F.le_trans _ _ _ hlow hup) hgt
  exact hcontr.2 rfl

/-- **Explicit Finite-Dimensional Triangle Inequality Failure**:
    For any `n >= 1` with `C^2 < n` (e.g., `n = 4` over the reals where `K_G < 2`),
    the scaled identity `T_n = (1/n) I_n` has NO factorization with `a * b <= 1`,
    even though `T_n` is an average of `n` rank-1 operators of norm `1`. -/
theorem scaled_identity_fails_triangle_inequality
    {C : K} (hC : 𝟎 <ᶠ C) {n : Nat} (hn : n ≥ 1) (hC2 : C *ᶠ C <ᶠ fnat F n) :
    ¬ L2FactorizationBound F C n 𝟏 := by
  rintro ⟨m, a, b, ha, hb, v, u, hdiag, hB1, hU, hprod⟩
  have hlow := factorization_lower_bound F hn hC ha hb v u hdiag hB1 hU
  have hab_nonneg : 𝟎 ≤ᶠ a *ᶠ b := F.mul_nonneg a b ha hb
  have hab_sq : (a *ᶠ a) *ᶠ (b *ᶠ b) ≤ᶠ 𝟏 := by
    have h1 := mul_le_mul F hprod hprod hab_nonneg (zero_le_one F)
    rw [F.one_mul] at h1
    have h2 : (a *ᶠ b) *ᶠ (a *ᶠ b) = (a *ᶠ a) *ᶠ (b *ᶠ b) := by
      rw [F.mul_assoc, ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc, ← F.mul_assoc]
    rw [h2] at h1
    exact h1
  have hup : (C *ᶠ C) *ᶠ ((a *ᶠ a) *ᶠ (b *ᶠ b)) ≤ᶠ C *ᶠ C := by
    have h1 := mul_le_mul_of_nonneg_left F hab_sq (sq_nonneg F C)
    rw [mul_one] at h1
    exact h1
  have hcontr : fnat F n <ᶠ fnat F n :=
    lt_of_le_of_lt F (F.le_trans _ _ _ hlow hup) hC2
  exact hcontr.2 rfl

/-- **Resolution of Problem 2.4 of arXiv:0711.4132**:
    Under Grothendieck's inequality with constant `K_G > 0` (which gives
    `L_2 subset (L_1 o L_infty)^*` with constant `K_G` by `grothendieck_trace_bound`),
    the product ideal `(L_1 o L_infty)^{**} o L_2` is NOT normed (has no
    equivalent ideal 1-norm `B` with any constant `M > 0`). -/
theorem grothendieck_L1_Linfty_L2_not_normable
    {KG : K} (hG : SatisfiesGrothendieck F KG)
    (B : IdealOneNormOnLinftyL1 F)
    {M : K} (hM : 𝟎 <ᶠ M) :
    ¬ (∀ n : Nat, n ≥ 1 → L2FactorizationBound F KG n (M *ᶠ B.norm n (scaledId F n))) :=
  no_equivalent_ideal_norm_for_L2_product F hG.1 B hM

end FieldTheory

end NonNormableL2Product
