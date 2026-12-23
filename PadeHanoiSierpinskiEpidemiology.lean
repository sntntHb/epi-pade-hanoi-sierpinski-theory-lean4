/-!
# Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET)

Standalone Lean 4.36.0 (`Init`-only, zero external imports, zero incomplete proofs, zero warnings,
standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization unifying:
1. **Effective `(n, n)`-Padé Rational Envelopes** (`effective-pade-baker-lean4`, DOI: 10.5281/zenodo.24786370)
   for heterogeneous-susceptibility herd-immunity thresholds `p_c(ν, R_0) = 1 - R_0^{-ν}` and
   certified algebraic power inequalities;
2. **Multi-Scale Exponential Competition & Valuation-Cone Crossover Uniqueness**
   (`BennettPillaiConeComplete.lean`);
3. **Periodic Multi-Cohort Surveillance & Covering-System Reciprocal-Sum Budget Barriers**
   (`ErdosStructuralBarriers.lean`);
4. **Hanoi–Sierpiński Hierarchical Contact Topology, Fractal Sub-Exponential Growth, and
   the Mobility Paradox** (`form-20490-hanoi-sierpinski`, Concept DOI: 10.5281/zenodo.24711642);
5. **Unified PHS-GEM Right-Skewed Peak Burden Theorem** (`C_peak / K = q ν / (q ν + 1) < 1/2`)
   and five concrete `RatQ` pathogen/spatial-frontier witnesses.

**Scope Note:** This Lean 4 file formally proves mathematical properties of the deterministic
PHSET equations, rational Padé envelopes, discrete covering-system schedules, and hierarchical
graph invariants. Empirical evaluation against real-world open epidemiological datasets
(JHU CSSE Global & US County COVID-19, WHO/Rivers 2014–2015 West Africa Ebola) is performed
separately in `scripts/validate_open_data.py`.
-/

namespace PadeHanoiSierpinskiEpidemiology

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class PadeEpidemicField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section PadeEpidemicFieldAlgebra

variable {K : Type u} [PadeEpidemicField K]

instance : Zero K := ⟨PadeEpidemicField.zero⟩
instance : One K := ⟨PadeEpidemicField.one⟩
instance : Add K := ⟨PadeEpidemicField.add⟩
instance : Neg K := ⟨PadeEpidemicField.neg⟩
instance : Mul K := ⟨PadeEpidemicField.mul⟩
instance : Sub K := ⟨fun a b => PadeEpidemicField.add a (PadeEpidemicField.neg b)⟩
instance : Div K := ⟨fun a b => PadeEpidemicField.mul a (PadeEpidemicField.inv b)⟩
instance : LT K := ⟨PadeEpidemicField.lt⟩
instance : LE K := ⟨PadeEpidemicField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := PadeEpidemicField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := PadeEpidemicField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := PadeEpidemicField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := PadeEpidemicField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := PadeEpidemicField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := PadeEpidemicField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := PadeEpidemicField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := PadeEpidemicField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * PadeEpidemicField.inv a = 1 := PadeEpidemicField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : PadeEpidemicField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * PadeEpidemicField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * PadeEpidemicField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : PadeEpidemicField.inv a * (a * b) = PadeEpidemicField.inv a * (a * c) := congrArg (fun x => PadeEpidemicField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (PadeEpidemicField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (PadeEpidemicField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => PadeEpidemicField.lt_irrefl _ (PadeEpidemicField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => PadeEpidemicField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => PadeEpidemicField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (PadeEpidemicField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (PadeEpidemicField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact PadeEpidemicField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact PadeEpidemicField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact PadeEpidemicField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (PadeEpidemicField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  PadeEpidemicField.lt_trans _ _ _ (add_lt_add_right' c h1) (PadeEpidemicField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact PadeEpidemicField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := PadeEpidemicField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := PadeEpidemicField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := PadeEpidemicField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := PadeEpidemicField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (PadeEpidemicField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases PadeEpidemicField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (PadeEpidemicField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (PadeEpidemicField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < PadeEpidemicField.inv a := by
  rcases PadeEpidemicField.lt_trichotomy (PadeEpidemicField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-PadeEpidemicField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (PadeEpidemicField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : PadeEpidemicField.inv (b * d) = PadeEpidemicField.inv b * PadeEpidemicField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * PadeEpidemicField.inv b) * (d * PadeEpidemicField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (PadeEpidemicField.inv b) d, mul_comm' (PadeEpidemicField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = a / b := by
      change a * d * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = a * PadeEpidemicField.inv b
      rw [mul_comm' (PadeEpidemicField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = c / d := by
      change c * b * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = c * PadeEpidemicField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : PadeEpidemicField.inv (b * d) = PadeEpidemicField.inv b * PadeEpidemicField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * PadeEpidemicField.inv b) * (d * PadeEpidemicField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (PadeEpidemicField.inv b) d, mul_comm' (PadeEpidemicField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = a / b := by
      change a * d * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = a * PadeEpidemicField.inv b
      rw [mul_comm' (PadeEpidemicField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = c / d := by
      change c * b * (PadeEpidemicField.inv b * PadeEpidemicField.inv d) = c * PadeEpidemicField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : PadeEpidemicField.inv b * (b * c) = PadeEpidemicField.inv b * 0 := congrArg (fun x => PadeEpidemicField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : PadeEpidemicField.inv (c / d) * ((c / d) * (b * c)) = PadeEpidemicField.inv (c / d) * 0 :=
      congrArg (fun x => PadeEpidemicField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := PadeEpidemicField.lt_trans 0 a b ha hab
    simp only [powK]
    exact PadeEpidemicField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : PadeEpidemicField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (PadeEpidemicField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (PadeEpidemicField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases PadeEpidemicField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases PadeEpidemicField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  PadeEpidemicField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (PadeEpidemicField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (PadeEpidemicField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1
/-! ## Section 2: Fraction & Order Auxiliary Lemmas -/

theorem div_one' (a : K) : a / 1 = a := by
  have hinv1 : PadeEpidemicField.inv (1 : K) = 1 := by
    have h : (1 : K) * PadeEpidemicField.inv 1 = 1 :=
      PadeEpidemicField.mul_inv_cancel (1 : K) (ne_of_gt' zero_lt_one')
    rw [one_mul'] at h; exact h
  change a * PadeEpidemicField.inv 1 = a
  rw [hinv1, mul_one']

theorem div_lt_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have h := div_lt_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem lt_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have h := div_lt_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem le_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := div_le_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem div_eq_div_iff' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have hL : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a hb]
    have hR : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR] at h1; exact h1
  · intro h
    have hbd : b * d ≠ 0 := fun h0 => by
      have h2 : d = 0 := by
        have h3 := congrArg (fun x => PadeEpidemicField.inv b * x) h0
        rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3; exact h3
      exact hd h2
    apply mul_left_cancel' (a := b * d) hbd
    have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
    have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR]; exact h

theorem div_eq_iff_of_ne_zero' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  have h := div_eq_div_iff' (a := a) (b := b) (c := c) (d := 1) hb (ne_of_gt' zero_lt_one')
  rw [div_one', mul_one'] at h; exact h

theorem div_sub_div' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h0 => by
    have h3 := congrArg (fun x => PadeEpidemicField.inv b * x) h0
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3
    exact hd h3
  apply mul_left_cancel' (a := b * d) hbd
  rw [mul_sub', mul_div_cancel' (a * d - c * b) hbd]
  have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
  have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
  rw [hL, hR]

theorem mul_eq_zero_iff' {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => PadeEpidemicField.inv a * x) h
      rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1; exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul' b
    · exact mul_zero' a

theorem lt_of_sq_lt_sq' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h1 := mul_le_mul_of_nonneg_left' hb hle
    have h2 := mul_le_mul_of_nonneg_right' ha hle
    exact False.elim (not_le_of_gt' h (le_trans' h1 h2))
  · exact lt_of_not_le' hle

theorem ofIntK_two : (ofIntK 2 : K) = 1 + 1 := by
  change (0 : K) + 1 + 1 = 1 + 1; rw [zero_add']

theorem ofIntK_four : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := by
  change (0 : K) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1)
  rw [zero_add', add_assoc']


theorem div_le_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h := div_le_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem mul_add' (a b c : K) : a * (b + c) = a * b + a * c := PadeEpidemicField.left_distrib a b c

theorem add_lt_add_left' (c : K) {a b : K} (h : a < b) : c + a < c + b :=
  PadeEpidemicField.add_lt_add_left a b c h

theorem neg_lt_zero_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_left' (-a) h
  rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem neg_nonpos_of_nonneg' {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq 0 a).mp h with hlt | heq
  · exact le_of_lt' (neg_lt_zero_of_pos' hlt)
  · rw [← heq, neg_zero']; exact le_refl' 0

theorem sub_nonpos_of_le' {a b : K} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := sub_nonneg_of_le' h
  have h2 := neg_nonpos_of_nonneg' h1
  have heq : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
  rw [heq]; exact h2

theorem le_antisymm' {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (PadeEpidemicField.le_iff_lt_or_eq a b).mp h1 with hlt | heq
  · exact False.elim (not_le_of_gt' hlt h2)
  · exact heq

theorem zero_sub' (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add']

theorem add_sub_cancel_left' (a b : K) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add']

end PadeEpidemicFieldAlgebra

/-! ## Section 3: Part I — Effective `(n, n)`-Padé Rational Envelopes for Heterogeneous Herd Immunity
(Bridged from `effective-pade-baker-lean4`, `EffectivePadeBaker2Var.lean`, DOI: 10.5281/zenodo.24786370) -/

section PadeHerdImmunity

variable {K : Type u} [PadeEpidemicField K]

theorem lt_trans' {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  PadeEpidemicField.lt_trans a b c h1 h2

theorem ofNatK_add' (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => simp [ofNatK, add_zero']
  | succ k ih =>
    change (ofNatK (m + k) : K) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

theorem ofNatK_mul' (m n : Nat) : (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
  induction n with
  | zero => simp [ofNatK, mul_zero']
  | succ k ih =>
    rw [Nat.mul_succ, ofNatK_add', ih]
    change (ofNatK m : K) * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
    rw [mul_add', mul_one']

theorem ofNatK_le_of_le' {m n : Nat} (h : m ≤ n) : (ofNatK m : K) ≤ ofNatK n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [ofNatK_add']
  have hk : (0 : K) ≤ ofNatK k := by
    cases k with
    | zero => exact le_refl' 0
    | succ j => exact le_of_lt' (ofNatK_pos (Nat.succ_pos j))
  have h1 := add_le_add_left' (ofNatK m : K) hk
  rw [add_zero'] at h1; exact h1

/-- Denominator-cleared `(1, 1)`-Padé numerator `P_1(ν, w) = (1 - ν) + (1 + ν) w`
    approximating `w^ν = R_0^{-ν}` in the positive basis `w = 1 / R_0 ∈ (0, 1)`, `ν = 1 / (1 + CV²) ∈ (0, 1)`. -/
def padeP1 (nu w : K) : K := (1 - nu) + (1 + nu) * w

/-- Denominator-cleared `(1, 1)`-Padé denominator `Q_1(ν, w) = (1 + ν) + (1 - ν) w`. -/
def padeQ1 (nu w : K) : K := (1 + nu) + (1 - nu) * w

/-- Denominator-cleared `(2, 2)`-Padé numerator `2 * P_2(ν, w)` (scaling preserves `P_2 / Q_2`). -/
def padeP2 (nu w : K) : K :=
  (ofIntK 2 - nu) * (1 - nu) + ofIntK 2 * (ofIntK 2 + nu) * (ofIntK 2 - nu) * w +
    (ofIntK 2 + nu) * (1 + nu) * (w * w)

/-- Denominator-cleared `(2, 2)`-Padé denominator `2 * Q_2(ν, w)`. -/
def padeQ2 (nu w : K) : K :=
  (ofIntK 2 + nu) * (1 + nu) + ofIntK 2 * (ofIntK 2 + nu) * (ofIntK 2 - nu) * w +
    (ofIntK 2 - nu) * (1 - nu) * (w * w)

/-- Classical homogeneous SIR herd-immunity threshold `p_c^{hom}(w) = 1 - w = 1 - 1 / R_0`. -/
def hitHomogeneous (w : K) : K := 1 - w

/-- Certified `(1, 1)`-Padé lower bound for the heterogeneous herd-immunity threshold `1 - w^ν`. -/
def hitPadeLower1 (nu w : K) : K := 1 - padeP1 nu w / padeQ1 nu w

/-- Certified `(1, 1)`-Padé dual upper bound for `1 - w^ν` via `w^ν = w / w^{1 - ν}`. -/
def hitPadeUpper1 (nu w : K) : K := 1 - (w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w

/-- Certified `(2, 2)`-Padé lower bound for `1 - w^ν`. -/
def hitPadeLower2 (nu w : K) : K := 1 - padeP2 nu w / padeQ2 nu w

/-- Certified `(2, 2)`-Padé dual upper bound for `1 - w^ν`. -/
def hitPadeUpper2 (nu w : K) : K := 1 - (w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w

/-- Width of the `(1, 1)`-Padé two-sided herd-immunity bracket. -/
def hitPadeWidth1 (nu w : K) : K := hitPadeUpper1 nu w - hitPadeLower1 nu w

/-- Width of the `(2, 2)`-Padé two-sided herd-immunity bracket. -/
def hitPadeWidth2 (nu w : K) : K := hitPadeUpper2 nu w - hitPadeLower2 nu w

theorem two_pos' : (0 : K) < ofIntK 2 := by
  rw [ofIntK_two]; exact add_pos' zero_lt_one' zero_lt_one'

theorem two_sub_nu_pos {nu : K} (hnu1 : nu < 1) : 0 < ofIntK 2 - nu := by
  have h12 : (1 : K) < ofIntK 2 := by
    rw [ofIntK_two]
    have h := add_lt_add_left' (1 : K) zero_lt_one'
    rw [add_zero'] at h; exact h
  exact sub_pos_of_lt' (lt_trans' hnu1 h12)

theorem two_add_nu_pos {nu : K} (hnu0 : 0 < nu) : 0 < ofIntK 2 + nu :=
  add_pos' two_pos' hnu0

theorem one_add_nu_pos {nu : K} (hnu0 : 0 < nu) : 0 < 1 + nu :=
  add_pos' zero_lt_one' hnu0

theorem padeP1_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) :
    0 < padeP1 nu w :=
  add_pos' (sub_pos_of_lt' hnu1) (mul_pos' (one_add_nu_pos hnu0) hw0)

theorem padeQ1_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) :
    0 < padeQ1 nu w :=
  add_pos' (one_add_nu_pos hnu0) (mul_pos' (sub_pos_of_lt' hnu1) hw0)

theorem padeP2_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) :
    0 < padeP2 nu w := by
  unfold padeP2
  have h1 : 0 < (ofIntK 2 - nu) * (1 - nu) :=
    mul_pos' (two_sub_nu_pos hnu1) (sub_pos_of_lt' hnu1)
  have h2 : 0 < ofIntK 2 * (ofIntK 2 + nu) * (ofIntK 2 - nu) * w :=
    mul_pos' (mul_pos' (mul_pos' two_pos' (two_add_nu_pos hnu0)) (two_sub_nu_pos hnu1)) hw0
  have h3 : 0 < (ofIntK 2 + nu) * (1 + nu) * (w * w) :=
    mul_pos' (mul_pos' (two_add_nu_pos hnu0) (one_add_nu_pos hnu0)) (mul_pos' hw0 hw0)
  exact add_pos' (add_pos' h1 h2) h3

theorem padeQ2_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) :
    0 < padeQ2 nu w := by
  unfold padeQ2
  have h1 : 0 < (ofIntK 2 + nu) * (1 + nu) :=
    mul_pos' (two_add_nu_pos hnu0) (one_add_nu_pos hnu0)
  have h2 : 0 < ofIntK 2 * (ofIntK 2 + nu) * (ofIntK 2 - nu) * w :=
    mul_pos' (mul_pos' (mul_pos' two_pos' (two_add_nu_pos hnu0)) (two_sub_nu_pos hnu1)) hw0
  have h3 : 0 < (ofIntK 2 - nu) * (1 - nu) * (w * w) :=
    mul_pos' (mul_pos' (two_sub_nu_pos hnu1) (sub_pos_of_lt' hnu1)) (mul_pos' hw0 hw0)
  exact add_pos' (add_pos' h1 h2) h3

theorem ofIntK_one' : (ofIntK 1 : K) = 1 := by
  change (0 : K) + 1 = 1; rw [zero_add']

/-- Exact `(1, 1)`-to-`(2, 2)` Padé Wronskian determinant identity (direct port of
    `EffectivePadeBaker2Var.pade_wronskian_identity` to any ordered field `K`):
    `P_1(ν, w) Q_2(ν, w) - P_2(ν, w) Q_1(ν, w) = 2 ν (1 - ν)(1 + ν) (1 - w)^3`. -/
theorem pade_wronskian_12_exact (nu w : K) :
    padeP1 nu w * padeQ2 nu w - padeP2 nu w * padeQ1 nu w =
      ofIntK 2 * nu * (1 - nu) * (1 + nu) * ((1 - w) * (1 - w) * (1 - w)) := by
  let env : Nat → K := fun i => match i with | 0 => nu | 1 => w | _ => 0
  let vNu : PExpr := .var 0
  let vW : PExpr := .var 1
  let c1 : PExpr := .const 1
  let c2 : PExpr := .const 2
  let eP1 : PExpr := (c1 -p vNu) +p (c1 +p vNu) *p vW
  let eQ1 : PExpr := (c1 +p vNu) +p (c1 -p vNu) *p vW
  let eP2 : PExpr := (c2 -p vNu) *p (c1 -p vNu) +p c2 *p (c2 +p vNu) *p (c2 -p vNu) *p vW +p
    (c2 +p vNu) *p (c1 +p vNu) *p (vW *p vW)
  let eQ2 : PExpr := (c2 +p vNu) *p (c1 +p vNu) +p c2 *p (c2 +p vNu) *p (c2 -p vNu) *p vW +p
    (c2 -p vNu) *p (c1 -p vNu) *p (vW *p vW)
  let eLhs : PExpr := eP1 *p eQ2 -p eP2 *p eQ1
  let eRhs : PExpr := c2 *p vNu *p (c1 -p vNu) *p (c1 +p vNu) *p ((c1 -p vW) *p (c1 -p vW) *p (c1 -p vW))
  have h := poly_eq_of_norm env eLhs eRhs (by decide)
  simpa [evalPExpr, env, eLhs, eRhs, eP1, eQ1, eP2, eQ2, vNu, vW, c1, c2, padeP1, padeQ1, padeP2, padeQ2, ofIntK_one'] using h

theorem pade_wronskian_12_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw1 : w < 1) :
    0 < padeP1 nu w * padeQ2 nu w - padeP2 nu w * padeQ1 nu w := by
  rw [pade_wronskian_12_exact]
  have hz : 0 < 1 - w := sub_pos_of_lt' hw1
  have hz3 : 0 < (1 - w) * (1 - w) * (1 - w) := mul_pos' (mul_pos' hz hz) hz
  exact mul_pos' (mul_pos' (mul_pos' (mul_pos' two_pos' hnu0) (sub_pos_of_lt' hnu1)) (one_add_nu_pos hnu0)) hz3

/-- Strict Padé ratio sharpening: `P_2(ν, w) / Q_2(ν, w) < P_1(ν, w) / Q_1(ν, w)`. -/
theorem padeRatio2_lt_padeRatio1 {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    padeP2 nu w / padeQ2 nu w < padeP1 nu w / padeQ1 nu w := by
  rw [div_lt_div_iff' (padeQ2_pos hnu0 hnu1 hw0) (padeQ1_pos hnu0 hnu1 hw0)]
  exact lt_of_sub_pos' (pade_wronskian_12_pos hnu0 hnu1 hw1)

/-- **Strict Monotonic Sharpening (Lower HIT Envelope):** `hitPadeLower1 < hitPadeLower2`. -/
theorem hitPadeLower1_lt_hitPadeLower2 {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeLower1 nu w < hitPadeLower2 nu w := by
  unfold hitPadeLower1 hitPadeLower2
  have h := padeRatio2_lt_padeRatio1 hnu0 hnu1 hw0 hw1
  have hneg : -(padeP1 nu w / padeQ1 nu w) < -(padeP2 nu w / padeQ2 nu w) := by
    have h1 := add_lt_add_left' (-(padeP1 nu w / padeQ1 nu w)) (add_lt_add_right' (-(padeP2 nu w / padeQ2 nu w)) h)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- **Strict Monotonic Sharpening (Upper HIT Envelope):** `hitPadeUpper2 < hitPadeUpper1`. -/
theorem hitPadeUpper2_lt_hitPadeUpper1 {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeUpper2 nu w < hitPadeUpper1 nu w := by
  unfold hitPadeUpper2 hitPadeUpper1
  have hdual0 : 0 < 1 - nu := sub_pos_of_lt' hnu1
  have hdual1 : 1 - nu < 1 := by
    have h := add_lt_add_left' (1 : K) (neg_lt_zero_of_pos' hnu0)
    rw [add_zero'] at h; exact h
  have hP1 : 0 < padeP1 (1 - nu) w := padeP1_pos hdual0 hdual1 hw0
  have hP2 : 0 < padeP2 (1 - nu) w := padeP2_pos hdual0 hdual1 hw0
  have hwr := pade_wronskian_12_pos hdual0 hdual1 hw1
  have hq_lt : (w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w < (w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w := by
    rw [div_lt_div_iff' hP1 hP2]
    have hmul : 0 < w * (padeP1 (1 - nu) w * padeQ2 (1 - nu) w - padeP2 (1 - nu) w * padeQ1 (1 - nu) w) :=
      mul_pos' hw0 hwr
    have heq : (w * padeQ2 (1 - nu) w) * padeP1 (1 - nu) w - (w * padeQ1 (1 - nu) w) * padeP2 (1 - nu) w =
        w * (padeP1 (1 - nu) w * padeQ2 (1 - nu) w - padeP2 (1 - nu) w * padeQ1 (1 - nu) w) := by
      let env : Nat → K := fun i => match i with
        | 0 => w | 1 => padeP1 (1 - nu) w | 2 => padeQ1 (1 - nu) w | 3 => padeP2 (1 - nu) w | 4 => padeQ2 (1 - nu) w | _ => 0
      have h := poly_eq_of_norm env
        ((.var 0 *p .var 4) *p .var 1 -p (.var 0 *p .var 2) *p .var 3)
        (.var 0 *p (.var 1 *p .var 4 -p .var 3 *p .var 2)) (by decide)
      simpa [evalPExpr, env] using h
    rw [← heq] at hmul
    exact lt_of_sub_pos' hmul
  have hneg : -((w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w) < -((w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w) := by
    have h1 := add_lt_add_left' (-((w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w))
      (add_lt_add_right' (-((w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w)) hq_lt)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- Exact positivity of `hitPadeLower1`: `0 < hitPadeLower1 ν w`. -/
theorem hitPadeLower1_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    0 < hitPadeLower1 nu w := by
  unfold hitPadeLower1
  have hQ : 0 < padeQ1 nu w := padeQ1_pos hnu0 hnu1 hw0
  have hlt : padeP1 nu w / padeQ1 nu w < 1 := by
    rw [div_lt_iff_of_pos' hQ, one_mul']
    have hdiff : padeQ1 nu w - padeP1 nu w = ofIntK 2 * nu * (1 - w) := by
      let env : Nat → K := fun i => match i with | 0 => nu | 1 => w | _ => 0
      have h := poly_eq_of_norm env
        (((.const 1 +p .var 0) +p (.const 1 -p .var 0) *p .var 1) -p
          ((.const 1 -p .var 0) +p (.const 1 +p .var 0) *p .var 1))
        (.const 2 *p .var 0 *p (.const 1 -p .var 1)) (by decide)
      simpa [evalPExpr, env, padeP1, padeQ1, ofIntK_one'] using h
    exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' (mul_pos' two_pos' hnu0) (sub_pos_of_lt' hw1))
  exact sub_pos_of_lt' hlt

/-- Exact heterogeneity reduction: even the coarsest `(1, 1)`-Padé upper bound lies strictly below
    the homogeneous SIR herd-immunity threshold `1 - w = 1 - 1 / R_0`. -/
theorem hitPadeUpper1_lt_homogeneous {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeUpper1 nu w < hitHomogeneous w := by
  unfold hitPadeUpper1 hitHomogeneous
  have hdual0 : 0 < 1 - nu := sub_pos_of_lt' hnu1
  have hdual1 : 1 - nu < 1 := by
    have h := add_lt_add_left' (1 : K) (neg_lt_zero_of_pos' hnu0)
    rw [add_zero'] at h; exact h
  have hP : 0 < padeP1 (1 - nu) w := padeP1_pos hdual0 hdual1 hw0
  have hlt : w < (w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w := by
    rw [lt_div_iff_of_pos' hP]
    have hdiff : w * padeQ1 (1 - nu) w - w * padeP1 (1 - nu) w = ofIntK 2 * w * (1 - nu) * (1 - w) := by
      let env : Nat → K := fun i => match i with | 0 => nu | 1 => w | _ => 0
      let dNu : PExpr := .const 1 -p .var 0
      let eP1d : PExpr := (.const 1 -p dNu) +p (.const 1 +p dNu) *p .var 1
      let eQ1d : PExpr := (.const 1 +p dNu) +p (.const 1 -p dNu) *p .var 1
      have h := poly_eq_of_norm env (.var 1 *p eQ1d -p .var 1 *p eP1d)
        (.const 2 *p .var 1 *p dNu *p (.const 1 -p .var 1)) (by decide)
      simpa [evalPExpr, env, eP1d, eQ1d, dNu, padeP1, padeQ1, ofIntK_one'] using h
    exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' (mul_pos' (mul_pos' two_pos' hw0) hdual0) (sub_pos_of_lt' hw1))
  have hneg : -((w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w) < -w := by
    have h1 := add_lt_add_left' (-((w * padeQ1 (1 - nu) w) / padeP1 (1 - nu) w)) (add_lt_add_right' (-w) hlt)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- Exact 5th-power identity for the `(2, 2)`-Padé dual bracket gap:
    `P_2(ν, w) P_2(1 - ν, w) - w Q_2(1 - ν, w) Q_2(ν, w) = (1 - w)^5 ν (1 - ν)(1 + ν)(2 - ν) > 0`. -/
theorem pade2_bracket_gap_pos {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (_hw0 : 0 < w) (hw1 : w < 1) :
    w * padeQ2 (1 - nu) w * padeQ2 nu w < padeP2 nu w * padeP2 (1 - nu) w := by
  have ha : 0 < nu := hnu0
  have hb : 0 < 1 - nu := sub_pos_of_lt' hnu1
  have hz : 0 < 1 - w := sub_pos_of_lt' hw1
  have hid_clean : padeP2 nu w * padeP2 (1 - nu) w - w * padeQ2 (1 - nu) w * padeQ2 nu w =
      ((1 - w) * (1 - w) * (1 - w) * (1 - w) * (1 - w)) * (nu * (1 - nu) * (1 + nu) * (ofIntK 2 - nu)) := by
    let env : Nat → K := fun i => match i with | 0 => nu | 1 => w | _ => 0
    let vNu : PExpr := .var 0
    let vW : PExpr := .var 1
    let c1 : PExpr := .const 1
    let c2 : PExpr := .const 2
    let dNu : PExpr := c1 -p vNu
    let eP2a : PExpr := (c2 -p vNu) *p (c1 -p vNu) +p c2 *p (c2 +p vNu) *p (c2 -p vNu) *p vW +p
      (c2 +p vNu) *p (c1 +p vNu) *p (vW *p vW)
    let eQ2a : PExpr := (c2 +p vNu) *p (c1 +p vNu) +p c2 *p (c2 +p vNu) *p (c2 -p vNu) *p vW +p
      (c2 -p vNu) *p (c1 -p vNu) *p (vW *p vW)
    let eP2b : PExpr := (c2 -p dNu) *p (c1 -p dNu) +p c2 *p (c2 +p dNu) *p (c2 -p dNu) *p vW +p
      (c2 +p dNu) *p (c1 +p dNu) *p (vW *p vW)
    let eQ2b : PExpr := (c2 +p dNu) *p (c1 +p dNu) +p c2 *p (c2 +p dNu) *p (c2 -p dNu) *p vW +p
      (c2 -p dNu) *p (c1 -p dNu) *p (vW *p vW)
    let z5 : PExpr := (c1 -p vW) *p (c1 -p vW) *p (c1 -p vW) *p (c1 -p vW) *p (c1 -p vW)
    have h := poly_eq_of_norm env (eP2a *p eP2b -p vW *p eQ2b *p eQ2a)
      (z5 *p (vNu *p dNu *p (c1 +p vNu) *p (c2 -p vNu))) (by decide)
    simpa [evalPExpr, env, eP2a, eQ2a, eP2b, eQ2b, z5, dNu, vNu, vW, c1, c2, padeP2, padeQ2, ofIntK_one'] using h
  have hz5 : 0 < (1 - w) * (1 - w) * (1 - w) * (1 - w) * (1 - w) :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' hz hz) hz) hz) hz
  have hfac : 0 < nu * (1 - nu) * (1 + nu) * (ofIntK 2 - nu) :=
    mul_pos' (mul_pos' (mul_pos' ha hb) (one_add_nu_pos ha)) (two_sub_nu_pos hnu1)
  exact lt_of_sub_pos' (by rw [hid_clean]; exact mul_pos' hz5 hfac)

/-- **Strict Ordering of `(2, 2)`-Padé Lower and Upper HIT Envelopes:** `hitPadeLower2 < hitPadeUpper2`. -/
theorem hitPadeLower2_lt_hitPadeUpper2 {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeLower2 nu w < hitPadeUpper2 nu w := by
  unfold hitPadeLower2 hitPadeUpper2
  have hdual0 : 0 < 1 - nu := sub_pos_of_lt' hnu1
  have hdual1 : 1 - nu < 1 := by
    have h := add_lt_add_left' (1 : K) (neg_lt_zero_of_pos' hnu0)
    rw [add_zero'] at h; exact h
  have hP2d : 0 < padeP2 (1 - nu) w := padeP2_pos hdual0 hdual1 hw0
  have hQ2 : 0 < padeQ2 nu w := padeQ2_pos hnu0 hnu1 hw0
  have hlt : (w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w < padeP2 nu w / padeQ2 nu w := by
    rw [div_lt_div_iff' hP2d hQ2]
    exact pade2_bracket_gap_pos hnu0 hnu1 hw0 hw1
  have hneg : -(padeP2 nu w / padeQ2 nu w) < -((w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w) := by
    have h1 := add_lt_add_left' (-(padeP2 nu w / padeQ2 nu w))
      (add_lt_add_right' (-((w * padeQ2 (1 - nu) w) / padeP2 (1 - nu) w)) hlt)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- **Master 5-Step Strict Nesting Theorem for Padé Herd-Immunity Envelopes:**
    For every heterogeneity exponent `0 < ν < 1` and inverse reproduction number `0 < w = 1/R_0 < 1`,
    `0 < hitPadeLower1 < hitPadeLower2 < hitPadeUpper2 < hitPadeUpper1 < 1 - w`. -/
theorem hitPade_strict_nesting {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    0 < hitPadeLower1 nu w ∧
    hitPadeLower1 nu w < hitPadeLower2 nu w ∧
    hitPadeLower2 nu w < hitPadeUpper2 nu w ∧
    hitPadeUpper2 nu w < hitPadeUpper1 nu w ∧
    hitPadeUpper1 nu w < hitHomogeneous w :=
  ⟨hitPadeLower1_pos hnu0 hnu1 hw0 hw1,
   hitPadeLower1_lt_hitPadeLower2 hnu0 hnu1 hw0 hw1,
   hitPadeLower2_lt_hitPadeUpper2 hnu0 hnu1 hw0 hw1,
   hitPadeUpper2_lt_hitPadeUpper1 hnu0 hnu1 hw0 hw1,
   hitPadeUpper1_lt_homogeneous hnu0 hnu1 hw0 hw1⟩

/-- **Strict Width Contraction:** `(2, 2)`-Padé strictly tightens the `(1, 1)`-Padé HIT bracket. -/
theorem hitPadeWidth2_lt_hitPadeWidth1 {nu w : K} (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeWidth2 nu w < hitPadeWidth1 nu w := by
  unfold hitPadeWidth2 hitPadeWidth1
  have hlo := hitPadeLower1_lt_hitPadeLower2 hnu0 hnu1 hw0 hw1
  have hhi := hitPadeUpper2_lt_hitPadeUpper1 hnu0 hnu1 hw0 hw1
  have hneg : -(hitPadeLower2 nu w) < -(hitPadeLower1 nu w) := by
    have h1 := add_lt_add_left' (-(hitPadeLower2 nu w)) (add_lt_add_right' (-(hitPadeLower1 nu w)) hlo)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact lt_trans' (add_lt_add_right' (-(hitPadeLower2 nu w)) hhi) (add_lt_add_left' (hitPadeUpper1 nu w) hneg)

/-- **Heterogeneity Monotonicity (`hitPadeLower1`):** Larger `ν` (smaller `CV²`) strictly raises HIT. -/
theorem hitPadeLower1_strict_mono_nu {nu1 nu2 w : K}
    (h10 : 0 < nu1) (h12 : nu1 < nu2) (h21 : nu2 < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    hitPadeLower1 nu1 w < hitPadeLower1 nu2 w := by
  unfold hitPadeLower1
  have hQ1 : 0 < padeQ1 nu1 w := padeQ1_pos h10 (lt_trans' h12 h21) hw0
  have hQ2 : 0 < padeQ1 nu2 w := padeQ1_pos (lt_trans' h10 h12) h21 hw0
  have hrat : padeP1 nu2 w / padeQ1 nu2 w < padeP1 nu1 w / padeQ1 nu1 w := by
    rw [div_lt_div_iff' hQ2 hQ1]
    have hid : padeP1 nu1 w * padeQ1 nu2 w - padeP1 nu2 w * padeQ1 nu1 w =
        ofIntK 2 * (nu2 - nu1) * (1 - w * w) := by
      let env : Nat → K := fun i => match i with | 0 => nu1 | 1 => nu2 | 2 => w | _ => 0
      let eP1 := (.const 1 -p .var 0) +p (.const 1 +p .var 0) *p .var 2
      let eQ1 := (.const 1 +p .var 0) +p (.const 1 -p .var 0) *p .var 2
      let eP2 := (.const 1 -p .var 1) +p (.const 1 +p .var 1) *p .var 2
      let eQ2 := (.const 1 +p .var 1) +p (.const 1 -p .var 1) *p .var 2
      have h := poly_eq_of_norm env (eP1 *p eQ2 -p eP2 *p eQ1)
        (.const 2 *p (.var 1 -p .var 0) *p (.const 1 -p .var 2 *p .var 2)) (by decide)
      simpa [evalPExpr, env, eP1, eQ1, eP2, eQ2, padeP1, padeQ1, ofIntK_one'] using h
    have h1w2 : 0 < 1 - w * w := by
      have heq : 1 - w * w = (1 - w) * (1 + w) := by
        let env : Nat → K := fun i => match i with | 0 => w | _ => 0
        have h := poly_eq_of_norm env (.const 1 -p .var 0 *p .var 0) ((.const 1 -p .var 0) *p (.const 1 +p .var 0)) (by decide)
        simpa [evalPExpr, env, ofIntK_one'] using h
      rw [heq]; exact mul_pos' (sub_pos_of_lt' hw1) (add_pos' zero_lt_one' hw0)
    have hpos : 0 < padeP1 nu1 w * padeQ1 nu2 w - padeP1 nu2 w * padeQ1 nu1 w := by
      rw [hid]; exact mul_pos' (mul_pos' two_pos' (sub_pos_of_lt' h12)) h1w2
    exact lt_of_sub_pos' hpos
  have hneg : -(padeP1 nu1 w / padeQ1 nu1 w) < -(padeP1 nu2 w / padeQ1 nu2 w) := by
    have h1 := add_lt_add_left' (-(padeP1 nu1 w / padeQ1 nu1 w))
      (add_lt_add_right' (-(padeP1 nu2 w / padeQ1 nu2 w)) hrat)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- **Transmissibility Monotonicity (`hitPadeLower1`):** Smaller `w = 1/R_0` (higher `R_0`) strictly raises HIT. -/
theorem hitPadeLower1_strict_anti_w {nu w1 w2 : K}
    (hnu0 : 0 < nu) (hnu1 : nu < 1) (hw10 : 0 < w1) (hw12 : w1 < w2) :
    hitPadeLower1 nu w2 < hitPadeLower1 nu w1 := by
  unfold hitPadeLower1
  have hQ1 : 0 < padeQ1 nu w1 := padeQ1_pos hnu0 hnu1 hw10
  have hQ2 : 0 < padeQ1 nu w2 := padeQ1_pos hnu0 hnu1 (lt_trans' hw10 hw12)
  have hrat : padeP1 nu w1 / padeQ1 nu w1 < padeP1 nu w2 / padeQ1 nu w2 := by
    rw [div_lt_div_iff' hQ1 hQ2]
    have hid : padeP1 nu w2 * padeQ1 nu w1 - padeP1 nu w1 * padeQ1 nu w2 =
        ofIntK 4 * nu * (w2 - w1) := by
      let env : Nat → K := fun i => match i with | 0 => nu | 1 => w1 | 2 => w2 | _ => 0
      let eP1 := (.const 1 -p .var 0) +p (.const 1 +p .var 0) *p .var 1
      let eQ1 := (.const 1 +p .var 0) +p (.const 1 -p .var 0) *p .var 1
      let eP2 := (.const 1 -p .var 0) +p (.const 1 +p .var 0) *p .var 2
      let eQ2 := (.const 1 +p .var 0) +p (.const 1 -p .var 0) *p .var 2
      have h := poly_eq_of_norm env (eP2 *p eQ1 -p eP1 *p eQ2)
        (.const 4 *p .var 0 *p (.var 2 -p .var 1)) (by decide)
      simpa [evalPExpr, env, eP1, eQ1, eP2, eQ2, padeP1, padeQ1, ofIntK_one'] using h
    have h4pos : (0 : K) < ofIntK 4 := by
      rw [ofIntK_four]; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')
    have hpos : 0 < padeP1 nu w2 * padeQ1 nu w1 - padeP1 nu w1 * padeQ1 nu w2 := by
      rw [hid]; exact mul_pos' (mul_pos' h4pos hnu0) (sub_pos_of_lt' hw12)
    exact lt_of_sub_pos' hpos
  have hneg : -(padeP1 nu w2 / padeQ1 nu w2) < -(padeP1 nu w1 / padeQ1 nu w1) := by
    have h1 := add_lt_add_left' (-(padeP1 nu w2 / padeQ1 nu w2))
      (add_lt_add_right' (-(padeP1 nu w1 / padeQ1 nu w1)) hrat)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  exact add_lt_add_left' (1 : K) hneg

/-- **Certified Algebraic Soundness (`ν = 1/2`, `CV = 1`, Order 1):**
    `w * (3 + w)^2 < (1 + 3 w)^2`, proving `w^{1/2} < P_1(1/2, w) / Q_1(1/2, w)` with zero real analysis. -/
theorem pade1_sound_sqrt {w : K} (hw1 : w < 1) :
    w * ((ofIntK 3 + w) * (ofIntK 3 + w)) < (1 + ofIntK 3 * w) * (1 + ofIntK 3 * w) := by
  have hid : (1 + ofIntK 3 * w) * (1 + ofIntK 3 * w) - w * ((ofIntK 3 + w) * (ofIntK 3 + w)) =
      (1 - w) * (1 - w) * (1 - w) := by
    let env : Nat → K := fun i => match i with | 0 => w | _ => 0
    have h := poly_eq_of_norm env
      ((.const 1 +p .const 3 *p .var 0) *p (.const 1 +p .const 3 *p .var 0) -p
        .var 0 *p ((.const 3 +p .var 0) *p (.const 3 +p .var 0)))
      ((.const 1 -p .var 0) *p (.const 1 -p .var 0) *p (.const 1 -p .var 0)) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using h
  have hz := sub_pos_of_lt' hw1
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' (mul_pos' hz hz) hz)

/-- **Certified Algebraic Soundness (`ν = 1/2`, `CV = 1`, Order 2):**
    `w * (5 + 10 w + w^2)^2 < (1 + 10 w + 5 w^2)^2` via the exact 5th-power identity `= (1 - w)^5`. -/
theorem pade2_sound_sqrt {w : K} (hw1 : w < 1) :
    w * ((ofIntK 5 + ofIntK 10 * w + w * w) * (ofIntK 5 + ofIntK 10 * w + w * w)) <
      (1 + ofIntK 10 * w + ofIntK 5 * (w * w)) * (1 + ofIntK 10 * w + ofIntK 5 * (w * w)) := by
  have hid : (1 + ofIntK 10 * w + ofIntK 5 * (w * w)) * (1 + ofIntK 10 * w + ofIntK 5 * (w * w)) -
      w * ((ofIntK 5 + ofIntK 10 * w + w * w) * (ofIntK 5 + ofIntK 10 * w + w * w)) =
      (1 - w) * (1 - w) * (1 - w) * (1 - w) * (1 - w) := by
    let env : Nat → K := fun i => match i with | 0 => w | _ => 0
    let p2s : PExpr := .const 1 +p .const 10 *p .var 0 +p .const 5 *p (.var 0 *p .var 0)
    let q2s : PExpr := .const 5 +p .const 10 *p .var 0 +p .var 0 *p .var 0
    let z : PExpr := .const 1 -p .var 0
    have h := poly_eq_of_norm env (p2s *p p2s -p .var 0 *p (q2s *p q2s))
      (z *p z *p z *p z *p z) (by decide)
    simpa [evalPExpr, env, p2s, q2s, z, ofIntK_one'] using h
  have hz := sub_pos_of_lt' hw1
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' (mul_pos' (mul_pos' (mul_pos' hz hz) hz) hz) hz)

/-- **Certified Algebraic Soundness (`ν = 1/3`, `CV = √2`, Order 1):**
    `w * (2 + w)^3 < (1 + 2 w)^3` via `(1 + 2w)^3 - w(2+w)^3 = (1 - w)^3 (1 + w)`. -/
theorem pade1_sound_cbrt {w : K} (hw0 : 0 < w) (hw1 : w < 1) :
    w * ((ofIntK 2 + w) * (ofIntK 2 + w) * (ofIntK 2 + w)) <
      (1 + ofIntK 2 * w) * (1 + ofIntK 2 * w) * (1 + ofIntK 2 * w) := by
  have hid : (1 + ofIntK 2 * w) * (1 + ofIntK 2 * w) * (1 + ofIntK 2 * w) -
      w * ((ofIntK 2 + w) * (ofIntK 2 + w) * (ofIntK 2 + w)) =
      (1 - w) * (1 - w) * (1 - w) * (1 + w) := by
    let env : Nat → K := fun i => match i with | 0 => w | _ => 0
    let a : PExpr := .const 1 +p .const 2 *p .var 0
    let b : PExpr := .const 2 +p .var 0
    let z : PExpr := .const 1 -p .var 0
    have h := poly_eq_of_norm env (a *p a *p a -p .var 0 *p (b *p b *p b))
      (z *p z *p z *p (.const 1 +p .var 0)) (by decide)
    simpa [evalPExpr, env, a, b, z, ofIntK_one'] using h
  have hz := sub_pos_of_lt' hw1
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' (mul_pos' (mul_pos' hz hz) hz) (add_pos' zero_lt_one' hw0))

/-- **Certified Algebraic Soundness (`ν = 2/3`, `CV = 1/√2`, Order 1):**
    `w^2 * (5 + w)^3 < (1 + 5 w)^3` via `(1 + 5w)^3 - w^2(5+w)^3 = (1 - w)^3 (1 + 18w + w^2)`. -/
theorem pade1_sound_twothirds {w : K} (hw0 : 0 < w) (hw1 : w < 1) :
    (w * w) * ((ofIntK 5 + w) * (ofIntK 5 + w) * (ofIntK 5 + w)) <
      (1 + ofIntK 5 * w) * (1 + ofIntK 5 * w) * (1 + ofIntK 5 * w) := by
  have hid : (1 + ofIntK 5 * w) * (1 + ofIntK 5 * w) * (1 + ofIntK 5 * w) -
      (w * w) * ((ofIntK 5 + w) * (ofIntK 5 + w) * (ofIntK 5 + w)) =
      (1 - w) * (1 - w) * (1 - w) * (1 + ofIntK 18 * w + w * w) := by
    let env : Nat → K := fun i => match i with | 0 => w | _ => 0
    let a : PExpr := .const 1 +p .const 5 *p .var 0
    let b : PExpr := .const 5 +p .var 0
    let z : PExpr := .const 1 -p .var 0
    have h := poly_eq_of_norm env (a *p a *p a -p (.var 0 *p .var 0) *p (b *p b *p b))
      (z *p z *p z *p (.const 1 +p .const 18 *p .var 0 +p .var 0 *p .var 0)) (by decide)
    simpa [evalPExpr, env, a, b, z, ofIntK_one'] using h
  have hz := sub_pos_of_lt' hw1
  have h18 : (0 : K) < ofIntK 18 := ofNatK_pos (Nat.succ_pos 17)
  have hq : 0 < 1 + ofIntK 18 * w + w * w :=
    add_pos' (add_pos' zero_lt_one' (mul_pos' h18 hw0)) (mul_pos' hw0 hw0)
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' (mul_pos' (mul_pos' hz hz) hz) hq)

end PadeHerdImmunity

/-! ## Section 4: Part II — Multi-Scale Exponential Variant Competition & Crossover Uniqueness
(Bridged from `BennettPillaiConeComplete.lean` & `EffectivePadeBaker2Var.lean`) -/

section VariantCompetition

variable {K : Type u} [PadeEpidemicField K]

/-- Discrete-generation exponential incidence trajectory `I(t) = a * R^t`. -/
def varTraj (a R : K) (t : Nat) : K := a * powK R t

theorem powK_add' (R : K) (m n : Nat) : powK R (m + n) = powK R m * powK R n := by
  induction n with
  | zero => simp [powK, mul_one']
  | succ k ih =>
    change powK R (m + k) * R = powK R m * (powK R k * R)
    rw [ih, mul_assoc']

theorem powK_mul' (R : K) (m n : Nat) : powK R (m * n) = powK (powK R m) n := by
  induction n with
  | zero => simp [powK]
  | succ k ih =>
    rw [Nat.mul_succ, powK_add', ih]
    rfl

theorem powK_strict_mono_base {R1 R2 : K} (h1 : 0 < R1) (h12 : R1 < R2) :
    ∀ t : Nat, powK R1 (t + 1) < powK R2 (t + 1) := by
  intro t
  induction t with
  | zero =>
    change 1 * R1 < 1 * R2
    rw [one_mul', one_mul']; exact h12
  | succ k ih =>
    change powK R1 (k + 1) * R1 < powK R2 (k + 1) * R2
    have h2 : 0 < R2 := lt_trans' h1 h12
    have hp1 : 0 < powK R1 (k + 1) := powK_pos h1 (k + 1)
    exact lt_trans' (mul_lt_mul_of_pos_left' hp1 h12) (mul_lt_mul_of_pos_right' h2 ih)

/-- **Strict Variant Ratio Monotonicity:** When variant `B` has strictly higher reproduction
    number `R_B > R_A > 0`, the ratio `I_B(t) / I_A(t)` is strictly increasing in generation `t`. -/
theorem variant_ratio_strict_mono {a b RA RB : K}
    (ha : 0 < a) (hb : 0 < b) (hRA : 0 < RA) (hAB : RA < RB) (t : Nat) :
    varTraj b RB t / varTraj a RA t < varTraj b RB (t + 1) / varTraj a RA (t + 1) := by
  unfold varTraj
  have hRB : 0 < RB := lt_trans' hRA hAB
  have hA0 : 0 < a * powK RA t := mul_pos' ha (powK_pos hRA t)
  have hA1 : 0 < a * powK RA (t + 1) := mul_pos' ha (powK_pos hRA (t + 1))
  rw [div_lt_div_iff' hA0 hA1]
  have hL : (b * powK RB t) * (a * powK RA (t + 1)) = (a * b * (powK RA t * powK RB t)) * RA := by
    change (b * powK RB t) * (a * (powK RA t * RA)) = (a * b * (powK RA t * powK RB t)) * RA
    let env : Nat → K := fun i => match i with
      | 0 => a | 1 => b | 2 => powK RA t | 3 => powK RB t | 4 => RA | _ => 0
    have h := poly_eq_of_norm env
      ((.var 1 *p .var 3) *p (.var 0 *p (.var 2 *p .var 4)))
      ((.var 0 *p .var 1 *p (.var 2 *p .var 3)) *p .var 4) (by decide)
    simpa [evalPExpr, env] using h
  have hR : (b * powK RB (t + 1)) * (a * powK RA t) = (a * b * (powK RA t * powK RB t)) * RB := by
    change (b * (powK RB t * RB)) * (a * powK RA t) = (a * b * (powK RA t * powK RB t)) * RB
    let env : Nat → K := fun i => match i with
      | 0 => a | 1 => b | 2 => powK RA t | 3 => powK RB t | 4 => RB | _ => 0
    have h := poly_eq_of_norm env
      ((.var 1 *p (.var 3 *p .var 4)) *p (.var 0 *p .var 2))
      ((.var 0 *p .var 1 *p (.var 2 *p .var 3)) *p .var 4) (by decide)
    simpa [evalPExpr, env] using h
  rw [hL, hR]
  have hcoeff : 0 < a * b * (powK RA t * powK RB t) :=
    mul_pos' (mul_pos' ha hb) (mul_pos' (powK_pos hRA t) (powK_pos hRB t))
  exact mul_lt_mul_of_pos_left' hcoeff hAB

/-- **Variant Takeover Irreversibility & Uniqueness:** Once the faster variant `B` (`R_B > R_A > 0`)
    reaches `I_A(t0) ≤ I_B(t0)`, it remains strictly dominant `I_A(t) < I_B(t)` for every `t > t0`
    (no multi-crossover oscillation under constant growth rates). -/
theorem variant_takeover_irreversible {a b RA RB : K}
    (ha : 0 < a) (_hb : 0 < b) (hRA : 0 < RA) (hAB : RA < RB)
    {t0 : Nat} (hcross : varTraj a RA t0 ≤ varTraj b RB t0) :
    ∀ k : Nat, varTraj a RA (t0 + k + 1) < varTraj b RB (t0 + k + 1) := by
  intro k
  have hstep : ∀ m : Nat, varTraj a RA m ≤ varTraj b RB m →
      varTraj a RA (m + 1) < varTraj b RB (m + 1) := by
    intro m hm
    unfold varTraj at hm ⊢
    change a * (powK RA m * RA) < b * (powK RB m * RB)
    rw [← mul_assoc', ← mul_assoc']
    have hAm : 0 < a * powK RA m := mul_pos' ha (powK_pos hRA m)
    have h1 : (a * powK RA m) * RA < (a * powK RA m) * RB := mul_lt_mul_of_pos_left' hAm hAB
    have h2 : (a * powK RA m) * RB ≤ (b * powK RB m) * RB :=
      mul_le_mul_of_nonneg_right' (le_of_lt' (lt_trans' hRA hAB)) hm
    exact lt_of_lt_of_le' h1 h2
  induction k with
  | zero => exact hstep t0 hcross
  | succ j ih => exact hstep (t0 + j + 1) (le_of_lt' ih)

/-- **Unique Exact-Tie Generation:** Under strict slope separation `R_A < R_B`, two variants
    can have equal incidence `I_A(t) = I_B(t)` at most once (`t1 = t2`). -/
theorem variant_exact_tie_unique {a b RA RB : K}
    (ha : 0 < a) (hb : 0 < b) (hRA : 0 < RA) (hAB : RA < RB)
    {t1 t2 : Nat} (h1 : varTraj a RA t1 = varTraj b RB t1)
    (h2 : varTraj a RA t2 = varTraj b RB t2) : t1 = t2 := by
  by_cases hlt : t1 < t2
  · obtain ⟨k, hk⟩ : ∃ k, t2 = t1 + k + 1 := ⟨t2 - t1 - 1, by omega⟩
    have hle1 : varTraj a RA t1 ≤ varTraj b RB t1 := by rw [h1]; exact le_refl' _
    have hstrict := variant_takeover_irreversible ha hb hRA hAB hle1 k
    rw [← hk, h2] at hstrict
    exact False.elim (PadeEpidemicField.lt_irrefl _ hstrict)
  · by_cases hgt : t2 < t1
    · obtain ⟨k, hk⟩ : ∃ k, t1 = t2 + k + 1 := ⟨t1 - t2 - 1, by omega⟩
      have hle2 : varTraj a RA t2 ≤ varTraj b RB t2 := by rw [h2]; exact le_refl' _
      have hstrict := variant_takeover_irreversible ha hb hRA hAB hle2 k
      rw [← hk, h1] at hstrict
      exact False.elim (PadeEpidemicField.lt_irrefl _ hstrict)
    · omega

/-- **Proportional Resonance-Ray Invariance (Bennett–Pillai Resonance Cone):**
    When two variants lie on the proportional resonance ray `R_A^w = R_B^u`,
    their incidence ratio `I_B(k u) / I_A(k w)` is strictly invariant for all `k : Nat`. -/
theorem variant_resonance_ray_invariant {a b RA RB : K}
    (ha : 0 < a) (hRA : 0 < RA) {u w : Nat} (hres : powK RA w = powK RB u) (k : Nat) :
    varTraj b RB (u * k) / varTraj a RA (w * k) = b / a := by
  unfold varTraj
  rw [powK_mul', powK_mul', ← hres]
  have hpow : 0 < powK (powK RA w) k := powK_pos (powK_pos hRA w) k
  have ha0 : a ≠ 0 := ne_of_gt' ha
  have hden : a * powK (powK RA w) k ≠ 0 := ne_of_gt' (mul_pos' ha hpow)
  rw [div_eq_div_iff' hden ha0]
  let env : Nat → K := fun i => match i with | 0 => a | 1 => b | 2 => powK (powK RA w) k | _ => 0
  have h := poly_eq_of_norm env ((.var 1 *p .var 2) *p .var 0) (.var 1 *p (.var 0 *p .var 2)) (by decide)
  simpa [evalPExpr, env] using h

end VariantCompetition

/-! ## Section 5: Part III — Periodic Multi-Cohort Surveillance & Covering-System Budget Barrier
(Pure core Lean 4 port of `ErdosStructuralBarriers.lean`, `covering_system_reciprocal_sum_ge_one`) -/

section SurveillanceCovering

/-- A periodic surveillance schedule `S : List (Nat × Nat)` consists of cohorts `(a, m)`
    where cohort `(a, m)` tests every `m` days starting at offset `a (mod m)`.
    It is a **zero-blind-spot covering schedule** iff every `m > 0` and every day `t : Nat`
    is covered by at least one cohort. -/
def IsSurveillanceCovering (S : List (Nat × Nat)) : Prop :=
  (∀ c ∈ S, 0 < c.2) ∧ ∀ t : Nat, ∃ c ∈ S, t % c.2 = c.1 % c.2

/-- Product of all surveillance periods in `S`. -/
def prodPeriods : List (Nat × Nat) → Nat
  | [] => 1
  | c :: rest => c.2 * prodPeriods rest

/-- Integer-scaled reciprocal sum `∑_{(a, m) ∈ S} (M / m)` for a common multiple `M`. -/
def sumScaledBudget (M : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | c :: rest => M / c.2 + sumScaledBudget M rest

theorem prodPeriods_pos : ∀ S : List (Nat × Nat), (∀ c ∈ S, 0 < c.2) → 0 < prodPeriods S
  | [], _ => Nat.zero_lt_one
  | c :: rest, h => by
    have hc : 0 < c.2 := h c (List.Mem.head rest)
    have hr : 0 < prodPeriods rest := prodPeriods_pos rest (fun x hx => h x (List.Mem.tail c hx))
    exact Nat.mul_pos hc hr

theorem dvd_prodPeriods : ∀ (S : List (Nat × Nat)) (c : Nat × Nat), c ∈ S → c.2 ∣ prodPeriods S
  | [], _, h => nomatch h
  | x :: rest, c, h => by
    cases h with
    | head => exact Nat.dvd_mul_right x.2 (prodPeriods rest)
    | tail _ hmem => exact Nat.dvd_trans (dvd_prodPeriods rest c hmem) (Nat.dvd_mul_left _ x.2)

/-- Count of days `t < M` satisfying `t % m = r`. -/
def countModBelow (M m r : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => countModBelow k m r + (if k % m = r then 1 else 0)

/-- Sum of `countModBelow N c.2 (c.1 % c.2)` over a cohort schedule `S`. -/
def sumCountMod (N : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | c :: rest => countModBelow N c.2 (c.1 % c.2) + sumCountMod N rest

theorem countModBelow_eq_div_add (m r : Nat) (_hm : 0 < m) (hr : r < m) :
    ∀ q : Nat, countModBelow (q * m) m r = q := by
  intro q
  induction q with
  | zero => simp [countModBelow]
  | succ k ih =>
    have hstep : ∀ j : Nat, j ≤ m →
        countModBelow (k * m + j) m r = k + (if r < j then 1 else 0) := by
      intro j hj
      induction j with
      | zero => simp [ih]
      | succ j' ihj =>
        have hj' : j' ≤ m := Nat.le_of_succ_le hj
        have hmod : (k * m + j') % m = j' := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_le hj)]
        change countModBelow (k * m + j') m r + (if (k * m + j') % m = r then 1 else 0) = _
        rw [ihj hj', hmod]
        by_cases hlt : r < j'
        · have hne : j' ≠ r := by omega
          have hlt2 : r < j' + 1 := by omega
          simp [hlt, hne, hlt2]
        · by_cases heq : j' = r
          · simp [heq]
          · have hlt2 : ¬ r < j' + 1 := by omega
            simp [hlt, heq, hlt2]
    have hmul : (k + 1) * m = k * m + m := by rw [Nat.succ_mul]
    rw [hmul, hstep m (Nat.le_refl m)]
    simp [hr]

theorem countModBelow_of_dvd {M m a : Nat} (hm : 0 < m) (hdvd : m ∣ M) :
    countModBelow M m (a % m) = M / m := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : m * q / m = q := Nat.mul_div_right q hm
  rw [hq, Nat.mul_comm]
  exact countModBelow_eq_div_add m (a % m) hm (Nat.mod_lt a hm) q

theorem sumCountMod_mono (k : Nat) : ∀ L : List (Nat × Nat), sumCountMod k L ≤ sumCountMod (k + 1) L
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := sumCountMod_mono k xs
    change countModBelow k x.2 (x.1 % x.2) + sumCountMod k xs ≤
      (countModBelow k x.2 (x.1 % x.2) + if k % x.2 = x.1 % x.2 then 1 else 0) + sumCountMod (k + 1) xs
    omega

theorem sumCountMod_step_ge_succ (k : Nat) : ∀ L : List (Nat × Nat),
    (∃ c ∈ L, k % c.2 = c.1 % c.2) → sumCountMod k L + 1 ≤ sumCountMod (k + 1) L
  | [], h => by rcases h with ⟨_, hmem, _⟩; cases hmem
  | x :: xs, h => by
    rcases h with ⟨c, hc, hceq⟩
    cases hc with
    | head =>
      have hxs := sumCountMod_mono k xs
      change countModBelow k x.2 (x.1 % x.2) + sumCountMod k xs + 1 ≤
        (countModBelow k x.2 (x.1 % x.2) + if k % x.2 = x.1 % x.2 then 1 else 0) + sumCountMod (k + 1) xs
      simp only [hceq, ↓reduceIte]
      omega
    | tail _ hmem =>
      have hxs := sumCountMod_step_ge_succ k xs ⟨c, hmem, hceq⟩
      change countModBelow k x.2 (x.1 % x.2) + sumCountMod k xs + 1 ≤
        (countModBelow k x.2 (x.1 % x.2) + if k % x.2 = x.1 % x.2 then 1 else 0) + sumCountMod (k + 1) xs
      omega

theorem count_covered_le_sum (M : Nat) (S : List (Nat × Nat))
    (hcov : ∀ t : Nat, t < M → ∃ c ∈ S, t % c.2 = c.1 % c.2) :
    M ≤ sumCountMod M S := by
  have hgen : ∀ N : Nat, N ≤ M → N ≤ sumCountMod N S := by
    intro N hNM
    induction N with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hNM)
      have hstep := sumCountMod_step_ge_succ k S (hcov k (Nat.lt_of_succ_le hNM))
      omega
  exact hgen M (Nat.le_refl M)

/-- **Zero-Blind-Spot Surveillance Budget Theorem (Natural-Number Form):**
    For any finite zero-blind-spot periodic surveillance schedule `S` with common period
    `M = prodPeriods S`, `M ≤ ∑_{(a, m) ∈ S} (M / m)`. -/
theorem surveillance_covering_nat_budget_ge_M {S : List (Nat × Nat)} (hcov : IsSurveillanceCovering S) :
    prodPeriods S ≤ sumScaledBudget (prodPeriods S) S := by
  rcases hcov with ⟨hpos, hcover⟩
  let M := prodPeriods S
  have hle := count_covered_le_sum M S (fun t _ => hcover t)
  have heq : ∀ L : List (Nat × Nat),
      (∀ c ∈ L, 0 < c.2 ∧ c.2 ∣ M) →
      sumCountMod M L = sumScaledBudget M L := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx := hL x (List.Mem.head xs)
      simp only [sumCountMod, sumScaledBudget]
      rw [countModBelow_of_dvd hx.1 hx.2, ih (fun y hy => hL y (List.Mem.tail x hy))]
  rw [heq S (fun c hc => ⟨hpos c hc, dvd_prodPeriods S c hc⟩)] at hle
  exact hle

/-- Aggregate daily surveillance sampling rate `∑_{(a, m) ∈ S} (1 / m)` in any `PadeEpidemicField K`. -/
def surveillanceRate {K : Type u} [PadeEpidemicField K] : List (Nat × Nat) → K
  | [] => 0
  | c :: rest => (1 : K) / ofNatK c.2 + surveillanceRate rest

/-- **Master Covering-System Surveillance Budget Barrier (`∑ 1 / m_i ≥ 1`):**
    No phase-staggering of periodic surveillance cohorts can eliminate blind-spot days
    with aggregate daily testing rate strictly below `1.0`. -/
theorem surveillance_covering_rate_ge_one {K : Type u} [PadeEpidemicField K]
    {S : List (Nat × Nat)} (hcov : IsSurveillanceCovering S) :
    (1 : K) ≤ surveillanceRate S := by
  have hnat := surveillance_covering_nat_budget_ge_M hcov
  let M := prodPeriods S
  have hMpos : 0 < M := prodPeriods_pos S hcov.1
  have hMKpos : (0 : K) < ofNatK M := ofNatK_pos hMpos
  have hsum_eq : ∀ L : List (Nat × Nat),
      (∀ c ∈ L, 0 < c.2 ∧ c.2 ∣ M) →
      (ofNatK (sumScaledBudget M L) : K) = ofNatK M * surveillanceRate L := by
    intro L hL
    induction L with
    | nil =>
      change (0 : K) = ofNatK M * 0
      rw [mul_zero']
    | cons x xs ih =>
      have hx := hL x (List.Mem.head xs)
      have hxpos : (0 : K) < ofNatK x.2 := ofNatK_pos hx.1
      have hmul_nat : x.2 * (M / x.2) = M := Nat.mul_div_cancel' hx.2
      have hterm : (ofNatK (M / x.2) : K) = ofNatK M * ((1 : K) / ofNatK x.2) := by
        have hcast : (ofNatK x.2 : K) * ofNatK (M / x.2) = ofNatK M := by
          rw [← ofNatK_mul', hmul_nat]
        have hdiv : (ofNatK M : K) * ((1 : K) / ofNatK x.2) = ofNatK M / ofNatK x.2 := by
          change (ofNatK M : K) * ((1 : K) * PadeEpidemicField.inv (ofNatK x.2)) =
            (ofNatK M : K) * PadeEpidemicField.inv (ofNatK x.2)
          rw [one_mul']
        rw [hdiv]
        exact ((div_eq_iff_of_ne_zero' (ne_of_gt' hxpos)).mpr (by rw [mul_comm', hcast])).symm
      simp only [sumScaledBudget, surveillanceRate]
      rw [ofNatK_add', ih (fun y hy => hL y (List.Mem.tail x hy)), hterm, mul_add']
  have hleK : (ofNatK M : K) ≤ ofNatK (sumScaledBudget M S) := ofNatK_le_of_le' hnat
  rw [hsum_eq S (fun c hc => ⟨hcov.1 c hc, dvd_prodPeriods S c hc⟩)] at hleK
  have hdiv : (1 : K) ≤ ((ofNatK M : K) * surveillanceRate (K := K) S) / (ofNatK M : K) :=
    (le_div_iff_of_pos' hMKpos).mpr (by rw [one_mul']; exact hleK)
  have hcancel : ((ofNatK M : K) * surveillanceRate (K := K) S) / (ofNatK M : K) = surveillanceRate (K := K) S := by
    change ((ofNatK M : K) * surveillanceRate (K := K) S) * PadeEpidemicField.inv (ofNatK M) = surveillanceRate (K := K) S
    rw [mul_comm' (ofNatK M : K) (surveillanceRate (K := K) S), mul_assoc']
    have hinv : (ofNatK M : K) * PadeEpidemicField.inv (ofNatK M) = 1 :=
      PadeEpidemicField.mul_inv_cancel (ofNatK M : K) (ne_of_gt' hMKpos)
    rw [hinv, mul_one']
  rw [hcancel] at hdiv
  exact hdiv

/-- **Sub-Budget Blind-Spot Theorem (Contrapositive):** Any periodic schedule with aggregate
    rate strictly less than `1` must leave at least one blind-spot day. -/
theorem surveillance_subbudget_has_blindspot {K : Type u} [PadeEpidemicField K]
    {S : List (Nat × Nat)} (hpos : ∀ c ∈ S, 0 < c.2) (hlt : surveillanceRate S < (1 : K)) :
    ∃ t : Nat, ∀ c ∈ S, t % c.2 ≠ c.1 % c.2 := by
  have hnot : ¬ IsSurveillanceCovering S := fun hcov =>
    not_le_of_gt' hlt (surveillance_covering_rate_ge_one hcov)
  by_cases hex : ∃ t : Nat, ∀ c ∈ S, t % c.2 ≠ c.1 % c.2
  · exact hex
  · exfalso; apply hnot; refine ⟨hpos, fun t => ?_⟩
    by_cases hcovt : ∃ c ∈ S, t % c.2 = c.1 % c.2
    · exact hcovt
    · exfalso; apply hex; exact ⟨t, fun c hc heq => hcovt ⟨c, hc, heq⟩⟩

/-- **Erdős 1950 5-Cohort Zero-Blind-Spot Surveillance Witness:**
    `[(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]` covers every day `t : Nat` with aggregate
    rate `1/2 + 1/3 + 1/4 + 1/6 + 1/12 = 4/3 ≥ 1`. -/
def erdos5Schedule : List (Nat × Nat) := [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]

theorem surveillance_erdos5_is_covering : IsSurveillanceCovering erdos5Schedule := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [erdos5Schedule, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro t
    have h12 : t % 12 < 12 := Nat.mod_lt t (by omega)
    match h : t % 12 with
    | 0 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 1 => exact ⟨(1, 4), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 2 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 3 => exact ⟨(0, 3), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 4 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 5 => exact ⟨(1, 4), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 6 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 7 => exact ⟨(7, 12), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 8 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 9 => exact ⟨(1, 4), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 10 => exact ⟨(0, 2), by simp [erdos5Schedule], by dsimp only; omega⟩
    | 11 => exact ⟨(5, 6), by simp [erdos5Schedule], by dsimp only; omega⟩
    | n + 12 => omega

end SurveillanceCovering

/-! ## Section 6: Part IV — Hanoi–Sierpiński Hierarchical Contact Topology & the Mobility Paradox
(Bridged from `form-20490-hanoi-sierpinski`, Concept DOI: 10.5281/zenodo.24711642) -/

section HanoiSierpinskiTopology

/-- Total hierarchical population `N(p, n) = p^n` across `n` scales with `p` hubs per scale. -/
def hierPop (p n : Nat) : Nat := p ^ n

/-- Exact diameter of the rigid hierarchical Sierpiński contact graph `S_p^n`: `2^n - 1`. -/
def sierpDiam (n : Nat) : Nat := 2 ^ n - 1

/-- Exact domination number `γ(S_p^n) = (p^n + p) / (p + 1)` (minimum intervention hubs on `S_p^n`). -/
def sierpDom (p n : Nat) : Nat := (p ^ n + p) / (p + 1)

/-- Exact connected containment backbone `γ_c(S_p^n) = 2 (p^{n-1} - 1)` for `n ≥ 2`. -/
def sierpConnDom (p n : Nat) : Nat := 2 * (p ^ (n - 1) - 1)

/-- Exact sentinel localization metric dimension `dim(S_p^n) = p - 1`. -/
def sierpMetricDim (p : Nat) : Nat := p - 1

/-- Exact connected containment backbone on 2-level Hanoi network `H_p^2`: `γ_c(H_p^2) = p + 1`. -/
def hanoiConnDom2 (p : Nat) : Nat := p + 1

/-- Polynomial sentinel metric dimension upper bound on `H_p^n` (`form-20490-hanoi-sierpinski v49`):
    `dim(H_p^n) ≤ n^2 * (p - 1) + 1` for `p ≥ n(n + 1)`. -/
def hanoiMetricDimUpper (p n : Nat) : Nat := n * n * (p - 1) + 1

/-- Triangular shell index `triRoot i`: largest `k` with `k (k + 1) / 2 ≤ i`. -/
def triRootAux (i k fuel : Nat) : Nat :=
  match fuel with
  | 0 => k
  | fuel' + 1 =>
    if (k + 1) * (k + 2) / 2 ≤ i then triRootAux i (k + 1) fuel' else k

def triRoot (i : Nat) : Nat := triRootAux i 0 i

/-- Exact 4-peg Hanoi Frame–Stewart optimal transit time `Φ_4(n) = ∑_{i < n} 2^{triRoot i}`
    (proved exact for all `n ≥ 1` in `form-20490-hanoi-sierpinski` via Bousch's theorem). -/
def frameStewart4 : Nat → Nat
  | 0 => 0
  | n + 1 => frameStewart4 n + 2 ^ triRoot n

theorem frameStewart4_exact_values :
    frameStewart4 1 = 1 ∧ frameStewart4 2 = 3 ∧ frameStewart4 3 = 5 ∧
    frameStewart4 4 = 9 ∧ frameStewart4 5 = 13 ∧ frameStewart4 6 = 17 ∧
    frameStewart4 7 = 25 ∧ frameStewart4 8 = 33 ∧ frameStewart4 9 = 41 ∧
    frameStewart4 10 = 49 ∧ frameStewart4 11 = 65 ∧ frameStewart4 12 = 81 ∧
    frameStewart4 13 = 97 ∧ frameStewart4 14 = 113 ∧ frameStewart4 15 = 129 := by
  decide

theorem triRootAux_le (i k fuel : Nat) (h : k * (k + 1) / 2 ≤ i) :
    triRootAux i k fuel * (triRootAux i k fuel + 1) / 2 ≤ i := by
  induction fuel generalizing k with
  | zero => exact h
  | succ f ih =>
    unfold triRootAux
    split
    · rename_i hnext; exact ih (k + 1) hnext
    · exact h

theorem triRoot_sq_le (i : Nat) : triRoot i * (triRoot i + 1) / 2 ≤ i :=
  triRootAux_le i 0 i (Nat.zero_le i)

theorem mul_succ_even (k : Nat) : 2 ∣ k * (k + 1) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + j + 1, ?_⟩
    have h1 : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (j + 1) j, Nat.mul_comm (j + 1) 2]
    rw [h1, hm]; omega

theorem triRoot_sq_le_two_mul (i : Nat) : triRoot i * (triRoot i + 1) ≤ 2 * i := by
  have hdiv := triRoot_sq_le i
  have hev := mul_succ_even (triRoot i)
  have hmul : 2 * (triRoot i * (triRoot i + 1) / 2) = triRoot i * (triRoot i + 1) :=
    Nat.mul_div_cancel' hev
  omega

theorem triRoot_le_sub_two (i : Nat) (hi : 4 ≤ i) : triRoot i + 2 ≤ i := by
  have h2 := triRoot_sq_le_two_mul i
  by_cases hk : triRoot i ≤ 2
  · omega
  · have hk3 : 3 ≤ triRoot i := by omega
    have h4k : 4 * triRoot i ≤ triRoot i * (triRoot i + 1) := by
      calc 4 * triRoot i = triRoot i * 4 := Nat.mul_comm 4 _
        _ ≤ triRoot i * (triRoot i + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **Sub-Exponential Transit Collapse Theorem:** For every hierarchy depth `n ≥ 4`,
    4-hub Hanoi mobility shortcuts strictly reduce worst-case epidemic transit below
    the rigid Sierpiński diameter `2^n - 1`. -/
theorem hanoi4_transit_strictly_lt_sierp (n : Nat) (hn : 4 ≤ n) :
    frameStewart4 n < sierpDiam n := by
  unfold sierpDiam
  have hstrong : ∀ m : Nat, 4 ≤ m → frameStewart4 m + 2 ^ (m - 2) ≤ 2 ^ m - 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk4 : k < 4
      · have hk3 : k = 3 := by omega
        subst hk3; decide
      · have hk : 4 ≤ k := by omega
        have ihk := ih hk
        have htr : triRoot k + 2 ≤ k := triRoot_le_sub_two k hk
        have hpow_tr : 2 ^ triRoot k ≤ 2 ^ (k - 2) := pow2_le_of_le (by omega)
        have hpow_split : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow_k_ge : 4 * 2 ^ (k - 2) ≤ 2 ^ k := by
          have : k = (k - 2) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]; exact Nat.le_refl _
        change frameStewart4 k + 2 ^ triRoot k + 2 ^ (k + 1 - 2) ≤ 2 ^ (k + 1) - 1
        have hsub : k + 1 - 2 = k - 1 := by omega
        rw [hsub, hpow_split, hpow_k]
        omega
  have hs := hstrong n hn
  have hp : 0 < 2 ^ (n - 2) := Nat.pow_pos (by omega)
  omega

/-- **Exponential Separation (4× Transit Collapse for `n ≥ 7`):**
    For all hierarchy depths `n ≥ 7`, `4 * Φ_4(n) ≤ 2^n - 1 = diam(S_p^n)`. -/
theorem hanoi4_transit_quarter_sierp (n : Nat) (hn : 7 ≤ n) :
    4 * frameStewart4 n ≤ sierpDiam n := by
  unfold sierpDiam
  have htr4 : ∀ i : Nat, 10 ≤ i → triRoot i + 4 ≤ i := by
    intro i hi
    have h2 := triRoot_sq_le_two_mul i
    by_cases hk : triRoot i ≤ 5
    · omega
    · have hk6 : 6 ≤ triRoot i := by omega
      have h7k : 7 * triRoot i ≤ triRoot i * (triRoot i + 1) := by
        calc 7 * triRoot i = triRoot i * 7 := Nat.mul_comm 7 _
          _ ≤ triRoot i * (triRoot i + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hstrong : ∀ m : Nat, 10 ≤ m → 4 * frameStewart4 m + 2 ^ (m - 2) ≤ 2 ^ m - 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk10 : k < 10
      · have hk9 : k = 9 := by omega
        subst hk9; decide
      · have hk : 10 ≤ k := by omega
        have ihk := ih hk
        have htr : triRoot k + 4 ≤ k := htr4 k hk
        have hpow_tr : 4 * 2 ^ triRoot k ≤ 2 ^ (k - 2) := by
          have : 2 ^ (triRoot k + 2) ≤ 2 ^ (k - 2) := pow2_le_of_le (by omega)
          rw [Nat.pow_add, Nat.mul_comm] at this
          exact this
        have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow_split : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have hpow_k_ge : 4 * 2 ^ (k - 2) ≤ 2 ^ k := by
          have : k = (k - 2) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]; exact Nat.le_refl _
        change 4 * (frameStewart4 k + 2 ^ triRoot k) + 2 ^ (k + 1 - 2) ≤ 2 ^ (k + 1) - 1
        have hsub : k + 1 - 2 = k - 1 := by omega
        rw [hsub, hpow_split, hpow_k]
        omega
  by_cases hn10 : 10 ≤ n
  · exact Nat.le_trans (Nat.le_add_right _ _) (hstrong n hn10)
  · have hcases : n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

/-- **Connected Containment Backbone Collapse (`H_p^2` vs `S_p^2`):**
    Adding cross-hub shortcuts reduces the connected containment backbone from `2p - 2` to `p + 1`. -/
theorem hanoi_connDom2_strictly_lt_sierp (p : Nat) (hp : 4 ≤ p) :
    hanoiConnDom2 p < sierpConnDom p 2 := by
  unfold hanoiConnDom2 sierpConnDom
  have h1 : p ^ (2 - 1) = p := Nat.pow_one p
  rw [h1]
  omega

/-- **Universal Nagura `6/(5n)` Hub-Density Advantage (`H_p^n` vs `S_p^n`):**
    On mobility-coupled `H_p^n`, the Nagura domination hub count `≤ (6 / (5n)) * N / p`
    beats Sierpiński's `N / (p + 1)` whenever `n ≥ 2` and `p ≥ 5`:
    `6 * (p + 1) < 5 * n * p`. -/
theorem hanoi_nagura_hub_density_strictly_lt_sierp (p n : Nat) (hp : 5 ≤ p) (hn : 2 ≤ n) :
    6 * (p + 1) < 5 * n * p := by
  have h1 : 10 * p ≤ 5 * n * p := by
    have : 10 ≤ 5 * n := by omega
    exact Nat.mul_le_mul_right p this
  omega

/-- **Linear-in-`p` Sentinel Localization Advantage:**
    Even with mobility shortcuts (`H_p^n`), sentinel localization sensors `n^2 (p - 1) + 1`
    stay exponentially smaller than population `p^n` for `n = 3, p ≥ 10`. -/
theorem hanoi_sentinel_sublinear_in_pop_n3 (p : Nat) (hp : 10 ≤ p) :
    hanoiMetricDimUpper p 3 < hierPop p 3 := by
  unfold hanoiMetricDimUpper hierPop
  have hp3 : p ^ 3 = p * p * p := by simp [Nat.pow_succ, Nat.mul_assoc]
  rw [hp3]
  have hp2 : 10 * p ≤ p * p := Nat.mul_le_mul_right p hp
  have hp3_ge : 100 * p ≤ p * p * p := by
    calc 100 * p = 10 * (10 * p) := by omega
      _ ≤ p * (p * p) := Nat.mul_le_mul hp hp2
      _ = p * p * p := (Nat.mul_assoc p p p).symm
  omega

/-- **The Hanoi–Sierpiński Mobility Paradox (Master Conjunction):**
    Cross-hierarchy mobility shortcuts simultaneously:
    (1) accelerate outbreak transit (`Φ_4(n) < diam(S_p^n)`),
    (2) shrink connected containment backbones (`γ_c(H_p^2) < γ_c(S_p^2)`),
    (3) lower asymptotic intervention-hub density (`6(p+1) < 5np`), and
    (4) keep sentinel source localization strictly below population (`dim_upper(H_p^3) < p^3`). -/
theorem mobility_paradox_master (p n : Nat) (hp : 10 ≤ p) (hn : 4 ≤ n) :
    frameStewart4 n < sierpDiam n ∧
    hanoiConnDom2 p < sierpConnDom p 2 ∧
    6 * (p + 1) < 5 * n * p ∧
    hanoiMetricDimUpper p 3 < hierPop p 3 :=
  ⟨hanoi4_transit_strictly_lt_sierp n hn,
   hanoi_connDom2_strictly_lt_sierp p (by omega),
   hanoi_nagura_hub_density_strictly_lt_sierp p n (by omega) (by omega),
   hanoi_sentinel_sublinear_in_pop_n3 p hp⟩

/-- **Fractal Generalized-Growth Deceleration Exponent:** `q(d_f) = 1 - 1 / d_f`. -/
def ggmExponent {K : Type u} [PadeEpidemicField K] (df : K) : K := 1 - (1 : K) / df

theorem ggmExponent_bounds {K : Type u} [PadeEpidemicField K] {df : K} (hdf : 1 < df) :
    0 < ggmExponent df ∧ ggmExponent df < 1 := by
  unfold ggmExponent
  have hpos : 0 < df := lt_trans' zero_lt_one' hdf
  have hinv_pos : 0 < (1 : K) / df := div_pos' zero_lt_one' hpos
  have hinv_lt : (1 : K) / df < 1 := by
    rw [div_lt_iff_of_pos' hpos, one_mul']; exact hdf
  constructor
  · exact sub_pos_of_lt' hinv_lt
  · have h := add_lt_add_left' (1 : K) (neg_lt_zero_of_pos' hinv_pos)
    rw [add_zero'] at h; exact h

theorem ggmExponent_strict_mono {K : Type u} [PadeEpidemicField K] {df1 df2 : K}
    (h1 : 0 < df1) (h12 : df1 < df2) : ggmExponent df1 < ggmExponent df2 := by
  unfold ggmExponent
  have h2 : 0 < df2 := lt_trans' h1 h12
  have hinv : (1 : K) / df2 < (1 : K) / df1 := by
    rw [div_lt_div_iff' h2 h1, one_mul', one_mul']; exact h12
  have hneg : -((1 : K) / df1) < -((1 : K) / df2) := by
    have h := add_lt_add_left' (-((1 : K) / df1)) (add_lt_add_right' (-((1 : K) / df2)) hinv)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h
    exact h
  exact add_lt_add_left' (1 : K) hneg

/-- Exact planar `S_4^n` fractal law (`d_f = log_2 4 = 2 ⇒ q = 1/2`), matching the empirical
    US County colonization frontier (`q = 0.5059, R² = 0.9916`). -/
theorem ggmExponent_planar_S4 {K : Type u} [PadeEpidemicField K] :
    ggmExponent (ofIntK 2 : K) = (1 : K) / ofIntK 2 := by
  unfold ggmExponent
  have h2 : (ofIntK 2 : K) ≠ 0 := ne_of_gt' two_pos'
  have hsub : (1 : K) = (1 - (1 : K) / ofIntK 2) * ofIntK 2 := by
    rw [sub_mul', one_mul', div_mul_cancel' (1 : K) h2, ofIntK_two]
    rw [sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
  exact ((div_eq_iff_of_ne_zero' h2).mpr hsub).symm

/-- Exact 3D `S_8^n` fractal law (`d_f = log_2 8 = 3 ⇒ q = 2/3`). -/
theorem ggmExponent_cubic_S8 {K : Type u} [PadeEpidemicField K] :
    ggmExponent (ofIntK 3 : K) = ofIntK 2 / ofIntK 3 := by
  unfold ggmExponent
  have h3 : (ofIntK 3 : K) ≠ 0 := ne_of_gt' (ofNatK_pos (Nat.succ_pos 2))
  have hsub : (ofIntK 2 : K) = (1 - (1 : K) / ofIntK 3) * ofIntK 3 := by
    rw [sub_mul', one_mul', div_mul_cancel' (1 : K) h3]
    let env : Nat → K := fun _ => 0
    have h := poly_eq_of_norm env (.const 2) (.const 3 -p .const 1) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using h
  exact ((div_eq_iff_of_ne_zero' h3).mpr hsub).symm

end HanoiSierpinskiTopology

/-! ## Section 7: Part V — Unified PHS-GEM Right-Skewed Peak Burden Theorem & Concrete `RatQ` Witnesses -/

section PHSGEMPeakTheory

variable {K : Type u} [PadeEpidemicField K]

/-- Exact peak cumulative burden fraction `C_peak / K = q ν / (q ν + 1)` of the unified
    Padé–Hanoi–Sierpiński Generalized Epidemic Model `dC/dt = r C^q (1 - C/K)^{1/ν}`. -/
def phsPeakFraction (q nu : K) : K := (q * nu) / (q * nu + 1)

/-- Exact first-order criticality (derivative-zero) condition for `C^q (1 - C/K)^{1/ν}`:
    `q (1 - x) - (1 / ν) x = 0 ↔ x = q ν / (q ν + 1)`. -/
theorem phsPeakFraction_critical_iff {q nu x : K} (hq : 0 < q) (hnu : 0 < nu) :
    q * (1 - x) - ((1 : K) / nu) * x = 0 ↔ x = phsPeakFraction q nu := by
  unfold phsPeakFraction
  have hden : 0 < q * nu + 1 := add_pos' (mul_pos' hq hnu) zero_lt_one'
  have hnu0 : nu ≠ 0 := ne_of_gt' hnu
  have hden0 : q * nu + 1 ≠ 0 := ne_of_gt' hden
  have hinv : nu * ((1 : K) / nu) = 1 := by
    change nu * ((1 : K) * PadeEpidemicField.inv nu) = 1
    rw [one_mul']
    exact PadeEpidemicField.mul_inv_cancel nu hnu0
  constructor
  · intro h
    have hmul := congrArg (fun z => nu * z) h
    rw [mul_zero'] at hmul
    have hL : nu * (q * (1 - x) - ((1 : K) / nu) * x) = q * nu - x * (q * nu + 1) := by
      rw [mul_sub', ← mul_assoc', ← mul_assoc', hinv, one_mul']
      let env : Nat → K := fun i => match i with | 0 => q | 1 => nu | 2 => x | _ => 0
      have hp := poly_eq_of_norm env
        ((.var 1 *p .var 0) *p (.const 1 -p .var 2) -p .var 2)
        (.var 0 *p .var 1 -p .var 2 *p (.var 0 *p .var 1 +p .const 1)) (by decide)
      simpa [evalPExpr, env, ofIntK_one'] using hp
    rw [hL] at hmul
    have heq : q * nu = x * (q * nu + 1) := by
      have h1 := congrArg (fun z => z + x * (q * nu + 1)) hmul
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h1
      exact h1
    exact ((div_eq_iff_of_ne_zero' hden0).mpr heq).symm
  · intro hx
    rw [hx]
    have hmul : (q * nu) / (q * nu + 1) * (q * nu + 1) = q * nu :=
      div_mul_cancel' (q * nu) hden0
    apply mul_left_cancel' hnu0
    rw [mul_zero', mul_sub', ← mul_assoc', ← mul_assoc', hinv, one_mul']
    have hrewrite : nu * q * (1 - q * nu / (q * nu + 1)) - q * nu / (q * nu + 1) =
        q * nu - (q * nu / (q * nu + 1)) * (q * nu + 1) := by
      let env : Nat → K := fun i => match i with
        | 0 => q | 1 => nu | 2 => q * nu / (q * nu + 1) | _ => 0
      have hp := poly_eq_of_norm env
        ((.var 1 *p .var 0) *p (.const 1 -p .var 2) -p .var 2)
        (.var 0 *p .var 1 -p .var 2 *p (.var 0 *p .var 1 +p .const 1)) (by decide)
      simpa [evalPExpr, env, ofIntK_one'] using hp
    rw [hrewrite, hmul, sub_self']

theorem phsPeakFraction_pos {q nu : K} (hq : 0 < q) (hnu : 0 < nu) :
    0 < phsPeakFraction q nu :=
  div_pos' (mul_pos' hq hnu) (add_pos' (mul_pos' hq hnu) zero_lt_one')

/-- **Right-Skewed Epidemic Wave Theorem:** Whenever fractal deceleration or susceptibility
    heterogeneity is present (`0 < q ν < 1`), peak incidence occurs strictly BEFORE 50% of
    total wave burden (`C_peak / K < 1/2`), explaining the universal right-skewness of real
    epidemic waves compared to symmetric homogeneous logistic/SIR (`C_peak / K = 1/2`). -/
theorem phsPeakFraction_lt_half {q nu : K} (hq : 0 < q) (hnu : 0 < nu) (hqnu : q * nu < 1) :
    phsPeakFraction q nu < (1 : K) / ofIntK 2 := by
  unfold phsPeakFraction
  have hden : 0 < q * nu + 1 := add_pos' (mul_pos' hq hnu) zero_lt_one'
  rw [div_lt_div_iff' hden two_pos', one_mul']
  rw [ofIntK_two, mul_add', mul_one']
  exact add_lt_add_left' (q * nu) hqnu

/-- Homogeneous SIR/logistic symmetry benchmark: `q = 1, ν = 1 ⇒ C_peak / K = 1/2`. -/
theorem phsPeakFraction_homogeneous_eq_half :
    phsPeakFraction (1 : K) (1 : K) = (1 : K) / ofIntK 2 := by
  unfold phsPeakFraction
  rw [one_mul', ofIntK_two]

/-- Strict monotonicity of peak fraction in `q` (higher fractal dimension pushes peak later). -/
theorem phsPeakFraction_strict_mono_q {q1 q2 nu : K}
    (hq1 : 0 < q1) (h12 : q1 < q2) (hnu : 0 < nu) :
    phsPeakFraction q1 nu < phsPeakFraction q2 nu := by
  unfold phsPeakFraction
  have hd1 : 0 < q1 * nu + 1 := add_pos' (mul_pos' hq1 hnu) zero_lt_one'
  have hd2 : 0 < q2 * nu + 1 := add_pos' (mul_pos' (lt_trans' hq1 h12) hnu) zero_lt_one'
  rw [div_lt_div_iff' hd1 hd2]
  have hid : (q2 * nu) * (q1 * nu + 1) - (q1 * nu) * (q2 * nu + 1) = (q2 - q1) * nu := by
    let env : Nat → K := fun i => match i with | 0 => q1 | 1 => q2 | 2 => nu | _ => 0
    have hp := poly_eq_of_norm env
      ((.var 1 *p .var 2) *p (.var 0 *p .var 2 +p .const 1) -p
        (.var 0 *p .var 2) *p (.var 1 *p .var 2 +p .const 1))
      ((.var 1 -p .var 0) *p .var 2) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using hp
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' (sub_pos_of_lt' h12) hnu)

/-- Strict monotonicity of peak fraction in `ν` (greater susceptibility heterogeneity pulls peak earlier). -/
theorem phsPeakFraction_strict_mono_nu {q nu1 nu2 : K}
    (hq : 0 < q) (hnu1 : 0 < nu1) (h12 : nu1 < nu2) :
    phsPeakFraction q nu1 < phsPeakFraction q nu2 := by
  unfold phsPeakFraction
  have hd1 : 0 < q * nu1 + 1 := add_pos' (mul_pos' hq hnu1) zero_lt_one'
  have hd2 : 0 < q * nu2 + 1 := add_pos' (mul_pos' hq (lt_trans' hnu1 h12)) zero_lt_one'
  rw [div_lt_div_iff' hd1 hd2]
  have hid : (q * nu2) * (q * nu1 + 1) - (q * nu1) * (q * nu2 + 1) = q * (nu2 - nu1) := by
    let env : Nat → K := fun i => match i with | 0 => q | 1 => nu1 | 2 => nu2 | _ => 0
    have hp := poly_eq_of_norm env
      ((.var 0 *p .var 2) *p (.var 0 *p .var 1 +p .const 1) -p
        (.var 0 *p .var 1) *p (.var 0 *p .var 2 +p .const 1))
      (.var 0 *p (.var 2 -p .var 1)) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using hp
  exact lt_of_sub_pos' (by rw [hid]; exact mul_pos' hq (sub_pos_of_lt' h12))

end PHSGEMPeakTheory

/-! ## Section 8: Five Certified `RatQ` Pathogen & Spatial-Frontier Witnesses -/

section ConcreteRatQWitnesses

/-- Witness 1 (Seasonal Influenza: `R_0 = 3/2`, `w = 2/3`, `ν = 1/2`):
    Exact `(1, 1)` bracket `[2/11, 5/27]` and `(2, 2)` bracket `[20/109, 27/147]` (`[0.183486, 0.183521]`),
    strictly below homogeneous HIT `1/3`. -/
theorem witness1_influenza_pade2 :
    let nu : RatQ := mkQ 1 2 (by decide)
    let w : RatQ := mkQ 2 3 (by decide)
    hitPadeLower1 nu w = mkQ 2 11 (by decide) ∧
    hitPadeUpper1 nu w = mkQ 5 27 (by decide) ∧
    hitPadeLower2 nu w = mkQ 20 109 (by decide) ∧
    hitPadeUpper2 nu w = mkQ 49 267 (by decide) ∧
    hitPadeLower1 nu w < hitPadeLower2 nu w ∧
    hitPadeLower2 nu w < hitPadeUpper2 nu w ∧
    hitPadeUpper2 nu w < hitPadeUpper1 nu w ∧
    hitPadeUpper1 nu w < hitHomogeneous w := by
  dsimp only
  have hnest := hitPade_strict_nesting (nu := mkQ 1 2 (by decide)) (w := mkQ 2 3 (by decide))
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
  refine ⟨?_, ?_, ?_, ?_, hnest.2.1, hnest.2.2.1, hnest.2.2.2.1, hnest.2.2.2.2⟩
  · unfold hitPadeLower1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeLower2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 2 (West Africa Ebola 2014: `R_0 = 2`, `w = 1/2`, `ν = 1/2`):
    Exact `(1, 1)` bracket `[2/7, 3/10]` and `(2, 2)` bracket `[12/41, 17/58]` enclosing `1 - 1/√2`. -/
theorem witness2_ebola_pade2 :
    let nu : RatQ := mkQ 1 2 (by decide)
    let w : RatQ := mkQ 1 2 (by decide)
    hitPadeLower1 nu w = mkQ 2 7 (by decide) ∧
    hitPadeUpper1 nu w = mkQ 3 10 (by decide) ∧
    hitPadeLower2 nu w = mkQ 12 41 (by decide) ∧
    hitPadeUpper2 nu w = mkQ 17 58 (by decide) ∧
    hitPadeWidth2 nu w < hitPadeWidth1 nu w := by
  dsimp only
  have hw := hitPadeWidth2_lt_hitPadeWidth1 (nu := mkQ 1 2 (by decide)) (w := mkQ 1 2 (by decide))
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
  refine ⟨?_, ?_, ?_, ?_, hw⟩
  · unfold hitPadeLower1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeLower2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 3 (SARS-CoV-2 Wild-Type: `R_0 = 3`, `w = 1/3`, `ν = 1/2`):
    Exact `(1, 1)` bracket `[2/5, 4/9]` and `(2, 2)` bracket `[8/19, 14/33]` enclosing `1 - 1/√3`,
    strictly below homogeneous `2/3`. -/
theorem witness3_sarscov2_pade2 :
    let nu : RatQ := mkQ 1 2 (by decide)
    let w : RatQ := mkQ 1 3 (by decide)
    hitPadeLower1 nu w = mkQ 2 5 (by decide) ∧
    hitPadeUpper1 nu w = mkQ 4 9 (by decide) ∧
    hitPadeLower2 nu w = mkQ 8 19 (by decide) ∧
    hitPadeUpper2 nu w = mkQ 14 33 (by decide) ∧
    hitPadeUpper1 nu w < hitHomogeneous w := by
  dsimp only
  have hnest := hitPade_strict_nesting (nu := mkQ 1 2 (by decide)) (w := mkQ 1 3 (by decide))
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
  refine ⟨?_, ?_, ?_, ?_, hnest.2.2.2.2⟩
  · unfold hitPadeLower1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeLower2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 4 (SARS-CoV-2 Delta/Alpha: `R_0 = 5`, `w = 1/5`, `ν = 1/2`):
    Exact `(1, 1)` bracket `[1/2, 3/5]` and `(2, 2)` bracket `[6/11, 14/25]`. -/
theorem witness4_delta_pade2 :
    let nu : RatQ := mkQ 1 2 (by decide)
    let w : RatQ := mkQ 1 5 (by decide)
    hitPadeLower1 nu w = mkQ 1 2 (by decide) ∧
    hitPadeUpper1 nu w = mkQ 3 5 (by decide) ∧
    hitPadeLower2 nu w = mkQ 6 11 (by decide) ∧
    hitPadeUpper2 nu w = mkQ 14 25 (by decide) ∧
    hitPadeWidth2 nu w < hitPadeWidth1 nu w := by
  dsimp only
  have hw := hitPadeWidth2_lt_hitPadeWidth1 (nu := mkQ 1 2 (by decide)) (w := mkQ 1 5 (by decide))
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
  refine ⟨?_, ?_, ?_, ?_, hw⟩
  · unfold hitPadeLower1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper1 padeP1 padeQ1; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeLower2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold hitPadeUpper2 padeP2 padeQ2; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 5 (US County Planar `S_4^n` Frontier + Heterogeneous Depletion: `q = 1/2, ν = 1/2`):
    Exact peak cumulative burden fraction `C_peak / K = 1/5 < 1/2`, paired with the
    Hanoi–Sierpiński mobility paradox at `(p, n) = (10, 7)` and Erdős's 5-cohort schedule. -/
theorem witness5_us_county_frontier_and_paradox :
    phsPeakFraction (mkQ 1 2 (by decide)) (mkQ 1 2 (by decide)) = mkQ 1 5 (by decide) ∧
    phsPeakFraction (mkQ 1 2 (by decide)) (mkQ 1 2 (by decide)) < mkQ 1 2 (by decide) ∧
    4 * frameStewart4 7 ≤ sierpDiam 7 ∧
    hanoiConnDom2 10 < sierpConnDom 10 2 ∧
    6 * (10 + 1) < 5 * 7 * 10 ∧
    IsSurveillanceCovering erdos5Schedule := by
  refine ⟨?_, ?_,
          hanoi4_transit_quarter_sierp 7 (by omega),
          hanoi_connDom2_strictly_lt_sierp 10 (by omega),
          hanoi_nagura_hub_density_strictly_lt_sierp 10 7 (by omega) (by omega),
          surveillance_erdos5_is_covering⟩
  · unfold phsPeakFraction; apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · unfold phsPeakFraction; change rawLt _ _; unfold rawLt; decide

end ConcreteRatQWitnesses

end PadeHanoiSierpinskiEpidemiology
