/-
  FORM-21948: Structural Classification of Generalized Tantrix Graphs T_n
  (Burgiel & El-Hashash, The Mathematical Gazette 101(550), 2017, pp. 83–89)

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace TantrixGraphs

/-! ## Section 0: Modular Arithmetic Helpers -/

theorem add_sub_mod_cancel (M r : Nat) (hM : 0 < M) :
    (M - r % M + r) % M = 0 := by
  have hrm : r % M < M := Nat.mod_lt r hM
  calc (M - r % M + r) % M
      = ((M - r % M) % M + r % M) % M := Nat.add_mod _ _ _
    _ = (M - r % M + r % M) % M := by rw [Nat.mod_add_mod]
    _ = M % M := by rw [Nat.sub_add_cancel (Nat.le_of_lt hrm)]
    _ = 0 := Nat.mod_self M

theorem add_sub_mod_cancel' (M r : Nat) (hM : 0 < M) :
    (r + (M - r % M)) % M = 0 := by
  rw [Nat.add_comm]; exact add_sub_mod_cancel M r hM

theorem shift_back_cancel (M r x : Nat) (hM : 0 < M) (hx : x < M) :
    ((x + (M - r % M)) % M + r) % M = x := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, add_sub_mod_cancel M r hM,
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem shift_fwd_cancel (M r x : Nat) (hM : 0 < M) (hx : x < M) :
    ((x + r) % M + (M - r % M)) % M = x := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, add_sub_mod_cancel' M r hM,
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem mod_succ_ne_self (p M : Nat) (hM : 2 ≤ M) : (p + 1) % M ≠ p % M := by
  have hlt : p % M < M := Nat.mod_lt p (by omega)
  have h1 : (p + 1) % M = (p % M + 1) % M := by rw [Nat.mod_add_mod]
  rw [h1]
  by_cases hlast : p % M + 1 < M
  · rw [Nat.mod_eq_of_lt hlast]; omega
  · have heq : p % M + 1 = M := by omega
    rw [heq, Nat.mod_self]; omega

/-! ## Section 1: Core Definitions of Tantrix Words, Tiles, and Adjacency -/

/-- A valid 2n-gonal Tantrix word assigns one of n colors to each of the 2n sides,
    such that every color appears on exactly two distinct sides. -/
def ValidWord (n : Nat) (f : Fin (2 * n) → Fin n) : Prop :=
  ∀ c : Fin n, ∃ i j : Fin (2 * n), i ≠ j ∧ f i = c ∧ f j = c ∧
    ∀ k : Fin (2 * n), f k = c → k = i ∨ k = j

/-- A bundled valid Tantrix word of parameter n. -/
structure TWord (n : Nat) where
  fn : Fin (2 * n) → Fin n
  valid : ValidWord n fn

theorem TWord.ext {n : Nat} {w₁ w₂ : TWord n} (h : w₁.fn = w₂.fn) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [TWord.mk.injEq]; exact h

/-- Cyclic rotation of a word by r steps. -/
def rotFn (n : Nat) (hn : 0 < n) (r : Nat) (f : Fin (2 * n) → Fin n) : Fin (2 * n) → Fin n :=
  fun i => f ⟨(i.val + r) % (2 * n), Nat.mod_lt _ (by omega)⟩

theorem rotFn_zero (n : Nat) (hn : 0 < n) (f : Fin (2 * n) → Fin n) :
    rotFn n hn 0 f = f := by
  funext i
  simp only [rotFn, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

theorem rotFn_add (n : Nat) (hn : 0 < n) (r₁ r₂ : Nat) (f : Fin (2 * n) → Fin n) :
    rotFn n hn r₁ (rotFn n hn r₂ f) = rotFn n hn (r₁ + r₂) f := by
  funext i
  simp only [rotFn]
  congr 1
  apply Fin.ext
  show ((i.val + r₁) % (2 * n) + r₂) % (2 * n) = (i.val + (r₁ + r₂)) % (2 * n)
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem rotFn_mod (n : Nat) (hn : 0 < n) (r : Nat) (f : Fin (2 * n) → Fin n) :
    rotFn n hn (r % (2 * n)) f = rotFn n hn r f := by
  funext i
  simp only [rotFn]
  congr 1
  apply Fin.ext
  exact Nat.add_mod_mod i.val r (2 * n)

theorem rotFn_valid (n : Nat) (hn : 0 < n) (r : Nat) (f : Fin (2 * n) → Fin n)
    (hf : ValidWord n f) : ValidWord n (rotFn n hn r f) := by
  intro c
  obtain ⟨i, j, hij, hfi, hfj, huniq⟩ := hf c
  let r' := 2 * n - r % (2 * n)
  let i' : Fin (2 * n) := ⟨(i.val + r') % (2 * n), Nat.mod_lt _ (by omega)⟩
  let j' : Fin (2 * n) := ⟨(j.val + r') % (2 * n), Nat.mod_lt _ (by omega)⟩
  refine ⟨i', j', ?_, ?_, ?_, ?_⟩
  · intro heq
    apply hij
    apply Fin.ext
    have hval := congrArg Fin.val heq
    have hi := shift_back_cancel (2 * n) r i.val (by omega) i.isLt
    have hj := shift_back_cancel (2 * n) r j.val (by omega) j.isLt
    rw [← hi, ← hj]
    exact congrArg (fun t => (t + r) % (2 * n)) hval
  · simp only [rotFn, i']
    have : (⟨((i.val + r') % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = i :=
      Fin.ext (shift_back_cancel (2 * n) r i.val (by omega) i.isLt)
    rw [this]; exact hfi
  · simp only [rotFn, j']
    have : (⟨((j.val + r') % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = j :=
      Fin.ext (shift_back_cancel (2 * n) r j.val (by omega) j.isLt)
    rw [this]; exact hfj
  · intro k hfk
    have hk := huniq ⟨(k.val + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ hfk
    have hinv : ∀ x : Fin (2 * n), ((k.val + r) % (2 * n)) = x.val →
        k = ⟨(x.val + r') % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
      intro x hx
      apply Fin.ext
      show k.val = (x.val + r') % (2 * n)
      rw [← hx]
      exact (shift_fwd_cancel (2 * n) r k.val (by omega) k.isLt).symm
    rcases hk with hki | hkj
    · left; exact hinv i (congrArg Fin.val hki)
    · right; exact hinv j (congrArg Fin.val hkj)

def rotWord (n : Nat) (hn : 0 < n) (r : Nat) (w : TWord n) : TWord n :=
  ⟨rotFn n hn r w.fn, rotFn_valid n hn r w.fn w.valid⟩

/-- Rotational equivalence on valid Tantrix words. -/
def RotEquiv (n : Nat) (hn : 0 < n) (w₁ w₂ : TWord n) : Prop :=
  ∃ r : Nat, rotFn n hn r w₁.fn = w₂.fn

theorem rotEquiv_refl (n : Nat) (hn : 0 < n) (w : TWord n) : RotEquiv n hn w w :=
  ⟨0, rotFn_zero n hn w.fn⟩

theorem rotEquiv_symm (n : Nat) (hn : 0 < n) {w₁ w₂ : TWord n}
    (h : RotEquiv n hn w₁ w₂) : RotEquiv n hn w₂ w₁ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨2 * n - r % (2 * n), ?_⟩
  rw [← hr, rotFn_add]
  funext i
  simp only [rotFn]
  congr 1
  apply Fin.ext
  show (i.val + (2 * n - r % (2 * n) + r)) % (2 * n) = i.val
  rw [Nat.add_mod, add_sub_mod_cancel (2 * n) r (by omega),
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

theorem rotEquiv_trans (n : Nat) (hn : 0 < n) {w₁ w₂ w₃ : TWord n}
    (h₁ : RotEquiv n hn w₁ w₂) (h₂ : RotEquiv n hn w₂ w₃) : RotEquiv n hn w₁ w₃ := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  refine ⟨r₂ + r₁, ?_⟩
  rw [← rotFn_add, hr₁, hr₂]

def rotSetoid (n : Nat) (hn : 0 < n) : Setoid (TWord n) where
  r := RotEquiv n hn
  iseqv := ⟨rotEquiv_refl n hn, fun h => rotEquiv_symm n hn h, fun h₁ h₂ => rotEquiv_trans n hn h₁ h₂⟩

/-- A Tantrix tile is a rotation equivalence class of valid 2n-gonal Tantrix words. -/
abbrev Tile (n : Nat) (hn : 0 < n) : Type := Quotient (rotSetoid n hn)

/-- Swapping two cyclically adjacent positions p and (p + 1) % (2n). -/
def swapIdx (n : Nat) (hn : 0 < n) (p : Nat) (i : Fin (2 * n)) : Fin (2 * n) :=
  let a := p % (2 * n)
  let b := (p + 1) % (2 * n)
  if i.val = a then ⟨b, Nat.mod_lt _ (by omega)⟩
  else if i.val = b then ⟨a, Nat.mod_lt _ (by omega)⟩
  else i

theorem swapIdx_invol (n : Nat) (hn : 0 < n) (p : Nat) (i : Fin (2 * n)) :
    swapIdx n hn p (swapIdx n hn p i) = i := by
  dsimp only [swapIdx]
  by_cases ha : i.val = p % (2 * n)
  · simp only [ha, ↓reduceIte]
    have hab : (p + 1) % (2 * n) ≠ p % (2 * n) := mod_succ_ne_self p (2 * n) (by omega)
    simp only [hab, ↓reduceIte]
    exact Fin.ext ha.symm
  · simp only [ha, ↓reduceIte]
    by_cases hb : i.val = (p + 1) % (2 * n)
    · simp only [hb, ↓reduceIte]
      exact Fin.ext hb.symm
    · simp only [hb, ↓reduceIte, ha]

def swapFn (n : Nat) (hn : 0 < n) (p : Nat) (f : Fin (2 * n) → Fin n) : Fin (2 * n) → Fin n :=
  fun i => f (swapIdx n hn p i)

theorem swapFn_invol (n : Nat) (hn : 0 < n) (p : Nat) (f : Fin (2 * n) → Fin n) :
    swapFn n hn p (swapFn n hn p f) = f := by
  funext i
  simp only [swapFn, swapIdx_invol]

theorem swapFn_valid (n : Nat) (hn : 0 < n) (p : Nat) (f : Fin (2 * n) → Fin n)
    (hf : ValidWord n f) : ValidWord n (swapFn n hn p f) := by
  intro c
  obtain ⟨i, j, hij, hfi, hfj, huniq⟩ := hf c
  refine ⟨swapIdx n hn p i, swapIdx n hn p j, ?_, ?_, ?_, ?_⟩
  · intro heq
    apply hij
    have := congrArg (swapIdx n hn p) heq
    rw [swapIdx_invol, swapIdx_invol] at this
    exact this
  · simp only [swapFn, swapIdx_invol]; exact hfi
  · simp only [swapFn, swapIdx_invol]; exact hfj
  · intro k hfk
    rcases huniq (swapIdx n hn p k) hfk with h1 | h2
    · left; have := congrArg (swapIdx n hn p) h1; rw [swapIdx_invol] at this; exact this
    · right; have := congrArg (swapIdx n hn p) h2; rw [swapIdx_invol] at this; exact this

def swapWord (n : Nat) (hn : 0 < n) (p : Nat) (w : TWord n) : TWord n :=
  ⟨swapFn n hn p w.fn, swapFn_valid n hn p w.fn w.valid⟩

theorem swapFn_mod (n : Nat) (hn : 0 < n) (p : Nat) (f : Fin (2 * n) → Fin n) :
    swapFn n hn (p % (2 * n)) f = swapFn n hn p f := by
  funext i
  simp only [swapFn, swapIdx, Nat.mod_mod]
  have h1 : (p % (2 * n) + 1) % (2 * n) = (p + 1) % (2 * n) := Nat.mod_add_mod p (2 * n) 1
  simp only [h1]

/-- Commutation of rotation and adjacent swap:
    rotFn r (swapFn p f) = swapFn (p + (2n - r % 2n)) (rotFn r f). -/
theorem rotFn_swapFn (n : Nat) (hn : 0 < n) (r p : Nat) (f : Fin (2 * n) → Fin n) :
    rotFn n hn r (swapFn n hn p f) =
    swapFn n hn (p + (2 * n - r % (2 * n))) (rotFn n hn r f) := by
  funext i
  simp only [rotFn, swapFn]
  congr 1
  apply Fin.ext
  dsimp only [swapIdx]
  have hM : 0 < 2 * n := by omega
  have hq_shift : ((p + (2 * n - r % (2 * n))) % (2 * n) + r) % (2 * n) = p % (2 * n) := by
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, add_sub_mod_cancel (2 * n) r hM,
        Nat.add_zero, Nat.mod_mod]
  have hq1_shift : ((p + (2 * n - r % (2 * n)) + 1) % (2 * n) + r) % (2 * n) = (p + 1) % (2 * n) := by
    have : p + (2 * n - r % (2 * n)) + 1 = (p + 1) + (2 * n - r % (2 * n)) := by omega
    rw [this, Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, add_sub_mod_cancel (2 * n) r hM,
        Nat.add_zero, Nat.mod_mod]
  have hqa : (i.val = (p + (2 * n - r % (2 * n))) % (2 * n)) ↔ ((i.val + r) % (2 * n) = p % (2 * n)) := by
    constructor
    · intro h; rw [h]; exact hq_shift
    · intro h
      have h1 := shift_fwd_cancel (2 * n) r i.val hM i.isLt
      rw [← h1, h, Nat.mod_add_mod]
  have hqb : (i.val = (p + (2 * n - r % (2 * n)) + 1) % (2 * n)) ↔ ((i.val + r) % (2 * n) = (p + 1) % (2 * n)) := by
    constructor
    · intro h; rw [h]; exact hq1_shift
    · intro h
      have h1 := shift_fwd_cancel (2 * n) r i.val hM i.isLt
      rw [← h1, h, Nat.mod_add_mod]
      congr 1; omega
  by_cases ha : (i.val + r) % (2 * n) = p % (2 * n)
  · have ha' : i.val = (p + (2 * n - r % (2 * n))) % (2 * n) := hqa.mpr ha
    simp only [ha', hq_shift, ↓reduceIte]
    exact hq1_shift.symm
  · have ha' : ¬ (i.val = (p + (2 * n - r % (2 * n))) % (2 * n)) := fun h => ha (hqa.mp h)
    simp only [ha, ha', ↓reduceIte]
    by_cases hb : (i.val + r) % (2 * n) = (p + 1) % (2 * n)
    · have hb' : i.val = (p + (2 * n - r % (2 * n)) + 1) % (2 * n) := hqb.mpr hb
      simp only [hb', hq1_shift, ↓reduceIte]
      exact hq_shift.symm
    · have hb' : ¬ (i.val = (p + (2 * n - r % (2 * n)) + 1) % (2 * n)) := fun h => hb (hqb.mp h)
      simp only [hb, hb', ↓reduceIte]

/-- Adjacency in the Tantrix graph T_n: two distinct tiles are adjacent iff
    they have representatives differing by a single cyclic adjacent transposition. -/
def TantrixAdj (n : Nat) (hn : 0 < n) (u v : Tile n hn) : Prop :=
  u ≠ v ∧ ∃ (w₁ w₂ : TWord n),
    Quotient.mk (rotSetoid n hn) w₁ = u ∧
    Quotient.mk (rotSetoid n hn) w₂ = v ∧
    ∃ p : Nat, swapFn n hn p w₁.fn = w₂.fn

theorem tantrixAdj_irrefl (n : Nat) (hn : 0 < n) (u : Tile n hn) :
    ¬ TantrixAdj n hn u u := fun h => h.1 rfl

theorem tantrixAdj_symm (n : Nat) (hn : 0 < n) {u v : Tile n hn}
    (h : TantrixAdj n hn u v) : TantrixAdj n hn v u := by
  obtain ⟨hne, w₁, w₂, hw₁, hw₂, p, hp⟩ := h
  refine ⟨hne.symm, w₂, w₁, hw₂, hw₁, p, ?_⟩
  rw [← hp, swapFn_invol]

/-- Any neighbor of [w] is represented by swapWord p w for some p < 2n. -/
theorem tantrixAdj_iff_swap_rep (n : Nat) (hn : 0 < n) (w₁ w₂ : TWord n) :
    TantrixAdj n hn (Quotient.mk (rotSetoid n hn) w₁) (Quotient.mk (rotSetoid n hn) w₂) ↔
    Quotient.mk (rotSetoid n hn) w₁ ≠ Quotient.mk (rotSetoid n hn) w₂ ∧
    ∃ p : Nat, p < 2 * n ∧
      Quotient.mk (rotSetoid n hn) (swapWord n hn p w₁) = Quotient.mk (rotSetoid n hn) w₂ := by
  constructor
  · rintro ⟨hne, u₁, u₂, hu₁, hu₂, p, hp⟩
    refine ⟨hne, ?_⟩
    have heq₁ : RotEquiv n hn u₁ w₁ := Quotient.exact hu₁
    have heq₂ : RotEquiv n hn u₂ w₂ := Quotient.exact hu₂
    obtain ⟨r₁, hr₁⟩ := heq₁
    let q := (p + (2 * n - r₁ % (2 * n))) % (2 * n)
    refine ⟨q, Nat.mod_lt _ (by omega), Quotient.sound ?_⟩
    have hsw : swapFn n hn q w₁.fn = rotFn n hn r₁ u₂.fn := by
      dsimp only [q]
      rw [swapFn_mod, ← hr₁, ← rotFn_swapFn, hp]
    have hrot1 : RotEquiv n hn (swapWord n hn q w₁) u₂ := by
      have : RotEquiv n hn u₂ (swapWord n hn q w₁) := ⟨r₁, hsw.symm⟩
      exact rotEquiv_symm n hn this
    exact rotEquiv_trans n hn hrot1 heq₂
  · rintro ⟨hne, p, _, hp⟩
    refine ⟨hne, w₁, swapWord n hn p w₁, rfl, hp, p, rfl⟩

/-! ## Section 2: Global Connectivity of T_n for all n >= 1 -/

/-- Reachability (reflexive-transitive closure of TantrixAdj). -/
inductive Reachable (n : Nat) (hn : 0 < n) : Tile n hn → Tile n hn → Prop where
  | refl (u : Tile n hn) : Reachable n hn u u
  | step {u v w : Tile n hn} : TantrixAdj n hn u v → Reachable n hn v w → Reachable n hn u w

theorem Reachable.trans {n : Nat} {hn : 0 < n} {u v w : Tile n hn}
    (h₁ : Reachable n hn u v) (h₂ : Reachable n hn v w) : Reachable n hn u w := by
  induction h₁ with
  | refl => exact h₂
  | step hadj _ ih => exact Reachable.step hadj (ih h₂)

theorem Reachable.symm {n : Nat} {hn : 0 < n} {u v : Tile n hn}
    (h : Reachable n hn u v) : Reachable n hn v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih => exact ih.trans (Reachable.step (tantrixAdj_symm n hn hadj) (Reachable.refl _))

/-- Canonical sorted word (0, 0, 1, 1, ..., n-1, n-1). -/
def canonFn (n : Nat) (i : Fin (2 * n)) : Fin n :=
  ⟨i.val / 2, by omega⟩

theorem canonFn_valid (n : Nat) : ValidWord n (canonFn n) := by
  intro c
  refine ⟨⟨2 * c.val, by omega⟩, ⟨2 * c.val + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro h; have hv : 2 * c.val = 2 * c.val + 1 := congrArg Fin.val h; omega
  · apply Fin.ext; show (2 * c.val) / 2 = c.val; omega
  · apply Fin.ext; show (2 * c.val + 1) / 2 = c.val; omega
  · intro k hk
    have hkv : k.val / 2 = c.val := congrArg Fin.val hk
    by_cases h : k.val = 2 * c.val
    · left; exact Fin.ext h
    · right; exact Fin.ext (show k.val = 2 * c.val + 1 by omega)

def canonWord (n : Nat) : TWord n := ⟨canonFn n, canonFn_valid n⟩

/-- If a valid word is monotone non-decreasing, it must equal canonFn. -/
theorem sorted_valid_eq_canon (n : Nat) (f : Fin (2 * n) → Fin n)
    (hf : ValidWord n f)
    (hmono : ∀ i j : Fin (2 * n), i.val < j.val → (f i).val ≤ (f j).val) :
    f = canonFn n := by
  have hmono_le : ∀ i j : Fin (2 * n), i.val ≤ j.val → (f i).val ≤ (f j).val := by
    intro i j hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact Nat.le_refl _
    · exact hmono i j hlt
  have hpair : ∀ c : Nat, (hc : c < n) →
      f ⟨2 * c, by omega⟩ = ⟨c, hc⟩ ∧ f ⟨2 * c + 1, by omega⟩ = ⟨c, hc⟩ := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro hc
      have hge : ∀ k : Fin (2 * n), 2 * c ≤ k.val → c ≤ (f k).val := by
        intro k hk
        exact Classical.byContradiction fun hlt => by
          have hv : (f k).val < c := by omega
          have hprev := ih (f k).val hv (by omega)
          obtain ⟨i₀, j₀, _, _, _, huniq₀⟩ := hf (f k)
          have h1 : (⟨2 * (f k).val, by omega⟩ : Fin (2 * n)) = i₀ ∨
                    (⟨2 * (f k).val, by omega⟩ : Fin (2 * n)) = j₀ :=
            huniq₀ ⟨2 * (f k).val, by omega⟩ hprev.1
          have h2 : (⟨2 * (f k).val + 1, by omega⟩ : Fin (2 * n)) = i₀ ∨
                    (⟨2 * (f k).val + 1, by omega⟩ : Fin (2 * n)) = j₀ :=
            huniq₀ ⟨2 * (f k).val + 1, by omega⟩ hprev.2
          have h3 : k = i₀ ∨ k = j₀ := huniq₀ k rfl
          have hk_ne1 : k.val ≠ 2 * (f k).val := by omega
          have hk_ne2 : k.val ≠ 2 * (f k).val + 1 := by omega
          have hne12 : (⟨2 * (f k).val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * (f k).val + 1, by omega⟩ := by
            intro heq; have hval : 2 * (f k).val = 2 * (f k).val + 1 := congrArg Fin.val heq; omega
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
          · exact hne12 (h1.trans h2.symm)
          · exact hne12 (h1.trans h2.symm)
          · exact hk_ne1 (congrArg Fin.val (h3.trans h1.symm))
          · exact hk_ne2 (congrArg Fin.val (h3.trans h2.symm))
          · exact hk_ne2 (congrArg Fin.val (h3.trans h2.symm))
          · exact hk_ne1 (congrArg Fin.val (h3.trans h1.symm))
          · exact hne12 (h1.trans h2.symm)
          · exact hne12 (h1.trans h2.symm)
      obtain ⟨i, j, hij, hfi, hfj, _⟩ := hf ⟨c, hc⟩
      have hi_ge : 2 * c ≤ i.val := Classical.byContradiction fun hlt => by
        have hv : i.val / 2 < c := by omega
        have hprev := ih (i.val / 2) hv (by omega)
        have hfi' : f i = ⟨i.val / 2, by omega⟩ := by
          by_cases hev : i.val = 2 * (i.val / 2)
          · exact (congrArg f (Fin.ext hev)).trans hprev.1
          · exact (congrArg f (Fin.ext (show i.val = 2 * (i.val / 2) + 1 by omega))).trans hprev.2
        rw [hfi] at hfi'
        have hval : c = i.val / 2 := congrArg Fin.val hfi'
        omega
      have hj_ge : 2 * c ≤ j.val := Classical.byContradiction fun hlt => by
        have hv : j.val / 2 < c := by omega
        have hprev := ih (j.val / 2) hv (by omega)
        have hfj' : f j = ⟨j.val / 2, by omega⟩ := by
          by_cases hev : j.val = 2 * (j.val / 2)
          · exact (congrArg f (Fin.ext hev)).trans hprev.1
          · exact (congrArg f (Fin.ext (show j.val = 2 * (j.val / 2) + 1 by omega))).trans hprev.2
        rw [hfj] at hfj'
        have hval : c = j.val / 2 := congrArg Fin.val hfj'
        omega
      have h0_le : (f ⟨2 * c, by omega⟩).val ≤ c := by
        have := hmono_le ⟨2 * c, by omega⟩ i hi_ge; rw [hfi] at this; exact this
      have h0_ge : c ≤ (f ⟨2 * c, by omega⟩).val := hge ⟨2 * c, by omega⟩ (Nat.le_refl _)
      have h1_ge : c ≤ (f ⟨2 * c + 1, by omega⟩).val := hge ⟨2 * c + 1, by omega⟩ (show 2 * c ≤ 2 * c + 1 by omega)
      have h1_le : (f ⟨2 * c + 1, by omega⟩).val ≤ c := by
        have hcase : 2 * c + 1 ≤ i.val ∨ 2 * c + 1 ≤ j.val := Classical.byContradiction fun h => by
          apply hij; apply Fin.ext; omega
        rcases hcase with h' | h'
        · have := hmono_le ⟨2 * c + 1, by omega⟩ i h'; rw [hfi] at this; exact this
        · have := hmono_le ⟨2 * c + 1, by omega⟩ j h'; rw [hfj] at this; exact this
      exact ⟨Fin.ext (show (f ⟨2 * c, by omega⟩).val = c by omega),
             Fin.ext (show (f ⟨2 * c + 1, by omega⟩).val = c by omega)⟩
  funext k
  have hp := hpair (k.val / 2) (by omega)
  by_cases hev : k.val = 2 * (k.val / 2)
  · have hk : k = ⟨2 * (k.val / 2), by omega⟩ := Fin.ext hev
    rw [hk, hp.1]; apply Fin.ext; show k.val / 2 = (2 * (k.val / 2)) / 2; omega
  · have hk : k = ⟨2 * (k.val / 2) + 1, by omega⟩ := Fin.ext (show k.val = 2 * (k.val / 2) + 1 by omega)
    rw [hk, hp.2]; apply Fin.ext; show k.val / 2 = (2 * (k.val / 2) + 1) / 2; omega

/-- If f is not monotone non-decreasing, there is an adjacent inversion p < m - 1. -/
theorem exists_adj_inversion {m n : Nat} (f : Fin m → Fin n)
    (hnot : ¬ ∀ i j : Fin m, i.val < j.val → (f i).val ≤ (f j).val) :
    ∃ p : Nat, ∃ hp : p + 1 < m, (f ⟨p + 1, hp⟩).val < (f ⟨p, by omega⟩).val := by
  exact Classical.byContradiction fun hno => by
    apply hnot
    intro i j hij
    have hadj : ∀ p : Nat, (hp : p + 1 < m) → (f ⟨p, by omega⟩).val ≤ (f ⟨p + 1, hp⟩).val := by
      intro p hp
      exact Classical.byContradiction fun hlt => hno ⟨p, hp, by omega⟩
    have hstep : ∀ d : Nat, (hd : i.val + d < m) → (f i).val ≤ (f ⟨i.val + d, hd⟩).val := by
      intro d
      induction d with
      | zero =>
        intro hd
        have : (⟨i.val + 0, hd⟩ : Fin m) = i := Fin.ext (Nat.add_zero _)
        rw [this]; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        exact Nat.le_trans (ih (by omega)) (hadj (i.val + d) hd)
    have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := Fin.ext (show i.val + (j.val - i.val) = j.val by omega)
    have := hstep (j.val - i.val) (by omega)
    rw [hj] at this
    exact this

/-- Weighted position sum: ∑_{i < k} i * (f i).val.
    Swapping an adjacent inversion (f(p) > f(p+1)) strictly INCREASES weightSum. -/
def weightSum {m n : Nat} (f : Fin m → Fin n) : Nat → Nat
  | 0 => 0
  | k + 1 => weightSum f k + if hk : k < m then k * (f ⟨k, hk⟩).val else 0

theorem weightSum_le {m n : Nat} (f : Fin m → Fin n) :
    ∀ k, weightSum f k ≤ k * m * n := by
  intro k
  induction k with
  | zero => simp only [weightSum, Nat.zero_mul, Nat.le_refl]
  | succ k ih =>
    simp only [weightSum]
    split
    · rename_i hk
      have hfv : (f ⟨k, hk⟩).val < n := (f ⟨k, hk⟩).isLt
      have hterm : k * (f ⟨k, hk⟩).val ≤ m * n :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk))
                     (Nat.mul_le_mul_left m (Nat.le_of_lt hfv))
      have hstep : (k + 1) * m * n = k * m * n + m * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega
    · have hstep : (k + 1) * m * n = k * m * n + m * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega

/-- Swapping an adjacent inversion (p, p+1) with p + 1 < 2n strictly increases weightSum. -/
theorem weightSum_swap_gt (n : Nat) (hn : 0 < n) (f : Fin (2 * n) → Fin n)
    (p : Nat) (hp : p + 1 < 2 * n)
    (hinv : (f ⟨p + 1, hp⟩).val < (f ⟨p, by omega⟩).val) :
    weightSum f (2 * n) < weightSum (swapFn n hn p f) (2 * n) := by
  let g := swapFn n hn p f
  have hgp : g ⟨p, by omega⟩ = f ⟨p + 1, hp⟩ := by
    simp only [g, swapFn, swapIdx, Nat.mod_eq_of_lt (by omega : p < 2 * n), ↓reduceIte]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hp
  have hgp1 : g ⟨p + 1, hp⟩ = f ⟨p, by omega⟩ := by
    simp only [g, swapFn, swapIdx, Nat.mod_eq_of_lt (by omega : p < 2 * n), Nat.mod_eq_of_lt hp]
    have hne : p + 1 ≠ p := by omega
    simp only [hne, ↓reduceIte]
  have hg_other : ∀ k : Fin (2 * n), k.val ≠ p → k.val ≠ p + 1 → g k = f k := by
    intro k hkp hkp1
    simp only [g, swapFn, swapIdx, Nat.mod_eq_of_lt (by omega : p < 2 * n),
               Nat.mod_eq_of_lt hp, hkp, hkp1, ↓reduceIte]
  have hle_p : ∀ k, k ≤ p → weightSum g k = weightSum f k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [weightSum, ih (by omega)]
      congr 1
      split
      · rename_i hkm
        rw [hg_other ⟨k, hkm⟩ (show k ≠ p by omega) (show k ≠ p + 1 by omega)]
      · rfl
  have h_p2 : weightSum f (p + 2) < weightSum g (p + 2) := by
    simp only [weightSum, hp, (by omega : p < 2 * n), ↓reduceDIte, hgp, hgp1, hle_p p (Nat.le_refl p)]
    let a := (f ⟨p, by omega⟩).val
    let b := (f ⟨p + 1, hp⟩).val
    have h1 : (p + 1) * a = p * a + a := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (p + 1) * b = p * b + b := by rw [Nat.add_mul, Nat.one_mul]
    show weightSum f p + p * a + (p + 1) * b < weightSum f p + p * b + (p + 1) * a
    omega
  have hge_p2 : ∀ k, p + 2 ≤ k → weightSum f k < weightSum g k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      by_cases heq : k + 1 = p + 2
      · rw [heq]; exact h_p2
      · have hprev := ih (by omega)
        simp only [weightSum]
        split
        · rename_i hkm
          rw [hg_other ⟨k, hkm⟩ (show k ≠ p by omega) (show k ≠ p + 1 by omega)]
          omega
        · omega
  exact hge_p2 (2 * n) (by omega)

/-- Every valid Tantrix tile is reachable from the canonical tile [0,0,1,1,...,n-1,n-1]. -/
theorem reachable_canon (n : Nat) (hn : 0 < n) (w : TWord n) :
    Reachable n hn (Quotient.mk (rotSetoid n hn) w) (Quotient.mk (rotSetoid n hn) (canonWord n)) := by
  let M := (2 * n) * (2 * n) * n
  have hrec : ∀ fuel : Nat, ∀ u : TWord n, M - weightSum u.fn (2 * n) ≤ fuel →
      Reachable n hn (Quotient.mk (rotSetoid n hn) u) (Quotient.mk (rotSetoid n hn) (canonWord n)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro u hfuel
      by_cases hmono : ∀ i j : Fin (2 * n), i.val < j.val → (u.fn i).val ≤ (u.fn j).val
      · have heq : u = canonWord n := TWord.ext (sorted_valid_eq_canon n u.fn u.valid hmono)
        rw [heq]; exact Reachable.refl _
      · obtain ⟨p, hp, hinv⟩ := exists_adj_inversion u.fn hmono
        have hgt := weightSum_swap_gt n hn u.fn p hp hinv
        have hle := weightSum_le (swapFn n hn p u.fn) (2 * n)
        omega
    | succ fuel ih =>
      intro u hfuel
      by_cases hmono : ∀ i j : Fin (2 * n), i.val < j.val → (u.fn i).val ≤ (u.fn j).val
      · have heq : u = canonWord n := TWord.ext (sorted_valid_eq_canon n u.fn u.valid hmono)
        rw [heq]; exact Reachable.refl _
      · obtain ⟨p, hp, hinv⟩ := exists_adj_inversion u.fn hmono
        let u' := swapWord n hn p u
        have hgt : weightSum u.fn (2 * n) < weightSum u'.fn (2 * n) :=
          weightSum_swap_gt n hn u.fn p hp hinv
        have hle : weightSum u.fn (2 * n) ≤ M := weightSum_le u.fn (2 * n)
        have hreach' : Reachable n hn (Quotient.mk (rotSetoid n hn) u') (Quotient.mk (rotSetoid n hn) (canonWord n)) :=
          ih u' (by omega)
        by_cases hq : Quotient.mk (rotSetoid n hn) u = Quotient.mk (rotSetoid n hn) u'
        · rw [hq]; exact hreach'
        · exact Reachable.step ⟨hq, u, u', rfl, rfl, p, rfl⟩ hreach'
  exact hrec M w (Nat.sub_le _ _)

/-- Theorem 1 (Global Connectivity): For every n >= 1, the Tantrix graph T_n is connected. -/
theorem tantrix_connected (n : Nat) (hn : 0 < n) (u v : Tile n hn) :
    Reachable n hn u v := by
  refine Quotient.inductionOn₂ u v (fun w₁ w₂ => ?_)
  exact (reachable_canon n hn w₁).trans (reachable_canon n hn w₂).symm

/-! ## Section 3: Complete Planarity Classification of T_n (n >= 1) -/

/-- Consecutive elements of a list are adjacent under Adj. -/
def AdjChain {V : Type} (Adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => Adj u v ∧ AdjChain Adj (v :: rest)

/-- Internal vertices of a path (removing first and last elements). -/
def internalVerts {V : Type} (P : List V) : List V :=
  P.tail.dropLast

/-- A simple path from u to v of length >= 2 in (V, Adj). -/
structure IsSimplePath {V : Type} (Adj : V → V → Prop) (u v : V) (P : List V) : Prop where
  nodup : P.Nodup
  len_ge2 : 2 ≤ P.length
  head_eq : P.head? = some u
  last_eq : P.getLast? = some v
  chain : AdjChain Adj P

/-- First-principles K_{3,3} topological minor (subdivision) in a graph (V, Adj):
    6 pairwise distinct branch vertices a_0,a_1,a_2, b_0,b_1,b_2 and 9 simple paths
    connecting each a_i to each b_j whose internal vertices are pairwise disjoint
    and disjoint from all 6 branch vertices. -/
structure K33Subdivision (V : Type) (Adj : V → V → Prop) where
  a : Fin 3 → V
  b : Fin 3 → V
  a_inj : ∀ i j, a i = a j → i = j
  b_inj : ∀ i j, b i = b j → i = j
  ab_disj : ∀ i j, a i ≠ b j
  path : Fin 3 → Fin 3 → List V
  path_valid : ∀ i j, IsSimplePath Adj (a i) (b j) (path i j)
  internal_disj_a : ∀ i j k x, x ∈ internalVerts (path i j) → x ≠ a k
  internal_disj_b : ∀ i j k x, x ∈ internalVerts (path i j) → x ≠ b k
  internal_disj : ∀ i₁ j₁ i₂ j₂ x, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
    x ∈ internalVerts (path i₁ j₁) → x ∉ internalVerts (path i₂ j₂)

theorem list_nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    exact h.1 (hf x y hfy.symm ▸ hy)

theorem adjChain_map {α β : Type} {Adj₁ : α → α → Prop} {Adj₂ : β → β → Prop}
    {f : α → β} (hf : ∀ x y, Adj₁ x y → Adj₂ (f x) (f y)) :
    ∀ L : List α, AdjChain Adj₁ L → AdjChain Adj₂ (L.map f) := by
  intro L
  match L with
  | [] => intro _; trivial
  | [_] => intro _; trivial
  | u :: v :: rest =>
    intro ⟨huv, hrest⟩
    exact ⟨hf u v huv, adjChain_map hf (v :: rest) hrest⟩

theorem dropLast_map {α β : Type} (f : α → β) :
    ∀ L : List α, (L.map f).dropLast = L.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, List.dropLast_cons_cons]
    congr 1
    exact dropLast_map f (b :: rest)

theorem internalVerts_map {α β : Type} (f : α → β) (L : List α) :
    internalVerts (L.map f) = (internalVerts L).map f := by
  cases L with
  | nil => rfl
  | cons x xs =>
    simp only [internalVerts, List.map_cons, List.tail_cons]
    exact dropLast_map f xs

/-- Functoriality of K_{3,3} subdivisions along injective graph homomorphisms. -/
def K33Subdivision.map {V₁ V₂ : Type} {Adj₁ : V₁ → V₁ → Prop} {Adj₂ : V₂ → V₂ → Prop}
    (φ : V₁ → V₂) (hinj : ∀ x y, φ x = φ y → x = y)
    (hadj : ∀ x y, Adj₁ x y → Adj₂ (φ x) (φ y))
    (K : K33Subdivision V₁ Adj₁) : K33Subdivision V₂ Adj₂ where
  a := fun i => φ (K.a i)
  b := fun j => φ (K.b j)
  a_inj := fun i j h => K.a_inj i j (hinj _ _ h)
  b_inj := fun i j h => K.b_inj i j (hinj _ _ h)
  ab_disj := fun i j h => K.ab_disj i j (hinj _ _ h)
  path := fun i j => (K.path i j).map φ
  path_valid := fun i j =>
    let hv := K.path_valid i j
    { nodup := list_nodup_map_inj hinj _ hv.nodup
      len_ge2 := by rw [List.length_map]; exact hv.len_ge2
      head_eq := by rw [List.head?_map, hv.head_eq]; rfl
      last_eq := by rw [List.getLast?_map, hv.last_eq]; rfl
      chain := adjChain_map hadj _ hv.chain }
  internal_disj_a := fun i j k x hx hxeq => by
    rw [internalVerts_map, List.mem_map] at hx
    obtain ⟨y, hy, hfy⟩ := hx
    exact K.internal_disj_a i j k y hy (hinj _ _ (hfy.trans hxeq))
  internal_disj_b := fun i j k x hx hxeq => by
    rw [internalVerts_map, List.mem_map] at hx
    obtain ⟨y, hy, hfy⟩ := hx
    exact K.internal_disj_b i j k y hy (hinj _ _ (hfy.trans hxeq))
  internal_disj := fun i₁ j₁ i₂ j₂ x hne hx₁ hx₂ => by
    rw [internalVerts_map, List.mem_map] at hx₁ hx₂
    obtain ⟨y₁, hy₁, hfy₁⟩ := hx₁
    obtain ⟨y₂, hy₂, hfy₂⟩ := hx₂
    have hy : y₁ = y₂ := hinj _ _ (hfy₁.trans hfy₂.symm)
    subst hy
    exact K.internal_disj i₁ j₁ i₂ j₂ y₁ hne hy₁ hy₂

/-! ### Small cases: n = 1 (K_1) and n = 2 (K_2) -/

/-- Theorem (n = 1): T_1 has a single vertex (isomorphic to K_1, trivially planar). -/
theorem tantrix_T1_unique (u v : Tile 1 (by omega)) : u = v := by
  refine Quotient.inductionOn₂ u v (fun w₁ w₂ => ?_)
  apply Quotient.sound
  refine ⟨0, ?_⟩
  rw [rotFn_zero]
  funext i
  exact Fin.ext (by omega)

/-- Second tile of T_2: (0, 1, 0, 1). -/
def alt2Fn (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩

theorem alt2Fn_valid : ValidWord 2 alt2Fn := by
  intro c
  rcases c with ⟨c, hc⟩
  match c with
  | 0 =>
    refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, rfl, rfl, ?_⟩
    intro k hk
    have hkv : k.val % 2 = 0 := congrArg Fin.val hk
    by_cases h0 : k.val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (show k.val = 2 by omega)
  | 1 =>
    refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, rfl, rfl, ?_⟩
    intro k hk
    have hkv : k.val % 2 = 1 := congrArg Fin.val hk
    by_cases h1 : k.val = 1
    · left; exact Fin.ext h1
    · right; exact Fin.ext (show k.val = 3 by omega)
  | _ + 2 => omega

def alt2Word : TWord 2 := ⟨alt2Fn, alt2Fn_valid⟩

/-- Helper: every valid TWord 2 is rotationally equivalent to canonWord 2 or alt2Word. -/
theorem tword2_cases (w : TWord 2) :
    RotEquiv 2 (by omega) w (canonWord 2) ∨ RotEquiv 2 (by omega) w alt2Word := by
  obtain ⟨i, j, hij, hfi, hfj, huniq⟩ := w.valid ⟨0, by omega⟩
  have h01 : ∀ k : Fin 4, k ≠ i → k ≠ j → w.fn k = ⟨1, by omega⟩ := by
    intro k hki hkj
    have hne0 : (w.fn k).val ≠ 0 := by
      intro h0
      rcases huniq k (Fin.ext h0) with h | h
      · exact hki h
      · exact hkj h
    have hlt : (w.fn k).val < 2 := (w.fn k).isLt
    exact Fin.ext (show (w.fn k).val = 1 by omega)
  have hval_i : (w.fn i).val = 0 := congrArg Fin.val hfi
  have hval_j : (w.fn j).val = 0 := congrArg Fin.val hfj
  have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
  -- Check distance between i and j mod 4
  by_cases hd2 : (j.val + 4 - i.val) % 4 = 2
  · right
    refine ⟨i.val, ?_⟩
    funext k
    apply Fin.ext
    show (w.fn ⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩).val = k.val % 2
    by_cases hk0 : k.val % 2 = 0
    · have hor : (k.val + i.val) % 4 = i.val ∨ (k.val + i.val) % 4 = j.val := by omega
      rcases hor with h1 | h2
      · have heq : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext h1
        rw [heq, hval_i, hk0]
      · have heq : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j := Fin.ext h2
        rw [heq, hval_j, hk0]
    · have hni : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ i := by
        intro h; have hv : (k.val + i.val) % 4 = i.val := congrArg Fin.val h; omega
      have hnj : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ j := by
        intro h; have hv : (k.val + i.val) % 4 = j.val := congrArg Fin.val h; omega
      rw [h01 _ hni hnj]; show 1 = k.val % 2; omega
  · left
    have hadj : (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by omega
    rcases hadj with hij1 | hji1
    · refine ⟨i.val, ?_⟩
      funext k
      apply Fin.ext
      show (w.fn ⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩).val = k.val / 2
      by_cases hk0 : k.val = 0
      · have heq : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i :=
          Fin.ext (show (k.val + i.val) % 4 = i.val by omega)
        rw [heq, hval_i]; omega
      · by_cases hk1 : k.val = 1
        · have heq : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j :=
            Fin.ext (show (k.val + i.val) % 4 = j.val by omega)
          rw [heq, hval_j]; omega
        · have hni : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ i := by
            intro h; have hv : (k.val + i.val) % 4 = i.val := congrArg Fin.val h; omega
          have hnj : (⟨(k.val + i.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ j := by
            intro h; have hv : (k.val + i.val) % 4 = j.val := congrArg Fin.val h; omega
          rw [h01 _ hni hnj]; show 1 = k.val / 2; omega
    · refine ⟨j.val, ?_⟩
      funext k
      apply Fin.ext
      show (w.fn ⟨(k.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩).val = k.val / 2
      by_cases hk0 : k.val = 0
      · have heq : (⟨(k.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j :=
          Fin.ext (show (k.val + j.val) % 4 = j.val by omega)
        rw [heq, hval_j]; omega
      · by_cases hk1 : k.val = 1
        · have heq : (⟨(k.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i :=
            Fin.ext (show (k.val + j.val) % 4 = i.val by omega)
          rw [heq, hval_i]; omega
        · have hni : (⟨(k.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ i := by
            intro h; have hv : (k.val + j.val) % 4 = i.val := congrArg Fin.val h; omega
          have hnj : (⟨(k.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ j := by
            intro h; have hv : (k.val + j.val) % 4 = j.val := congrArg Fin.val h; omega
          rw [h01 _ hni hnj]; show 1 = k.val / 2; omega

theorem canon2_ne_alt2 :
    Quotient.mk (rotSetoid 2 (by omega)) (canonWord 2) ≠
    Quotient.mk (rotSetoid 2 (by omega)) alt2Word := by
  intro h
  obtain ⟨r, hr⟩ := Quotient.exact h
  have h0 := congrArg (fun f => (f ⟨0, by omega⟩).val) hr
  have h1 := congrArg (fun f => (f ⟨1, by omega⟩).val) hr
  have h2 := congrArg (fun f => (f ⟨2, by omega⟩).val) hr
  simp only [rotFn, canonWord, canonFn, alt2Word, alt2Fn] at h0 h1 h2
  have hrm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hrm with h' | h' | h' | h' <;> omega

/-- Theorem (n = 2): T_2 has exactly 2 adjacent vertices (isomorphic to K_2, trivially planar). -/
theorem tantrix_T2_is_K2 :
    ∃ u v : Tile 2 (by omega), u ≠ v ∧
      (∀ x : Tile 2 (by omega), x = u ∨ x = v) ∧
      TantrixAdj 2 (by omega) u v := by
  refine ⟨Quotient.mk (rotSetoid 2 (by omega)) (canonWord 2),
          Quotient.mk (rotSetoid 2 (by omega)) alt2Word,
          canon2_ne_alt2, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x (fun w => ?_)
    rcases tword2_cases w with h | h
    · left; exact Quotient.sound h
    · right; exact Quotient.sound h
  · refine ⟨canon2_ne_alt2, canonWord 2, alt2Word, rfl, rfl, 1, ?_⟩
    funext i
    have hdec : ∀ k : Fin 4, swapFn 2 (by omega) 1 (canonWord 2).fn k = alt2Word.fn k := by decide
    exact hdec i

/-! ### Case n = 3 (and T_3^comm): Explicit 8-vertex K_{3,3} subdivision -/

/-- Helper to build a Fin 6 -> Fin 3 word from 6 explicit values. -/
def mkWord6 (a0 a1 a2 a3 a4 a5 : Fin 3) (i : Fin 6) : Fin 3 :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | _ => a5

/-- Decidable check for ValidWord 3. -/
def isValidWord3Bool (f : Fin 6 → Fin 3) : Bool :=
  (List.finRange 3).all fun c =>
    ((List.finRange 6).filter (fun i => decide (f i = c))).length == 2

theorem validWord3_of_bool (f : Fin 6 → Fin 3) (h : isValidWord3Bool f = true) :
    ValidWord 3 f := by
  intro c
  -- Extract the exact two positions by case split on Fin 6
  have hmem : c ∈ List.finRange 3 := List.mem_finRange c
  simp only [isValidWord3Bool, List.all_eq_true] at h
  have hc := h c hmem
  simp only [beq_iff_eq] at hc
  generalize hL : (List.finRange 6).filter (fun i => decide (f i = c)) = L at hc
  match L with
  | [i, j] =>
    have hnodup : [i, j].Nodup := by
      rw [← hL]; exact (List.nodup_finRange 6).filter _
    rw [List.nodup_cons] at hnodup
    have hij : i ≠ j := fun heq => hnodup.1 (heq ▸ List.mem_cons_self)
    have hfi : f i = c := by
      have hm : i ∈ (List.finRange 6).filter (fun i => decide (f i = c)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at hm
      exact of_decide_eq_true hm.2
    have hfj : f j = c := by
      have hm : j ∈ (List.finRange 6).filter (fun i => decide (f i = c)) := by
        rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self
      rw [List.mem_filter] at hm
      exact of_decide_eq_true hm.2
    refine ⟨i, j, hij, hfi, hfj, ?_⟩
    intro k hfk
    have hm : k ∈ [i, j] := by
      rw [← hL, List.mem_filter]
      exact ⟨List.mem_finRange k, decide_eq_true hfk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  | [] => simp at hc
  | [_] => simp at hc
  | _ :: _ :: _ :: _ => simp at hc

/-- The 8 commercial Tantrix words forming a K_{3,3} subdivision in T_3^comm (and T_3). -/
def k33T3Fn (idx : Fin 8) : Fin 6 → Fin 3 :=
  match idx.val with
  | 0 => mkWord6 0 0 1 2 1 2  -- a0: BBRYRY
  | 1 => mkWord6 0 0 2 1 2 1  -- a1: BBYRYR
  | 2 => mkWord6 0 1 0 1 2 2  -- a2: BRBRYY
  | 3 => mkWord6 0 0 1 2 2 1  -- b0: BBRYYR
  | 4 => mkWord6 0 1 0 2 1 2  -- b1: BRBYRY
  | 5 => mkWord6 0 0 2 1 1 2  -- b2: BBYRRY
  | 6 => mkWord6 0 0 1 1 2 2  -- int1: BBRRYY
  | _ => mkWord6 0 1 1 2 0 2  -- int2: BRRYBY

theorem k33T3Fn_valid : ∀ idx : Fin 8, ValidWord 3 (k33T3Fn idx) := by
  have hall : ∀ idx : Fin 8, isValidWord3Bool (k33T3Fn idx) = true := by decide
  intro idx
  exact validWord3_of_bool (k33T3Fn idx) (hall idx)

def k33T3Word (idx : Fin 8) : TWord 3 := ⟨k33T3Fn idx, k33T3Fn_valid idx⟩

def k33T3Tile (idx : Fin 8) : Tile 3 (by omega) :=
  Quotient.mk (rotSetoid 3 (by omega)) (k33T3Word idx)

/-- All 8 tiles in k33T3Tile are pairwise distinct (non-rotation-equivalent). -/
theorem k33T3Tile_inj (i j : Fin 8) (h : k33T3Tile i = k33T3Tile j) : i = j := by
  obtain ⟨r, hr⟩ := Quotient.exact h
  have hr' : rotFn 3 (by omega) (r % 6) (k33T3Fn i) = k33T3Fn j := by
    rw [rotFn_mod]; exact hr
  have hdec : ∀ (a b : Fin 8) (s : Fin 6),
      (∀ k : Fin 6, rotFn 3 (by omega) s.val (k33T3Fn a) k = k33T3Fn b k) → a = b := by
    decide
  exact hdec i j ⟨r % 6, Nat.mod_lt r (by omega)⟩ (fun k => congrFun hr' k)

/-- Undirected edge relation of the 8-vertex K_{3,3} subdivision graph. -/
def k33T3Edge (u v : Fin 8) : Bool :=
  let pairs : List (Fin 8 × Fin 8) :=
    [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(6,7),(7,5)]
  pairs.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Explicit witness (p, r) showing every edge of k33T3Edge maps to a TantrixAdj edge in T_3. -/
theorem k33T3Tile_adj (u v : Fin 8) (h : k33T3Edge u v = true) :
    TantrixAdj 3 (by omega) (k33T3Tile u) (k33T3Tile v) := by
  have hne : u ≠ v := by
    have h1 : ∀ a b : Fin 8, k33T3Edge a b = true → a ≠ b := by decide
    exact h1 u v h
  have hne_tile : k33T3Tile u ≠ k33T3Tile v := fun heq => hne (k33T3Tile_inj u v heq)
  rw [k33T3Tile, k33T3Tile, tantrixAdj_iff_swap_rep]
  refine ⟨hne_tile, ?_⟩
  have hex : ∀ a b : Fin 8, k33T3Edge a b = true →
      ∃ p : Fin 6, ∃ r : Fin 6, ∀ k : Fin 6,
        rotFn 3 (by omega) r.val (swapFn 3 (by omega) p.val (k33T3Fn a)) k = k33T3Fn b k := by
    decide
  obtain ⟨p, r, hpr⟩ := hex u v h
  refine ⟨p.val, p.isLt, Quotient.sound ⟨r.val, funext hpr⟩⟩

def k33Fin8Path (i j : Fin 3) : List (Fin 8) :=
  match i.val, j.val with
  | 2, 2 => [⟨2, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨5, by omega⟩]
  | _, _ => [⟨i.val, by omega⟩, ⟨j.val + 3, by omega⟩]

def adjChainBool {V : Type} (E : V → V → Bool) : List V → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => E u v && adjChainBool E (v :: rest)

theorem adjChain_of_bool {V : Type} (E : V → V → Bool) :
    ∀ L : List V, adjChainBool E L = true → AdjChain (fun u v => E u v = true) L
  | [], _ => trivial
  | [_], _ => trivial
  | u :: v :: rest, h => by
    simp only [adjChainBool, Bool.and_eq_true] at h
    exact ⟨h.1, adjChain_of_bool E (v :: rest) h.2⟩

/-- The 8-vertex K_{3,3} subdivision on Fin 8. -/
def k33Fin8 : K33Subdivision (Fin 8) (fun u v => k33T3Edge u v = true) where
  a := fun i => ⟨i.val, by omega⟩
  b := fun j => ⟨j.val + 3, by omega⟩
  a_inj := by decide
  b_inj := by decide
  ab_disj := by decide
  path := k33Fin8Path
  path_valid := fun i j =>
    { nodup := by
        have h : ∀ i j : Fin 3, (k33Fin8Path i j).Nodup := by decide
        exact h i j
      len_ge2 := by
        have h : ∀ i j : Fin 3, 2 ≤ (k33Fin8Path i j).length := by decide
        exact h i j
      head_eq := by
        have h : ∀ i j : Fin 3, (k33Fin8Path i j).head? = some ⟨i.val, by omega⟩ := by decide
        exact h i j
      last_eq := by
        have h : ∀ i j : Fin 3, (k33Fin8Path i j).getLast? = some ⟨j.val + 3, by omega⟩ := by decide
        exact h i j
      chain := by
        have h : ∀ i j : Fin 3, adjChainBool k33T3Edge (k33Fin8Path i j) = true := by decide
        exact adjChain_of_bool k33T3Edge (k33Fin8Path i j) (h i j) }
  internal_disj_a := by
    have h : ∀ (i j k : Fin 3) (x : Fin 8), x ∈ internalVerts (k33Fin8Path i j) → x ≠ ⟨k.val, by omega⟩ := by decide
    exact h
  internal_disj_b := by
    have h : ∀ (i j k : Fin 3) (x : Fin 8), x ∈ internalVerts (k33Fin8Path i j) → x ≠ ⟨k.val + 3, by omega⟩ := by decide
    exact h
  internal_disj := by
    have h : ∀ (i₁ j₁ i₂ j₂ : Fin 3) (x : Fin 8), (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
        x ∈ internalVerts (k33Fin8Path i₁ j₁) → x ∉ internalVerts (k33Fin8Path i₂ j₂) := by decide
    exact h

/-- Theorem (n = 3): T_3 contains an explicit 8-vertex K_{3,3} subdivision. -/
def tantrix_T3_K33 : K33Subdivision (Tile 3 (by omega)) (TantrixAdj 3 (by omega)) :=
  k33Fin8.map k33T3Tile k33T3Tile_inj k33T3Tile_adj

/-! ### Case n >= 4: Injective Embedding of W_3 into T_n and Explicit 18-vertex K_{3,3} -/

/-- Embed any valid 6-letter word w (colors in Fin 3) into a valid 2n-letter word (n >= 4)
    by appending the canonical tail (3, 3, 4, 4, ..., n-1, n-1). -/
def embedW3Fn (n : Nat) (hn : 4 ≤ n) (w : Fin 6 → Fin 3) (i : Fin (2 * n)) : Fin n :=
  if hi : i.val < 6 then ⟨(w ⟨i.val, hi⟩).val, by omega⟩
  else ⟨i.val / 2, by omega⟩

theorem embedW3Fn_valid (n : Nat) (hn : 4 ≤ n) (w : Fin 6 → Fin 3) (hw : ValidWord 3 w) :
    ValidWord n (embedW3Fn n hn w) := by
  intro c
  by_cases hc3 : c.val < 3
  · obtain ⟨i, j, hij, hfi, hfj, huniq⟩ := hw ⟨c.val, hc3⟩
    refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro h; exact hij (Fin.ext (congrArg (Fin.val : Fin (2 * n) → Nat) h))
    · apply Fin.ext; simp only [embedW3Fn, i.isLt, ↓reduceDIte]; exact congrArg Fin.val hfi
    · apply Fin.ext; simp only [embedW3Fn, j.isLt, ↓reduceDIte]; exact congrArg Fin.val hfj
    · intro k hfk
      by_cases hk6 : k.val < 6
      · simp only [embedW3Fn, hk6, ↓reduceDIte] at hfk
        have hfk' : w ⟨k.val, hk6⟩ = ⟨c.val, hc3⟩ :=
          Fin.ext (show (w ⟨k.val, hk6⟩).val = c.val from congrArg Fin.val hfk)
        rcases huniq ⟨k.val, hk6⟩ hfk' with h1 | h2
        · left; exact Fin.ext (show k.val = i.val from congrArg Fin.val h1)
        · right; exact Fin.ext (show k.val = j.val from congrArg Fin.val h2)
      · simp only [embedW3Fn, hk6, ↓reduceDIte] at hfk
        have hval : k.val / 2 = c.val := congrArg Fin.val hfk
        omega
  · refine ⟨⟨2 * c.val, by omega⟩, ⟨2 * c.val + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro h; have hv : 2 * c.val = 2 * c.val + 1 := congrArg Fin.val h; omega
    · apply Fin.ext
      have hnot : ¬ (2 * c.val < 6) := by omega
      simp only [embedW3Fn, hnot, ↓reduceDIte]; omega
    · apply Fin.ext
      have hnot : ¬ (2 * c.val + 1 < 6) := by omega
      simp only [embedW3Fn, hnot, ↓reduceDIte]; omega
    · intro k hfk
      by_cases hk6 : k.val < 6
      · simp only [embedW3Fn, hk6, ↓reduceDIte] at hfk
        have hval : (w ⟨k.val, hk6⟩).val = c.val := congrArg Fin.val hfk
        have hlt3 : (w ⟨k.val, hk6⟩).val < 3 := (w ⟨k.val, hk6⟩).isLt
        omega
      · simp only [embedW3Fn, hk6, ↓reduceDIte] at hfk
        have hval : k.val / 2 = c.val := congrArg Fin.val hfk
        by_cases hev : k.val = 2 * c.val
        · left; exact Fin.ext hev
        · right; exact Fin.ext (show k.val = 2 * c.val + 1 by omega)

def embedW3Word (n : Nat) (hn : 4 ≤ n) (w : Fin 6 → Fin 3) (hw : ValidWord 3 w) : TWord n :=
  ⟨embedW3Fn n hn w, embedW3Fn_valid n hn w hw⟩

/-- Key 3,3-anchor lemma: for n >= 4, the embedding w |-> [w · 3344...(n-1)(n-1)] is INJECTIVE! -/
theorem embedW3_injective (n : Nat) (hn : 4 ≤ n)
    (w₁ w₂ : Fin 6 → Fin 3) (hw₁ : ValidWord 3 w₁) (hw₂ : ValidWord 3 w₂)
    (heq : Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₁ hw₁) =
           Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₂ hw₂)) :
    w₁ = w₂ := by
  obtain ⟨r, hr⟩ := Quotient.exact heq
  -- Positions 6 and 7 are the UNIQUE positions with color 3 in both words!
  have hval3 : ∀ w : Fin 6 → Fin 3, ∀ idx : Fin (2 * n),
      (embedW3Fn n hn w idx).val = 3 ↔ idx.val = 6 ∨ idx.val = 7 := by
    intro w idx
    by_cases h6 : idx.val < 6
    · simp only [embedW3Fn, h6, ↓reduceDIte]
      have hlt : (w ⟨idx.val, h6⟩).val < 3 := (w ⟨idx.val, h6⟩).isLt
      constructor <;> intro h <;> omega
    · simp only [embedW3Fn, h6, ↓reduceDIte]
      constructor <;> intro h <;> omega
  have h6 : (embedW3Fn n hn w₁ ⟨(6 + r) % (2 * n), Nat.mod_lt _ (by omega)⟩).val = 3 := by
    have := congrArg (fun f => (f ⟨6, by omega⟩).val) hr
    simp only [rotFn, embedW3Word] at this
    rw [this]; exact (hval3 w₂ ⟨6, by omega⟩).mpr (Or.inl rfl)
  have h7 : (embedW3Fn n hn w₁ ⟨(7 + r) % (2 * n), Nat.mod_lt _ (by omega)⟩).val = 3 := by
    have := congrArg (fun f => (f ⟨7, by omega⟩).val) hr
    simp only [rotFn, embedW3Word] at this
    rw [this]; exact (hval3 w₂ ⟨7, by omega⟩).mpr (Or.inr rfl)
  have h6_pos : (6 + r) % (2 * n) = 6 ∨ (6 + r) % (2 * n) = 7 := (hval3 w₁ _).mp h6
  have h7_pos : (7 + r) % (2 * n) = 6 ∨ (7 + r) % (2 * n) = 7 := (hval3 w₁ _).mp h7
  -- Since 2n >= 8, (6 + r) % 2n in {6, 7} and (7 + r) % 2n in {6, 7} forces r % 2n = 0!
  have hr0 : r % (2 * n) = 0 := by
    have hrm : r % (2 * n) < 2 * n := Nat.mod_lt r (by omega)
    have h6' : (6 + r) % (2 * n) = (6 + r % (2 * n)) % (2 * n) := by rw [Nat.add_mod_mod]
    have h7' : (7 + r) % (2 * n) = (7 + r % (2 * n)) % (2 * n) := by rw [Nat.add_mod_mod]
    rw [h6'] at h6_pos; rw [h7'] at h7_pos
    have hmod_cases : ∀ a : Nat, a < 2 * n →
        (a + r % (2 * n) < 2 * n ∧ (a + r % (2 * n)) % (2 * n) = a + r % (2 * n)) ∨
        (2 * n ≤ a + r % (2 * n) ∧ (a + r % (2 * n)) % (2 * n) = a + r % (2 * n) - 2 * n) := by
      intro a ha
      by_cases h : a + r % (2 * n) < 2 * n
      · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    rcases hmod_cases 6 (by omega) with ⟨_, hm6⟩ | ⟨_, hm6⟩ <;>
      rcases hmod_cases 7 (by omega) with ⟨_, hm7⟩ | ⟨_, hm7⟩
    · rw [hm6] at h6_pos; rw [hm7] at h7_pos; omega
    · rw [hm6] at h6_pos; rw [hm7] at h7_pos; omega
    · rw [hm6] at h6_pos; rw [hm7] at h7_pos; omega
    · rw [hm6] at h6_pos; rw [hm7] at h7_pos; omega
  have hr_eq : embedW3Fn n hn w₁ = embedW3Fn n hn w₂ := by
    have h1 := hr
    rw [← rotFn_mod, hr0, rotFn_zero] at h1
    exact h1
  funext k
  have hk := congrArg (fun f => (f ⟨k.val, by omega⟩).val) hr_eq
  simp only [embedW3Fn, k.isLt, ↓reduceDIte] at hk
  exact Fin.ext hk

/-- Interior adjacent swaps (p < 5) on Fin 6 -> Fin 3 map to adjacent swaps in T_n (n >= 4). -/
theorem embedW3_preserves_swap (n : Nat) (hn : 4 ≤ n)
    (w₁ w₂ : Fin 6 → Fin 3) (hw₁ : ValidWord 3 w₁) (hw₂ : ValidWord 3 w₂)
    (hne : w₁ ≠ w₂) (p : Nat) (hp : p < 5)
    (hsw : swapFn 3 (by omega) p w₁ = w₂) :
    TantrixAdj n (by omega)
      (Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₁ hw₁))
      (Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₂ hw₂)) := by
  have hne_tile : Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₁ hw₁) ≠
                  Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn w₂ hw₂) :=
    fun heq => hne (embedW3_injective n hn w₁ w₂ hw₁ hw₂ heq)
  refine ⟨hne_tile, embedW3Word n hn w₁ hw₁, embedW3Word n hn w₂ hw₂, rfl, rfl, p, ?_⟩
  funext i
  simp only [embedW3Word, swapFn, swapIdx,
             Nat.mod_eq_of_lt (by omega : p < 2 * n),
             Nat.mod_eq_of_lt (by omega : p + 1 < 2 * n)]
  by_cases hi1 : i.val = p
  · simp only [hi1, ↓reduceIte]
    have hlt1 : p + 1 < 6 := by omega
    have hlt0 : p < 6 := by omega
    have hi6 : i.val < 6 := by omega
    simp only [embedW3Fn, hlt1, hi6, ↓reduceDIte]
    have hval := congrArg (fun f => (f ⟨p, hlt0⟩).val) hsw
    simp only [swapFn, swapIdx,
               Nat.mod_eq_of_lt (by omega : p < 6),
               Nat.mod_eq_of_lt (by omega : p + 1 < 6), ↓reduceIte] at hval
    apply Fin.ext
    show (w₁ ⟨p + 1, hlt1⟩).val = (w₂ ⟨i.val, hi6⟩).val
    have hi_eq : (⟨i.val, hi6⟩ : Fin 6) = ⟨p, hlt0⟩ := Fin.ext hi1
    rw [hi_eq]; exact hval
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i.val = p + 1
    · simp only [hi2, ↓reduceIte]
      have hlt0 : p < 6 := by omega
      have hlt1 : p + 1 < 6 := by omega
      have hi6 : i.val < 6 := by omega
      simp only [embedW3Fn, hlt0, hi6, ↓reduceDIte]
      have hval := congrArg (fun f => (f ⟨p + 1, hlt1⟩).val) hsw
      have hne_p : p + 1 ≠ p := by omega
      simp only [swapFn, swapIdx,
                 Nat.mod_eq_of_lt (by omega : p < 6),
                 Nat.mod_eq_of_lt (by omega : p + 1 < 6), hne_p, ↓reduceIte] at hval
      apply Fin.ext
      show (w₁ ⟨p, hlt0⟩).val = (w₂ ⟨i.val, hi6⟩).val
      have hi_eq : (⟨i.val, hi6⟩ : Fin 6) = ⟨p + 1, hlt1⟩ := Fin.ext hi2
      rw [hi_eq]; exact hval
    · simp only [hi2, ↓reduceIte]
      by_cases hi6 : i.val < 6
      · simp only [embedW3Fn, hi6, ↓reduceDIte]
        have hval := congrArg (fun f => (f ⟨i.val, hi6⟩).val) hsw
        simp only [swapFn, swapIdx,
                   Nat.mod_eq_of_lt (by omega : p < 6),
                   Nat.mod_eq_of_lt (by omega : p + 1 < 6), hi1, hi2, ↓reduceIte] at hval
        exact Fin.ext hval
      · simp only [embedW3Fn, hi6, ↓reduceDIte]

/-- The 18 words in W_3 forming a K_{3,3} subdivision under interior swaps p in {0,1,2,3,4}. -/
def k33W3Fn (idx : Fin 18) : Fin 6 → Fin 3 :=
  match idx.val with
  | 0  => mkWord6 0 1 0 2 1 2  -- a0
  | 1  => mkWord6 0 1 2 0 1 2  -- a1
  | 2  => mkWord6 0 1 2 0 2 1  -- a2
  | 3  => mkWord6 0 1 2 1 0 2  -- b0
  | 4  => mkWord6 0 2 1 0 1 2  -- b1
  | 5  => mkWord6 1 0 2 0 1 2  -- b2
  | 6  => mkWord6 0 1 0 1 2 2  -- path(a0,b0) #1
  | 7  => mkWord6 0 1 1 0 2 2  -- path(a0,b0) #2
  | 8  => mkWord6 0 1 1 2 0 2  -- path(a0,b0) #3
  | 9  => mkWord6 0 0 1 2 1 2  -- path(a0,b1) #1
  | 10 => mkWord6 0 0 2 1 1 2  -- path(a0,b1) #2
  | 11 => mkWord6 0 2 0 1 1 2  -- path(a0,b1) #3
  | 12 => mkWord6 1 0 0 2 1 2  -- path(a0,b2) #1
  | 13 => mkWord6 0 1 2 2 0 1  -- path(a2,b0) #1
  | 14 => mkWord6 0 1 2 2 1 0  -- path(a2,b0) #2
  | 15 => mkWord6 0 1 2 1 2 0  -- path(a2,b0) #3
  | 16 => mkWord6 0 2 1 0 2 1  -- path(a2,b1) #1
  | _  => mkWord6 1 0 2 0 2 1  -- path(a2,b2) #1

theorem k33W3Fn_valid : ∀ idx : Fin 18, ValidWord 3 (k33W3Fn idx) := by
  have hall : ∀ idx : Fin 18, isValidWord3Bool (k33W3Fn idx) = true := by decide
  intro idx
  exact validWord3_of_bool (k33W3Fn idx) (hall idx)

theorem k33W3Fn_inj : ∀ i j : Fin 18, k33W3Fn i = k33W3Fn j → i = j := by
  intro i j h
  have hdec : ∀ a b : Fin 18, (∀ k : Fin 6, k33W3Fn a k = k33W3Fn b k) → a = b := by decide
  exact hdec i j (fun k => congrFun h k)

/-- Undirected edge relation of the 18-vertex K_{3,3} subdivision graph in W_3. -/
def k33W3Edge (u v : Fin 18) : Bool :=
  let pairs : List (Fin 18 × Fin 18) :=
    [(0,6),(6,7),(7,8),(8,3),
     (0,9),(9,10),(10,11),(11,4),
     (0,12),(12,5),
     (1,3),(1,4),(1,5),
     (2,13),(13,14),(14,15),(15,3),
     (2,16),(16,4),
     (2,17),(17,5)]
  pairs.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def k33Fin18Path (i j : Fin 3) : List (Fin 18) :=
  match i.val, j.val with
  | 0, 0 => [⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨3, by omega⟩]
  | 0, 1 => [⟨0, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨4, by omega⟩]
  | 0, 2 => [⟨0, by omega⟩, ⟨12, by omega⟩, ⟨5, by omega⟩]
  | 1, 0 => [⟨1, by omega⟩, ⟨3, by omega⟩]
  | 1, 1 => [⟨1, by omega⟩, ⟨4, by omega⟩]
  | 1, 2 => [⟨1, by omega⟩, ⟨5, by omega⟩]
  | 2, 0 => [⟨2, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨3, by omega⟩]
  | 2, 1 => [⟨2, by omega⟩, ⟨16, by omega⟩, ⟨4, by omega⟩]
  | 2, 2 => [⟨2, by omega⟩, ⟨17, by omega⟩, ⟨5, by omega⟩]
  | _, _ => []

/-- The 18-vertex K_{3,3} subdivision on Fin 18. -/
def k33Fin18 : K33Subdivision (Fin 18) (fun u v => k33W3Edge u v = true) where
  a := fun i => ⟨i.val, by omega⟩
  b := fun j => ⟨j.val + 3, by omega⟩
  a_inj := by decide
  b_inj := by decide
  ab_disj := by decide
  path := k33Fin18Path
  path_valid := fun i j =>
    { nodup := by
        have h : ∀ i j : Fin 3, (k33Fin18Path i j).Nodup := by decide
        exact h i j
      len_ge2 := by
        have h : ∀ i j : Fin 3, 2 ≤ (k33Fin18Path i j).length := by decide
        exact h i j
      head_eq := by
        have h : ∀ i j : Fin 3, (k33Fin18Path i j).head? = some ⟨i.val, by omega⟩ := by decide
        exact h i j
      last_eq := by
        have h : ∀ i j : Fin 3, (k33Fin18Path i j).getLast? = some ⟨j.val + 3, by omega⟩ := by decide
        exact h i j
      chain := by
        have h : ∀ i j : Fin 3, adjChainBool k33W3Edge (k33Fin18Path i j) = true := by decide
        exact adjChain_of_bool k33W3Edge (k33Fin18Path i j) (h i j) }
  internal_disj_a := by
    have h : ∀ (i j k : Fin 3) (x : Fin 18), x ∈ internalVerts (k33Fin18Path i j) → x ≠ ⟨k.val, by omega⟩ := by decide
    exact h
  internal_disj_b := by
    have h : ∀ (i j k : Fin 3) (x : Fin 18), x ∈ internalVerts (k33Fin18Path i j) → x ≠ ⟨k.val + 3, by omega⟩ := by decide
    exact h
  internal_disj := by
    have h : ∀ (i₁ j₁ i₂ j₂ : Fin 3) (x : Fin 18), (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
        x ∈ internalVerts (k33Fin18Path i₁ j₁) → x ∉ internalVerts (k33Fin18Path i₂ j₂) := by decide
    exact h

theorem k33W3Edge_swap_exists :
    ∀ a b : Fin 18, k33W3Edge a b = true →
      ∃ p : Fin 5, ∀ k : Fin 6, swapFn 3 (by omega) p.val (k33W3Fn a) k = k33W3Fn b k := by
  decide

/-- Theorem (n >= 4): Every T_n for n >= 4 contains an explicit 18-vertex K_{3,3} subdivision. -/
def tantrix_Tn_K33_ge4 (n : Nat) (hn : 4 ≤ n) :
    K33Subdivision (Tile n (by omega)) (TantrixAdj n (by omega)) :=
  k33Fin18.map
    (fun idx => Quotient.mk (rotSetoid n (by omega)) (embedW3Word n hn (k33W3Fn idx) (k33W3Fn_valid idx)))
    (fun i j h => k33W3Fn_inj i j (embedW3_injective n hn _ _ _ _ h))
    (fun u v huv => by
      have hne : u ≠ v := by
        have h1 : ∀ a b : Fin 18, k33W3Edge a b = true → a ≠ b := by decide
        exact h1 u v huv
      have hne_w : k33W3Fn u ≠ k33W3Fn v := fun heq => hne (k33W3Fn_inj u v heq)
      obtain ⟨p, hp⟩ := k33W3Edge_swap_exists u v huv
      exact embedW3_preserves_swap n hn (k33W3Fn u) (k33W3Fn v)
        (k33W3Fn_valid u) (k33W3Fn_valid v) hne_w p.val p.isLt (funext hp))

/-- Theorem 2 (Complete Non-Planarity for all n >= 3):
    For every n >= 3, the Tantrix graph T_n contains an explicit K_{3,3} topological minor
    (subdivision), hence is non-planar (and never a 3-polytope 1-skeleton by Steinitz). -/
theorem tantrix_has_K33_for_all_ge3 (n : Nat) (hn : 3 ≤ n) :
    Nonempty (K33Subdivision (Tile n (by omega)) (TantrixAdj n (by omega))) := by
  by_cases h3 : n = 3
  · subst h3; exact ⟨tantrix_T3_K33⟩
  · exact ⟨tantrix_Tn_K33_ge4 n (by omega)⟩

/-! ## Section 4: Complete Eulerian Classification of T_n (n >= 1) -/

/-- Exact vertex degree in T_n, defined via a duplicate-free list of all neighbors. -/
def HasDegree (n : Nat) (hn : 0 < n) (u : Tile n hn) (d : Nat) : Prop :=
  ∃ L : List (Tile n hn), L.Nodup ∧ L.length = d ∧ ∀ v, v ∈ L ↔ TantrixAdj n hn u v

/-- A Tantrix graph T_n is Eulerian (necessary and sufficient since T_n is connected)
    iff every vertex has even degree. -/
def AllDegreesEven (n : Nat) (hn : 0 < n) : Prop :=
  ∀ u d, HasDegree n hn u d → d % 2 = 0

/-- Rotation-invariant predicate: the two occurrences of color c are cyclically adjacent. -/
def ColorAdj (n : Nat) (hn : 0 < n) (f : Fin (2 * n) → Fin n) (c : Fin n) : Prop :=
  ∃ i : Fin (2 * n), f i = c ∧ f ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ = c

theorem colorAdj_rot (n : Nat) (hn : 0 < n) (r : Nat) (f : Fin (2 * n) → Fin n) (c : Fin n) :
    ColorAdj n hn (rotFn n hn r f) c ↔ ColorAdj n hn f c := by
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨⟨(i.val + r) % (2 * n), Nat.mod_lt _ (by omega)⟩, h1, ?_⟩
    have hidx : ((i.val + r) % (2 * n) + 1) % (2 * n) = ((i.val + 1) % (2 * n) + r) % (2 * n) := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hfin : (⟨((i.val + r) % (2 * n) + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
                ⟨((i.val + 1) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
    rw [hfin]; exact h2
  · rintro ⟨i, h1, h2⟩
    let r' := 2 * n - r % (2 * n)
    refine ⟨⟨(i.val + r') % (2 * n), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · simp only [rotFn]
      have hfin : (⟨((i.val + r') % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = i :=
        Fin.ext (shift_back_cancel (2 * n) r i.val (by omega) i.isLt)
      rw [hfin]; exact h1
    · simp only [rotFn]
      have hidx : (((i.val + r') % (2 * n) + 1) % (2 * n) + r) % (2 * n) = (i.val + 1) % (2 * n) := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r, ← Nat.add_assoc,
            Nat.add_mod, shift_back_cancel (2 * n) r i.val (by omega) i.isLt]
        exact Nat.add_mod_mod i.val 1 (2 * n)
      have hfin : (⟨(((i.val + r') % (2 * n) + 1) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
                  ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
      rw [hfin]; exact h2

theorem colorAdj_of_rotEquiv (n : Nat) (hn : 0 < n) {w₁ w₂ : TWord n}
    (h : RotEquiv n hn w₁ w₂) (c : Fin n) :
    ColorAdj n hn w₁.fn c ↔ ColorAdj n hn w₂.fn c := by
  obtain ⟨r, hr⟩ := h
  rw [← hr, colorAdj_rot]

/-- Rotation-invariant predicate: color mid sits cyclically between two copies of color c. -/
def ColorTrapped (n : Nat) (hn : 0 < n) (f : Fin (2 * n) → Fin n) (c mid : Fin n) : Prop :=
  ∃ i : Fin (2 * n), f i = c ∧
    f ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ = mid ∧
    f ⟨(i.val + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ = c

theorem colorTrapped_rot (n : Nat) (hn : 0 < n) (r : Nat) (f : Fin (2 * n) → Fin n) (c mid : Fin n) :
    ColorTrapped n hn (rotFn n hn r f) c mid ↔ ColorTrapped n hn f c mid := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨⟨(i.val + r) % (2 * n), Nat.mod_lt _ (by omega)⟩, h1, ?_, ?_⟩
    · have hidx : ((i.val + r) % (2 * n) + 1) % (2 * n) = ((i.val + 1) % (2 * n) + r) % (2 * n) := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      rw [show (⟨((i.val + r) % (2 * n) + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
               ⟨((i.val + 1) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext hidx]
      exact h2
    · have hidx : ((i.val + r) % (2 * n) + 2) % (2 * n) = ((i.val + 2) % (2 * n) + r) % (2 * n) := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      rw [show (⟨((i.val + r) % (2 * n) + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
               ⟨((i.val + 2) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext hidx]
      exact h3
  · rintro ⟨i, h1, h2, h3⟩
    let r' := 2 * n - r % (2 * n)
    refine ⟨⟨(i.val + r') % (2 * n), Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_⟩
    · simp only [rotFn]
      rw [show (⟨((i.val + r') % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = i
          from Fin.ext (shift_back_cancel (2 * n) r i.val (by omega) i.isLt)]
      exact h1
    · simp only [rotFn]
      have hidx : (((i.val + r') % (2 * n) + 1) % (2 * n) + r) % (2 * n) = (i.val + 1) % (2 * n) := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r, ← Nat.add_assoc,
            Nat.add_mod, shift_back_cancel (2 * n) r i.val (by omega) i.isLt]
        exact Nat.add_mod_mod i.val 1 (2 * n)
      rw [show (⟨(((i.val + r') % (2 * n) + 1) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
               ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext hidx]
      exact h2
    · simp only [rotFn]
      have hidx : (((i.val + r') % (2 * n) + 2) % (2 * n) + r) % (2 * n) = (i.val + 2) % (2 * n) := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 2 r, ← Nat.add_assoc,
            Nat.add_mod, shift_back_cancel (2 * n) r i.val (by omega) i.isLt]
        exact Nat.add_mod_mod i.val 2 (2 * n)
      rw [show (⟨(((i.val + r') % (2 * n) + 2) % (2 * n) + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
               ⟨(i.val + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext hidx]
      exact h3

theorem colorTrapped_of_rotEquiv (n : Nat) (hn : 0 < n) {w₁ w₂ : TWord n}
    (h : RotEquiv n hn w₁ w₂) (c mid : Fin n) :
    ColorTrapped n hn w₁.fn c mid ↔ ColorTrapped n hn w₂.fn c mid := by
  obtain ⟨r, hr⟩ := h
  rw [← hr, colorTrapped_rot]

/-- Helper: if swapping positions p and (p+1)%2n touches two EQUAL values, swapFn fixes f. -/
theorem swapFn_eq_self_of_eq (n : Nat) (hn : 0 < n) (p : Nat) (f : Fin (2 * n) → Fin n)
    (heq : f ⟨p % (2 * n), Nat.mod_lt _ (by omega)⟩ = f ⟨(p + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩) :
    swapFn n hn p f = f := by
  funext i
  simp only [swapFn, swapIdx]
  by_cases ha : i.val = p % (2 * n)
  · simp only [ha, ↓reduceIte]
    have hi : i = ⟨p % (2 * n), Nat.mod_lt _ (by omega)⟩ := Fin.ext ha
    rw [hi, heq]
  · simp only [ha, ↓reduceIte]
    by_cases hb : i.val = (p + 1) % (2 * n)
    · simp only [hb, ↓reduceIte]
      have hi : i = ⟨(p + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := Fin.ext hb
      rw [hi, heq]
    · simp only [hb, ↓reduceIte]

/-! ### Eulerian case n = 1 and non-Eulerian case n = 2 -/

theorem tantrix_T1_all_degrees_even : AllDegreesEven 1 (by omega) := by
  intro u d ⟨L, _, hlen, hmem⟩
  cases L with
  | nil => simp at hlen; omega
  | cons v _ =>
    have hadj := (hmem v).mp List.mem_cons_self
    exact absurd (tantrix_T1_unique u v) hadj.1

theorem tantrix_T2_canon_degree_1 :
    HasDegree 2 (by omega) (Quotient.mk (rotSetoid 2 (by omega)) (canonWord 2)) 1 := by
  refine ⟨[Quotient.mk (rotSetoid 2 (by omega)) alt2Word], by simp, rfl, ?_⟩
  intro v
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hv
    rw [hv]
    refine ⟨canon2_ne_alt2, canonWord 2, alt2Word, rfl, rfl, 1, ?_⟩
    funext i
    have hdec : ∀ k : Fin 4, swapFn 2 (by omega) 1 (canonWord 2).fn k = alt2Word.fn k := by decide
    exact hdec i
  · intro hadj
    obtain ⟨u₁, u₂, hne, hall, _⟩ := tantrix_T2_is_K2
    refine Quotient.inductionOn v (fun w => ?_) hadj
    intro hadj'
    rcases tword2_cases w with h1 | h2
    · exact absurd (Quotient.sound h1).symm hadj'.1
    · exact Quotient.sound h2

/-! ### Exact degree of canonWord n for all n >= 3: deg([0,0,1,1,...,n-1,n-1]) = n -/

theorem canonFn_colorAdj_all (n : Nat) (hn : 0 < n) (c : Fin n) :
    ColorAdj n hn (canonFn n) c := by
  refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
  · apply Fin.ext; show (2 * c.val) / 2 = c.val; omega
  · apply Fin.ext
    show ((2 * c.val + 1) % (2 * n)) / 2 = c.val
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- In swapFn (2j+1) (canonFn n) (n >= 3, j < n), color c fails ColorAdj iff c = j or c = (j+1)%n. -/
theorem canon_swap_not_colorAdj_iff (n : Nat) (hn : 3 ≤ n) (j : Nat) (hj : j < n) (c : Fin n) :
    ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * j + 1) (canonFn n)) c ↔
    c.val = j ∨ c.val = (j + 1) % n := by
  let a := 2 * j + 1
  let b := (2 * j + 2) % (2 * n)
  have ha_mod : a % (2 * n) = a := Nat.mod_eq_of_lt (by omega)
  have hb_eq : b = 2 * ((j + 1) % n) := by
    dsimp only [b]
    by_cases hlast : j + 1 < n
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlast]; omega
    · have hjeq : j + 1 = n := by omega
      have h2 : 2 * j + 2 = 2 * n := by omega
      rw [hjeq, h2, Nat.mod_self, Nat.mod_self]
  have hval_a : (swapFn n (by omega) a (canonFn n) ⟨a, by omega⟩).val = (j + 1) % n := by
    simp only [swapFn, swapIdx, ha_mod, ↓reduceIte, canonFn]
    show ((2 * j + 1 + 1) % (2 * n)) / 2 = (j + 1) % n
    have : 2 * j + 1 + 1 = 2 * j + 2 := by omega
    rw [this, show (2 * j + 2) % (2 * n) = b from rfl, hb_eq]; omega
  have hval_b : (swapFn n (by omega) a (canonFn n) ⟨b, Nat.mod_lt _ (by omega)⟩).val = j := by
    have hba : (a + 1) % (2 * n) ≠ a := by
      have := mod_succ_ne_self a (2 * n) (by omega)
      rw [ha_mod] at this
      exact this
    have hbb : b = (a + 1) % (2 * n) := rfl
    simp only [swapFn, swapIdx, ha_mod, hbb, hba, ↓reduceIte, canonFn]
    show (2 * j + 1) / 2 = j; omega
  have hval_other : ∀ k : Fin (2 * n), k.val ≠ a → k.val ≠ b →
      (swapFn n (by omega) a (canonFn n) k).val = k.val / 2 := by
    intro k hka hkb
    have hkb' : k.val ≠ (a + 1) % (2 * n) := hkb
    simp only [swapFn, swapIdx, ha_mod, hka, hkb', ↓reduceIte, canonFn]
  constructor
  · intro hnot
    exact Classical.byContradiction fun hne => by
      have hcj : c.val ≠ j := fun h => hne (Or.inl h)
      have hcj1 : c.val ≠ (j + 1) % n := fun h => hne (Or.inr h)
      apply hnot
      refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        rw [hval_other ⟨2 * c.val, by omega⟩ (show 2 * c.val ≠ a by omega)
            (show 2 * c.val ≠ b by rw [hb_eq]; omega)]
        show (2 * c.val) / 2 = c.val; omega
      · apply Fin.ext
        have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hval_other ⟨(2 * c.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
            (show (2 * c.val + 1) % (2 * n) ≠ a by rw [hmod]; omega)
            (show (2 * c.val + 1) % (2 * n) ≠ b by rw [hmod, hb_eq]; omega)]
        show ((2 * c.val + 1) % (2 * n)) / 2 = c.val; rw [hmod]; omega
  · intro hor ⟨i, hi1, hi2⟩
    have hv1 : (swapFn n (by omega) a (canonFn n) i).val = c.val := congrArg Fin.val hi1
    have hv2 : (swapFn n (by omega) a (canonFn n) ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩).val = c.val :=
      congrArg Fin.val hi2
    -- Identify the exact two positions of color c in swapFn a (canonFn n):
    rcases hor with hcj | hcj1
    · -- c = j: its two positions are 2*j and b = 2*((j+1)%n). They are NOT cyclically adjacent since n >= 3!
      have hpos : ∀ k : Fin (2 * n), (swapFn n (by omega) a (canonFn n) k).val = j →
          k.val = 2 * j ∨ k.val = b := by
        intro k hk
        by_cases hka : k.val = a
        · have : k = ⟨a, by omega⟩ := Fin.ext hka
          rw [this, hval_a] at hk
          by_cases hlast : j + 1 < n
          · rw [Nat.mod_eq_of_lt hlast] at hk; omega
          · have : j + 1 = n := by omega
            rw [this, Nat.mod_self] at hk; omega
        · by_cases hkb : k.val = b
          · right; exact hkb
          · rw [hval_other k hka hkb] at hk; left; omega
      have h1 := hpos i (hcj ▸ hv1)
      have h2 : (i.val + 1) % (2 * n) = 2 * j ∨ (i.val + 1) % (2 * n) = b :=
        hpos ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ (hcj ▸ hv2)
      -- Neither (2*j + 1) % 2n nor (b + 1) % 2n is in {2*j, b}
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have hmod : (i.val + 1) % (2 * n) = 2 * j + 1 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h2; omega
      · have hmod : (i.val + 1) % (2 * n) = 2 * j + 1 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, hb_eq] at h2; omega
      · have hmod : (i.val + 1) % (2 * n) = b + 1 := by
          rw [h1, hb_eq]; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (j + 1) (by omega : 0 < n); omega)
        rw [hmod, hb_eq] at h2; omega
      · have hmod : (i.val + 1) % (2 * n) = b + 1 := by
          rw [h1, hb_eq]; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (j + 1) (by omega : 0 < n); omega)
        rw [hmod] at h2; omega
    · -- c = (j + 1) % n: its two positions are a = 2*j + 1 and b + 1 = 2*((j+1)%n) + 1. Not cyclically adjacent!
      have hpos : ∀ k : Fin (2 * n), (swapFn n (by omega) a (canonFn n) k).val = (j + 1) % n →
          k.val = a ∨ k.val = b + 1 := by
        intro k hk
        by_cases hka : k.val = a
        · left; exact hka
        · by_cases hkb : k.val = b
          · have : k = ⟨b, Nat.mod_lt _ (by omega)⟩ := Fin.ext hkb
            rw [this, hval_b] at hk
            by_cases hlast : j + 1 < n
            · rw [Nat.mod_eq_of_lt hlast] at hk; omega
            · have : j + 1 = n := by omega
              rw [this, Nat.mod_self] at hk; omega
          · rw [hval_other k hka hkb] at hk
            right; rw [hb_eq] at hkb ⊢; omega
      have h1 := hpos i (hcj1 ▸ hv1)
      have h2 : (i.val + 1) % (2 * n) = a ∨ (i.val + 1) % (2 * n) = b + 1 :=
        hpos ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ (hcj1 ▸ hv2)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have hmod : (i.val + 1) % (2 * n) = b := by rw [h1]
        rw [hmod, hb_eq] at h2; omega
      · have hmod : (i.val + 1) % (2 * n) = b := by rw [h1]
        rw [hmod] at h2; omega
      · have hblt : b < 2 * n := Nat.mod_lt _ (by omega)
        rw [h1] at h2
        by_cases hwrap : b + 2 < 2 * n
        · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
        · have hbeq : b + 2 = 2 * n := by omega
          rw [hbeq, Nat.mod_self] at h2; omega
      · have hblt : b < 2 * n := Nat.mod_lt _ (by omega)
        rw [h1] at h2
        by_cases hwrap : b + 2 < 2 * n
        · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
        · have hbeq : b + 2 = 2 * n := by omega
          rw [hbeq, Nat.mod_self] at h2; omega

/-- Exact degree of canonWord n is n for every n >= 3. -/
theorem tantrix_Tn_canon_degree (n : Nat) (hn : 3 ≤ n) :
    HasDegree n (by omega) (Quotient.mk (rotSetoid n (by omega)) (canonWord n)) n := by
  let f : Fin n → Tile n (by omega) := fun j =>
    Quotient.mk (rotSetoid n (by omega)) (swapWord n (by omega) (2 * j.val + 1) (canonWord n))
  have hf_inj : ∀ j k : Fin n, f j = f k → j = k := by
    intro j k heq
    have hrot := Quotient.exact heq
    have h1 := (canon_swap_not_colorAdj_iff n hn j.val j.isLt ⟨j.val, j.isLt⟩).mpr (Or.inl rfl)
    have h1' : ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * k.val + 1) (canonFn n)) ⟨j.val, j.isLt⟩ := by
      intro hc; exact h1 ((colorAdj_of_rotEquiv n (by omega) hrot ⟨j.val, j.isLt⟩).mpr hc)
    have hj_in := (canon_swap_not_colorAdj_iff n hn k.val k.isLt ⟨j.val, j.isLt⟩).mp h1'
    have h2 := (canon_swap_not_colorAdj_iff n hn j.val j.isLt ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩).mpr (Or.inr rfl)
    have h2' : ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * k.val + 1) (canonFn n)) ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro hc; exact h2 ((colorAdj_of_rotEquiv n (by omega) hrot _).mpr hc)
    have hj1_in := (canon_swap_not_colorAdj_iff n hn k.val k.isLt ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩).mp h2'
    apply Fin.ext
    rcases hj_in with hj1 | hj2 <;> rcases hj1_in with hj3 | hj4
    · exact hj1
    · exact hj1
    · -- j = (k+1)%n and (j+1)%n = k -> (k+2)%n = k, impossible for n >= 3!
      have hmod : (k.val + 2) % n = k.val := by
        have : ((k.val + 1) % n + 1) % n = (k.val + 2) % n := by rw [Nat.mod_add_mod]
        rw [← this, ← hj2]; exact hj3
      by_cases hlt : k.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · -- j = (k+1)%n and (j+1)%n = (k+1)%n -> j = (j+1)%n, impossible for n >= 3!
      have := mod_succ_ne_self j.val n (by omega)
      rw [Nat.mod_eq_of_lt j.isLt] at this
      exact absurd (hj4.trans hj2.symm) this
  refine ⟨(List.finRange n).map f, list_nodup_map_inj hf_inj _ (List.nodup_finRange n),
          by rw [List.length_map, List.length_finRange], ?_⟩
  intro v
  constructor
  · intro hv
    rw [List.mem_map] at hv
    obtain ⟨j, _, hfj⟩ := hv
    rw [← hfj]
    have hne : Quotient.mk (rotSetoid n (by omega)) (canonWord n) ≠ f j := by
      intro heq
      have hrot := Quotient.exact heq
      have h1 := canonFn_colorAdj_all n (by omega) j
      have h2 := (colorAdj_of_rotEquiv n (by omega) hrot j).mp h1
      exact (canon_swap_not_colorAdj_iff n hn j.val j.isLt j).mpr (Or.inl rfl) h2
    exact ⟨hne, canonWord n, swapWord n (by omega) (2 * j.val + 1) (canonWord n), rfl, rfl, 2 * j.val + 1, rfl⟩
  · refine Quotient.inductionOn v (fun w hadj => ?_)
    rw [tantrixAdj_iff_swap_rep] at hadj
    obtain ⟨hne, p, hp, hsw⟩ := hadj
    by_cases hev : p % 2 = 0
    · exfalso
      apply hne
      rw [← hsw]
      apply Quotient.sound
      refine ⟨0, ?_⟩
      rw [rotFn_zero]
      symm
      exact swapFn_eq_self_of_eq n (by omega) p (canonFn n) (by
        apply Fin.ext
        show (p % (2 * n)) / 2 = ((p + 1) % (2 * n)) / 2
        rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [List.mem_map]
      refine ⟨⟨p / 2, by omega⟩, List.mem_finRange _, ?_⟩
      have hpeq : 2 * (p / 2) + 1 = p := by omega
      simp only [f, hpeq, hsw]

/-! ### Exact degree of vB n = (0,1,0,2,1,2,3,3,...,n-1,n-1) for all n >= 4: deg(vB n) = n + 3 -/

def vBPrefix : Fin 6 → Fin 3 := mkWord6 0 1 0 2 1 2

theorem vBPrefix_valid : ValidWord 3 vBPrefix :=
  validWord3_of_bool vBPrefix (by decide)

def vBFn (n : Nat) (hn : 4 ≤ n) : Fin (2 * n) → Fin n := embedW3Fn n hn vBPrefix

def vBWord (n : Nat) (hn : 4 ≤ n) : TWord n := embedW3Word n hn vBPrefix vBPrefix_valid

/-- In vBFn n, every color c >= 3 satisfies ColorAdj (its two copies are at 2c and 2c+1). -/
theorem vBFn_colorAdj_ge3 (n : Nat) (hn : 4 ≤ n) (c : Fin n) (hc : 3 ≤ c.val) :
    ColorAdj n (by omega) (vBFn n hn) c := by
  refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
  · apply Fin.ext
    have hnot : ¬ (2 * c.val < 6) := by omega
    simp only [vBFn, embedW3Fn, hnot, ↓reduceDIte]; omega
  · apply Fin.ext
    have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnot : ¬ ((2 * c.val + 1) % (2 * n) < 6) := by omega
    simp only [vBFn, embedW3Fn, hnot, ↓reduceDIte]; rw [hmod]; omega

/-- For an interior prefix swap p < 5, every color c >= 3 still satisfies ColorAdj. -/
theorem vB_prefix_swap_colorAdj_ge3 (n : Nat) (hn : 4 ≤ n) (p : Nat) (hp : p < 5)
    (c : Fin n) (hc : 3 ≤ c.val) :
    ColorAdj n (by omega) (swapFn n (by omega) p (vBFn n hn)) c := by
  refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
  · apply Fin.ext
    have hne1 : 2 * c.val ≠ p % (2 * n) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hne2 : 2 * c.val ≠ (p + 1) % (2 * n) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hnot : ¬ (2 * c.val < 6) := by omega
    simp only [swapFn, swapIdx, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot, ↓reduceDIte]; omega
  · apply Fin.ext
    have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hne1 : (2 * c.val + 1) % (2 * n) ≠ p % (2 * n) := by
      rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    have hne2 : (2 * c.val + 1) % (2 * n) ≠ (p + 1) % (2 * n) := by
      rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    have hnot : ¬ ((2 * c.val + 1) % (2 * n) < 6) := by omega
    simp only [swapFn, swapIdx, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot, ↓reduceDIte]
    rw [hmod]; omega

/-- For swap p = 5 on vB n (swapping pos 5='2' and pos 6='3'):
    among colors c >= 3, ONLY c = 3 fails ColorAdj. -/
theorem vB_swap5_not_colorAdj_ge3_iff (n : Nat) (hn : 4 ≤ n) (c : Fin n) (hc : 3 ≤ c.val) :
    ¬ ColorAdj n (by omega) (swapFn n (by omega) 5 (vBFn n hn)) c ↔ c.val = 3 := by
  have hm5 : 5 % (2 * n) = 5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : 6 % (2 * n) = 6 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hnot
    exact Classical.byContradiction fun hne3 => by
      apply hnot
      refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        have hne1 : 2 * c.val ≠ 5 := by omega
        have hne2 : 2 * c.val ≠ 6 := by omega
        have hnot6 : ¬ (2 * c.val < 6) := by omega
        simp only [swapFn, swapIdx, hm5, hm6, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]; omega
      · apply Fin.ext
        have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hne1 : (2 * c.val + 1) % (2 * n) ≠ 5 := by omega
        have hne2 : (2 * c.val + 1) % (2 * n) ≠ 6 := by omega
        have hnot6 : ¬ ((2 * c.val + 1) % (2 * n) < 6) := by omega
        simp only [swapFn, swapIdx, hm5, hm6, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
        rw [hmod]; omega
  · intro hc3 ⟨i, hi1, hi2⟩
    -- Positions of color 3 in swapFn 5 (vBFn n hn) are ONLY 5 and 7 (not adjacent since 2n >= 8)
    have hpos3 : ∀ k : Fin (2 * n), (swapFn n (by omega) 5 (vBFn n hn) k).val = 3 →
        k.val = 5 ∨ k.val = 7 := by
      intro k hk
      by_cases h5 : k.val = 5
      · left; exact h5
      · by_cases h6 : k.val = 6
        · simp only [swapFn, swapIdx, hm5, hm6, h6, ↓reduceIte, vBFn, embedW3Fn] at hk
          change (vBPrefix ⟨5, by omega⟩).val = 3 at hk
          have : (vBPrefix ⟨5, by omega⟩).val = 2 := rfl
          omega
        · simp only [swapFn, swapIdx, hm5, hm6, h5, h6, ↓reduceIte, vBFn, embedW3Fn] at hk
          split at hk
          · rename_i hlt6
            change (vBPrefix ⟨k.val, hlt6⟩).val = 3 at hk
            have : (vBPrefix ⟨k.val, hlt6⟩).val < 3 := (vBPrefix ⟨k.val, hlt6⟩).isLt
            omega
          · change k.val / 2 = 3 at hk
            right; omega
    have h1 := hpos3 i (hc3 ▸ congrArg Fin.val hi1)
    have h2 : (i.val + 1) % (2 * n) = 5 ∨ (i.val + 1) % (2 * n) = 7 :=
      hpos3 ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ (hc3 ▸ congrArg Fin.val hi2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have : (i.val + 1) % (2 * n) = 6 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [this] at h2; omega
    · have : (i.val + 1) % (2 * n) = 6 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [this] at h2; omega
    · rw [h1] at h2
      by_cases hlt : 8 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have heq : 7 + 1 = 2 * n := by omega
        rw [heq, Nat.mod_self] at h2; omega
    · rw [h1] at h2
      by_cases hlt : 8 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have heq : 7 + 1 = 2 * n := by omega
        rw [heq, Nat.mod_self] at h2; omega

/-- For swap p = 5 on vB n, ColorTrapped 3 0 is FALSE (between the two 3's at pos 5 and 7 sits color 2, not 0). -/
theorem vB_swap5_not_trapped_3_0 (n : Nat) (hn : 4 ≤ n) :
    ¬ ColorTrapped n (by omega) (swapFn n (by omega) 5 (vBFn n hn)) ⟨3, by omega⟩ ⟨0, by omega⟩ := by
  have hm5 : 5 % (2 * n) = 5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : 6 % (2 * n) = 6 := Nat.mod_eq_of_lt (by omega)
  rintro ⟨i, hi1, hi2, hi3⟩
  have hpos3 : ∀ k : Fin (2 * n), (swapFn n (by omega) 5 (vBFn n hn) k).val = 3 →
      k.val = 5 ∨ k.val = 7 := by
    intro k hk
    by_cases h5 : k.val = 5
    · left; exact h5
    · by_cases h6 : k.val = 6
      · simp only [swapFn, swapIdx, hm5, hm6, h6, ↓reduceIte, vBFn, embedW3Fn] at hk
        change (vBPrefix ⟨5, by omega⟩).val = 3 at hk
        have : (vBPrefix ⟨5, by omega⟩).val = 2 := rfl
        omega
      · simp only [swapFn, swapIdx, hm5, hm6, h5, h6, ↓reduceIte, vBFn, embedW3Fn] at hk
        split at hk
        · rename_i hlt6
          change (vBPrefix ⟨k.val, hlt6⟩).val = 3 at hk
          have := (vBPrefix ⟨k.val, hlt6⟩).isLt; omega
        · change k.val / 2 = 3 at hk; right; omega
  have h1 := hpos3 i (congrArg Fin.val hi1)
  have h3 : (i.val + 2) % (2 * n) = 5 ∨ (i.val + 2) % (2 * n) = 7 :=
    hpos3 ⟨(i.val + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ (congrArg Fin.val hi3)
  rcases h1 with h1 | h1
  · -- i = 5, so i + 1 = 6 has value 2 ≠ 0!
    have hm1 : (i.val + 1) % (2 * n) = 6 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = ⟨6, by omega⟩ := Fin.ext hm1
    rw [hfin] at hi2
    have hv2 := congrArg Fin.val hi2
    simp only [swapFn, swapIdx, hm5, hm6, ↓reduceIte, vBFn, embedW3Fn] at hv2
    change (vBPrefix ⟨5, by omega⟩).val = 0 at hv2
    have : (vBPrefix ⟨5, by omega⟩).val = 2 := rfl
    omega
  · -- i = 7, so (i + 2) % 2n cannot be 5 or 7 (since 2n >= 8)
    rw [h1] at h3
    by_cases hlt : 9 < 2 * n
    · rw [Nat.mod_eq_of_lt hlt] at h3; omega
    · have : 2 * n = 8 := by omega
      rw [this] at h3; omega

/-- For swap p = 2n - 1 on vB n (swapping pos 2n-1='n-1' and pos 0='0'):
    among colors c >= 3, ONLY c = n - 1 fails ColorAdj. -/
theorem vB_swapLast_not_colorAdj_ge3_iff (n : Nat) (hn : 4 ≤ n) (c : Fin n) (hc : 3 ≤ c.val) :
    ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * n - 1) (vBFn n hn)) c ↔ c.val = n - 1 := by
  have hm1 : (2 * n - 1) % (2 * n) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
  have hm0 : (2 * n - 1 + 1) % (2 * n) = 0 := by
    have : 2 * n - 1 + 1 = 2 * n := by omega
    rw [this, Nat.mod_self]
  constructor
  · intro hnot
    exact Classical.byContradiction fun hne => by
      apply hnot
      refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        have hne1 : 2 * c.val ≠ 2 * n - 1 := by omega
        have hne2 : 2 * c.val ≠ 0 := by omega
        have hnot6 : ¬ (2 * c.val < 6) := by omega
        simp only [swapFn, swapIdx, hm1, hm0, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]; omega
      · apply Fin.ext
        have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hne1 : (2 * c.val + 1) % (2 * n) ≠ 2 * n - 1 := by omega
        have hne2 : (2 * c.val + 1) % (2 * n) ≠ 0 := by omega
        have hnot6 : ¬ ((2 * c.val + 1) % (2 * n) < 6) := by omega
        simp only [swapFn, swapIdx, hm1, hm0, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
        rw [hmod]; omega
  · intro hcn ⟨i, hi1, hi2⟩
    -- Positions of color n-1 in swapFn (2n-1) (vBFn n hn) are ONLY 0 and 2n-2 (not cyclically adjacent since 2n >= 8)
    have hpos : ∀ k : Fin (2 * n), (swapFn n (by omega) (2 * n - 1) (vBFn n hn) k).val = n - 1 →
        k.val = 0 ∨ k.val = 2 * n - 2 := by
      intro k hk
      by_cases h0 : k.val = 0
      · left; exact h0
      · by_cases hlast : k.val = 2 * n - 1
        · simp only [swapFn, swapIdx, hm1, hm0, hlast, ↓reduceIte, vBFn, embedW3Fn] at hk
          change (vBPrefix ⟨0, by omega⟩).val = n - 1 at hk
          have h00 : (vBPrefix ⟨0, by omega⟩).val = 0 := rfl
          rw [h00] at hk; omega
        · simp only [swapFn, swapIdx, hm1, hm0, hlast, h0, ↓reduceIte, vBFn, embedW3Fn] at hk
          split at hk
          · rename_i hlt6
            change (vBPrefix ⟨k.val, hlt6⟩).val = n - 1 at hk
            have := (vBPrefix ⟨k.val, hlt6⟩).isLt; omega
          · change k.val / 2 = n - 1 at hk; right; omega
    have h1 := hpos i (hcn ▸ congrArg Fin.val hi1)
    have h2 : (i.val + 1) % (2 * n) = 0 ∨ (i.val + 1) % (2 * n) = 2 * n - 2 :=
      hpos ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ (hcn ▸ congrArg Fin.val hi2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- For swap p = 2n - 1 on vB n, ColorTrapped (n - 1) 0 is TRUE (at i = 2n - 2: n-1, 0, n-1). -/
theorem vB_swapLast_trapped_last_0 (n : Nat) (hn : 4 ≤ n) :
    ColorTrapped n (by omega) (swapFn n (by omega) (2 * n - 1) (vBFn n hn)) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  have hm1 : (2 * n - 1) % (2 * n) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
  have hm0 : (2 * n - 1 + 1) % (2 * n) = 0 := by
    have : 2 * n - 1 + 1 = 2 * n := by omega
    rw [this, Nat.mod_self]
  refine ⟨⟨2 * n - 2, by omega⟩, ?_, ?_, ?_⟩
  · apply Fin.ext
    have hne1 : 2 * n - 2 ≠ 2 * n - 1 := by omega
    have hne2 : 2 * n - 2 ≠ 0 := by omega
    have hnot6 : ¬ (2 * n - 2 < 6) := by omega
    simp only [swapFn, swapIdx, hm1, hm0, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
    show (2 * n - 2) / 2 = n - 1; omega
  · apply Fin.ext
    have hm : (2 * n - 2 + 1) % (2 * n) = 2 * n - 1 := by
      have : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      rw [this, hm1]
    have hfin : (⟨(2 * n - 2 + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ :=
      Fin.ext hm
    rw [hfin]
    simp only [swapFn, swapIdx, hm1, hm0, ↓reduceIte, vBFn, embedW3Fn, (by omega : 0 < 6), ↓reduceDIte]
    rfl
  · apply Fin.ext
    have hm : (2 * n - 2 + 2) % (2 * n) = 0 := by
      have : 2 * n - 2 + 2 = 2 * n := by omega
      rw [this, Nat.mod_self]
    have hfin : (⟨(2 * n - 2 + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = ⟨0, by omega⟩ :=
      Fin.ext hm
    rw [hfin]
    have hne1 : 0 ≠ 2 * n - 1 := by omega
    have hnot6 : ¬ (2 * n - 1 < 6) := by omega
    simp only [swapFn, swapIdx, hm1, hm0, hne1, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
    show (2 * n - 1) / 2 = n - 1; omega

/-- For a tail swap p = 2*j + 1 with 3 <= j <= n - 2 on vB n:
    among colors c >= 3, c fails ColorAdj iff c = j or c = j + 1. -/
theorem vB_tail_swap_not_colorAdj_ge3_iff (n : Nat) (hn : 4 ≤ n) (j : Nat)
    (hj3 : 3 ≤ j) (hj : j + 1 < n) (c : Fin n) (hc : 3 ≤ c.val) :
    ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * j + 1) (vBFn n hn)) c ↔
    c.val = j ∨ c.val = j + 1 := by
  have hma : (2 * j + 1) % (2 * n) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
  have hmb : (2 * j + 1 + 1) % (2 * n) = 2 * j + 2 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hnot
    exact Classical.byContradiction fun hne => by
      have hcj : c.val ≠ j := fun h => hne (Or.inl h)
      have hcj1 : c.val ≠ j + 1 := fun h => hne (Or.inr h)
      apply hnot
      refine ⟨⟨2 * c.val, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        have hne1 : 2 * c.val ≠ 2 * j + 1 := by omega
        have hne2 : 2 * c.val ≠ 2 * j + 2 := by omega
        have hnot6 : ¬ (2 * c.val < 6) := by omega
        simp only [swapFn, swapIdx, hma, hmb, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
        show (2 * c.val) / 2 = c.val; omega
      · apply Fin.ext
        have hmod : (2 * c.val + 1) % (2 * n) = 2 * c.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hne1 : (2 * c.val + 1) % (2 * n) ≠ 2 * j + 1 := by omega
        have hne2 : (2 * c.val + 1) % (2 * n) ≠ 2 * j + 2 := by omega
        have hnot6 : ¬ ((2 * c.val + 1) % (2 * n) < 6) := by omega
        simp only [swapFn, swapIdx, hma, hmb, hne1, hne2, ↓reduceIte, vBFn, embedW3Fn, hnot6, ↓reduceDIte]
        show ((2 * c.val + 1) % (2 * n)) / 2 = c.val
        rw [hmod]; omega
  · intro hor ⟨i, hi1, hi2⟩
    rcases hor with hcj | hcj1
    · -- c = j: positions are ONLY 2*j and 2*j + 2 (not adjacent)
      have hpos : ∀ k : Fin (2 * n), (swapFn n (by omega) (2 * j + 1) (vBFn n hn) k).val = j →
          k.val = 2 * j ∨ k.val = 2 * j + 2 := by
        intro k hk
        by_cases hka : k.val = 2 * j + 1
        · simp only [swapFn, swapIdx, hma, hmb, hka, ↓reduceIte, vBFn, embedW3Fn] at hk
          have hnot6 : ¬ (2 * j + 2 < 6) := by omega
          simp only [hnot6, ↓reduceDIte] at hk
          change (2 * j + 2) / 2 = j at hk; omega
        · by_cases hkb : k.val = 2 * j + 2
          · right; exact hkb
          · simp only [swapFn, swapIdx, hma, hmb, hka, hkb, ↓reduceIte, vBFn, embedW3Fn] at hk
            split at hk
            · rename_i hlt6
              change (vBPrefix ⟨k.val, hlt6⟩).val = j at hk
              have := (vBPrefix ⟨k.val, hlt6⟩).isLt; omega
            · change k.val / 2 = j at hk; left; omega
      have h1 := hpos i ((congrArg Fin.val hi1).trans hcj)
      have h2 : (i.val + 1) % (2 * n) = 2 * j ∨ (i.val + 1) % (2 * n) = 2 * j + 2 :=
        hpos ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ ((congrArg Fin.val hi2).trans hcj)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · -- c = j + 1: positions are ONLY 2*j + 1 and 2*j + 3 (not adjacent)
      have hpos : ∀ k : Fin (2 * n), (swapFn n (by omega) (2 * j + 1) (vBFn n hn) k).val = j + 1 →
          k.val = 2 * j + 1 ∨ k.val = 2 * j + 3 := by
        intro k hk
        by_cases hka : k.val = 2 * j + 1
        · left; exact hka
        · by_cases hkb : k.val = 2 * j + 2
          · have hswk : swapIdx n (by omega) (2 * j + 1) k = ⟨2 * j + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only [swapIdx]
              have hne21 : 2 * j + 2 ≠ 2 * j + 1 := by omega
              simp only [hma, hmb, hkb, hne21, ↓reduceIte]
            simp only [swapFn, hswk, vBFn, embedW3Fn] at hk
            have hnot6 : ¬ (2 * j + 1 < 6) := by omega
            simp only [hnot6, ↓reduceDIte] at hk
            change (2 * j + 1) / 2 = j + 1 at hk; omega
          · simp only [swapFn, swapIdx, hma, hmb, hka, hkb, ↓reduceIte, vBFn, embedW3Fn] at hk
            split at hk
            · rename_i hlt6
              change (vBPrefix ⟨k.val, hlt6⟩).val = j + 1 at hk
              have := (vBPrefix ⟨k.val, hlt6⟩).isLt; omega
            · change k.val / 2 = j + 1 at hk; right; omega
      have h1 := hpos i ((congrArg Fin.val hi1).trans hcj1)
      have h2 : (i.val + 1) % (2 * n) = 2 * j + 1 ∨ (i.val + 1) % (2 * n) = 2 * j + 3 :=
        hpos ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ ((congrArg Fin.val hi2).trans hcj1)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [h1] at h2
        by_cases hlt : 2 * j + 4 < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have heq : 2 * j + 4 = 2 * n := by omega
          rw [heq, Nat.mod_self] at h2; omega
      · rw [h1] at h2
        by_cases hlt : 2 * j + 4 < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have heq : 2 * j + 4 = 2 * n := by omega
          rw [heq, Nat.mod_self] at h2; omega

/-- Helper: interior swap p < 5 on vBFn equals embedW3Fn of swapFn p vBPrefix. -/
theorem swapFn_vBFn_prefix (n : Nat) (hn : 4 ≤ n) (p : Nat) (hp : p < 5) :
    swapFn n (by omega) p (vBFn n hn) = embedW3Fn n hn (swapFn 3 (by omega) p vBPrefix) := by
  funext i
  have hmp : p % (2 * n) = p := Nat.mod_eq_of_lt (by omega)
  have hmp1 : (p + 1) % (2 * n) = p + 1 := Nat.mod_eq_of_lt (by omega)
  have hmp6 : p % 6 = p := Nat.mod_eq_of_lt (by omega)
  have hmp16 : (p + 1) % 6 = p + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [swapFn, swapIdx, hmp, hmp1]
  by_cases hi1 : i.val = p
  · simp only [hi1, ↓reduceIte, vBFn, embedW3Fn, (by omega : p < 6), (by omega : p + 1 < 6), ↓reduceDIte]
    apply Fin.ext
    show (vBPrefix ⟨p + 1, by omega⟩).val = (vBPrefix (swapIdx 3 (by omega) p ⟨p, by omega⟩)).val
    simp only [swapIdx, hmp6, hmp16, ↓reduceIte]
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i.val = p + 1
    · simp only [hi2, ↓reduceIte, vBFn, embedW3Fn, (by omega : p < 6), (by omega : p + 1 < 6), ↓reduceDIte]
      apply Fin.ext
      show (vBPrefix ⟨p, by omega⟩).val = (vBPrefix (swapIdx 3 (by omega) p ⟨p + 1, by omega⟩)).val
      have hne_p : p + 1 ≠ p := by omega
      simp only [swapIdx, hmp6, hmp16, hne_p, ↓reduceIte]
    · simp only [hi2, ↓reduceIte, vBFn, embedW3Fn]
      split
      · rename_i hi6
        apply Fin.ext
        show (vBPrefix ⟨i.val, hi6⟩).val = (vBPrefix (swapIdx 3 (by omega) p ⟨i.val, hi6⟩)).val
        simp only [swapIdx, hmp6, hmp16, hi1, hi2, ↓reduceIte]
      · rfl

theorem vBPrefix_swap_inj :
    ∀ a b : Fin 5, (∀ k : Fin 6, swapFn 3 (by omega) a.val vBPrefix k =
                                  swapFn 3 (by omega) b.val vBPrefix k) → a = b := by
  decide

theorem vBPrefix_swap_ne :
    ∀ a : Fin 5, ¬ (∀ k : Fin 6, vBPrefix k = swapFn 3 (by omega) a.val vBPrefix k) := by
  decide

/-- Exact list of the n + 3 active swap indices for vB n (n >= 4). -/
def vBSwapList (n : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 2 * n - 1] ++ (List.finRange (n - 4)).map (fun k => 2 * (k.val + 3) + 1)

theorem vBSwapList_length (n : Nat) (hn : 4 ≤ n) : (vBSwapList n).length = n + 3 := by
  simp only [vBSwapList, List.length_append, List.length_cons, List.length_nil,
             List.length_map, List.length_finRange]
  omega

/-- Exact degree of vB n is n + 3 for every n >= 4! -/
theorem tantrix_Tn_vB_degree (n : Nat) (hn : 4 ≤ n) :
    HasDegree n (by omega) (Quotient.mk (rotSetoid n (by omega)) (vBWord n hn)) (n + 3) := by
  let g : Nat → Tile n (by omega) := fun p =>
    Quotient.mk (rotSetoid n (by omega)) (swapWord n (by omega) p (vBWord n hn))
  -- Prove distinctness of g p₁ and g p₂ for distinct elements of vBSwapList n
  have hprefix_inj : ∀ p₁ p₂ : Fin 5, g p₁.val = g p₂.val → p₁ = p₂ := by
    intro p₁ p₂ heq
    have h1 : swapWord n (by omega) p₁.val (vBWord n hn) =
              embedW3Word n hn (swapFn 3 (by omega) p₁.val vBPrefix)
                (swapFn_valid 3 (by omega) p₁.val vBPrefix vBPrefix_valid) :=
      TWord.ext (swapFn_vBFn_prefix n hn p₁.val p₁.isLt)
    have h2 : swapWord n (by omega) p₂.val (vBWord n hn) =
              embedW3Word n hn (swapFn 3 (by omega) p₂.val vBPrefix)
                (swapFn_valid 3 (by omega) p₂.val vBPrefix vBPrefix_valid) :=
      TWord.ext (swapFn_vBFn_prefix n hn p₂.val p₂.isLt)
    dsimp only [g] at heq
    rw [h1, h2] at heq
    have hfn := embedW3_injective n hn _ _ _ _ heq
    exact vBPrefix_swap_inj p₁ p₂ (fun k => congrFun hfn k)
  have hprefix_ne_vB : ∀ p : Fin 5, Quotient.mk (rotSetoid n (by omega)) (vBWord n hn) ≠ g p.val := by
    intro p heq
    have h1 : swapWord n (by omega) p.val (vBWord n hn) =
              embedW3Word n hn (swapFn 3 (by omega) p.val vBPrefix)
                (swapFn_valid 3 (by omega) p.val vBPrefix vBPrefix_valid) :=
      TWord.ext (swapFn_vBFn_prefix n hn p.val p.isLt)
    dsimp only [g] at heq
    rw [h1] at heq
    have hfn := embedW3_injective n hn _ _ _ _ heq
    exact vBPrefix_swap_ne p (fun k => congrFun hfn k)
  -- Helper: g p₁ ≠ g p₂ whenever p₁, p₂ ∈ vBSwapList n and p₁ ≠ p₂
  have hg_inj : ∀ p₁ p₂, p₁ ∈ vBSwapList n → p₂ ∈ vBSwapList n → g p₁ = g p₂ → p₁ = p₂ := by
    intro p₁ p₂ hm₁ hm₂ heq
    -- Classify membership in vBSwapList n
    have hclass : ∀ p, p ∈ vBSwapList n →
        p < 5 ∨ p = 5 ∨ p = 2 * n - 1 ∨ ∃ j, 3 ≤ j ∧ j + 1 < n ∧ p = 2 * j + 1 := by
      intro p hm
      simp only [vBSwapList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
      rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩
      · left; omega
      · left; omega
      · left; omega
      · left; omega
      · left; omega
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; exact ⟨k.val + 3, by omega, by omega, rfl⟩
    have hrot := Quotient.exact heq
    have hca : ∀ c : Fin n, ColorAdj n (by omega) (swapFn n (by omega) p₁ (vBFn n hn)) c ↔
                            ColorAdj n (by omega) (swapFn n (by omega) p₂ (vBFn n hn)) c :=
      colorAdj_of_rotEquiv n (by omega) hrot
    rcases hclass p₁ hm₁ with h1 | h1 | h1 | ⟨j₁, hj1a, hj1b, rfl⟩ <;>
      rcases hclass p₂ hm₂ with h2 | h2 | h2 | ⟨j₂, hj2a, hj2b, rfl⟩
    · exact congrArg Fin.val (hprefix_inj ⟨p₁, h1⟩ ⟨p₂, h2⟩ heq)
    · exfalso; subst h2
      have := (hca ⟨3, by omega⟩).mp (vB_prefix_swap_colorAdj_ge3 n hn p₁ h1 ⟨3, by omega⟩ (Nat.le_refl 3))
      exact (vB_swap5_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mpr rfl this
    · exfalso; subst h2
      have := (hca ⟨n - 1, by omega⟩).mp (vB_prefix_swap_colorAdj_ge3 n hn p₁ h1 ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega))
      exact (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega)).mpr rfl this
    · exfalso
      have := (hca ⟨j₂, by omega⟩).mp (vB_prefix_swap_colorAdj_ge3 n hn p₁ h1 ⟨j₂, by omega⟩ hj2a)
      exact (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₂, by omega⟩ hj2a).mpr (Or.inl rfl) this
    · exfalso; subst h1
      have := (hca ⟨3, by omega⟩).mpr (vB_prefix_swap_colorAdj_ge3 n hn p₂ h2 ⟨3, by omega⟩ (Nat.le_refl 3))
      exact (vB_swap5_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mpr rfl this
    · rw [h1, h2]
    · exfalso; subst h1; subst h2
      by_cases hn4 : n = 4
      · subst hn4
        have htr := (colorTrapped_of_rotEquiv 4 (by omega) hrot ⟨3, by omega⟩ ⟨0, by omega⟩).mpr
          (vB_swapLast_trapped_last_0 4 (by omega))
        exact vB_swap5_not_trapped_3_0 4 (by omega) htr
      · have hnot3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mpr rfl
        have hnot3' : ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * n - 1) (vBFn n hn)) ⟨3, by omega⟩ :=
          fun hc => hnot3 ((hca ⟨3, by omega⟩).mpr hc)
        have h3eq : 3 = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mp hnot3'
        omega
    · exfalso; subst h1
      have hnot_j2 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₂, by omega⟩ hj2a).mpr (Or.inl rfl)
      have hnot_j2' : j₂ = 3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨j₂, by omega⟩ hj2a).mp (fun hc => hnot_j2 ((hca _).mp hc))
      have hnot_j2p := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₂ + 1, by omega⟩ (show 3 ≤ j₂ + 1 by omega)).mpr (Or.inr rfl)
      have hnot_j2p' : j₂ + 1 = 3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨j₂ + 1, by omega⟩ (show 3 ≤ j₂ + 1 by omega)).mp (fun hc => hnot_j2p ((hca _).mp hc))
      omega
    · exfalso; subst h1
      have := (hca ⟨n - 1, by omega⟩).mpr (vB_prefix_swap_colorAdj_ge3 n hn p₂ h2 ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega))
      exact (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega)).mpr rfl this
    · exfalso; subst h1; subst h2
      by_cases hn4 : n = 4
      · subst hn4
        have htr := (colorTrapped_of_rotEquiv 4 (by omega) hrot ⟨3, by omega⟩ ⟨0, by omega⟩).mp
          (vB_swapLast_trapped_last_0 4 (by omega))
        exact vB_swap5_not_trapped_3_0 4 (by omega) htr
      · have hnot3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mpr rfl
        have hnot3' : ¬ ColorAdj n (by omega) (swapFn n (by omega) (2 * n - 1) (vBFn n hn)) ⟨3, by omega⟩ :=
          fun hc => hnot3 ((hca ⟨3, by omega⟩).mp hc)
        have h3eq : 3 = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mp hnot3'
        omega
    · rw [h1, h2]
    · exfalso; subst h1
      have hnot_j2 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₂, by omega⟩ hj2a).mpr (Or.inl rfl)
      have hnot_j2' : j₂ = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨j₂, by omega⟩ hj2a).mp (fun hc => hnot_j2 ((hca _).mp hc))
      have hnot_j2p := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₂ + 1, by omega⟩ (show 3 ≤ j₂ + 1 by omega)).mpr (Or.inr rfl)
      have hnot_j2p' : j₂ + 1 = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨j₂ + 1, by omega⟩ (show 3 ≤ j₂ + 1 by omega)).mp (fun hc => hnot_j2p ((hca _).mp hc))
      omega
    · exfalso
      have := (hca ⟨j₁, by omega⟩).mpr (vB_prefix_swap_colorAdj_ge3 n hn p₂ h2 ⟨j₁, by omega⟩ hj1a)
      exact (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁, by omega⟩ hj1a).mpr (Or.inl rfl) this
    · exfalso; subst h2
      have hnot_j1 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁, by omega⟩ hj1a).mpr (Or.inl rfl)
      have hnot_j1' : j₁ = 3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨j₁, by omega⟩ hj1a).mp (fun hc => hnot_j1 ((hca _).mpr hc))
      have hnot_j1p := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mpr (Or.inr rfl)
      have hnot_j1p' : j₁ + 1 = 3 := (vB_swap5_not_colorAdj_ge3_iff n hn ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mp (fun hc => hnot_j1p ((hca _).mpr hc))
      omega
    · exfalso; subst h2
      have hnot_j1 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁, by omega⟩ hj1a).mpr (Or.inl rfl)
      have hnot_j1' : j₁ = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨j₁, by omega⟩ hj1a).mp (fun hc => hnot_j1 ((hca _).mpr hc))
      have hnot_j1p := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mpr (Or.inr rfl)
      have hnot_j1p' : j₁ + 1 = n - 1 := (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mp (fun hc => hnot_j1p ((hca _).mpr hc))
      omega
    · have hnot_j1 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁, by omega⟩ hj1a).mpr (Or.inl rfl)
      have h1_in : j₁ = j₂ ∨ j₁ = j₂ + 1 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₁, by omega⟩ hj1a).mp (fun hc => hnot_j1 ((hca _).mpr hc))
      have hnot_j1p := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₁ hj1a hj1b ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mpr (Or.inr rfl)
      have h1p_in : j₁ + 1 = j₂ ∨ j₁ + 1 = j₂ + 1 := (vB_tail_swap_not_colorAdj_ge3_iff n hn j₂ hj2a hj2b ⟨j₁ + 1, by omega⟩ (show 3 ≤ j₁ + 1 by omega)).mp (fun hc => hnot_j1p ((hca _).mpr hc))
      omega
  -- Prove vBSwapList n is Nodup
  have hlist_nodup : (vBSwapList n).Nodup := by
    have htail_nodup : ((List.finRange (n - 4)).map (fun k => 2 * (k.val + 3) + 1)).Nodup :=
      list_nodup_map_inj (fun a b h => Fin.ext (by omega)) _ (List.nodup_finRange (n - 4))
    have hhead_nodup : ([0, 1, 2, 3, 4, 5, 2 * n - 1] : List Nat).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩,
              by omega,
              ⟨fun h => h, List.nodup_nil⟩⟩
    rw [vBSwapList, List.nodup_append]
    refine ⟨hhead_nodup, htail_nodup, ?_⟩
    intro a ha b hb heq
    rw [List.mem_map] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Hence (vBSwapList n).map g is Nodup
  have hmap_nodup : ((vBSwapList n).map g).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x, x ∈ L → x ∈ vBSwapList n) → (L.map g).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun y hy => hsub y (List.mem_cons_of_mem x hy))⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hgy⟩ := hmem
        have hxy := hg_inj y x (hsub y (List.mem_cons_of_mem x hy)) (hsub x List.mem_cons_self) hgy
        exact hnd.1 (hxy ▸ hy)
    exact haux (vBSwapList n) hlist_nodup (fun _ h => h)
  refine ⟨(vBSwapList n).map g, hmap_nodup, by rw [List.length_map, vBSwapList_length n hn], ?_⟩
  intro v
  constructor
  · intro hv
    rw [List.mem_map] at hv
    obtain ⟨p, hp_mem, rfl⟩ := hv
    have hne : Quotient.mk (rotSetoid n (by omega)) (vBWord n hn) ≠ g p := by
      simp only [vBSwapList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp_mem
      rcases hp_mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩
      · exact hprefix_ne_vB ⟨0, by omega⟩
      · exact hprefix_ne_vB ⟨1, by omega⟩
      · exact hprefix_ne_vB ⟨2, by omega⟩
      · exact hprefix_ne_vB ⟨3, by omega⟩
      · exact hprefix_ne_vB ⟨4, by omega⟩
      · intro heq
        have hrot := Quotient.exact heq
        have := (colorAdj_of_rotEquiv n (by omega) hrot ⟨3, by omega⟩).mp
          (vBFn_colorAdj_ge3 n hn ⟨3, by omega⟩ (Nat.le_refl 3))
        exact (vB_swap5_not_colorAdj_ge3_iff n hn ⟨3, by omega⟩ (Nat.le_refl 3)).mpr rfl this
      · intro heq
        have hrot := Quotient.exact heq
        have := (colorAdj_of_rotEquiv n (by omega) hrot ⟨n - 1, by omega⟩).mp
          (vBFn_colorAdj_ge3 n hn ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega))
        exact (vB_swapLast_not_colorAdj_ge3_iff n hn ⟨n - 1, by omega⟩ (show 3 ≤ n - 1 by omega)).mpr rfl this
      · intro heq
        have hrot := Quotient.exact heq
        have := (colorAdj_of_rotEquiv n (by omega) hrot ⟨k.val + 3, by omega⟩).mp
          (vBFn_colorAdj_ge3 n hn ⟨k.val + 3, by omega⟩ (show 3 ≤ k.val + 3 by omega))
        exact (vB_tail_swap_not_colorAdj_ge3_iff n hn (k.val + 3) (by omega) (by omega)
          ⟨k.val + 3, by omega⟩ (show 3 ≤ k.val + 3 by omega)).mpr (Or.inl rfl) this
    exact ⟨hne, vBWord n hn, swapWord n (by omega) p (vBWord n hn), rfl, rfl, p, rfl⟩
  · refine Quotient.inductionOn v (fun w hadj => ?_)
    rw [tantrixAdj_iff_swap_rep] at hadj
    obtain ⟨hne, p, hp, hsw⟩ := hadj
    by_cases hp6 : p < 6
    · rw [List.mem_map]
      refine ⟨p, ?_, hsw⟩
      simp only [vBSwapList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; omega
    · by_cases hplast : p = 2 * n - 1
      · rw [List.mem_map]
        refine ⟨2 * n - 1, ?_, by rw [← hplast]; exact hsw⟩
        simp only [vBSwapList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        left; right; right; right; right; right; right; trivial
      · by_cases hev : p % 2 = 0
        · exfalso
          apply hne
          rw [← hsw]
          apply Quotient.sound
          refine ⟨0, ?_⟩
          rw [rotFn_zero]
          symm
          exact swapFn_eq_self_of_eq n (by omega) p (vBFn n hn) (by
            apply Fin.ext
            have hm1 : p % (2 * n) = p := Nat.mod_eq_of_lt hp
            have hm2 : (p + 1) % (2 * n) = p + 1 := Nat.mod_eq_of_lt (by omega)
            have hnot1 : ¬ (p % (2 * n) < 6) := by omega
            have hnot2 : ¬ ((p + 1) % (2 * n) < 6) := by omega
            simp only [vBFn, embedW3Fn, hnot1, hnot2, ↓reduceDIte]
            rw [hm1, hm2]; omega)
        · rw [List.mem_map]
          refine ⟨p, ?_, hsw⟩
          simp only [vBSwapList, List.mem_append, List.mem_map]
          right
          refine ⟨⟨p / 2 - 3, by omega⟩, List.mem_finRange _, show 2 * (p / 2 - 3 + 3) + 1 = p by omega⟩

/-- Theorem 3 (Complete Eulerian Classification):
    For every n >= 1, the Tantrix graph T_n is Eulerian (all vertex degrees even)
    if and only if n = 1. -/
theorem tantrix_eulerian_iff (n : Nat) (hn : 0 < n) :
    AllDegreesEven n hn ↔ n = 1 := by
  constructor
  · intro heven
    by_cases h1 : n = 1
    · exact h1
    · exfalso
      by_cases h2 : n = 2
      · subst h2
        have hodd := heven _ _ tantrix_T2_canon_degree_1
        omega
      · by_cases hodd_n : n % 2 = 1
        · have hdeg := tantrix_Tn_canon_degree n (by omega)
          have := heven _ _ hdeg
          omega
        · have hdeg := tantrix_Tn_vB_degree n (by omega)
          have := heven _ _ hdeg
          omega
  · intro h1
    subst h1
    exact tantrix_T1_all_degrees_even

/-! ## Section 5: Commercial Tantrix Graph T_3^comm (14 vertices) vs. Full T_3 (16 vertices) -/

/-- Exact enumeration of all 16 rotation-equivalence classes of 3-color hexagonal Tantrix tiles. -/
def t3Fn (idx : Fin 16) : Fin 6 → Fin 3 :=
  match idx.val with
  | 0  => mkWord6 0 0 1 1 2 2  -- BBRRYY
  | 1  => mkWord6 0 0 1 2 1 2  -- BBRYRY
  | 2  => mkWord6 0 0 1 2 2 1  -- BBRYYR
  | 3  => mkWord6 0 0 2 1 1 2  -- BBYRRY
  | 4  => mkWord6 0 0 2 1 2 1  -- BBYRYR
  | 5  => mkWord6 0 0 2 2 1 1  -- BBYYRR
  | 6  => mkWord6 0 1 0 1 2 2  -- BRBRYY
  | 7  => mkWord6 0 1 0 2 1 2  -- BRBYRY
  | 8  => mkWord6 0 1 0 2 2 1  -- BRBYYR
  | 9  => mkWord6 0 1 1 0 2 2  -- BRRBYY
  | 10 => mkWord6 0 1 1 2 0 2  -- BRRYBY
  | 11 => mkWord6 0 1 2 0 1 2  -- BRYBRY (omitted in commercial Tantrix: 3 straight lines)
  | 12 => mkWord6 0 1 2 0 2 1  -- BRYBYR
  | 13 => mkWord6 0 1 2 1 0 2  -- BRYRBY
  | 14 => mkWord6 0 2 0 2 1 1  -- BYBYRR
  | _  => mkWord6 0 2 1 0 2 1  -- BYRBYR (omitted in commercial Tantrix: 3 straight lines)

theorem t3Fn_valid_bool : ∀ idx : Fin 16, isValidWord3Bool (t3Fn idx) = true := by decide

theorem t3Fn_valid (idx : Fin 16) : ValidWord 3 (t3Fn idx) :=
  validWord3_of_bool (t3Fn idx) (t3Fn_valid_bool idx)

def t3Word (idx : Fin 16) : TWord 3 := ⟨t3Fn idx, t3Fn_valid idx⟩

def t3Tile (idx : Fin 16) : Tile 3 (by omega) :=
  Quotient.mk (rotSetoid 3 (by omega)) (t3Word idx)

theorem t3Tile_inj_aux :
    ∀ (a b : Fin 16) (s : Fin 6),
      (∀ k : Fin 6, rotFn 3 (by omega) s.val (t3Fn a) k = t3Fn b k) → a = b := by
  decide

/-- All 16 tiles in t3Tile are pairwise distinct. -/
theorem t3Tile_inj (i j : Fin 16) (h : t3Tile i = t3Tile j) : i = j := by
  obtain ⟨r, hr⟩ := Quotient.exact h
  have hr' : rotFn 3 (by omega) (r % 6) (t3Fn i) = t3Fn j := by
    rw [rotFn_mod]; exact hr
  exact t3Tile_inj_aux i j ⟨r % 6, Nat.mod_lt r (by omega)⟩ (fun k => congrFun hr' k)

/-- Converse of validWord3_of_bool: every ValidWord 3 passes isValidWord3Bool. -/
theorem validWord3_to_bool (f : Fin 6 → Fin 3) (hf : ValidWord 3 f) :
    isValidWord3Bool f = true := by
  simp only [isValidWord3Bool, List.all_eq_true, beq_iff_eq]
  intro c _
  obtain ⟨i, j, hij, hfi, hfj, huniq⟩ := hf c
  -- The filtered list of Fin 6 has Nodup and exact membership {i, j}, so length = 2
  let L := (List.finRange 6).filter (fun k => decide (f k = c))
  have hnd : L.Nodup := (List.nodup_finRange 6).filter _
  have hmem : ∀ k : Fin 6, k ∈ L ↔ k = i ∨ k = j := by
    intro k
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · exact huniq k
    · rintro (rfl | rfl); exact hfi; exact hfj
  have hi_mem : i ∈ L := (hmem i).mpr (Or.inl rfl)
  have hj_mem : j ∈ L := (hmem j).mpr (Or.inr rfl)
  match hL : L with
  | [] => exact absurd hi_mem List.not_mem_nil
  | [x] =>
    rw [List.mem_singleton] at hi_mem hj_mem
    exact absurd (hi_mem.trans hj_mem.symm) hij
  | [_, _] => show L.length = 2; rw [hL]; rfl
  | x :: y :: z :: rest =>
    have hx := (hmem x).mp List.mem_cons_self
    have hy := (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz := (hmem z).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hxz : x ≠ z := fun h => hnd.1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hnd2 := hnd.2
    rw [List.nodup_cons] at hnd2
    have hyz : y ≠ z := fun h => hnd2.1 (h ▸ List.mem_cons_self)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxz
    · exact absurd rfl hyz
    · exact absurd rfl hyz
    · exact absurd rfl hxz
    · exact absurd rfl hxy
    · exact absurd rfl hxy

theorem t3_surj_dec :
    ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
      isValidWord3Bool (mkWord6 a0 a1 a2 a3 a4 a5) = true →
      ∃ idx : Fin 16, ∃ r : Fin 6, ∀ k : Fin 6,
        rotFn 3 (by omega) r.val (t3Fn idx) k = mkWord6 a0 a1 a2 a3 a4 a5 k := by
  decide

/-- Every tile in T_3 is one of the 16 canonical tiles t3Tile 0..15 (proving |V(T_3)| = 16). -/
theorem t3Tile_surj (u : Tile 3 (by omega)) : ∃ idx : Fin 16, t3Tile idx = u := by
  refine Quotient.inductionOn u (fun w => ?_)
  have hmk : w.fn = mkWord6 (w.fn 0) (w.fn 1) (w.fn 2) (w.fn 3) (w.fn 4) (w.fn 5) := by
    funext k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
  have hbool : isValidWord3Bool (mkWord6 (w.fn 0) (w.fn 1) (w.fn 2) (w.fn 3) (w.fn 4) (w.fn 5)) = true := by
    rw [← hmk]; exact validWord3_to_bool w.fn w.valid
  obtain ⟨idx, r, hr⟩ := t3_surj_dec (w.fn 0) (w.fn 1) (w.fn 2) (w.fn 3) (w.fn 4) (w.fn 5) hbool
  refine ⟨idx, Quotient.sound ⟨r.val, ?_⟩⟩
  rw [hmk]; exact funext hr

/-- First-principles definitions of Hamiltonian path and Hamiltonian cycle. -/
def IsHamiltonianPath {V : Type} (Adj : V → V → Prop) (P : List V) : Prop :=
  P.Nodup ∧ (∀ v : V, v ∈ P) ∧ AdjChain Adj P

def IsHamiltonianCycle {V : Type} (Adj : V → V → Prop) (C : List V) : Prop :=
  IsHamiltonianPath Adj C ∧ 3 ≤ C.length ∧
  match C.head?, C.getLast? with
  | some u, some v => Adj v u
  | _, _ => False

/-- Explicit 16-vertex Hamiltonian cycle in T_3. -/
def t3HamIdxList : List (Fin 16) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
   ⟨3, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩,
   ⟨5, by omega⟩, ⟨14, by omega⟩, ⟨12, by omega⟩, ⟨11, by omega⟩,
   ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩]

def t3AdjBool (a b : Fin 16) : Bool :=
  a != b && (List.finRange 6).any (fun p =>
    (List.finRange 6).any (fun r =>
      (List.finRange 6).all (fun k =>
        rotFn 3 (by omega) r.val (swapFn 3 (by omega) p.val (t3Fn a)) k == t3Fn b k)))

theorem t3Adj_of_bool (a b : Fin 16) (h : t3AdjBool a b = true) :
    TantrixAdj 3 (by omega) (t3Tile a) (t3Tile b) := by
  simp only [t3AdjBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.all_eq_true,
             beq_iff_eq, List.mem_finRange, true_and] at h
  obtain ⟨hne, p, r, hpr⟩ := h
  have hne_tile : t3Tile a ≠ t3Tile b := fun heq => hne (t3Tile_inj a b heq)
  rw [t3Tile, t3Tile, tantrixAdj_iff_swap_rep]
  refine ⟨hne_tile, p.val, p.isLt, Quotient.sound ⟨r.val, funext (fun k => hpr k trivial)⟩⟩

theorem t3HamIdx_nodup : t3HamIdxList.Nodup := by decide
theorem t3HamIdx_all : ∀ i : Fin 16, i ∈ t3HamIdxList := by decide
theorem t3HamIdx_chain : adjChainBool t3AdjBool t3HamIdxList = true := by decide
theorem t3HamIdx_close : t3AdjBool ⟨6, by omega⟩ ⟨0, by omega⟩ = true := by decide

/-- Theorem 4a: The full 16-vertex Tantrix graph T_3 IS Hamiltonian. -/
theorem T3_hamiltonian :
    IsHamiltonianCycle (TantrixAdj 3 (by omega)) (t3HamIdxList.map t3Tile) := by
  refine ⟨⟨list_nodup_map_inj t3Tile_inj _ t3HamIdx_nodup, ?_, ?_⟩, ?_, ?_⟩
  · intro u
    obtain ⟨idx, rfl⟩ := t3Tile_surj u
    exact List.mem_map.mpr ⟨idx, t3HamIdx_all idx, rfl⟩
  · exact adjChain_map t3Adj_of_bool _ (adjChain_of_bool t3AdjBool _ t3HamIdx_chain)
  · simp [t3HamIdxList]
  · simp only [t3HamIdxList, List.map_cons, List.map_nil, List.head?_cons, List.getLast?_cons_cons,
               List.getLast?_singleton]
    exact t3Adj_of_bool ⟨6, by omega⟩ ⟨0, by omega⟩ t3HamIdx_close

/-! ### Commercial Tantrix Graph T_3^comm (14 vertices, omitting BRYBRY and BYRBYR) -/

/-- A tile of T_3 belongs to the commercial Tantrix game iff it is not one of the two
    3-straight-line tiles BRYBRY (idx 11) and BYRBYR (idx 15). -/
def IsCommercialTile3 (u : Tile 3 (by omega)) : Prop :=
  u ≠ t3Tile ⟨11, by omega⟩ ∧ u ≠ t3Tile ⟨15, by omega⟩

abbrev CommTile3 : Type := { u : Tile 3 (by omega) // IsCommercialTile3 u }

def CommAdj3 (u v : CommTile3) : Prop :=
  TantrixAdj 3 (by omega) u.val v.val

/-- All 8 vertices of our K_{3,3} subdivision of T_3 are commercial Tantrix tiles! -/
theorem k33T3Tile_is_commercial : ∀ idx : Fin 8, IsCommercialTile3 (k33T3Tile idx) := by
  have h11 : ∀ (idx : Fin 8) (s : Fin 6),
      ¬ (∀ k : Fin 6, rotFn 3 (by omega) s.val (k33T3Fn idx) k = t3Fn ⟨11, by omega⟩ k) := by decide
  have h15 : ∀ (idx : Fin 8) (s : Fin 6),
      ¬ (∀ k : Fin 6, rotFn 3 (by omega) s.val (k33T3Fn idx) k = t3Fn ⟨15, by omega⟩ k) := by decide
  intro idx
  constructor
  · intro heq
    obtain ⟨r, hr⟩ := Quotient.exact heq
    have hr' : rotFn 3 (by omega) (r % 6) (k33T3Fn idx) = t3Fn ⟨11, by omega⟩ := by
      rw [rotFn_mod]; exact hr
    exact h11 idx ⟨r % 6, Nat.mod_lt r (by omega)⟩ (fun k => congrFun hr' k)
  · intro heq
    obtain ⟨r, hr⟩ := Quotient.exact heq
    have hr' : rotFn 3 (by omega) (r % 6) (k33T3Fn idx) = t3Fn ⟨15, by omega⟩ := by
      rw [rotFn_mod]; exact hr
    exact h15 idx ⟨r % 6, Nat.mod_lt r (by omega)⟩ (fun k => congrFun hr' k)

/-- Theorem 4b: The 14-vertex commercial Tantrix graph T_3^comm contains an explicit
    8-vertex K_{3,3} subdivision, hence is NON-PLANAR. -/
def T3_comm_K33 : K33Subdivision CommTile3 CommAdj3 :=
  k33Fin8.map
    (fun idx => ⟨k33T3Tile idx, k33T3Tile_is_commercial idx⟩)
    (fun i j h => k33T3Tile_inj i j (congrArg Subtype.val h))
    (fun u v huv => k33T3Tile_adj u v huv)

/-- Explicit 2-coloring of T_3: 8 tiles colored false, 8 tiles colored true.
    Both omitted commercial tiles (11 and 15) have color true, leaving an unbalanced (8, 6) bipartition! -/
def t3BipColor (idx : Fin 16) : Bool :=
  match idx.val with
  | 0 | 2 | 3 | 5 | 7 | 9 | 12 | 13 => false
  | _ => true

theorem t3_adj_switches_color :
    ∀ a b : Fin 16, ∀ p : Fin 6, ∀ r : Fin 6,
      (∀ k : Fin 6, rotFn 3 (by omega) r.val (swapFn 3 (by omega) p.val (t3Fn a)) k = t3Fn b k) →
      a ≠ b → t3BipColor a ≠ t3BipColor b := by
  decide

/-- Simultaneous alternating-path bound:
    (1) count(!c) <= count(c) + 1 always;
    (2) if the path starts with a `true` vertex, count(!c) <= count(c). -/
theorem alternating_count_bounds {V : Type} (c : V → Bool) :
    ∀ L : List V, AdjChain (fun u v => c u ≠ c v) L →
      L.countP (fun x => !c x) ≤ L.countP (fun x => c x) + 1 ∧
      (∀ h, L.head? = some h → c h = true → L.countP (fun x => !c x) ≤ L.countP (fun x => c x)) := by
  intro L
  match L with
  | [] =>
    intro _; exact ⟨by simp, fun _ h => by simp at h⟩
  | [x] =>
    intro _
    constructor
    · cases hcx : c x <;> simp [hcx]
    · intro h hhd hct
      simp at hhd; subst hhd
      simp [hct]
  | x :: y :: rest =>
    intro ⟨hxy, hrest⟩
    obtain ⟨ih1, ih2⟩ := alternating_count_bounds c (y :: rest) hrest
    cases hx : c x <;> cases hy : c y
    · exact absurd (hx.trans hy.symm) hxy
    · have hyt : (y :: rest).countP (fun z => !c z) ≤ (y :: rest).countP (fun z => c z) :=
        ih2 y rfl hy
      constructor
      · simp only [List.countP_cons, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                   Nat.add_zero] at hyt ⊢
        omega
      · intro h hhd hct
        simp at hhd; subst hhd; rw [hx] at hct; exact absurd hct (by decide)
    · constructor
      · simp only [List.countP_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   Nat.add_zero] at ih1 ⊢
        omega
      · intro h hhd hct
        simp only [List.countP_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   Nat.add_zero] at ih1 ⊢
        omega
    · exact absurd (hx.trans hy.symm) hxy

/-- Helper: if a Nodup list L of Fin 16 elements has every element satisfying P (and contains all such elements),
    then L.countP q equals ((List.finRange 16).filter P).countP q. -/
theorem countP_nodup_subset_le {α : Type} [DecidableEq α] (q : α → Bool) :
    ∀ (L M : List α), L.Nodup → (∀ x, x ∈ L → x ∈ M) → L.countP q ≤ M.countP q := by
  intro L
  induction L with
  | nil => intro _ _ _; simp
  | cons x xs ih =>
    intro M hnd hsub
    rw [List.nodup_cons] at hnd
    have hxm : x ∈ M := hsub x List.mem_cons_self
    -- Split M = M₁ ++ x :: M₂ via erase
    have hM_erase : M.countP q = (M.erase x).countP q + if q x then 1 else 0 := by
      clear ih hnd hsub
      induction M with
      | nil => exact absurd hxm List.not_mem_nil
      | cons m ms ihm =>
        by_cases hmx : m = x
        · subst hmx
          simp only [List.erase_cons_head, List.countP_cons]
        · have hxm' : x ∈ ms := by
            simp only [List.mem_cons] at hxm
            rcases hxm with rfl | hm'
            · exact absurd rfl hmx
            · exact hm'
          have hne_xm : (m == x) = false := beq_false_of_ne hmx
          have herase : (m :: ms).erase x = m :: ms.erase x := by
            simp only [List.erase_cons, hne_xm, Bool.false_eq_true, ↓reduceIte]
          rw [herase]
          simp only [List.countP_cons, ihm hxm']
          omega
    have hsub' : ∀ y, y ∈ xs → y ∈ M.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hrec := ih (M.erase x) hnd.2 hsub'
    simp only [List.countP_cons, hM_erase]
    omega

theorem countP_nodup_eq {α : Type} [DecidableEq α] (q : α → Bool) (L M : List α)
    (hndL : L.Nodup) (hndM : M.Nodup) (hiff : ∀ x, x ∈ L ↔ x ∈ M) :
    L.countP q = M.countP q :=
  Nat.le_antisymm
    (countP_nodup_subset_le q L M hndL (fun x hx => (hiff x).mp hx))
    (countP_nodup_subset_le q M L hndM (fun x hx => (hiff x).mpr hx))

/-- The 14 commercial indices in Fin 16 (all indices except 11 and 15). -/
def commIdxList : List (Fin 16) :=
  (List.finRange 16).filter (fun i => i.val != 11 && i.val != 15)

theorem commIdxList_count_false : commIdxList.countP (fun i => !t3BipColor i) = 8 := by decide
theorem commIdxList_count_true  : commIdxList.countP (fun i => t3BipColor i) = 6 := by decide

/-- Theorem 4c: The 14-vertex commercial Tantrix graph T_3^comm has NO Hamiltonian path
    (and hence NO Hamiltonian cycle), because its bipartition is unbalanced (8 vs. 6). -/
theorem T3_comm_no_hamiltonian_path (P : List CommTile3) :
    ¬ IsHamiltonianPath CommAdj3 P := by
  rintro ⟨hnd, hall, hchain⟩
  -- Pull back each vertex u ∈ P to its unique index in Fin 16 using Classical.choose on t3Tile_surj
  let idxOf : CommTile3 → Fin 16 := fun u => Classical.choose (t3Tile_surj u.val)
  have hidx_eq : ∀ u : CommTile3, t3Tile (idxOf u) = u.val :=
    fun u => Classical.choose_spec (t3Tile_surj u.val)
  have hidx_inj : ∀ u v : CommTile3, idxOf u = idxOf v → u = v := by
    intro u v h
    apply Subtype.ext
    rw [← hidx_eq u, ← hidx_eq v, h]
  let Q : List (Fin 16) := P.map idxOf
  have hQ_nodup : Q.Nodup := list_nodup_map_inj hidx_inj P hnd
  have hQ_mem : ∀ i : Fin 16, i ∈ Q ↔ i ∈ commIdxList := by
    intro i
    simp only [Q, List.mem_map, commIdxList, List.mem_filter, List.mem_finRange, true_and,
               Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨u, _, rfl⟩
      have hcomm := u.property
      rw [← hidx_eq u] at hcomm
      constructor
      · intro h11; apply hcomm.1; congr 1; exact Fin.ext h11
      · intro h15; apply hcomm.2; congr 1; exact Fin.ext h15
    · rintro ⟨h11, h15⟩
      have hcomm : IsCommercialTile3 (t3Tile i) := by
        constructor
        · intro heq; exact h11 (congrArg Fin.val (t3Tile_inj i ⟨11, by omega⟩ heq))
        · intro heq; exact h15 (congrArg Fin.val (t3Tile_inj i ⟨15, by omega⟩ heq))
      let u : CommTile3 := ⟨t3Tile i, hcomm⟩
      refine ⟨u, hall u, t3Tile_inj (idxOf u) i (hidx_eq u)⟩
  -- Every adjacent step in Q switches t3BipColor
  have hQ_alt : AdjChain (fun a b => t3BipColor a ≠ t3BipColor b) Q := by
    apply adjChain_map _ P hchain
    intro u v huv
    have hadj : TantrixAdj 3 (by omega) (t3Tile (idxOf u)) (t3Tile (idxOf v)) := by
      rw [hidx_eq u, hidx_eq v]; exact huv
    rw [t3Tile, t3Tile, tantrixAdj_iff_swap_rep] at hadj
    obtain ⟨hne_tile, p, hp, hsw⟩ := hadj
    obtain ⟨r, hr⟩ := Quotient.exact hsw
    have hr' : rotFn 3 (by omega) (r % 6) (swapFn 3 (by omega) p (t3Fn (idxOf u))) = t3Fn (idxOf v) := by
      rw [rotFn_mod]; exact hr
    have hne_idx : idxOf u ≠ idxOf v := fun h => hne_tile (congrArg t3Tile h)
    exact t3_adj_switches_color (idxOf u) (idxOf v) ⟨p, hp⟩ ⟨r % 6, Nat.mod_lt r (by omega)⟩
      (fun k => congrFun hr' k) hne_idx
  -- Apply alternating_count_bounds to Q
  have hbound := (alternating_count_bounds t3BipColor Q hQ_alt).1
  have hnd_comm : commIdxList.Nodup := (List.nodup_finRange 16).filter _
  have hc_false : Q.countP (fun i => !t3BipColor i) = 8 := by
    rw [countP_nodup_eq (fun i => !t3BipColor i) Q commIdxList hQ_nodup hnd_comm hQ_mem]
    exact commIdxList_count_false
  have hc_true : Q.countP (fun i => t3BipColor i) = 6 := by
    rw [countP_nodup_eq (fun i => t3BipColor i) Q commIdxList hQ_nodup hnd_comm hQ_mem]
    exact commIdxList_count_true
  omega

theorem T3_comm_no_hamiltonian_cycle (C : List CommTile3) :
    ¬ IsHamiltonianCycle CommAdj3 C :=
  fun h => T3_comm_no_hamiltonian_path C h.1

/-- Theorem 4d (Polytope / "Tantrix-tope" Degree Obstruction for T_3):
    T_3 has a vertex of exact degree 3 (canonWord 3, ruling out any d >= 4 polytope by Balinski)
    and a vertex with 6 distinct neighbors (BRBYRY, ruling out any d <= 2 polytope),
    while containing a K_{3,3} subdivision (ruling out d = 3 by Steinitz). -/
theorem T3_polytope_degree_obstruction :
    HasDegree 3 (by omega) (t3Tile ⟨0, by omega⟩) 3 ∧
    ∃ N : List (Tile 3 (by omega)), N.Nodup ∧ N.length = 6 ∧
      ∀ v, v ∈ N → TantrixAdj 3 (by omega) (t3Tile ⟨7, by omega⟩) v := by
  constructor
  · have h0 : t3Tile ⟨0, by omega⟩ = Quotient.mk (rotSetoid 3 (by omega)) (canonWord 3) := by
      apply Quotient.sound
      refine ⟨0, ?_⟩
      rw [rotFn_zero]
      funext k
      have hdec : ∀ i : Fin 6, t3Fn ⟨0, by omega⟩ i = canonFn 3 i := by decide
      exact hdec k
    rw [h0]
    exact tantrix_Tn_canon_degree 3 (by omega)
  · let nbrs : List (Fin 16) :=
      [⟨1, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩, ⟨15, by omega⟩]
    have hnd : nbrs.Nodup := by decide
    have hadj : ∀ x : Fin 16, x ∈ nbrs → t3AdjBool ⟨7, by omega⟩ x = true := by decide
    refine ⟨nbrs.map t3Tile, list_nodup_map_inj t3Tile_inj nbrs hnd, rfl, ?_⟩
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact t3Adj_of_bool ⟨7, by omega⟩ x (hadj x hx)

end TantrixGraphs

#print axioms TantrixGraphs.tantrix_connected
#print axioms TantrixGraphs.tantrix_T1_unique
#print axioms TantrixGraphs.tantrix_T2_is_K2
#print axioms TantrixGraphs.tantrix_has_K33_for_all_ge3
#print axioms TantrixGraphs.tantrix_eulerian_iff
#print axioms TantrixGraphs.T3_hamiltonian
#print axioms TantrixGraphs.T3_comm_K33
#print axioms TantrixGraphs.T3_comm_no_hamiltonian_path
#print axioms TantrixGraphs.T3_comm_no_hamiltonian_cycle
#print axioms TantrixGraphs.T3_polytope_degree_obstruction
