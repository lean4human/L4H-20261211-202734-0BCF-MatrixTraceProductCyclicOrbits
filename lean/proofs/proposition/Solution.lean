import Target

private lemma trace_prod_rotate {R : Type*} [CommRing R] {m : ℕ}
    (w : List (Matrix (Fin m) (Fin m) R)) (k : ℕ) :
    Matrix.trace (w.rotate k).prod = Matrix.trace w.prod := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [List.rotate_eq_drop_append_take_mod, List.prod_append, Matrix.trace_mul_comm,
      ← List.prod_append, List.take_append_drop]

private lemma rotate_mul_eq_self {α : Type*} {w : List α} {k : ℕ}
    (h : w.rotate k = w) (c : ℕ) : w.rotate (c * k) = w := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← List.rotate_rotate, ih, h]

private lemma exists_nat_mul_mod_eq_gcd (k n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, (c * k) % n = Nat.gcd k n % n := by
  have hbez : (Nat.gcd k n : ℤ) = (k : ℤ) * Nat.gcdA k n + (n : ℤ) * Nat.gcdB k n :=
    Nat.gcd_eq_gcd_ab k n
  let c : ℕ := Int.toNat (Nat.gcdA k n % (n : ℤ))
  refine ⟨c, ?_⟩
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hmod_nonneg : 0 ≤ Nat.gcdA k n % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
  have hc_cast : (c : ℤ) = Nat.gcdA k n % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have h1 : ((c * k : ℕ) : ℤ) % (n : ℤ) = ((Nat.gcd k n : ℕ) : ℤ) % (n : ℤ) := by
    push_cast
    rw [hc_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm,
      hbez, Int.add_mul_emod_self_left]
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h1)

private lemma rotate_eq_self_iff_gcd {α : Type*} {w : List α} {k n : ℕ}
    (hlen : w.length = n) (hn : 0 < n) :
    w.rotate k = w ↔ w.rotate (Nat.gcd k n) = w := by
  constructor
  · intro hk
    rcases exists_nat_mul_mod_eq_gcd k n hn with ⟨c, hc⟩
    have h1 : w.rotate (Nat.gcd k n) = w.rotate (Nat.gcd k n % w.length) :=
      (List.rotate_mod w (Nat.gcd k n)).symm
    rw [h1, hlen, ← hc, ← hlen, List.rotate_mod]
    exact rotate_mul_eq_self hk c
  · intro hg
    rcases Nat.gcd_dvd_left k n with ⟨c, hc⟩
    rw [hc, mul_comm]
    exact rotate_mul_eq_self hg c

private lemma prod_flatten_replicate {α : Type*} [Monoid α] (u : List α) (d : ℕ) :
    (List.replicate d u).flatten.prod = u.prod ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, List.prod_append, ih, pow_succ']

private lemma length_flatten_replicate {α : Type*} (u : List α) (d : ℕ) :
    (List.replicate d u).flatten.length = d * u.length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, add_comm]

private lemma rotate_flatten_replicate {α : Type*} (u : List α) (d : ℕ) :
    (List.replicate d u).flatten.rotate u.length = (List.replicate d u).flatten := by
  cases d with
  | zero => simp
  | succ d =>
    rw [List.replicate_succ, List.flatten_cons]
    have hrot : (u ++ (List.replicate d u).flatten).rotate u.length =
        (List.replicate d u).flatten ++ u := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    rw [hrot]
    clear hrot
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih,
        ← List.flatten_cons, ← List.replicate_succ]

private lemma getElem_rotate_eq_self {α : Type*} {w : List α} {q : ℕ}
    (hrot : w.rotate q = w) (i : ℕ) (hi : i < w.length) :
    w[(i + q) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w[i] := by
  have h1 : (w.rotate q)[i]'(by rw [List.length_rotate]; exact hi) = w[i] := by
    simp [hrot]
  rw [List.getElem_rotate] at h1
  exact h1

private lemma getElem_mod_of_rotate {α : Type*} {w : List α} {q d : ℕ}
    (hlen : w.length = d * q) (hq : 0 < q) (hrot : w.rotate q = w)
    (i : ℕ) (hi : i < w.length) :
    w[i % q]'(lt_of_lt_of_le (Nat.mod_lt i hq) (by
      have hd : 1 ≤ d := by
        cases d with
        | zero => simp only [zero_mul] at hlen; omega
        | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
      rw [hlen]; exact Nat.le_mul_of_pos_left q hd)) = w[i] := by
  have hqle : q ≤ w.length := by
    have hd : 1 ≤ d := by
      cases d with
      | zero => simp only [zero_mul] at hlen; omega
      | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
    rw [hlen]; exact Nat.le_mul_of_pos_left q hd
  have hstep : ∀ (m r : ℕ) (hr : r < q) (hm : m * q + r < w.length),
      w[m * q + r]'hm = w[r]'(lt_of_lt_of_le hr hqle) := by
    intro m
    induction m with
    | zero => intro r hr hm; simp
    | succ m ih =>
      intro r hr hlt
      have hsucc : (m + 1) * q + r = m * q + r + q := by ring
      have hlt' : m * q + r < w.length := by omega
      have hmod : (m * q + r + q) % w.length = (m + 1) * q + r := by
        rw [← hsucc]; exact Nat.mod_eq_of_lt hlt
      have hgr := getElem_rotate_eq_self hrot (m * q + r) hlt'
      have heq : w[(m + 1) * q + r]'hlt =
          w[(m * q + r + q) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hlt')) := by
        congr 1; exact hmod.symm
      rw [heq, hgr, ih r hr hlt']
  have hdecomp : (i / q) * q + i % q = i := by
    have := Nat.div_add_mod i q
    linarith
  have hlt' : (i / q) * q + i % q < w.length := by rw [hdecomp]; exact hi
  have := hstep (i / q) (i % q) (Nat.mod_lt i hq) hlt'
  have heq : w[(i / q) * q + i % q]'hlt' = w[i]'hi := by congr 1
  rw [← this, heq]

private lemma flatten_replicate_take_eq {α : Type*} {w : List α} {q d : ℕ}
    (hlen : w.length = d * q) (hq : 0 < q) (hrot : w.rotate q = w) :
    (List.replicate d (w.take q)).flatten = w := by
  cases d with
  | zero =>
    simp only [zero_mul] at hlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw; simp
  | succ d' =>
    have hd : 1 ≤ d' + 1 := Nat.succ_le_succ (Nat.zero_le d')
    have hqle : q ≤ w.length := by
      rw [hlen]; exact Nat.le_mul_of_pos_left q hd
    have htakelen : (w.take q).length = q := List.length_take_of_le hqle
    apply List.ext_getElem
    · rw [length_flatten_replicate, htakelen, hlen]
    · intro i hi1 hi2
      have hrep_get : ∀ (k : ℕ) (u : List α) (hu : 0 < u.length) (j : ℕ)
          (hj : j < (List.replicate k u).flatten.length),
          (List.replicate k u).flatten[j]'hj = u[j % u.length]'(Nat.mod_lt j hu) := by
        intro k
        induction k with
        | zero => intro u _ j hj; simp at hj
        | succ k ih =>
          intro u hu j hj
          simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
          by_cases hjlt : j < u.length
          · rw [List.getElem_append_left hjlt]
            congr 1
            exact (Nat.mod_eq_of_lt hjlt).symm
          · have hjge : u.length ≤ j := Nat.le_of_not_lt hjlt
            rw [List.getElem_append_right hjge]
            have hj' : j - u.length < (List.replicate k u).flatten.length := by
              rw [List.length_append] at hj; omega
            rw [ih u hu (j - u.length) hj']
            congr 1
            have : (j - u.length) % u.length = j % u.length := by
              conv_rhs => rw [← Nat.sub_add_cancel hjge, Nat.add_mod_right]
            exact this
      rw [hrep_get (d' + 1) (w.take q) (by rw [htakelen]; exact hq) i hi1]
      simp only [List.getElem_take]
      have hmod_eq : i % (w.take q).length = i % q := by rw [htakelen]
      have h1 : w[i % (w.take q).length]'(by
        rw [hmod_eq]; exact lt_of_lt_of_le (Nat.mod_lt i hq) hqle) =
          w[i % q]'(lt_of_lt_of_le (Nat.mod_lt i hq) hqle) := by
        congr 1
      rw [h1]
      exact getElem_mod_of_rotate hlen hq hrot i hi2

private lemma transition_pow_eq_card {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (q : ℕ) (B : M) :
    let transition : Matrix M M ℕ := fun C D => Nat.card { A : M // C * A = D }
    (transition ^ q) 1 B = Fintype.card { u : Fin q → M // (List.ofFn u).prod = B } := by
  intro transition
  induction q generalizing B with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hB : (1 : M) = B
    · subst hB
      simp only [↓reduceIte]
      symm
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, by simp⟩, fun ⟨u, _⟩ => ?_⟩
      ext i; exact i.elim0
    · simp only [hB, ↓reduceIte]
      symm
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨u, hu⟩ => hB (by simpa using hu)⟩
  | succ q ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hcard_trans : ∀ C : M, transition C B = Fintype.card { A : M // C * A = B } := by
      intro C; exact Nat.card_eq_fintype_card
    simp_rw [ih, hcard_trans]
    have heq : { u : Fin (q + 1) → M // (List.ofFn u).prod = B } ≃
        Σ C : M, { u' : Fin q → M // (List.ofFn u').prod = C } × { A : M // C * A = B } :=
      { toFun := fun ⟨u, hu⟩ =>
          ⟨(List.ofFn (fun i : Fin q => u i.castSucc)).prod,
            ⟨fun i : Fin q => u i.castSucc, rfl⟩,
            ⟨u (Fin.last q), by
              rw [List.ofFn_succ', List.prod_concat] at hu
              exact hu⟩⟩
        invFun := fun ⟨C, ⟨u', hu'⟩, ⟨A, hA⟩⟩ =>
          ⟨Fin.snoc u' A, by
            rw [List.ofFn_succ', List.prod_concat]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [hu', hA]⟩
        left_inv := fun ⟨u, _⟩ => by
          apply Subtype.ext
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨C, ⟨u', hu'⟩, ⟨A, hA⟩⟩ => by
          dsimp only
          have hfront : (fun i : Fin q => Fin.snoc (α := fun _ => M) u' A i.castSucc) = u' := by
            funext i; simp
          have hC : (List.ofFn (fun i : Fin q => Fin.snoc (α := fun _ => M) u' A i.castSucc)).prod = C := by
            rw [hfront, hu']
          cases hC
          simp }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    congr 1; ext C
    exact (Fintype.card_prod _ _).symm

private lemma card_fin_div_gcd_eq {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    (Finset.univ.filter (fun k : Fin n => n / Nat.gcd k.val n = d)).card = d.totient := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  let q := n / d
  have hqn : q * d = n := Nat.div_mul_cancel hdvd
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun k _ => k.val / q) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hgd : Nat.gcd k.val n = q := by
      have hg_dvd : Nat.gcd k.val n ∣ n := Nat.gcd_dvd_right _ _
      have h1 : n / (n / Nat.gcd k.val n) = Nat.gcd k.val n := Nat.div_div_self hg_dvd (ne_of_gt hn)
      rw [hk] at h1
      exact h1.symm
    have hq_dvd_k : q ∣ k.val := hgd ▸ Nat.gcd_dvd_left _ _
    have hlt : k.val / q < d := by
      rw [Nat.div_lt_iff_lt_mul hqpos, mul_comm, hqn]
      exact k.isLt
    have hcop : Nat.Coprime d (k.val / q) := by
      have hmul : q * Nat.gcd (k.val / q) d = Nat.gcd (q * (k.val / q)) (q * d) :=
        (Nat.gcd_mul_left q (k.val / q) d).symm
      rw [Nat.mul_div_cancel' hq_dvd_k, hqn, hgd] at hmul
      have hg1 : Nat.gcd (k.val / q) d = 1 :=
        Nat.eq_of_mul_eq_mul_left hqpos (by simpa using hmul)
      rwa [Nat.Coprime, Nat.gcd_comm]
    exact ⟨Finset.mem_range.mpr hlt, hcop⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hgd₁ : Nat.gcd k₁.val n = q := by
      have h1 := Nat.div_div_self (Nat.gcd_dvd_right k₁.val n) (ne_of_gt hn)
      rw [hk₁] at h1; exact h1.symm
    have hgd₂ : Nat.gcd k₂.val n = q := by
      have h1 := Nat.div_div_self (Nat.gcd_dvd_right k₂.val n) (ne_of_gt hn)
      rw [hk₂] at h1; exact h1.symm
    have h1 : q * (k₁.val / q) = k₁.val := Nat.mul_div_cancel' (hgd₁ ▸ Nat.gcd_dvd_left _ _)
    have h2 : q * (k₂.val / q) = k₂.val := Nat.mul_div_cancel' (hgd₂ ▸ Nat.gcd_dvd_left _ _)
    ext; rw [← h1, ← h2, heq]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrlt, hrcop⟩
    have hlt : q * r < n := by
      rw [← hqn]; exact Nat.mul_lt_mul_of_pos_left hrlt hqpos
    refine ⟨⟨q * r, hlt⟩, ?_, Nat.mul_div_cancel_left r hqpos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hgd : Nat.gcd (q * r) n = q := by
      rw [← hqn, Nat.gcd_mul_left, Nat.gcd_comm, hrcop.gcd_eq_one, mul_one]
    rw [hgd, ← hqn, Nat.mul_div_cancel_left d hqpos]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro R _ _ n m h hn
  let M := Matrix (Fin m) (Fin m) R
  let : Fintype R := Fintype.ofFinite R
  let : DecidableEq R := Classical.decEq R
  let : Fintype M := Fintype.ofEquiv (Fin m → Fin m → R) (Equiv.refl M)
  let : DecidableEq M := Classical.decEq M
  let : NeZero n := ⟨ne_of_gt hn⟩
  let X := { word : List M // word.length = n ∧ Matrix.trace word.prod = h }
  let Orbit := Quot (fun a b : X => ∃ k : Fin n, b.val = a.val.rotate (n - k.val))
  let transition : Matrix M M ℕ := fun B C => Nat.card { A : M // B * A = C }
  let : Fintype X := Fintype.ofEquiv
    { f : Fin n → M // Matrix.trace (List.ofFn f).prod = h }
    { toFun := fun ⟨f, hf⟩ => ⟨List.ofFn f, List.length_ofFn, hf⟩
      invFun := fun ⟨w, hlen, hw⟩ =>
        ⟨fun i => w[i.val]'(by omega), by
          have : List.ofFn (fun i : Fin n => w[i.val]'(by omega)) = w := by
            apply List.ext_getElem (by simp [hlen])
            intro i hi1 hi2; simp
          rw [this]; exact hw⟩
      left_inv := fun ⟨f, _⟩ => by ext i; simp
      right_inv := fun ⟨w, hlen, _⟩ => by
        apply Subtype.ext
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2; simp }
  let : MulAction (Multiplicative (ZMod n)) X :=
    { smul := fun g x =>
        ⟨x.val.rotate (Multiplicative.toAdd g).val,
          by rw [List.length_rotate]; exact x.property.1,
          by rw [trace_prod_rotate]; exact x.property.2⟩
      one_smul := fun x => by
        apply Subtype.ext
        change x.val.rotate (0 : ZMod n).val = x.val
        simp
      mul_smul := fun g₁ g₂ x => by
        apply Subtype.ext
        change x.val.rotate ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val) =
          (x.val.rotate (Multiplicative.toAdd g₂).val).rotate (Multiplicative.toAdd g₁).val
        rw [List.rotate_rotate, ZMod.val_add, add_comm]
        have hlen : x.val.length = n := x.property.1
        simpa [hlen] using List.rotate_mod x.val ((Multiplicative.toAdd g₂).val + (Multiplicative.toAdd g₁).val) }
  have hrel : ∀ a b : X,
      (∃ k : Fin n, b.val = a.val.rotate (n - k.val)) ↔
      (MulAction.orbitRel (Multiplicative (ZMod n)) X).r a b := by
    intro a b
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd (k.val : ZMod n), ?_⟩
      apply Subtype.ext
      change b.val.rotate (k.val : ZMod n).val = a.val
      rw [hk, List.rotate_rotate, ZMod.val_natCast_of_lt k.isLt,
        Nat.sub_add_cancel (le_of_lt k.isLt)]
      have ha : a.val.length = n := a.property.1
      simpa [ha] using List.rotate_length a.val
    · rintro ⟨g, hg⟩
      have hval : b.val.rotate (Multiplicative.toAdd g).val = a.val := congrArg Subtype.val hg
      let r := (Multiplicative.toAdd g).val
      have hr : r < n := (Multiplicative.toAdd g).val_lt
      refine ⟨⟨r, hr⟩, ?_⟩
      rw [← hval, List.rotate_rotate, Nat.add_sub_of_le (le_of_lt hr)]
      have hb : b.val.length = n := b.property.1
      have hrot_b : b.val.rotate n = b.val := by simpa [hb] using List.rotate_length b.val
      exact hrot_b.symm
  have horb_equiv : Orbit ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) X :=
    { toFun := Quot.lift (Quotient.mk _) (fun a b hab => Quotient.sound ((hrel a b).mp hab))
      invFun := Quotient.lift (Quot.mk _) (fun a b hab => Quot.sound ((hrel a b).mpr hab))
      left_inv := fun q => Quot.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  have hburnside : n * Nat.card Orbit =
      ∑ k : Fin n, Fintype.card { x : X // x.val.rotate k.val = x.val } := by
    rw [Nat.card_congr horb_equiv, Nat.card_eq_fintype_card]
    have hcardG : Fintype.card (Multiplicative (ZMod n)) = n := by
      simp [ZMod.card]
    rw [mul_comm]
    conv_lhs => rhs; rw [← hcardG]
    rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative (ZMod n)) X]
    let e : Multiplicative (ZMod n) ≃ Fin n :=
      { toFun := fun g => ⟨(Multiplicative.toAdd g).val, (Multiplicative.toAdd g).val_lt⟩
        invFun := fun k => Multiplicative.ofAdd (k.val : ZMod n)
        left_inv := fun g => by simp
        right_inv := fun k => by ext; simp [ZMod.val_natCast_of_lt k.isLt] }
    refine Fintype.sum_equiv e _ _ (fun g => ?_)
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hfixed : ∀ k : Fin n,
      Fintype.card { x : X // x.val.rotate k.val = x.val } =
      Finset.sum (Finset.univ : Finset M) (fun B =>
        if Matrix.trace (B ^ (n / Nat.gcd k.val n)) = h then
          (transition ^ (n / (n / Nat.gcd k.val n))) 1 B
        else 0) := by
    intro k
    let g := Nat.gcd k.val n
    let d := n / g
    have hg_dvd : g ∣ n := Nat.gcd_dvd_right _ _
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hn
    have hnd : n / d = g := Nat.div_div_self hg_dvd (ne_of_gt hn)
    have hdg : d * g = n := Nat.div_mul_cancel hg_dvd
    rw [hnd]
    have hfix_equiv : { x : X // x.val.rotate k.val = x.val } ≃
        { u : Fin g → M // Matrix.trace ((List.ofFn u).prod ^ d) = h } :=
      { toFun := fun ⟨⟨w, hlen, htr⟩, hrot⟩ =>
          have hrotg : w.rotate g = w := (rotate_eq_self_iff_gcd hlen hn).mp hrot
          have hrep : (List.replicate d (w.take g)).flatten = w :=
            flatten_replicate_take_eq (hlen.trans hdg.symm) hg_pos hrotg
          have hgle : g ≤ w.length := by rw [hlen, ← hdg]; exact Nat.le_mul_of_pos_left g (Nat.div_pos (Nat.le_of_dvd hn hg_dvd) hg_pos)
          ⟨fun i => w[i.val]'(lt_of_lt_of_le i.isLt hgle), by
            have hofFn : List.ofFn (fun i : Fin g => w[i.val]'(lt_of_lt_of_le i.isLt hgle)) = w.take g := by
              apply List.ext_getElem
              · simp [List.length_take_of_le hgle]
              · intro i hi1 hi2; simp
            rw [hofFn, ← prod_flatten_replicate, hrep]
            exact htr⟩
        invFun := fun ⟨u, hu⟩ =>
          ⟨⟨(List.replicate d (List.ofFn u)).flatten,
            by rw [length_flatten_replicate, List.length_ofFn, hdg],
            by rw [prod_flatten_replicate]; exact hu⟩,
           by
            apply (rotate_eq_self_iff_gcd (by rw [length_flatten_replicate, List.length_ofFn, hdg]) hn).mpr
            have := rotate_flatten_replicate (List.ofFn u) d
            rwa [List.length_ofFn] at this⟩
        left_inv := fun ⟨⟨w, hlen, htr⟩, hrot⟩ => by
          apply Subtype.ext; apply Subtype.ext; dsimp only
          have hrotg : w.rotate g = w := (rotate_eq_self_iff_gcd hlen hn).mp hrot
          have hgle : g ≤ w.length := by rw [hlen, ← hdg]; exact Nat.le_mul_of_pos_left g (Nat.div_pos (Nat.le_of_dvd hn hg_dvd) hg_pos)
          have hofFn : List.ofFn (fun i : Fin g => w[i.val]'(lt_of_lt_of_le i.isLt hgle)) = w.take g := by
            apply List.ext_getElem
            · simp [List.length_take_of_le hgle]
            · intro i hi1 hi2; simp
          rw [hofFn]
          exact flatten_replicate_take_eq (hlen.trans hdg.symm) hg_pos hrotg
        right_inv := fun ⟨u, hu⟩ => by
          apply Subtype.ext
          funext i
          dsimp only
          have hlen_u : (List.ofFn u).length = g := List.length_ofFn
          have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hg_dvd) hg_pos
          rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hdpos) with ⟨d', hd_eq⟩
          have hget : ((List.replicate d (List.ofFn u)).flatten)[i.val]'(by
            rw [length_flatten_replicate, hlen_u, hdg]; exact lt_of_lt_of_le i.isLt (Nat.le_of_dvd hn hg_dvd)) =
              (List.ofFn u)[i.val]'(by rw [hlen_u]; exact i.isLt) := by
            have hfl : (List.replicate d (List.ofFn u)).flatten =
                List.ofFn u ++ (List.replicate d' (List.ofFn u)).flatten := by
              rw [hd_eq, List.replicate_succ, List.flatten_cons]
            simp only [hfl]
            exact List.getElem_append_left (by rw [hlen_u]; exact i.isLt)
          rw [hget]
          simp }
    rw [Fintype.card_congr hfix_equiv]
    have hfiber : { u : Fin g → M // Matrix.trace ((List.ofFn u).prod ^ d) = h } ≃
        Σ B : { B : M // Matrix.trace (B ^ d) = h },
          { u : Fin g → M // (List.ofFn u).prod = B.val } :=
      { toFun := fun ⟨u, hu⟩ => ⟨⟨(List.ofFn u).prod, hu⟩, ⟨u, rfl⟩⟩
        invFun := fun ⟨⟨B, hB⟩, ⟨u, hu⟩⟩ => ⟨u, by rw [hu]; exact hB⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨B, hB⟩, ⟨u, hu⟩⟩ => by
          dsimp only
          cases hu
          rfl }
    rw [Fintype.card_congr hfiber, Fintype.card_sigma]
    have htp : ∀ B : M,
        Fintype.card { u : Fin g → M // (List.ofFn u).prod = B } = (transition ^ g) 1 B :=
      fun B => (transition_pow_eq_card g B).symm
    simp_rw [htp]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun B : M => Matrix.trace (B ^ d) = h)
      (by intro B; simp) (fun B => (transition ^ g) 1 B)).symm
  dsimp only
  rw [hburnside]
  simp_rw [hfixed]
  let f : ℕ → ℕ := fun d =>
    Finset.sum (Finset.univ : Finset M) (fun B =>
      if Matrix.trace (B ^ d) = h then (transition ^ (n / d)) 1 B else 0)
  change ∑ k : Fin n, f (n / Nat.gcd k.val n) = ∑ d ∈ n.divisors, d.totient * f d
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Fin n => n / Nat.gcd k.val n)
    (t := n.divisors) (fun k _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), ne_of_gt hn⟩)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
    Finset.sum_const, smul_eq_mul, card_fin_div_gcd_eq hn hd]
